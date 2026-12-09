// CptnTrainer - a standalone in-game trainer
// Copyright (C) 2025-2026 CptnMath
//
// License: GNU Affero General Public License v3 with additional terms
// (attribution is mandatory in any reuse, including AI-generated output).
// See the LICENSE file at the repository root. This notice must not be
// removed.

//! ============================================================================
//! CptnTrainer
//! Created by CptnMath
//!
//! Created by CptnMath for CptnTrainer.
//!
//! You are welcome to learn from, reference, and build upon this project.
//! If you use, modify, redistribute, or include any part of this code in
//! your own project, please give proper credit.
//!
//! Attribution is appreciated:
//! - Credit: CptnMath
//! - Original project: CptnTrainer
//! - GitHub: https://github.com/CptnMathh/CptnTrainer
//!
//! Please do not claim this project or its original code as your own.
//!
//! If you share a project based on CptnTrainer, please mention the original
//! author and link back to the original repository.
//!
//! Thanks for respecting the work behind this project.
//!
//! ============================================================================
//! Copyright (c) 2026 CptnMath
//! ============================================================================

use std::collections::VecDeque;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::atomic::{
    AtomicBool, AtomicI32, AtomicI64, AtomicU32, AtomicU64, AtomicUsize, Ordering,
};
use std::sync::{Mutex, OnceLock};
use std::time::Duration;

use super::mem;
use super::natives::{self, Natives};
use super::pe::Image;
use super::scriptthread::{self, Want};
use super::sites::{self as places, Site, Sites};
use crate::model::Value;

/// The title's deferred call takes four words: what the function is given,
/// the function, how its argument is copied into the queue and how the copy
/// is dropped (the pattern of `Site::Defer` fills them in that order).
#[repr(C)]
struct Closure {
    data: *mut u32,
    call: unsafe extern "win64" fn(*mut u32),
    copy: unsafe extern "win64" fn(*mut u32, *const u32),
    drop: unsafe extern "win64" fn(*mut u32),
}

/// The closure's three words must stay callable after this module is
/// gone: the title's deferred queue can still hold an entry when the
/// trainer unloads (a paused title drains nothing, and the queue's own
/// bookkeeping may call `copy`/`drop` even later). They point into a
/// page of ours that is never freed — `call` jumps to [`deferred`] until
/// [`quiet_closures`] rewrites it to a bare `ret`, `copy` is the ticket
/// copy itself and `drop` a `ret`, all of it valid with no code of ours
/// left. Offsets into the page.
const CLOSURE_CALL: usize = 0;
const CLOSURE_COPY: usize = 0;
const CLOSURE_DROP: usize = 0;
/// The page [`closure_page`] made, 0 until then.
static CLOSURE_PAGE: AtomicUsize = AtomicUsize::new(0);

/// The page the closure's words point into, made once and never freed:
/// a queued entry calling it after the unload finds working code.
fn closure_page() -> usize {
    let page = CLOSURE_PAGE.load(Ordering::Relaxed);
    if page != 0 {
        return page;
    }
    use windows_sys::Win32::System::Memory::{
        MEM_COMMIT, MEM_RESERVE, PAGE_EXECUTE_READWRITE, VirtualAlloc,
    };
 // SAFETY: reserves one committed page of ours, anywhere.
    let page = unsafe {
        VirtualAlloc(
            std::ptr::null(),
            0x1000,
            MEM_COMMIT | MEM_RESERVE,
            PAGE_EXECUTE_READWRITE,
        )
    } as usize;
    if page == 0 {
        return 0;
    }
    let deferred_addr = deferred as *const () as usize;
    let mut code = vec![0u8; 0x1000];
 // call.
    code[0..6].copy_from_slice(&[0xFF, 0x25, 0, 0, 0, 0]);
    code[6..14].copy_from_slice(&(deferred_addr as u64).to_le_bytes());
 // copy: the ticket's four bytes, null-checked, then ret — what
 // `copy_ticket` does, with no code of ours needed.
    code[CLOSURE_COPY..CLOSURE_COPY + 15].copy_from_slice(&[
        0x48, 0x85, 0xC9, 0x74, 0x09, 0x48, 0x85, 0xD2, 0x74, 0x04, 0x8B, 0x02, 0x89, 0x01, 0xC3,
    ]);
 // drop: nothing to drop.
    code[CLOSURE_DROP] = 0xC3;
 // SAFETY: the page is ours, committed and writable.
    unsafe { std::ptr::copy_nonoverlapping(code.as_ptr(), page as *mut u8, code.len()) };
    CLOSURE_PAGE.store(page, Ordering::Relaxed);
    page
}

/// Rewrites the closure page's `call` trampoline to a bare `ret`, every
/// thread held for the write: an entry the title's queue still holds
/// then does nothing instead of calling code this module is about to
/// lose. The page itself is never freed.
pub(super) fn quiet_closures() {
    let page = CLOSURE_PAGE.load(Ordering::Relaxed);
    if page == 0 {
        return;
    }
    let _held = crate::game::hold_threads();
 // SAFETY: the page is ours and writable.
    unsafe { (page as *mut u8).write_unaligned(0xC3) };
}

/// What the menu (or the test script) asks the title's thread to do.
#[derive(Clone, Debug, PartialEq)]
enum Request {
 /// One of the title's own cheats, by its number in the title's table.
    Cheat(u32),
 /// The player's wanted level; 0 clears it.
    Wanted(i32),
 /// The time of day.
    Time {
        hour: i32,
        minute: i32,
        second: i32,
    },
 /// The hour, the minute kept.
    Hour(i32),
 /// So many hours on (or back).
    Hours(i32),
 /// The clock stopped or running.
    ClockPaused(bool),
 /// The weather type with this index, kept until [`Request::WeatherFree`].
    Weather(u32),
 /// The weather forced to what it is now.
    WeatherFreeze,
    WeatherFree,
 /// The ped's position written for so many frames
 /// (`CPTNTRAINER_GAME_ACTIONS_WARP=1`). Relative: added to where the ped is
 /// when the request is taken.
    Warp {
        to: [f32; 3],
        relative: bool,
        frames: u32,
    },
 /// A vehicle of this model key ([`model_key`]) made by the title's
 /// vehicle spawn, as its vehicle cheats make theirs (ahead of the
 /// player; the vehicle the spawn made before goes, as with the cheats).
    Spawn(u64),
 /// The player's ped invincible or not: SET_ENTITY_INVINCIBLE on
 /// PLAYER_PED_ID's reference ([`natives`]).
    God(bool),
 /// The player's ped set at a place by the title's own teleport:
 /// SET_ENTITY_COORDS on PLAYER_PED_ID's reference.
    Teleport {
        to: [f32; 3],
    },
 /// palmline's multi-slot positions: save the player into slot `i`
 /// (0-9), or jump back to it.
    SaveSlot(usize),
    TeleportSlot(usize),
 /// palmline's spawn management: retire the last vehicle the
 /// trainer spawned, or every one of them.
    RemoveLastSpawn,
    RemoveAllSpawns,
 /// The saved body spawned and taken (the script-thread spawn).
    PlaySaved,
 /// Save the model of the NPC the player currently controls to one
 /// named character slot, or play a model already stored there.
    SaveCharacterSlot(usize),
    PlayCharacterSlot(usize),
 /// Spawn a catalog model and switch the player into it once it lands.
    PlayModel(u64),
 /// Spawn the catalogued model nearby as a plain person (no switch).
    SpawnModel(u64),
 /// palmline's micro teleports: forward through walls (50 m) and
 /// straight up (20 m).
    NudgeForward,
    NudgeUp,
 /// palmline's bring-nearest: the closest vehicle moved to the
 /// player, on its wheels.
    BringNearestVehicle,
 /// palmline's get-in-last-spawn: the player put at the wheel of
 /// the newest spawned vehicle still around.
    EnterLastSpawn,
 /// The player set at the map's active waypoint
 /// (IS_WAYPOINT_ACTIVE, then GET_ACTIVE_WAYPOINT_COORDS, then
 /// [`Request::Teleport`]).
    Waypoint,
 /// palmline's unit controls: the engine flipped, the doors all
 /// opened or shut, the lights cycled, the hazard lights set.
    VehicleEngine,
    VehicleDoors,
    VehicleLights,
    VehicleHazards(bool),
 /// palmline's autopilot: the car driven to the map's waypoint
 /// (true), the driving task cleared (false).
    Autopilot(bool),
 /// palmline's body-switching: become the nearest person within
 /// 10 m, or back to the player's own ped.
    PlayNearest,
    BackToMe,
 /// palmline's teleport to the mission objective: the mission GPS
 /// route's end; nuke: nine explosions at the waypoint.
    TeleportObjective,
    NukeWaypoint,
 /// palmline's bodyguards: the ped creation submitted to the
 /// script tasks; the poll finishes it. The usize is the count.
    SpawnGuards(usize),
    DismissGuards,
 /// palmline's ped spawner: the model, the count, what the ped
 /// becomes (2 plain, 3 enemy).
    SpawnPeds {
        model: u64,
        count: usize,
        kind: u8,
    },
    SpawnCopyNearest,
 /// palmline's skip checkpoint: the mission's own skip-stage event.
    SkipCheckpoint,
 /// palmline's personal vehicle: claim the current car, bring it
 /// to the player, drop the claim.
    MakeMine,
    BringMine,
    ForgetMine,
 /// palmline's tracker removal: the installed anti-theft mod stripped
 /// from the closest vehicle's component list.
    RemoveTracker,
 /// The player's ped set so many metres above (or below) its place in
 /// the world (GET_ENTITY_COORDS, then [`Request::Teleport`]).
    Lift(f32),
 /// 10 000 added to the wallet's cash (`bank` picks the bank
 /// balance): the HUD provider's plain-memory write.
 /// The stats attempt on every candidate money stat (`bank` picks
 /// the bank-flavoured names): IS_VALID, then increment/set; each
 /// answer is in the log.
 /// The decorator attempt on the player's ped for every candidate
 /// property name (`bank` picks the bank-flavoured names): exist,
 /// read, set, read again; each answer is in the log.
 /// The live vehicle's locks and wanted state cleared, with its map blip
 /// removed. This does not edit the anti-theft tracker in a garage record.
    VehicleClean,
 /// A native by its hash with these argument slots, its first four result
 /// slots into the log (for tests: the arguments are the caller's to get
 /// right).
    Native {
        hash: u64,
        args: Vec<u64>,
    },
 /// A native of the menu's flags ([`FLAGS`]) on the ped, the player's
 /// index, the player's vehicle or nothing, `args` after the target's
 /// own slots.
    Flag {
        id: &'static str,
    },
 /// A native by its hash on the ped, the player's index, the player's
 /// vehicle or nothing, `args` after the target's own slots (the menu's
 /// one-shot actions: repair, clean…).
    NativeOn {
        target: NativeTarget,
        hash: u64,
        args: Vec<u64>,
    },
 /// The animpostfx stacks' strengths zeroed once (the "no vignette"
 /// experiment); `work` repeats it while the toggle is on.
    Vignette,
 /// The map's fog of war revealed on a grid around the player.
    RevealMap,
 /// Cash granted through the title's inventory reward path, in
 /// batches until the balance catches up (the CptnTrainer approach).
    AddCash(i64),
 /// The wallet's cash synced to this total: the grant is the
 /// difference against the balance the title reports, so spending
 /// and asking again only tops up what is missing.
    AddCashTo(i64),
 /// Noclip on or off: the ped (or its vehicle) frozen, collision off,
 /// moved by the camera each update (the CptnTrainer approach).
    Noclip(bool),
 /// Four attribute ranks (0-100) for one character (CptnTrainer).
    Attributes {
        character: usize,
        ranks: [i32; 4],
    },
 /// One attribute rank (0-100) for one character (CptnTrainer; the
 /// menu's per-attribute numbers).
    Attribute {
        character: usize,
        attribute: usize,
        rank: i32,
    },
 /// Relationship points (0-100) (CptnTrainer).
    Relationship(i32),
 /// A criminal record level (0-3) for one character (CptnTrainer).
    Criminal {
        character: usize,
        level: i32,
    },
 /// The CE table's criminal status: mode 0 natural, 1-4 the records
 /// Psycho, Violent, Hardened, Professional — written on every
 /// protagonist hash through the temperament score.
    CriminalStatus(usize),
 /// MISC::CLEAR_AREA around the player at [`CLEAR_RADIUS`].
    ClearArea,
 /// MISC::SET_TIME_SCALE with this rate (1.0 restores).
    TimeScale(f32),
 /// A weapon's 32-bit hash granted through the title's inventory
 /// request path (CptnTrainer's `acquire_weapon`).
    AcquireWeapon(u32),
 /// What the runtime sees of the title, into the log.
    Info,
}

/// What a [`Request::NativeOn`] or a flag's call is made on.
#[derive(Clone, Copy, Debug, PartialEq)]
enum NativeTarget {
 /// PLAYER_PED_ID's reference (two slots).
    Ped,
 /// PLAYER_ID's index (one slot).
    #[allow(dead_code)]
    Player,
 /// GET_PLAYERS_LAST_VEHICLE's reference (two slots).
    Vehicle,
 /// No target: the native takes only `args`.
    Global,
}

/// The title's functions, each at the address its pattern gave.
struct Game {
    base: usize,
    size: usize,
    sites: Sites,
    cheats_update: unsafe extern "win64" fn(),
    defer: unsafe extern "win64" fn(u32, *const Closure),
 /// The title's natives by hash ([`natives::scan`]).
    natives: Natives,
}

static GAME: OnceLock<Game> = OnceLock::new();
static QUEUE: Mutex<VecDeque<Request>> = Mutex::new(VecDeque::new());
/// Times the hook ran (the title's update steps), and times our deferred
/// work ran: inside the hook's own call, and later, at the queue's point of
/// rest.
static FRAMES: AtomicU64 = AtomicU64::new(0);
/// The frame the last vehicle spawn was asked on: the title's spawn
/// function is synchronous and can block when asks overlap.
static LAST_SPAWN_CALL: AtomicU64 = AtomicU64::new(0);
static RAN_AT_ONCE: AtomicU64 = AtomicU64::new(0);
static RAN_LATER: AtomicU64 = AtomicU64::new(0);
static IN_HOOK: AtomicBool = AtomicBool::new(false);
/// The threads the hook and the work last ran on.
static HOOK_THREAD: AtomicU64 = AtomicU64::new(0);
static WORK_THREAD: AtomicU64 = AtomicU64::new(0);
/// A panic in our work: nothing more is done in the title.
static BROKEN: AtomicBool = AtomicBool::new(false);
/// The wanted level last seen (-1: not yet), and whether the menu wants it
/// read again.
static WANTED: AtomicI32 = AtomicI32::new(-1);
static SAMPLE: AtomicBool = AtomicBool::new(false);
static NEVER_WANTED: AtomicBool = AtomicBool::new(false);
/// The wanted ceiling the menu wants enforced: -1 the title's own, 0
/// while never wanted is on, 6 while the slider's sixth star is up.
/// palmline's tick re-asserts it — the title puts its own cap back when
/// the wanted state changes, so a one-shot write does not survive.
/// (palmline's values are 0-6: nothing above MAX_LEVEL is valid.)
static WANTED_CAP: AtomicI32 = AtomicI32::new(-1);
/// The ceiling last written through here: the transition back to the
/// title's own restores the default once rather than every tick.
static CAP_WAS: AtomicI32 = AtomicI32::new(-1);
/// God mode as last asked, and the update it was last given to the title
/// at: kept up (a ped made anew, after a death or a switch of character, is
/// not invincible).
static GOD: AtomicBool = AtomicBool::new(false);
static GOD_AT: AtomicU64 = AtomicU64::new(0);
/// The menu's native toggles that are on ([`FLAGS`]): kept up on the
/// title's thread while on, so a ped or vehicle made anew gets them again.
static FLAGS_ON: Mutex<std::collections::BTreeSet<&'static str>> =
    Mutex::new(std::collections::BTreeSet::new());
/// Whether any flag is on: lets [`work_waits`] skip the upkeep check.
static FLAGS_ANY: AtomicBool = AtomicBool::new(false);
static FLAGS_AT: AtomicU64 = AtomicU64::new(0);
/// No traffic: the title's "this frame" density natives are given a zero
/// multiplier on every update while on (they forget it otherwise).
static NO_TRAFFIC: AtomicBool = AtomicBool::new(false);
/// Infinite fuel and nitro: the tank's fraction, its floor and the nitro
/// level are set back to full on the title's thread while on (the
/// consumption scale alone did not hold).
static FUEL_KEEP: AtomicBool = AtomicBool::new(false);
/// Nitro: the mod part installed on the player's vehicle and the
/// nitro kept charged while on. The vehicle's two slots the mod was
/// last installed on: a new vehicle (spawned or entered) gets it again.
static NITRO: AtomicBool = AtomicBool::new(false);
static NITRO_VEH: Mutex<Option<[u64; 2]>> = Mutex::new(None);
/// Weapon damage multiplier (the CE table's): on, the f32 multiplier
/// (1-100) and the weapon hash it was last set on — a weapon change
/// restores the old one's modifier to 1.0 first. `WPN_HASH_OUT` is the
/// pointer slot GET_CURRENT_PED_WEAPON writes the weapon hash into.
static WPN_DMG_ON: AtomicBool = AtomicBool::new(false);
static WPN_DMG_MULT: AtomicU64 = AtomicU64::new(10.0f32.to_bits() as u64);
static WPN_DMG_LAST: AtomicU64 = AtomicU64::new(0);
static WPN_HASH_OUT: AtomicU64 = AtomicU64::new(0);
/// Slow motion through MISC::SET_TIME_SCALE: the f32 rate asked for
/// (1.0 is the title's own) and whether the toggle is on — `work`
/// re-asserts it while on and the drain gives 1.0 back.
static SLOWMO_ON: AtomicBool = AtomicBool::new(false);
/// palmline's skip cutscenes: the toggle, the frame the playing cutscene
/// was first seen (0 = none), and whether this one was given up on.
static SKIP_CUTSCENES: AtomicBool = AtomicBool::new(false);
static SCENE_FIRST: AtomicU64 = AtomicU64::new(0);
static SCENE_GAVE_UP: AtomicBool = AtomicBool::new(false);
/// palmline's hide HUD: no interface on screen while on.
static HIDE_HUD: AtomicBool = AtomicBool::new(false);
/// palmline's no black bars: cinematics without the letterbox strips.
static NO_BARS: AtomicBool = AtomicBool::new(false);
/// palmline's fast run: the toggle, and the multiplier slot's place and
/// what the title had in it, for the restore.
static FAST_RUN: AtomicBool = AtomicBool::new(false);
static RUN_HELD: Mutex<Option<(usize, f32)>> = Mutex::new(None);
/// palmline's speedometer: the toggle, the speed in m/s as the f32's
/// bits (NaN away from a vehicle), the model's estimated top the same
/// way, and the first-person camera's state.
static SPEEDO_ON: AtomicBool = AtomicBool::new(false);
static SPEEDO_SPEED: AtomicU32 = AtomicU32::new(0x7fc0_0000);
static SPEEDO_TOP: AtomicU32 = AtomicU32::new(0);
static SPEEDO_FP: AtomicBool = AtomicBool::new(false);
static SPEEDO_VEHICLE: AtomicU64 = AtomicU64::new(0);

/// One ESP rectangle in screen space (fractions of the frame), palmline's
/// frame and text as the hud thread's snapshot unit: the colour, the
/// distance line and the vehicle's name under it when known.
#[derive(Clone)]
pub struct EspMark {
    pub x: f32,
    pub y: f32,
    pub w: f32,
    pub h: f32,
    pub colour: [u8; 3],
    pub label: String,
    pub sub: String,
}

/// palmline's ESP: the mode (0 off, 1 people, 2 vehicles, 3 both), the
/// step into [`ESP_RANGES_M`], and the hud thread's snapshot.
static ESP_MODE: AtomicUsize = AtomicUsize::new(0);
static ESP_RANGE: AtomicUsize = AtomicUsize::new(1);
pub(crate) static ESP_MARKS: Mutex<Vec<EspMark>> = Mutex::new(Vec::new());
/// The range steps of palmline's ESP, metres.
pub(crate) const ESP_RANGES_M: [f32; 4] = [50.0, 100.0, 200.0, 400.0];
/// palmline's super strength: the toggle, and the melee target's last
/// health — a drop while it is the same entity is the hit.
static SUPER_STRENGTH: AtomicBool = AtomicBool::new(false);
static STRUCK: Mutex<([u64; 2], u32)> = Mutex::new(([0; 2], 0));
/// palmline's vehicle unit controls: the hazard lights and the lights
/// mode (0 as the game has them, then forced on, then forced off), and
/// the autopilot's state.
static HAZARDS: AtomicBool = AtomicBool::new(false);
static LIGHT_MODE: AtomicUsize = AtomicUsize::new(0);
static AUTOPILOT: AtomicBool = AtomicBool::new(false);
/// palmline's body-switching: the player's own ped while borrowed.
static SWAP_ORIGINAL: Mutex<Option<[u64; 2]>> = Mutex::new(None);
/// palmline's auto-skip: the toggle, and the frame the player went
/// down (the high bit: the screen has faded since), palmline's thirty
/// seconds window.
static FAIL_SKIP: AtomicBool = AtomicBool::new(false);
static FAIL_ARMED: AtomicU64 = AtomicU64::new(0);
const FAIL_WINDOW_FRAMES: u64 = 1800;
const FAIL_FADED: u64 = 1 << 63;
/// palmline's riot: the toggle and the peds already turned (at most
/// 200, the oldest forgotten) so they calm down when it goes off.
static RIOT_ON: AtomicBool = AtomicBool::new(false);
static RIOTERS: Mutex<Vec<[u64; 2]>> = Mutex::new(Vec::new());

/// palmline's scriptspawn: a ped creation submitted to the title's
/// script tasks, polled across frames until the task reports done —
/// blocking the title's thread would stall the very scheduler that
/// completes it, so the machine sleeps between frames, not within.
struct PedSpawnJob {
 /// Where the spawn is: the submit or the polls, both run inside
 /// the title's script threads — the creation natives find their
 /// caller's script through the thread's TLS, they answer nothing
 /// on the main thread. The answers come back on channels.
    state: SpawnState,
 /// What the ped becomes when it lands: 1 bodyguard, 2 plain person
 /// (palmline's spawn — stands still, armed when a cop), 3 enemy.
    kind: u8,
 /// Kept so a successful body switch can persist the exact model.
    model: u64,
 /// True only for the one startup restore; failed attempts may retry.
    restore: bool,
 /// The frame the request was made on; 300 frames is the give-up.
    frame0: u64,
}

/// palmline's scriptspawn machine, spread across the script threads:
enum SpawnState {
 /// The creation was posted, the pin's holder and the owning
 /// thread's id come back on the channel.
    Submitting(std::sync::mpsc::Receiver<Result<([u64; 4], u32), String>>),
 /// The task is pinned; a poll at a time is in flight on the
 /// thread that owns it.
    Polling {
 /// The pin's hold on the task: the handle is the first slot.
        holder: [u64; 4],
 /// The script thread the task belongs to.
        thread: u32,
 /// The poll in flight, when one is.
        waiting: Option<std::sync::mpsc::Receiver<PollAnswer>>,
    },
}

/// What a poll of the task answers inside the script thread.
enum PollAnswer {
 /// Status 5: the pin is already released, the error slot and the
 /// entity's two slots are in.
    Done(u64, [u64; 2]),
 /// Not yet, or the task would not read.
    NotYet,
}

static SPAWN_JOBS: Mutex<Vec<PedSpawnJob>> = Mutex::new(Vec::new());
/// The bodyguards in the world, for the dismissal and the count.
static GUARDS_LIST: Mutex<Vec<[u64; 2]>> = Mutex::new(Vec::new());
/// How many guards one press asks for: palmline's sizes cycle.
static GUARD_COUNT: AtomicUsize = AtomicUsize::new(0);
const GUARD_SIZES: [usize; 4] = [1, 2, 3, 5];
/// palmline's personal vehicle: the claimed car's guid, this session
/// (a guid does not survive the title's reloads — the garage that
/// respawns a copy is the full system, this is the honest core).
static MY_CAR: Mutex<Option<[u64; 2]>> = Mutex::new(None);
/// The ten position slots (palmline's multi-slot saves): x, y, z and
/// the heading, written through to the settings file on every save.
static POS_SLOTS: [Mutex<Option<[f32; 4]>>; 10] = [const { Mutex::new(None) }; 10];
/// The slot the save action writes (the menu's picker, 0-9).
static SLOT_INDEX: AtomicUsize = AtomicUsize::new(0);
/// Ten named character models. Slots store one model key, never nearby
/// ped handles or multiple entities from the world.
static PED_SLOTS: [Mutex<Option<u64>>; 10] = [const { Mutex::new(None) }; 10];
static PED_SLOT_INDEX: AtomicUsize = AtomicUsize::new(0);
/// palmline's continuous car care toggles.
static CAR_FIX_ON: AtomicBool = AtomicBool::new(false);
static CAR_CLEAN_ON: AtomicBool = AtomicBool::new(false);
/// palmline's fly: the toggle, the speed (f32 bits, 12 m/s like their
/// Normal), and whether the gravity/ragdoll pin was planted.
static FLY_ON: AtomicBool = AtomicBool::new(false);
static FLY_SPEED: AtomicU64 = AtomicU64::new(12.0f32.to_bits() as u64);
static FLY_PINNED: AtomicBool = AtomicBool::new(false);
/// The Fly row's speeds after Off: palmline's Slow, Normal, Fast, Very fast.
const FLY_STEPS: [f32; 4] = [4.0, 12.0, 35.0, 90.0];
/// palmline's freecam: the toggle, the camera handle, its place and
/// the frozen entity, and the last tick's instant for the frame delta.
static FREECAM_ON: AtomicBool = AtomicBool::new(false);
static FREECAM_CAM: AtomicU64 = AtomicU64::new(0);
/// One tick in the queue at a time: posting every frame otherwise
/// stacks copies of the same move job whenever the script threads are
/// busy — wasted work, and a longer race window at teardown.
static FREECAM_QUEUED: AtomicBool = AtomicBool::new(false);
static FREECAM_AT: Mutex<([f32; 3], Option<[u64; 2]>)> = Mutex::new(([0.0; 3], None));
static FREECAM_LAST: Mutex<Option<std::time::Instant>> = Mutex::new(None);
/// palmline's story-killable: the toggle and the characters already
/// turned (hashes — turned back when the toggle goes off).
static KILLABLE_ON: AtomicBool = AtomicBool::new(false);
static KILLABLE_LIST: Mutex<Vec<u64>> = Mutex::new(Vec::new());

/// The slots as the settings file left them, at startup: `pos1` to
/// `pos10`, "x,y,z,heading" — a bad line leaves its slot empty.
pub(crate) fn restore_pos_slots(saved: &[(String, String)]) {
    for i in 0..10 {
        let key = format!("pos{}", i + 1);
        let Some((_, v)) = saved.iter().find(|(k, _)| *k == key) else {
            continue;
        };
        let f: Vec<f32> = v.split(',').filter_map(|w| w.trim().parse().ok()).collect();
        if f.len() == 4 && f[..3].iter().all(|c| c.is_finite() && c.abs() < 1.0e6) {
            *POS_SLOTS[i].lock().unwrap_or_else(|e| e.into_inner()) =
                Some([f[0], f[1], f[2], f[3]]);
        }
    }
}

/// One slot written through to the settings file.
fn write_pos_slot(i: usize, at: [f32; 4]) {
    write_key(
        &format!("pos{}", i + 1),
        format!("{:.2},{:.2},{:.2},{:.2}", at[0], at[1], at[2], at[3]),
    );
}

/// One `key=value` of the settings file written through; an empty
/// value takes the key out.
fn write_key(key: &str, value: String) {
    let mut lines = crate::settings::load();
    lines.retain(|(k, _)| k != key);
    if !value.is_empty() {
        lines.push((key.to_owned(), value));
    }
    crate::settings::save(&lines);
}

/// The slots' names, typed by the player (`pos1_name`.. / `ped1_name`..).
static POS_NAMES: [Mutex<String>; 10] = [const { Mutex::new(String::new()) }; 10];
static PED_NAMES: [Mutex<String>; 10] = [const { Mutex::new(String::new()) }; 10];
/// The body last played as (its model key, `player_body`): none is the
/// protagonist's own — cleared by Back to yourself.
static BODY_SAVED: Mutex<Option<u64>> = Mutex::new(None);
/// The start's restore: the first frame it may run on (0: not armed).
static RESTORE_AT: AtomicU64 = AtomicU64::new(0);
static RESTORE_TRIES: AtomicUsize = AtomicUsize::new(0);

/// A typed name made safe for the settings file: one line, no `=`,
/// at most 24 characters.
fn clean_name(name: &str) -> String {
    name.chars()
        .filter(|c| !c.is_control() && *c != '=' && *c != '#')
        .take(24)
        .collect::<String>()
        .trim()
        .to_owned()
}

/// The slot behind a position row or character row. The bool is true for
/// position slots; rename actions resolve to the currently picked slot.
fn slot_of(id: &str) -> Option<(bool, usize)> {
    match id {
        "teleport.slot_rename" | "teleport.slot_save" => {
            return Some((true, SLOT_INDEX.load(Ordering::Relaxed)));
        }
        "people.slot_rename" | "people.slot_save" => {
            return Some((false, PED_SLOT_INDEX.load(Ordering::Relaxed)));
        }
        _ => {}
    }
    let (position, n) = if let Some(n) = id.strip_prefix("teleport.slot") {
        (true, n)
    } else if let Some(n) = id.strip_prefix("people.slot") {
        (false, n)
    } else {
        return None;
    };
    n.parse::<usize>()
        .ok()
        .filter(|n| (1..=10).contains(n))
        .map(|n| (position, n - 1))
}

/// A catalog row id is a full 64-bit model key, accepted only for a bundled
/// ped or animal name.
fn catalog_model_key(id: &str) -> Option<u64> {
    let key = u64::from_str_radix(id.strip_prefix("people.model_")?, 16).ok()?;
    crate::peds::find(key).map(|_| key)
}

/// The spawn catalogue rows' model key (`people.spawnped_<hex>`), if the
/// row is one and the model is in the bundled list.
pub(crate) fn catalog_spawn_key(id: &str) -> Option<u64> {
    let key = u64::from_str_radix(id.strip_prefix("people.spawnped_")?, 16).ok()?;
    crate::peds::find(key).map(|_| key)
}

/// Whether row `id` takes a typed name.
pub(crate) fn renamable(id: &str) -> bool {
    slot_of(id).is_some()
}

/// Row `id`'s slot renamed (an empty name clears it).
pub(crate) fn rename_slot(id: &str, name: &str) -> Result<Option<String>, String> {
    let (position, i) = slot_of(id).ok_or("this row takes no name")?;
    let name = clean_name(name);
    if position {
        *POS_NAMES[i].lock().unwrap_or_else(|e| e.into_inner()) = name.clone();
        write_key(&format!("pos{}_name", i + 1), name.clone());
    } else {
        *PED_NAMES[i].lock().unwrap_or_else(|e| e.into_inner()) = name.clone();
        write_key(&format!("ped{}_name", i + 1), name.clone());
    }
    Ok(Some(if name.is_empty() {
        format!("Slot {} name cleared.", i + 1)
    } else {
        format!("Slot {} is \"{name}\".", i + 1)
    }))
}

/// What a row shows after its label: a position slot's name, saved or
/// empty; Back to yourself, the body you are kept in across restarts.
pub(crate) fn slot_suffix(id: &str) -> Option<String> {
 // The save/rename rows carry the last-touched index for the entry
 // machinery, but they are not slots themselves — no suffix on them.
    if matches!(
        id,
        "teleport.slot_rename" | "teleport.slot_save" | "people.slot_rename" | "people.slot_save"
    ) {
        return None;
    }
    if id == "people.back_to_me" {
 // The saved body's key is the title's business, not the user's —
 // no hex on the row.
        return BODY_SAVED
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .map(|_| "  \u{2014} body saved".to_string());
    }
    let (position, i) = slot_of(id)?;
    if position {
        let at = *POS_SLOTS[i].lock().unwrap_or_else(|e| e.into_inner());
        let name = POS_NAMES[i]
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone();
        Some(match at {
            None => "  \u{2014} empty".into(),
            Some(_) if !name.is_empty() => format!("  \u{2014} {name}"),
            Some(a) => format!("  \u{2014} saved ({:.0}, {:.0})", a[0], a[1]),
        })
    } else {
        let model = *PED_SLOTS[i].lock().unwrap_or_else(|e| e.into_inner());
        let name = PED_NAMES[i]
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone();
        Some(match (model, name.is_empty()) {
            (None, _) => "  \u{2014} empty".into(),
            (Some(_), false) => format!("  \u{2014} {name}"),
            (Some(key), true) => format!("  \u{2014} saved {key:#x}"),
        })
    }
}

/// The small saves the settings file keeps beyond the toggles: the car
/// care, the fly speed, the guard count, the saved body.
pub(crate) fn extra_saves() -> Vec<(String, String)> {
    let on = |b: bool| if b { "1".to_owned() } else { "0".to_owned() };
    let mut v = vec![];
    if let Some(k) = *BODY_SAVED.lock().unwrap_or_else(|e| e.into_inner()) {
        v.push(("player_body".to_owned(), format!("{k:x}")));
    }
 // The flags the user keeps across sessions: weapons anywhere,
 // infinite ammo, first person, no vignette — and the clock sync
 // and clear-area radius below.
    let flags = FLAGS_ON.lock().unwrap_or_else(|e| e.into_inner());
    for (key, id) in [
        ("weapons_anywhere", "weapons.anywhere"),
        ("infinite_ammo", "weapons.infinite_ammo"),
        ("first_person", "player.first_person"),
        ("no_vignette", "display.no_vignette"),
    ] {
        v.push((key.to_owned(), on(flags.contains(id))));
    }
    drop(flags);
    v.push(("clock_sync".to_owned(), on(CLOCK_SYNC.load(Ordering::Relaxed))));
    v.push(("save_bodyswap".to_owned(), on(SAVE_BODY_SWAP.load(Ordering::Relaxed))));
    v.push((
        "w_clear_radius".to_owned(),
        format!("{:.0}", f32::from_bits(CLEAR_RADIUS.load(Ordering::Relaxed) as u32)),
    ));
    for (i, slot) in PED_SLOTS.iter().enumerate() {
        if let Some(model) = *slot.lock().unwrap_or_else(|e| e.into_inner()) {
            v.push((format!("ped{}", i + 1), format!("{model:x}")));
        }
    }
    v
}

/// The small saves as the settings file left them, at startup.
pub(crate) fn restore_extras(saved: &[(String, String)]) {
    let get = |k: &str| {
        saved
            .iter()
            .find(|(key, _)| key == k)
            .map(|(_, v)| v.trim())
    };
 // The car care, the fly speed and the guard count are session-only
 // now: they are never read back. The switched body restores as it
 // always did — a saved model comes back on its own.
    SAVE_BODY_SWAP.store(
        get("save_bodyswap").is_none_or(|v| matches!(v, "1" | "true" | "on")),
        Ordering::Relaxed,
    );
    let body = get("player_body")
        .and_then(|v| u64::from_str_radix(v, 16).ok())
        .filter(|&k| k != 0 && !is_protagonist_model(k))
        .filter(|_| SAVE_BODY_SWAP.load(Ordering::Relaxed));
    *BODY_SAVED.lock().unwrap_or_else(|e| e.into_inner()) = body;
    RESTORE_TRIES.store(0, Ordering::Relaxed);
    RESTORE_AT.store(if body.is_some() { 0 } else { u64::MAX }, Ordering::Relaxed);
    {
        let flag = |k: &str| get(k).is_some_and(|v| matches!(v, "1" | "true" | "on"));
        let mut flags = FLAGS_ON.lock().unwrap_or_else(|e| e.into_inner());
        for (key, id) in [
            ("weapons_anywhere", "weapons.anywhere"),
            ("infinite_ammo", "weapons.infinite_ammo"),
            ("first_person", "player.first_person"),
            ("no_vignette", "display.no_vignette"),
        ] {
            if flag(key) {
                flags.insert(id);
            }
        }
        CLOCK_SYNC.store(flag("clock_sync"), Ordering::Relaxed);
        if let Some(r) = get("w_clear_radius").and_then(|v| v.parse::<f32>().ok()).filter(|r| r.is_finite() && *r > 0.0) {
            CLEAR_RADIUS.store(r.clamp(5.0, 120.0).to_bits() as u64, Ordering::Relaxed);
        }
    }
    for i in 0..10 {
        if let Some(n) = get(&format!("pos{}_name", i + 1)) {
            *POS_NAMES[i].lock().unwrap_or_else(|e| e.into_inner()) = clean_name(n);
        }
        if let Some(n) = get(&format!("ped{}_name", i + 1)) {
            *PED_NAMES[i].lock().unwrap_or_else(|e| e.into_inner()) = clean_name(n);
        }
        let model = get(&format!("ped{}", i + 1))
            .and_then(|v| u64::from_str_radix(v, 16).ok())
            .filter(|&key| key != 0);
        *PED_SLOTS[i].lock().unwrap_or_else(|e| e.into_inner()) = model;
    }
}

/// The body taken: kept as the saved one (the settings file too).
/// The model key of the body currently worn (set by `save_body` before
/// its protagonist filter): how the swap knows a departed Lucia/Jason
/// body is a catalogue clone that must vanish, not the player's own.
static CURRENT_BODY_KEY: Mutex<Option<u64>> = Mutex::new(None);

fn save_body(model: Option<u64>) {
 // The body actually worn, protagonists included: the swap needs it
 // to know whether the body being left is a throwaway clone.
    *CURRENT_BODY_KEY.lock().unwrap_or_else(|e| e.into_inner()) = model;
 // Jason and Lucia are the title's own leads: being them is not a
 // swap, so nothing about it ever reaches the save.
    let model = model.filter(|&k| !is_protagonist_model(k));
    *BODY_SAVED.lock().unwrap_or_else(|e| e.into_inner()) = model;
    RESTORE_AT.store(u64::MAX, Ordering::Relaxed);
    if SAVE_BODY_SWAP.load(Ordering::Relaxed) || model.is_none() {
        write_key(
            "player_body",
            model.map_or_else(String::new, |k| format!("{k:x}")),
        );
    }
}

/// A failed startup body restore is retried a few times, then stops so
/// a broken game hook cannot keep queuing work indefinitely.
fn retry_saved_body(frame: u64) {
    let tries = RESTORE_TRIES.fetch_add(1, Ordering::Relaxed) + 1;
    if tries <= 3 {
        RESTORE_AT.store(frame + 120, Ordering::Relaxed);
    } else {
        RESTORE_AT.store(u64::MAX, Ordering::Relaxed);
        log(
            "restore body: stopped after three failed attempts; the saved model remains available in settings",
        );
    }
}

/// A ped's title model key. The entity's model pointer and the key are
/// read only from a known live entity; callers still validate the key
/// through the title before using it for a spawn.
fn ped_model_key(entity: usize) -> Option<u64> {
    let model = mem::read_u64(entity.checked_add(0x20)?)? as usize;
    if model <= 0x10000 {
        return None;
    }
    mem::read_u64(model.checked_add(0x60)?).filter(|&key| key != 0)
}

static SLOWMO_RATE: AtomicU64 = AtomicU64::new(F1);
/// The CE table's `w_slowmo_scale`: the rate Slow motion runs at
/// (0.3 there; the table clamps its float 0.05..1.0).
static SLOWMO_SCALE: AtomicU64 = AtomicU64::new(0.3f32.to_bits() as u64);
/// The clear area's radius in metres (5-120, the CE table's range,
/// default 60 as `w_clear_radius`).
static CLEAR_RADIUS: AtomicU64 = AtomicU64::new(60.0f32.to_bits() as u64);
/// The criminal status mode last picked on the menu (0 natural,
/// 1-4 Psycho..Professional): the choice's shown value — the game's
/// own state is read by "Current criminal status".
static CRIM_STATUS: AtomicUsize = AtomicUsize::new(0);
/// Noclip as last asked, its speed in m/s (the f32's bits), and the last
/// update it moved on (milliseconds, for the frame delta).
static NOCLIP: AtomicBool = AtomicBool::new(false);

/// Whether noclip is on: the HUD thread reads it to keep the
/// navigation hints up while the menu is closed.
pub(crate) fn noclip_on() -> bool {
    NOCLIP.load(Ordering::Relaxed)
}

/// palmline's gauge: the speedometer's km/h and its dial's top while
/// the toggle is on, the speed is real and the camera is not first
/// person (the dashboard shows it there).
pub(crate) fn speedo() -> Option<(f32, f32)> {
    let s = f32::from_bits(SPEEDO_SPEED.load(Ordering::Relaxed));
    let top = f32::from_bits(SPEEDO_TOP.load(Ordering::Relaxed)) * 3.6;
    (SPEEDO_ON.load(Ordering::Relaxed) && s.is_finite() && !SPEEDO_FP.load(Ordering::Relaxed))
        .then(|| (s * 3.6, dial_top(top, s * 3.6)))
}

/// Fit the dial to this vehicle's estimated top speed, rounded up in
/// 20 km/h increments. Use a modest fallback while its estimate is missing.
fn dial_top(estimated_kmh: f32, current_kmh: f32) -> f32 {
    let estimate = if estimated_kmh.is_finite() && estimated_kmh > 0.0 {
        estimated_kmh
    } else {
        current_kmh.max(60.0) + 20.0
    };
    (estimate.max(current_kmh + 20.0).clamp(20.0, 400.0) / 20.0).ceil() * 20.0
}

/// The speedometer's state, for the settings file.
pub(crate) fn speedo_on() -> bool {
    SPEEDO_ON.load(Ordering::Relaxed)
}

/// The speedometer as the settings file left it, before the menu first
/// asks (the work loop picks it up at its next update).
pub(crate) fn set_speedo(on: bool) {
    SPEEDO_ON.store(on, Ordering::Relaxed);
    if !on {
        SPEEDO_SPEED.store(f32::NAN.to_bits(), Ordering::Relaxed);
    }
}

/// The ESP's mode and range step, for the settings file.
pub(crate) fn esp_state() -> (usize, usize) {
    (
        ESP_MODE.load(Ordering::Relaxed),
        ESP_RANGE.load(Ordering::Relaxed),
    )
}

/// The ESP as the settings file or the menu left it; off clears the
/// hud thread's snapshot at once.
pub(crate) fn set_esp(mode: usize, range: usize) {
    ESP_RANGE.store(range % ESP_RANGES_M.len(), Ordering::Relaxed);
    ESP_MODE.store(mode % 4, Ordering::Relaxed);
    if mode % 4 == 0 {
        ESP_MARKS.lock().unwrap_or_else(|e| e.into_inner()).clear();
    }
}

/// The kept palmline toggles' states, for the settings file: the
/// benign ones persist across sessions (riot and the autopilot do
/// not — chaos and a driving car are no way to start a game).
pub(crate) fn kept_toggles() -> [bool; 6] {
    [
        FAST_RUN.load(Ordering::Relaxed),
        SUPER_STRENGTH.load(Ordering::Relaxed),
        FAIL_SKIP.load(Ordering::Relaxed),
        SKIP_CUTSCENES.load(Ordering::Relaxed),
        HIDE_HUD.load(Ordering::Relaxed),
        NO_BARS.load(Ordering::Relaxed),
    ]
}

/// The kept toggles as the settings file left them, before the menu
/// first asks (the work loop picks them up at its next update).
pub(crate) fn set_kept_toggles(on: [bool; 6]) {
    FAST_RUN.store(on[0], Ordering::Relaxed);
    SUPER_STRENGTH.store(on[1], Ordering::Relaxed);
    FAIL_SKIP.store(on[2], Ordering::Relaxed);
    SKIP_CUTSCENES.store(on[3], Ordering::Relaxed);
    HIDE_HUD.store(on[4], Ordering::Relaxed);
    NO_BARS.store(on[5], Ordering::Relaxed);
}

/// The hud thread's copy of the ESP snapshot.
pub(crate) fn esp_marks() -> Vec<EspMark> {
    ESP_MARKS.lock().unwrap_or_else(|e| e.into_inner()).clone()
}

/// palmline's script block scan: the thread-local slots hold the
/// script runtime's block — the one whose context chain lands in the
/// title's image. Cached: the block does not move within a session.
/// palmline's script program: the context's vtable entry 4 answers it.
fn script_program(block: usize) -> Option<usize> {
    let ctx = mem::read_u64(block + 0x1478).filter(|&c| c != 0)? as usize;
    let vt = mem::read_u64(ctx)? as usize;
    let f = mem::read_u64(vt + 0x20)? as usize;
 // SAFETY: palmline's exact call — the title's own accessor, read
 // from the context's vtable, called with the context.
    let func: unsafe extern "win64" fn(usize) -> usize = unsafe { std::mem::transmute(f) };
 // SAFETY: as above.
    let p = unsafe { func(ctx) };
    (p != 0).then_some(p)
}

/// palmline's task token: the program's type ranges, each module's
/// records 136 bytes wide, the type hash at +0x10 — the token is the
/// registration's own index.
fn task_token(prog: usize, hash: u64) -> Option<u32> {
    let tab = mem::read_u64(prog + 0x148)? as usize;
    let count = mem::read_u32(prog + 0x144)?.min(64);
    for i in 0..count as usize {
        let (Some(m), Some(first), Some(end)) = (
            mem::read_u64(tab + i * 24).map(|v| v as usize),
            mem::read_u32(tab + i * 24 + 16),
            mem::read_u32(tab + i * 24 + 20),
        ) else {
            continue;
        };
        let Some(recs) = mem::read_u64(m + 0x30).map(|v| v as usize) else {
            continue;
        };
        for k in first..end {
            let rec = recs + (k - first) as usize * 136;
            if mem::read_u64(rec + 0x10) == Some(hash) {
                return Some(k);
            }
        }
    }
    None
}

/// palmline's type record: the same walk as the token's, but the
/// record's own address — the script events need it, not the token.
pub(super) fn type_record(prog: usize, hash: u64) -> Option<usize> {
    let tab = mem::read_u64(prog + 0x148)? as usize;
    let count = mem::read_u32(prog + 0x144)?.min(64);
    for i in 0..count as usize {
        let (Some(m), Some(first), Some(end)) = (
            mem::read_u64(tab + i * 24).map(|v| v as usize),
            mem::read_u32(tab + i * 24 + 16),
            mem::read_u32(tab + i * 24 + 20),
        ) else {
            continue;
        };
        let Some(recs) = mem::read_u64(m + 0x30).map(|v| v as usize) else {
            continue;
        };
        for k in first..end {
            let rec = recs + (k - first) as usize * 136;
            if mem::read_u64(rec + 0x10) == Some(hash) {
                return Some(rec);
            }
        }
    }
    None
}

/// palmline's handle resolution: the object table behind the script
/// context, the handle's high bits picked off.
fn resolve_task(block: usize, handle: u32) -> Option<usize> {
    let ctx = mem::read_u64(block + 0x1470).filter(|&c| c != 0)? as usize;
    let slots = mem::read_u64(ctx + 0x1610)? as usize;
    let stride = mem::read_u32(ctx + 0x161c)? as usize;
    if slots == 0 || stride == 0 {
        return None;
    }
    let at = mem::read_u64(slots + usize::try_from((handle >> 4) & 0xff_ffff).ok()? * stride)
        .unwrap_or(0);
    let at = (at & 0x00ff_ffff_ffff_ffff) as usize;
    (at != 0).then_some(at)
}

/// palmline's vector math, free-standing for the scan's closures.
fn f3(b: &[u8], at: usize) -> [f32; 3] {
    let f = |i: usize| f32::from_le_bytes(b[at + 4 * i..at + 4 * i + 4].try_into().unwrap());
    [f(0), f(1), f(2)]
}

/// The packed position of palmline's layouts: three floats plus the
/// x/y cell offsets of 32 m (the entity position's encoding).
fn unpack_pos(b: &[u8], at: usize) -> [f32; 3] {
    let [x, y, z] = f3(b, at);
    let c =
        |i: usize| f32::from(i16::from_le_bytes([b[at + 12 + 2 * i], b[at + 13 + 2 * i]])) * 32.0;
    [x + c(0), y + c(1), z]
}

fn sub3(a: [f32; 3], b: [f32; 3]) -> [f32; 3] {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
}

fn dot3(a: [f32; 3], b: [f32; 3]) -> f32 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}
static NOCLIP_SPEED: AtomicU64 = AtomicU64::new(10.0f32.to_bits() as u64);
static NOCLIP_AT: AtomicU64 = AtomicU64::new(0);
/// The pad cache for noclip's sticks: an empty slot is not re-asked
/// every frame.
static NOCLIP_PAD: std::sync::OnceLock<Mutex<crate::poll::Pads>> = std::sync::OnceLock::new();
/// The entity noclip last froze: the target switches between the ped
/// and its vehicle — without restoring the old one it stays frozen
/// mid-air (or the ped keeps its gravity) forever.
static NOCLIP_TARGET: Mutex<Option<[u64; 2]>> = Mutex::new(None);
/// The fly spot noclip owns: a physics contact can still shove a
/// frozen ped, and the game falls back to gravity the moment nothing
/// drives the position — so the spot is kept here and re-asserted
/// every frame, idle included, instead of drifting.
static NOCLIP_POS: Mutex<Option<[f32; 3]>> = Mutex::new(None);
/// The menu numbers' shown values (CptnTrainer): the cash total granted
/// the eight attribute ranks last asked for (-1: never set, shown 0).
static GM_RELATIONSHIP: AtomicI64 = AtomicI64::new(-1);
static GM_ATTRS: [AtomicI64; 8] = [const { AtomicI64::new(-1) }; 8];
/// The money the title last reported for the player (-1: not read yet),
/// and whether the menu wants it read at the next update.
static MONEY: AtomicI64 = AtomicI64::new(-1);
static MONEY_SAMPLE: AtomicBool = AtomicBool::new(false);
/// The bank balance the title's stat engine last reported (-1: not
/// read yet) — shown by `player.bank` until the wallet
/// has an answer of its own.
static BANK: AtomicI64 = AtomicI64::new(-1);
/// Whether the menu wants the bank read from the stat engine at the
/// next update (set when `player.bank`'s value is asked for).
static BANK_SAMPLE: AtomicBool = AtomicBool::new(false);
/// The cash on hand the title's stat engine last reported (-1: not
/// read yet) — shown by `player.cash` like the bank's.
static CASH_BAL: AtomicI64 = AtomicI64::new(-1);
/// Whether the menu wants the cash read from the stat engine at the
/// next update (set when `player.cash`'s value is asked for).
static CASH_SAMPLE: AtomicBool = AtomicBool::new(false);
/// The last vehicle cheat number the menu asked for (the spawn picker's
/// shown value).
static SPAWN_CHEAT: AtomicI64 = AtomicI64::new(-1);
/// Whether the "no vignette" sweep runs on the title's thread.
static VIGNETTE_OFF: AtomicBool = AtomicBool::new(false);
/// "Everyone loves you" as the menu shows it; the pairs themselves are
/// set on the title's thread ([`Request::Love`]).
/// Flags that crashed the game on this build: greyed as WIP, not run.
const CRASHED: &[&str] = &["weapons.explosive", "player.wip_regen"];
/// Whether the natives that give the player's place in the world were
/// found; that place, and the update it was read at (on the title's thread,
/// every [`WORLD_EVERY`] updates: the menu's thread may not call a native).
static WORLD_ON: AtomicBool = AtomicBool::new(false);
static WORLD: Mutex<Option<[f32; 3]>> = Mutex::new(None);
static WORLD_AT: AtomicU64 = AtomicU64::new(0);
const WORLD_EVERY: u64 = 15;
static CLOCK_SYNC: AtomicBool = AtomicBool::new(false);
/// The Save Body Swap toggle: off keeps the.txt free of any swapped
/// body. The protagonists' keys — playing as Jason or Lucia is the
/// title's own cast, a false swap that must never be saved or restored.
static SAVE_BODY_SWAP: AtomicBool = AtomicBool::new(true);
const MODEL_PLAYER_JASON: u64 = 0;
const MODEL_PLAYER_LUCIA: u64 = 0;

fn is_protagonist_model(key: u64) -> bool {
    key == MODEL_PLAYER_JASON || key == MODEL_PLAYER_LUCIA
}
/// The clock held at a time of day while the pause is wanted: `work`
/// writes it back through the title's own setter on every pass, so the
/// time loops on that hour (PAUSE_CLOCK itself crashes this build).
static CLOCK_FREEZE: Mutex<Option<(i32, i32, i32)>> = Mutex::new(None);
/// Vehicles this trainer spawned, with where they were made and their
/// reach: a new spawn at the same spot retires the old one — the title
/// keeps every spawn otherwise and they stack inside each other.
static SPAWNED: Mutex<Vec<([u64; 2], [f32; 3], f32)>> = Mutex::new(Vec::new());
/// ENTITY::DELETE_ENTITY guesses (the scarlett hash is not confirmed):
/// each is tried only when the native scan finds it — a miss changes
/// nothing, the drop-below fallback still retires the vehicle.
const DELETE_ENTITY: [u64; 2] = [0x18DF_83E9_A16B_15F6, 0xEA38_6986_E177_01A1];
/// When the spawned vehicles' live-state clean-up is due, about three seconds
/// after creation; several can be pending at once.
static SPAWN_CLEAN: Mutex<Vec<u64>> = Mutex::new(Vec::new());
/// How far from the player the spawn clean-up looks for the spawned car's
/// tracker: the settle puts a car about 4 m ahead, the bigger classes
/// further.
const SPAWN_TRACKER_REACH: f32 = 10.0;
/// The settle of a spawned car, bike or moto: (the frame each try is
/// due on, the tries left, the vehicle handle to leave alone — the one
/// closest before the spawn — and the spawn call's own answer, tried
/// first as the fresh vehicle's handle; last, the pool snapshot taken
/// before the call, whose diff names the vehicle even when the closest
/// search cannot). The title's spawn drops its
/// vehicle without a place, so the settle puts it down in front of the
/// player as soon as it exists — polled from a few frames on, not once
/// the drop has visibly landed.
static SPAWN_SETTLE: Mutex<Vec<(u64, u8, u64, u64, u64, Option<SpawnSnap>)>> =
    Mutex::new(Vec::new());
/// The physics wakes of freshly settled vehicles: (the frame each is
/// due on, the vehicle's reference). A settled vehicle is teleported
/// frozen and only unfrozen ~15 frames later — the burst of physics
/// activation in the same frame as the drop, right while a dense area
/// is still streaming the model in, is what took the game down on
/// spawns in town.
static SPAWN_WAKE: Mutex<Vec<(u64, [u64; 2])>> = Mutex::new(Vec::new());
/// The vehicle creation request in flight (CptnTrainer's
/// `vehicle_spawn.cpp`): the title makes the vehicle itself, at the
/// asked spot — no sky drop, no settle. `work` advances it each frame.
static VEHICLE_SPAWN: Mutex<Option<SpawnJob>> = Mutex::new(None);

/// The vehicle creation request, as the title's worker reads it
/// (CptnTrainer's `Request`, 0xC0 bytes; `mods` points at `inline_mods`
/// even when `mod_count` is 0, patched in before the submit).
#[repr(C, align(16))]
struct SpawnRequest {
    model: u64,
    random_type: u32,
    reserved0: u32,
    variation: u64,
    variation_hash: u32,
    region: i32,
    position: [f32; 4],
    heading: f32,
    ground_offset: f32,
    flags: [u8; 0x18],
    tuning: f32,
    placement_radius: f32,
    reserved1: u64,
    mod_capacity: u32,
    mod_count: u32,
    mods: u64,
    inline_mods: [u32; 9],
    reserved2: [u32; 3],
    rotation: [f32; 4],
    script_hash: u32,
    source_index: i32,
    extra_tuning: f32,
    reserved3: u32,
}

const _: () = assert!(std::mem::size_of::<SpawnRequest>() == 0xC0);
const _: () = assert!(std::mem::offset_of!(SpawnRequest, position) == 0x20);
const _: () = assert!(std::mem::offset_of!(SpawnRequest, mods) == 0x68);
const _: () = assert!(std::mem::offset_of!(SpawnRequest, inline_mods) == 0x70);
const _: () = assert!(std::mem::offset_of!(SpawnRequest, extra_tuning) == 0xB8);

/// A creation request's state between frames.
struct SpawnJob {
 /// The player's ped reference the request was made for.
    ped: [u64; 2],
 /// The model's key.
    model: u64,
 /// Where the vehicle is asked for (the spot `work` polls for it).
    target: [f32; 3],
 /// The ped's heading at request time, for the request's orientation.
    heading: f32,
 /// The drop distance the spot was picked at (the request's
 /// placement radius scales with it).
    reach: f32,
 /// The frame the request was started on (the timeout counts from it).
    started: u64,
 /// The frame the request was submitted on; 0 while the model loads.
    submitted: u64,
 /// The next frame the state machine polls on.
    next_poll: u64,
 /// The pool's identity at submit, and the slot values before it:
 /// the diff finds the vehicle the request made.
    pool_storage: usize,
    pool_slots: usize,
    pool_capacity: u32,
    before: Vec<u32>,
}

/// The vehicle pool's slot values as they stood when a spawn was
/// asked: the settle's pool diff finds the vehicle the call made even
/// when the closest-vehicle search cannot — an identical model parked
/// nearer, or a drop farther than the search's radius.
struct SpawnSnap {
 /// The pool's storage base and entry stride.
    storage: usize,
    stride: u32,
 /// The slot array's address, its capacity and the values before.
    slots_addr: usize,
    capacity: u32,
    before: Vec<u32>,
 /// The frame the spawn was asked on: a pool-diff find this fresh
 /// is an entity the title is still standing up.
    born: u64,
}

/// What [`Game::vehicle_spawn_step`] answers for one frame.
enum SpawnStep {
 /// Still on its way, with its state as it now stands.
    Active(SpawnJob),
 /// Finished — made, refused or timed out; logged already.
    Done,
}

/// One pass of the fog-of-war reveal: the whole grid dripped
/// under one candidate FoW layer.
struct RevealPass {
 /// The layer hash this pass reveals under — the "hash" the scripts
 /// pass is not documented for this build, so each plausible layer
 /// gets its own pass: a wrong one reveals a layer nobody sees.
    layer: u64,
    label: &'static str,
    points: std::collections::VecDeque<(u64, u64)>,
    total: usize,
    done: usize,
    failed: usize,
}
/// The fog-of-war reveal's queue of passes: the table drips 200
/// cells a tick, so the whole grid goes through `work` a batch a
/// frame instead of fired in one call.
struct Reveal {
    passes: std::collections::VecDeque<RevealPass>,
}
static REVEAL: Mutex<Reveal> = Mutex::new(Reveal {
    passes: std::collections::VecDeque::new(),
});
/// The position a warp holds, and for how many more frames.
static WARP: Mutex<Option<([f32; 3], u32)>> = Mutex::new(None);
/// The update at which a teleport to z = 0 is set back on the ground
/// (the spot files give no height; 0 means none pending), and how many
/// tries are left of it (the ground takes a moment to stream in).
static SNAP_AT: AtomicU64 = AtomicU64::new(0);
static SNAP_LEFT: AtomicU32 = AtomicU32::new(0);
/// The (x, y) a pending ground snap is for: the snap re-asks the ground
/// query there once the spot's collision has streamed in.
static SNAP_XY: Mutex<Option<(f32, f32)>> = Mutex::new(None);
/// A drop asked for whose model is still streaming in: the candidate
/// models' keys, its place (two slots), the frame it was asked on and
/// the stage (0 = the request is due, 1 = waiting for a model, done
/// after the object is made or the wait runs out).
/// The deferred call copies four bytes of this; what they are does not
/// matter.
static TICKET: AtomicU64 = AtomicU64::new(0);

/// Set by [`quit`]: the work in the title stops at its next deferred
/// call, the hook keeps only calling the title's own update — the
/// injected build's way out before it restores the call site.
static QUIT: AtomicBool = AtomicBool::new(false);

/// Set by [`quit`] before QUIT: the next `work` pass turns every kept-up
/// cheat off through the title — the flags' off calls, god mode, the
/// frozen clock — then sets FLAGS_DRAINED so `quit` can go on. A title
/// that never runs `work` again (paused on a menu) times out instead.
static FLAGS_DRAIN: AtomicBool = AtomicBool::new(false);
static FLAGS_DRAINED: AtomicBool = AtomicBool::new(false);

/// The game actions' thread of `CPTNTRAINER_GAME_ACTIONS_RUN`, kept so
/// [`quit`] can wait on it.
static SCRIPT_THREAD: Mutex<Option<std::thread::JoinHandle<()>>> = Mutex::new(None);

/// Stops the game actions: the kept-up cheats are turned off through the
/// title first (a paused title times out and is left as it is), then no
/// queued request runs again, the script's thread (when there is one)
/// is waited on.
pub(super) fn quit() {
    FLAGS_DRAIN.store(true, Ordering::Relaxed);
    for _ in 0..200 {
        if FLAGS_DRAINED.load(Ordering::Relaxed) {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    if !FLAGS_DRAINED.load(Ordering::Relaxed) {
        log("the kept-up cheats could not be turned off before the shutdown");
    }
    QUIT.store(true, Ordering::Relaxed);
 // The detached money scan reads the title's memory in chunks: it
 // answers the quit flag inside one read, but it must be GONE, not
 // merely asked, before the module unmaps.
    if let Some(thread) = SCRIPT_THREAD
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()
    {
        let _ = thread.join();
    }
}

/// Whether the shutdown was asked for.
pub(super) fn quit_requested() -> bool {
    QUIT.load(Ordering::Relaxed)
}

/// Jenkins one-at-a-time of the lower-cased name: the title's hash of
/// names (its weather types').
pub fn joaat(name: &str) -> u32 {
    let mut h = 0u32;
    for c in name.to_ascii_lowercase().bytes() {
        h = h.wrapping_add(u32::from(c));
        h = h.wrapping_add(h << 10);
        h ^= h >> 6;
    }
    h = h.wrapping_add(h << 3);
    h ^= h >> 11;
    h.wrapping_add(h << 15)
}

/// A model's key in the title: the low 64 bits of MurmurHash3_x64_128
/// (seed 0) of its ASCII-lower-cased name. The title's vehicle cheats hand
/// their models' keys so (one of them is a model name's key of this hash,
/// checked against the 1.0.2.1 executable); the form is
/// kylepelham/El1xr's finding (`modmenu/names.rs`, GPL-3.0). The hash is
/// Austin Appleby's public-domain algorithm, written here from its
/// definition ([`murmur3_x64_128_low`]).
pub fn model_key(name: &str) -> u64 {
    crate::peds::model_key(name)
}

/// Natives by their hash in modpapi/scripthook-vi's native database (CC BY
/// 4.0, build 1.0.2.1). PLAYER_PED_ID takes nothing and gives the player's
/// ped as a script reference of two slots; SET_ENTITY_INVINCIBLE takes an
/// entity's reference (two slots) and on or off.
const PLAYER_PED_ID: u64 = 0;
const SET_ENTITY_INVINCIBLE: u64 = 0;
/// SET_ENTITY_COORDS: an entity's reference (two slots), a place as four
/// packed floats (two slots), three axis flags, a flag to clear the area,
/// and a float; the database has it go to the title's teleport.
/// CLEAR_PLAYER_WANTED_LEVEL: a ped's reference (two slots); it resets the
/// ped's wanted state.
const SET_ENTITY_COORDS: u64 = 0;
const CLEAR_PLAYER_WANTED_LEVEL: u64 = 0;
/// GET_ENTITY_COORDS: an entity's reference (two slots) and a flag; its
/// place in the world as four floats (two slots). The title keeps an
/// entity's place at +0x70 relative to an origin of its own, which this
/// native turns into the world's coordinates SET_ENTITY_COORDS takes.
const GET_ENTITY_COORDS: u64 = 0;

/// Natives of the menu's extra items, by their hashes in modpapi/
/// scripthook-vi's native database (build 1.0.2.1, CC BY 4.0). Each was
/// checked against the database's parameter list; whether the title's own
/// behaviour matches the studio's name for it is what playing tells.
const GET_PLAYERS_LAST_VEHICLE: u64 = 0;
const SET_ENTITY_VISIBLE: u64 = 0;
const SET_PED_CAN_RAGDOLL: u64 = 0;
const SET_STAMINA_DEPLETION_MULTIPLIER: u64 = 0;
const SET_PED_INFINITE_AMMO_ALL_WEAPONS: u64 = 0;
const SET_PED_INFINITE_AMMO_CLIP: u64 = 0;
const SET_PED_TO_PLAYER_WEAPON_DAMAGE_MODIFIER: u64 = 0;
const SET_PED_ARMOUR: u64 = 0;
const SET_PED_MONEY: u64 = 0;
/// SET_PED_UNDERWATER_TIME_MULTIPLIER (CptnTrainer's `breath`): the ped's
/// breath limit, a float. 100000 is effectively endless.
const SET_PED_UNDERWATER_TIME_MULTIPLIER: u64 = 0;
const SET_PED_DRUNKNESS: u64 = 0;
const SET_PLAYER_SPECIAL_ABILITY_METER: u64 = 0;
/// The traffic densities are "this frame" natives: they must be called
/// every update while No traffic is on (see [`NO_TRAFFIC`]).
const SET_VEHICLE_DENSITY_MULTIPLIER_THIS_FRAME: u64 = 0;
const SET_RANDOM_VEHICLE_DENSITY_MULTIPLIER_THIS_FRAME: u64 = 0;
const SET_PARKED_VEHICLE_DENSITY_MULTIPLIER_THIS_FRAME: u64 = 0;
const TURN_PLAYER_RADIO_OFF: u64 = 0;
const TURN_PLAYER_RADIO_ON: u64 = 0;
const SET_VEHICLE_FIXED: u64 = 0;
const SET_VEHICLE_DIRT_LEVEL: u64 = 0;
const PLACE_ENTITY_ON_GROUND_PROPERLY: u64 = 0;
const SET_VEHICLE_DAMAGE_ENABLED: u64 = 0;
/// SET_VEHICLE_ENGINE_CAN_DEGRADE: the engine's life may fall or not.
const SET_VEHICLE_ENGINE_CAN_DEGRADE: u64 = 0;
/// _SET_VEHICLE_PARTS_DAMAGE_ENABLED: the vehicle's parts may be damaged
/// or not.
const SET_VEHICLE_PARTS_DAMAGE_ENABLED: u64 = 0;
/// SET_DISABLE_VEHICLE_PETROL_TANK_DAMAGE: the fuel tank's damage.
const SET_DISABLE_VEHICLE_PETROL_TANK_DAMAGE: u64 = 0;
/// SET_VEHICLE_ENGINE_HEALTH: the engine's life, a float.
const SET_VEHICLE_ENGINE_HEALTH: u64 = 0;
/// SET_VEHICLE_BODY_HEALTH: the body's life, a float.
const SET_VEHICLE_BODY_HEALTH: u64 = 0;
/// SET_VEHICLE_PETROL_TANK_HEALTH: the tank's life, a float.
const SET_VEHICLE_PETROL_TANK_HEALTH: u64 = 0;
const SET_CUSTOM_VEHICLE_SPEED_MULTIPLIERS: u64 = 0;
const GET_PED_MONEY: u64 = 0;
/// STATS::_STAT_ID_IS_VALID / _STAT_ID_SET_STAT_ID_IS_VALIDINT /
/// _STAT_ID_INCREMENT_INT (CptnTrainer): a stat-id buffer's pointer and a
/// value; the buffer is eight bytes — the stat's hash as int32 at 0,
/// 0 at 4.
//const STAT_ID_IS_VALID: u64 = 0;
//const STAT_ID_SET_INT: u64 = 0;
//const STAT_ID_INCREMENT_INT: u64 = 0;
/// DECORATOR::DECOR_EXIST_ON / _GET_INT / _SET_INT / _REGISTER
/// (CptnTrainer): entity decorators — named int properties the title keeps
/// on objects; the money experiments try them on the player's ped.
//const DECOR_EXIST_ON: u64 = 0;
//const DECOR_GET_INT: u64 = 0;
//const DECOR_SET_INT: u64 = 0;
//const DECOR_REGISTER: u64 = 0;
/// The stat names the stats attempts try, hashed by [`joaat`].
const SET_WANTED_LEVEL_FOR_PED: u64 = 0;
const SET_MIN_FUEL_LEVEL: u64 = 0;
const SET_PETROL_LEVEL_FRACTION: u64 = 0;
const SET_NITROUS_LEVEL: u64 = 0;
/// VEHICLE mod install/remove (CptnTrainer's `mod_add`/`mod_remove` in
/// `trainer_features`): the vehicle's reference (two slots) and the
/// 32-bit part hash. The nitro toggle installs NITRO_PART; off does
/// nothing, the vehicle keeps whatever it came with.
const VEHICLE_MOD_ADD: u64 = 0;
const NITRO_PART: u64 = 0;
const SET_PED_GRAVITY: u64 = 0;
const SET_PED_CAN_BE_KNOCKED_OFF_VEHICLE: u64 = 0;
const REFILL_AMMO_IN_CURRENT_PED_WEAPON: u64 = 0;
const IS_WAYPOINT_ACTIVE: u64 = 0;
const GET_ACTIVE_WAYPOINT_COORDS: u64 = 0;
/// GET_GROUND_Z_AND_NORMAL_FOR_3D_COORD: a place (two slots), a ground
/// Vector3 out and a normal Vector3 out; whether it answered. The spot
/// files give no height (z = 0): the ground under the spot is asked
/// for before the teleport.
const GET_GROUND_Z_AND_NORMAL: u64 = 0;
/// REQUEST_COLLISION_AT_COORD / LOAD_SCENE_START_SPHERE / LOAD_SCENE_STOP:
/// the spot's collision is asked for before the ground is, so the
/// ground query finds the terrain instead of the void under the map.
const REQUEST_COLLISION_AT_COORD: u64 = 0;
const LOAD_SCENE_START_SPHERE: u64 = 0;
const LOAD_SCENE_STOP: u64 = 0;
/// SET_VEHICLE_IS_STOLEN: what marks a vehicle the title's systems
/// track; cleared, it reads as never stolen.
const SET_VEHICLE_IS_STOLEN: u64 = 0;
/// SET_EVERYONE_IGNORE_PLAYER: the world stops reacting to the ped —
/// pedestrians cross the road, nobody flees or calls it in. The menu's
/// "Noiseless".
const SET_EVERYONE_IGNORE_PLAYER: u64 = 0;
/// _SET_DISABLE_PLAYER_WANTED_LEVEL: the wanted level cannot rise, so
/// the law never dispatches — "Noiseless"'s second call.
const SET_DISABLE_PLAYER_WANTED_LEVEL: u64 = 0;
/// _SET_AMBIENT_PED_DENSITY_MULTIPLIER_THIS_FRAME: the wandering
/// pedestrians' spawn rate, per frame — 0 empties the streets.
const SET_AMBIENT_PED_DENSITY_MULTIPLIER: u64 = 0;
/// Natives of the noclip experiment (CptnTrainer's `trainer_features`):
/// the vehicle the ped is in, the freeze/collision/velocity setters,
/// the heading and the camera rotation the movement follows.
const GET_VEHICLE_PED_IS_IN: u64 = 0;
const FREEZE_ENTITY_POSITION: u64 = 0;
const SET_ENTITY_COLLISION: u64 = 0;
const SET_ENTITY_VELOCITY: u64 = 0;
const GET_GAMEPLAY_CAM_ROT: u64 = 0;
/// ENTITY::MOVE_ENTITY: the per-frame noclip move (CptnTrainer's
/// `trainer_features`), instead of SET_ENTITY_COORDS.
const MOVE_ENTITY: u64 = 0;
/// Character progress natives (CptnTrainer's `player_progress`): attribute
/// ranks, statistics, relationship and criminal record.
const RANK_SET: u64 = 0;
const STAT_SET: u64 = 0;
const RELATION_SET: u64 = 0;
const RELATION_GRADE: u64 = 0;
const RELATION_GET: u64 = 0;
const CRIMINAL_SCORE: u64 = 0;
const CRIMINAL_LEVEL: u64 = 0;
const CRIMINAL_STATE: u64 = 0;
const CRIMINAL_RESET: u64 = 0;
const CRIMINAL_TRANSITION: u64 = 0;
/// The two characters' ids, their scopes and the four attribute items
/// (CptnTrainer's `player_progress`).
const CHARACTERS: [u64; 2] = [0x2FE5_AF54, 0x257E_5BAC];
/// The four protagonist hashes the CE table's criminal status writes
/// (its two extra hashes answer "not this character" on CRIMINAL_LEVEL).
const PROTAGONISTS: [u64; 4] = [0x072B_3FF4, 0x257E_5BAC, 0xD058_819F, 0x2FE5_AF54];
/// GET_TEMPERAMENT_SCORE: the criminal record's float score, read back
/// as bits (the CE table's fn_get_ts).
const TEMPERAMENT_SCORE_GET: u64 = 0;
/// WEAPON::GET_CURRENT_PED_WEAPON (Ped, Hash*, int slotIndex, BOOL
/// doDeadCheck): the weapon in hand's hash through a pointer slot.
const GET_CURRENT_PED_WEAPON: u64 = 0;
/// The CE table's per-weapon damage modifier (Ped, Hash, float): scales
/// the weapon in hand's damage; 1.0 is the title's own.
const SET_WEAPON_DAMAGE_MODIFIER: u64 = 0;
/// MISC::SET_TIME_SCALE (float): the CE table's slow motion — the clock
/// hook is not needed for it.
const SET_TIME_SCALE: u64 = 0;
/// MISC::CLEAR_AREA (Vector3, float radius, int flag): the CE table's
/// clear area, radius adjustable.
const CLEAR_AREA: u64 = 0;
/// The CE table's first-person camera toggle (BOOL).
const SET_FIRST_PERSON: u64 = 0;
/// The FoW layer hash the CE table's map reveal passes
/// (SET_MINIMAP_FOW_REVEAL_COORDINATE's Hash argument).
const FOW_LAYER_CE: u64 = 0;
const SCOPES: [u32; 2] = [0xB363_4B85, 0x2535_0E5C];
const ATTRIBUTE_ITEMS: [u32; 4] = [0x9DCA_FF51, 0xBCE5_4899, 0x5370_CE85, 0x3FCF_821A];
/// Weapon natives (CptnTrainer's `game_features`): does the ped have
/// the weapon, is the weapon valid (DOES_ENTITY_EXIST is declared
/// above, with the other entity natives).
const HAS_PED_GOT_WEAPON: u64 = 0;
const IS_WEAPON_VALID: u64 = 0;
/// WEAPON::REMOVE_WEAPON_FROM_PED, the scarlett native table's
/// `Entity ped, Hash weapon, BOOL p2` handler: empties a weapon slot
/// before a grant — the title's slots hold one item each, so an owned
/// weapon makes the acquisition request refused.
const REMOVE_WEAPON_FROM_PED: u64 = 0;
/// INVENTORY::SET_INVENTORY_ITEM_COUNT (`Entity ped, Any item, int
/// count`): "Any item" is probably an inventory item object, not a
/// weapon hash — passing the hash crashed the title, so the constant
/// stays unused until the item layout is verified.
#[allow(dead_code)]
const SET_INVENTORY_ITEM_COUNT: u64 = 0;
/// The unnamed native that submits a weapon through the title's own
/// equip flow (scarlett analysis `weapon-acquisition-scarlett.md`):
/// script args are the ped GUID, a 48-byte request (weapon key at
/// request +0x10, config key +0x14, quantity mode +0x18, quantity
/// +0x1C) and two async-result slots. Its async-result contract is not
/// fully known — calling it with zeroed slots crashed the title, so
/// the constant stays unused until the layout is verified.
#[allow(dead_code)]
const GIVE_WEAPON_NATIVE: u64 = 0;
/// LAW::SUPPRESS_CRIME_THIS_FRAME: crimes are not reported this frame —
/// per frame, it is what keeps the law from ever dispatching.
const SUPPRESS_CRIME_THIS_FRAME: u64 = 0;
/// The [WIP] natives, every hash read off CptnTrainer's named tables.
const SET_ALL_RANDOM_PEDS_FLEE_THIS_FRAME: u64 = 0;
const SET_PLAYER_HEALTH_RECHARGE_MULTIPLIER: u64 = 0;
const MODIFY_VEHICLE_TOP_SPEED: u64 = 0;
const SET_VEHICLE_FORWARD_SPEED: u64 = 0;
const SET_VEHICLE_TYRES_CAN_BURST: u64 = 0;
/// MAP::SET_MINIMAP_FOW_REVEAL_COORDINATE: the fog-of-war reveal —
/// "Reveal map" reveals a grid of them.
const SET_MINIMAP_FOW_REVEAL_COORDINATE: u64 = 0;
/// MAP::GET_MINIMAP_IS_FOW_REVEALED: is one fog cell open already —
/// the CE table asks it before every reveal and skips the open ones.
const GET_MINIMAP_IS_FOW_REVEALED: u64 = 0;
/// MAP::_SET_MINIMAP_FOW_SHOULD_UPDATE: the fog's updates on or off,
/// with a style hash (0 for all).
const SET_MINIMAP_FOW_SHOULD_UPDATE: u64 = 0;
/// MAP::SET_MINIMAP_HIDE_FOW: the whole fog lifted at once — kept for
/// builds where the title registers it under a known hash (it is not
/// in this build's named table, so it is skipped there).
const SET_MINIMAP_HIDE_FOW: u64 = 0;
/// GET_CLOSEST_VEHICLE: a place (two slots), a radius, a model hash and
/// flags; the nearest vehicle's reference, whatever spawned it.
const GET_CLOSEST_VEHICLE: u64 = 0;
/// ENTITY::GET_ENTITY_MODEL (CptnTrainer's `entity_model`): the
/// candidate's model key — the settle's proof when the
/// closest-vehicle search is unfiltered. VEHICLE::IS_VEHICLE_MODEL is
/// not in this build's natives (the settle logged it missing on every
/// try), so the model is read and compared instead.
const ENTITY_MODEL: u64 = 0;
/// ENTITY::DOES_ENTITY_EXIST: an entity's reference (two slots); the
/// spawn settle tries the spawn call's answer as the fresh vehicle.
const DOES_ENTITY_EXIST: u64 = 0;
/// ENTITY::GET_ENTITY_FORWARD_VECTOR: the entity's way, a Vector3 —
/// where "in front of the player" is for the spawn settle.
const GET_ENTITY_FORWARD_VECTOR: u64 = 0;
/// GET_BLIP_FROM_ENTITY / REMOVE_BLIP / _REMOVE_COP_BLIP_FROM_PED: live map
/// marker cleanup for a vehicle and the player's cop marker.
const GET_BLIP_FROM_ENTITY: u64 = 0;
const REMOVE_BLIP: u64 = 0;
const REMOVE_COP_BLIP_FROM_PED: u64 = 0;
/// SET_VEHICLE_DOORS_LOCKED (status 1 is the studio's "unlocked"), its
/// all-players and per-ped forms, and the wanted-level influence switch:
/// what a stripped vehicle gets.
const SET_VEHICLE_DOORS_LOCKED: u64 = 0;
const SET_VEHICLE_DOORS_LOCKED_FOR_ALL_PLAYERS: u64 = 0;
const SET_VEHICLE_DOORS_LOCKED_FOR_PED: u64 = 0;
const SET_VEHICLE_INFLUENCES_WANTED_LEVEL: u64 = 0;
/// SET_VEHICLE_ALARM: a vehicle's reference (two slots) and on or off — a
/// spawned car is given no alarm, so getting back in after stepping out
/// does not set it off.
const SET_VEHICLE_ALARM: u64 = 0;
/// The animpostfx stacks by index and a postfx's strength: the "no
/// vignette" toggle zeroes every stack's strength it finds (an
/// experiment — whether the title's vignette is one of them is what
/// playing tells).
const ANIMPOSTFX_GET_STACKHASH: u64 = 0;
const SET_ANIMPOSTFX_STRENGTH: u64 = 0;
/// SET_EXPLOSIVE_AMMO / SET_FIRE_AMMO (palmline's toggles, worldsmith by
/// worldsmithh GPL-3.0-or-later): the player index and on or off — the
/// title's own explosive-ammo cheat crashes on this build, but these
/// natives are what the cheat was meant to reach.
const SET_EXPLOSIVE_AMMO: u64 = 0;
const SET_FIRE_AMMO: u64 = 0;
/// SET_ENTITY_ALPHA (palmline): the entity's opacity, 255 opaque; the
/// see-through toggle sits at 110.
const SET_ENTITY_ALPHA: u64 = 0;
/// RESET_ENTITY_ALPHA (palmline): the title's own restore — its release
/// path is cleaner than forcing 255 back.
const RESET_ENTITY_ALPHA: u64 = 0;
/// SET_RAGDOLL_BLOCKING_FLAGS / CLEAR_RAGDOLL_BLOCKING_FLAGS (palmline's
/// unflinching): hits, bumps and blasts no longer stagger the ped.
const SET_RAGDOLL_BLOCKING_FLAGS: u64 = 0;
const CLEAR_RAGDOLL_BLOCKING_FLAGS: u64 = 0;
/// Every ragdoll block the title knows (palmline's ALL_RAGDOLL_BLOCKS).
const ALL_RAGDOLL_BLOCKS: u64 = 0;
/// SET_PED_FALL_DAMAGE_SCALE (palmline's no fall damage): -1.0 cancels
/// fall harm; 15.0 is the title's own scale.
const SET_PED_FALL_DAMAGE_SCALE: u64 = 0;
/// SET_ENTITY_PROOFS (palmline's damage proofs): the ped's damage
/// immunities as a bitmask — 1 bullet, 2 fire, 4 explosion — and a zero
/// slot. 7 is every proof palmline's submenu holds.
const SET_ENTITY_PROOFS: u64 = 0;
const ALL_PROOFS: u64 = 7;
/// RESET_ALL_VEHICLE_DIRT (palmline's always clean): every dirt layer —
/// dirt, mud, inside, wet — gone in one call, kept up while the toggle
/// is on (their CAR_CLEAN slow tick).
const RESET_ALL_VEHICLE_DIRT: u64 = 0;
/// ENABLE_WEAPON_SELECTION (palmline's weapons anywhere): the ped may
/// draw where the title holsters — the second half of theirs
/// (DISABLE_PLAYER_FIRING off) is the firing lock the title manages.
const ENABLE_WEAPON_SELECTION: u64 = 0;
/// palmline's weapons-anywhere check (worldsmith, GPL-3.0-or-later): the
/// selection is only re-enabled when the title disabled it.
const IS_WEAPON_SELECTION_DISABLED: u64 = 0;
/// palmline's DISABLE_PLAYER_FIRING(false) — the firing lock's release.
const DISABLE_PLAYER_FIRING: u64 = 0;
/// palmline's wanted-ceiling global: an i32 at base + this, written
/// directly when the native answer does not stick.
const MAX_WANTED_GLOBAL_RVA: usize = 0;
/// SET_PED_CAN_RAGDOLL_FROM_PLAYER_IMPACT (palmline's unflinching, second
/// half): other peds crashing into you no longer knock you over.
#[allow(dead_code)]
const SET_PED_CAN_RAGDOLL_FROM_PLAYER_IMPACT: u64 = 0;
/// Skip cutscenes (palmline, worldsmith by worldsmithh GPL-3.0-or-later):
/// the playing check, the faded check (the game may load behind a black
/// screen — never inject then), the control-value injector and the skip
/// input's id.
const IS_CUTSCENE_PLAYING: u64 = 0;
const IS_SCREEN_FADED_OUT: u64 = 0;
const SET_CONTROL_VALUE_NEXT_FRAME: u64 = 0;
const INPUT_SKIP_CUTSCENE: u64 = 0;
/// GRAPHICS::PHOTO_MODE_THIS_FRAME (palmline's hide HUD): the HUD is not
/// drawn this frame — every frame while the toggle is on. Clean footage
/// for the recorder.
const PHOTO_MODE_THIS_FRAME: u64 = 0;
/// GET_VEHICLE_PED_IS_USING's reference: the vehicle the player is
/// driving or climbing into (palmline's speedometer source).
const GET_VEHICLE_PED_IS_USING: u64 = 0;
/// GET_ENTITY_SPEED's reference: the entity's speed in m/s.
const GET_ENTITY_SPEED: u64 = 0;
/// GET_VEHICLE_ESTIMATED_MAX_SPEED's reference: the model's top speed,
/// for the gauge's dial.
const GET_VEHICLE_ESTIMATED_MAX_SPEED: u64 = 0;
/// IS_FIRST_PERSON_CAMERA_ACTIVE's reference: the dashboard already
/// shows the speed there, so the gauge hides (palmline's check).
const IS_FIRST_PERSON_CAMERA_ACTIVE: u64 = 0;
/// palmline's ESP: the camera matrix's owner block and the render
/// size's, as image offsets (their build's offsets — this image).
const ESP_CAMERA_RVA: usize = 0;
const ESP_RENDER_SIZE_RVA: usize = 0;
/// The classification natives of palmline's ESP.
const IS_PED_DEAD_OR_DYING: u64 = 0;
const IS_PED_A_COP: u64 = 0;
const IS_PED_IN_COMBAT: u64 = 0;
const GET_RELATIONSHIP_BETWEEN_PEDS: u64 = 0;
const IS_LAW_ENFORCEMENT_VEHICLE: u64 = 0;
const IS_PED_IN_VEHICLE: u64 = 0;
/// palmline's super strength: the melee target and the hit's proof.
const GET_MELEE_TARGET_FOR_PED: u64 = 0;
const HAS_ENTITY_BEEN_DAMAGED_BY_ENTITY: u64 = 0;
const GET_ENTITY_HEALTH: u64 = 0;
const APPLY_FORCE_TO_ENTITY_CENTER_OF_MASS: u64 = 0;
/// palmline's vehicle unit controls and autopilot.
const SET_VEHICLE_ENGINE_ON: u64 = 0;
const IS_VEHICLE_ENGINE_ON: u64 = 0;
const SET_VEHICLE_LIGHTS: u64 = 0;
const SET_VEHICLE_INDICATOR_LIGHTS: u64 = 0;
const SET_VEHICLE_DOOR_OPEN: u64 = 0;
const SET_VEHICLE_DOORS_SHUT: u64 = 0;
const GET_VEHICLE_DOOR_ANGLE_RATIO: u64 = 0;
const TASK_VEHICLE_DRIVE_TO_DESTINATION: u64 = 0;
const CLEAR_PED_TASKS: u64 = 0;
/// palmline's autopilot: 30 m/s, the careful driving style.
const AUTOPILOT_SPEED: f32 = 30.0;
const AUTOPILOT_STYLE: u64 = 0;
/// palmline's body-switching: become the nearest person and back.
const CHANGE_PLAYER_TO_PED: u64 = 0;
const GET_PLAYER_INDEX: u64 = 0;
const IS_PLAYER_SWITCH_IN_PROGRESS: u64 = 0;
const CHARACTER_IS_SWITCHING: u64 = 0;
const IS_PED_HUMAN: u64 = 0;
const GET_OFFSET_FROM_ENTITY_IN_WORLD_COORDS: u64 = 0;
const GET_PERSCHAR_INDEX_FROM_PED_INDEX: u64 = 0;
const GET_PERSCHAR_INFO_HASH: u64 = 0;
const HAS_ROUTE_IN_GPS_SLOT: u64 = 0;
/// palmline's auto-skip: down or arrested, the fail screen's skip
/// option pressed for you (the game offers it from the third fail).
const IS_PLAYER_BEING_ARRESTED: u64 = 0;
const INPUT_GAME_MENU_OPTION: u64 = 0;
/// palmline's riot.
const GIVE_WEAPON_COLLECTION: u64 = 0;
const TASK_COMBAT_PED: u64 = 0;
const SET_PED_KEEP_TASK: u64 = 0;
/// palmline's people.rs set: blocking non-temporary events off and the
/// standard wander — what a ped back to plain-NPC life gets.
const SET_BLOCKING_OF_NON_TEMPORARY_EVENTS: u64 = 0;
const TASK_WANDER_STANDARD: u64 = 0;
const SET_PED_RELATIONSHIP_GROUP_HASH: u64 = 0;
/// joaat("rel_civilian"): the everyday-ped group a swapped-out body is
/// returned to. Unknown names simply do not bite — no harm done.
const REL_CIVILIAN: u64 = 0;
const IS_PED_A_PLAYER: u64 = 0;
const IS_ENTITY_A_MISSION_ENTITY: u64 = 0;
/// palmline's teleport-to-objective and nuke: the mission route's end
/// query and the explosion.
const GET_ROUTE_END: u64 = 0;
const ADD_EXPLOSION: u64 = 0;
/// palmline's scriptspawn: peds come into the world through the
/// title's own script task system — the task type and its create
/// command, the pin and unpin that hold a task while it completes.
const PED_TASK: u64 = 0;
const CREATE_PED: u64 = 0;
const TASK_PIN_RVA: u64 = 0;
const TASK_UNPIN_RVA: u64 = 0;
/// The bodyguards' soldier model and the dismissal's delete.
const SOLDIER_MODEL: u64 = 0;
const DELETE_PED: u64 = 0;
const SET_ENTITY_AS_MISSION_ENTITY: u64 = 0;
/// palmline's dismissal sequence (worldsmith by worldsmithh,
/// GPL-3.0-or-later): out of the player's group, the guards' tasks
/// cleared with their scenario hash, the ped's own reset.
const GROUP_REMOVE: u64 = 0;
const GUARD_TASKS_CLEAR: u64 = 0;
const GUARD_RESET: u64 = 0;
/// palmline's six stars: the wanted ceiling is a native away.
const SET_MAX_WANTED_LEVEL: u64 = 0;
/// palmline's continuous car care: auto-repair is the fix native, the
/// always-clean is the dirt reset, the decals and the four levels at 0.
const REMOVE_DECALS_FROM_VEHICLE: u64 = 0;
const SET_VEHICLE_MUD_LEVEL: u64 = 0;
const SET_INTERIOR_DIRT_LEVEL: u64 = 0;
const SET_VEHICLE_WET_LEVEL: u64 = 0;
/// palmline's fly/jetpack: gravity off and the camera-rot-directed
/// velocity — different from noclip in that physics and collisions
/// stay live, the ped really flies.
const SET_ENTITY_HEADING: u64 = 0;
/// palmline's story-killable: the persistent-character chain — the
/// ped's perschar index, the character's hash, the protection flag.
const SET_PERSCHAR_CAN_BE_KILLED: u64 = 0;
/// palmline's freecam: a scripted camera of the title, born at the
/// gameplay camera's place and steered with the fly keys; the player
/// is frozen while it runs. Perfect recorder companion.
const CREATE_CAMERA: u64 = 0;
const DEFAULT_SCRIPTED_CAMERA: u64 = 0;
const SET_CAM_ACTIVE: u64 = 0;
const RENDER_SCRIPT_CAMS: u64 = 0;
const SET_CAM_COORD: u64 = 0;
const SET_CAM_ROT: u64 = 0;
const DESTROY_CAM: u64 = 0;
const SET_FOCUS_POS_AND_VEL: u64 = 0;
const CLEAR_FOCUS: u64 = 0;
const GET_GAMEPLAY_CAM_COORD: u64 = 0;
/// palmline's ped spawner: the copy-nearest model lookup and the
/// validity checks, the named story characters.
const IS_MODEL_VALID: u64 = 0;
const IS_MODEL_A_PED: u64 = 0;
const TASK_STAND_STILL: u64 = 0;
const MANDY_MODEL: u64 = 0;
const VICKI_MODEL: u64 = 0;
/// palmline's skip checkpoint: the mission script event, submitted
/// through the event type's record.
const MISSION_EVENT_TYPE: u64 = 0;
const SKIP_STAGE: u64 = 4;
const SUBMIT_SCRIPT_EVENT: u64 = 0;
const GET_ID_OF_THIS_THREAD: u64 = 0;
/// palmline's personal vehicle: the car put back on its wheels.
const SET_ON_GROUND_PROPERLY: u64 = 0;
/// palmline's TASK_ENTER_VEHICLE (their escort's get-in): ped, vehicle,
/// timeout ms, seat (-1 driver), speed, flags (1 = warp in).
const TASK_ENTER_VEHICLE: u64 = 0;
/// palmline's punch: away at 18 m/s, up at 7.
const PUSH: f32 = 18.0;
const LIFT: f32 = 7.0;
/// The classification bits of palmline's ESP tags.
const ESP_POLICE: u8 = 1;
const ESP_HOSTILE: u8 = 2;
const ESP_DEAD: u8 = 4;
/// palmline's no black bars: the letterbox kill switch is a byte of the
/// title's data, re-armed every frame. The RVAs are the larp build's —
/// the code at LETTERBOX_OFF (the instruction aiming at the
/// switch) is verified before the first write; another build no-ops.
const LETTERBOX_OFF: usize = 0;
const LETTERBOX_KILL: usize = 0;
/// palmline's fast run: the ped component resolver of the larp build
/// (verified by its first eight bytes), the run multiplier's offset in
/// the component, and the x1.5 they hold it at.
const PED_COMPONENT_51: usize = 0;
const PED_COMPONENT_51_CODE: [u8; 8] = [0x89, 0xC8, 0x25, 0x00, 0x00, 0x3E, 0x00, 0x3D];
/// palmline's tracker removal (worldsmith by worldsmithh, GPL-3.0-or-later):
/// the vehicle component resolver, the mod-list removal and the look
/// rebuild of the larp build, each verified by its first bytes — another
/// build no-ops. The slot lookup palmline calls between them is a
/// byte-verified identity on this build (the instruction), so the
/// def's own key is the removal slot. The tracker's slot and the advanced
/// tracker's item hash are palmline's constants.
const VEH_COMP_OF: usize = 0;
const VEH_COMP_OF_CODE: [u8; 8] = [0x89, 0xC8, 0x25, 0x00, 0x00, 0x3E, 0x00, 0x3D];
const VEH_MOD_REMOVE: usize = 0;
const VEH_MOD_REMOVE_CODE: [u8; 8] = [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54];
const VEH_MOD_REBUILD: usize = 0;
const VEH_MOD_REBUILD_CODE: [u8; 8] = [0x55, 0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41];
const TRACKER_SLOT: u32 = 0x8C57_0222;
const ADVANCED_TRACKER: u32 = 0xBCD8_A25F;
const RUN_MULTIPLIER: usize = 0;
const FAST_RUN_MULT: f32 = 1.5;
/// The title's own fall damage scale (palmline's FALL_DAMAGE_DEFAULT).
const FALL_SCALE_DEFAULT: u64 = 15.0f32.to_bits() as u64;
/// The fall-cancel scale (palmline).
const FALL_SCALE_NONE: u64 = ((-1.0f32).to_bits()) as u64;

/// The vehicle creation request's natives (CptnTrainer's
/// `vehicle_spawn.cpp`): MODEL_IS_VALID and MODEL_IS_VEHICLE gate the
/// key, MODEL_REQUEST asks the title to stream it, MODEL_LOADED says it
/// can be spawned, MODEL_RELEASE gives the request back, and
/// COLLISION_REQUEST prepares the drop spot. ENTITY_HEADING is the
/// ped's heading in radians, for the request's orientation.
const MODEL_IS_VALID: u64 = 0;
const MODEL_IS_VEHICLE: u64 = 0;
const MODEL_REQUEST: u64 = 0;
const MODEL_LOADED: u64 = 0;
const MODEL_RELEASE: u64 = 0;
const COLLISION_REQUEST: u64 = 0;
const ENTITY_HEADING: u64 = 0;
/// The creation request's two code addresses, as offsets in the image
/// (CptnTrainer's `vehicle_spawn.cpp`): the submit worker and the
/// entity's script GUID from its pool slot. The vehicle pool's owner
/// pointer is data at its own offset.
const VEHICLE_SPAWN_SUBMIT_RVA: usize = 0;
const ENTITY_GUID_RVA: usize = 0;
const VEHICLE_POOL_RVA: usize = 0;
/// The ped pool's owner block — the table's `addr_ped_pool`, same
/// layout as the vehicle pool's.
const PED_POOL_RVA: usize = 0;
/// The local ped's entity pointer — the table's `addr_local_ped`.
const LOCAL_PED_RVA: usize = 0;
/// The table's entity functions, as image offsets (its G_* defines).
const VEH_DELETE_RVA: usize = 0;
const PED_DELETE_RVA: usize = 0;
const PED_CAN_DELETE_RVA: usize = 0;
const ENT_SCRIPT_OWNER_RVA: usize = 0;
const VEH_NONRAND_OCC_RVA: usize = 0;
/// One of the menu's toggles, as the natives that turn it on and off. A
/// float argument is the f32's bits in the slot's low half, as the title's
/// handlers read their slots.
struct Flag {
 /// The menu item's id.
    id: &'static str,
 /// What the calls are made on.
    target: NativeTarget,
 /// The native and its arguments (after the target's slots) while on.
    on: (u64, &'static [u64]),
 /// The same while off (another hash when the on-call has no inverse,
 /// as the radio's).
    off: (u64, &'static [u64]),
 /// Whether `work` gives it to the title again while on: a ped or
 /// vehicle made anew loses what was set on the old one.
    keep: bool,
}

const F1: u64 = 1.0f32.to_bits() as u64;
const F15: u64 = 1.5f32.to_bits() as u64;
const F0: u64 = 0.0f32.to_bits() as u64;
const F5: u64 = 5.0f32.to_bits() as u64;
const F10: u64 = 10.0f32.to_bits() as u64;
const F30: u64 = 30.0f32.to_bits() as u64;
const F1000: u64 = 1000.0f32.to_bits() as u64;
const F100000: u64 = 100000.0f32.to_bits() as u64;

/// The menu's extra toggles. `player.fast_swim` and `player.fast_run` are
/// guesses at what the title's natives do with them: the move-rate
/// override for the swim, the scripted speed multiplier for the run.
static FLAGS: &[Flag] = &[
    Flag {
        id: "player.invisible",
        target: NativeTarget::Ped,
        on: (SET_ENTITY_VISIBLE, &[0]),
        off: (SET_ENTITY_VISIBLE, &[1]),
        keep: true,
    },
    Flag {
        id: "player.no_ragdoll",
        target: NativeTarget::Ped,
        on: (SET_PED_CAN_RAGDOLL, &[0]),
        off: (SET_PED_CAN_RAGDOLL, &[1]),
        keep: true,
    },
    Flag {
        id: "player.noiseless",
        target: NativeTarget::Ped,
        on: (SET_EVERYONE_IGNORE_PLAYER, &[1]),
        off: (SET_EVERYONE_IGNORE_PLAYER, &[0]),
        keep: true,
    },
 // palmline's six stars: the wanted ceiling itself, set once on
 // toggle (the title keeps it), back to the title's five when off.
    Flag {
        id: "player.stamina",
        target: NativeTarget::Ped,
        on: (SET_STAMINA_DEPLETION_MULTIPLIER, &[F0]),
        off: (SET_STAMINA_DEPLETION_MULTIPLIER, &[F1]),
        keep: true,
    },
    Flag {
        id: "player.long_breath",
        target: NativeTarget::Ped,
        on: (SET_PED_UNDERWATER_TIME_MULTIPLIER, &[F100000]),
        off: (SET_PED_UNDERWATER_TIME_MULTIPLIER, &[F1]),
        keep: true,
    },
 // Fast run and fast swim: the move blend ratio native blocked the
 // player's run and did not speed the swim up — greyed as WIP, not run.
 // Flag { id: "player.fast_run" / "player.fast_swim",... } — disabled.
    Flag {
        id: "weapons.infinite_ammo",
        target: NativeTarget::Ped,
        on: (SET_PED_INFINITE_AMMO_ALL_WEAPONS, &[1]),
        off: (SET_PED_INFINITE_AMMO_ALL_WEAPONS, &[0]),
        keep: true,
    },
    Flag {
        id: "weapons.no_reload",
        target: NativeTarget::Ped,
        on: (SET_PED_INFINITE_AMMO_CLIP, &[1]),
        off: (SET_PED_INFINITE_AMMO_CLIP, &[0]),
        keep: true,
    },
 // The damage modifier native, not incendiary ammo: the menu's "fire"
 // hits harder while it is on.
    Flag {
        id: "weapons.fire",
        target: NativeTarget::Ped,
        on: (SET_PED_TO_PLAYER_WEAPON_DAMAGE_MODIFIER, &[F5]),
        off: (SET_PED_TO_PLAYER_WEAPON_DAMAGE_MODIFIER, &[F1]),
        keep: true,
    },
 // The CE table's first-person camera: a one-shot BOOL setter, not
 // kept up (the title manages the camera itself).
    Flag {
        id: "player.first_person",
        target: NativeTarget::Global,
        on: (SET_FIRST_PERSON, &[1]),
        off: (SET_FIRST_PERSON, &[0]),
        keep: false,
    },
 // The title's own explosive-ammo cheat crashes on this build: greyed
 // as WIP (see CRASHED), not run.
 // Flag { id: "weapons.explosive",... } — disabled.
 // The focus meter is topped up on every keep-up: the concentration
 // never empties.
    Flag {
        id: "player.focus",
        target: NativeTarget::Ped,
        on: (SET_PLAYER_SPECIAL_ABILITY_METER, &[0, F1]),
        off: (SET_PLAYER_SPECIAL_ABILITY_METER, &[0, F1]),
        keep: true,
    },
    Flag {
        id: "vehicle.god",
        target: NativeTarget::Vehicle,
        on: (SET_VEHICLE_DAMAGE_ENABLED, &[0]),
        off: (SET_VEHICLE_DAMAGE_ENABLED, &[1]),
        keep: true,
    },
    Flag {
        id: "vehicle.boost",
        target: NativeTarget::Vehicle,
        on: (SET_CUSTOM_VEHICLE_SPEED_MULTIPLIERS, &[F15, F15, F15]),
        off: (SET_CUSTOM_VEHICLE_SPEED_MULTIPLIERS, &[F1, F1, F1]),
        keep: true,
    },
 // Fuel and nitro never burn: FUEL_KEEP tops the tank and the nitro up
 // on the title's thread (see `work`); the consumption scale alone did
 // not hold.
    Flag {
        id: "vehicle.seatbelt",
        target: NativeTarget::Ped,
        on: (SET_PED_CAN_BE_KNOCKED_OFF_VEHICLE, &[0]),
        off: (SET_PED_CAN_BE_KNOCKED_OFF_VEHICLE, &[1]),
        keep: true,
    },
    Flag {
        id: "world.moon_gravity",
        target: NativeTarget::Ped,
        on: (SET_PED_GRAVITY, &[0]),
        off: (SET_PED_GRAVITY, &[1]),
        keep: true,
    },
 // SUPPRESS_CRIME_THIS_FRAME's crime type: -1 asks the law to swallow
 // every report, so nothing ever dispatches. -2 matches nothing and
 // is the off call (suppression itself stops when the keep ends).
    Flag {
        id: "world.no_police",
        target: NativeTarget::Ped,
        on: (SUPPRESS_CRIME_THIS_FRAME, &[0xFFFF_FFFF, 0, 0, 0]),
        off: (SUPPRESS_CRIME_THIS_FRAME, &[0xFFFF_FFFE, 0, 0, 0]),
        keep: true,
    },
    Flag {
        id: "world.no_peds",
        target: NativeTarget::Global,
        on: (SET_AMBIENT_PED_DENSITY_MULTIPLIER, &[F0]),
        off: (SET_AMBIENT_PED_DENSITY_MULTIPLIER, &[F1]),
        keep: true,
    },
 // palmline's bullet mods (worldsmith by worldsmithh, GPL-3.0-or-later):
 // the player-index setters the title's own crashing cheat never reaches.
    Flag {
        id: "weapons.explosive_ammo",
        target: NativeTarget::Player,
        on: (SET_EXPLOSIVE_AMMO, &[1]),
        off: (SET_EXPLOSIVE_AMMO, &[0]),
        keep: true,
    },
    Flag {
        id: "weapons.fire_ammo",
        target: NativeTarget::Player,
        on: (SET_FIRE_AMMO, &[1]),
        off: (SET_FIRE_AMMO, &[0]),
        keep: true,
    },
 // palmline's see-through me: the ped half transparent; 255 is opaque again.
    Flag {
        id: "player.see_through",
        target: NativeTarget::Ped,
        on: (SET_ENTITY_ALPHA, &[110, 0]),
        off: (SET_ENTITY_ALPHA, &[255, 0]),
        keep: true,
    },
 // palmline's unflinching: hits, bumps and blasts do not stagger the ped.
    Flag {
        id: "player.unflinching",
        target: NativeTarget::Ped,
        on: (SET_RAGDOLL_BLOCKING_FLAGS, &[ALL_RAGDOLL_BLOCKS]),
        off: (CLEAR_RAGDOLL_BLOCKING_FLAGS, &[ALL_RAGDOLL_BLOCKS]),
        keep: true,
    },
 // palmline's no fall damage: the scale alone, as their FALL toggle's
 // ped half (the defense-type modifier is the player half — one native
 // covers what playing meets).
    Flag {
        id: "player.no_fall_damage",
        target: NativeTarget::Ped,
        on: (SET_PED_FALL_DAMAGE_SCALE, &[FALL_SCALE_NONE]),
        off: (SET_PED_FALL_DAMAGE_SCALE, &[FALL_SCALE_DEFAULT]),
        keep: true,
    },
 // palmline's damage proofs in one switch: bullets, fire and blasts
 // do not hurt. The granular per-type switches come with the
 // composed-mask work (see FEATURE-PORT.md).
    Flag {
        id: "player.damage_proofs",
        target: NativeTarget::Ped,
        on: (SET_ENTITY_PROOFS, &[ALL_PROOFS, 0]),
        off: (SET_ENTITY_PROOFS, &[0, 0]),
        keep: true,
    },
 // palmline's continuous vehicle care: the kept-up calls re-run every
 // minute of frames while on — the car you drive repairs itself and
 // stays spotless. Their off calls have no inverse (a repair is a
 // repair); switching off only stops the re-running.
    Flag {
        id: "vehicle.auto_repair",
        target: NativeTarget::Vehicle,
        on: (SET_VEHICLE_FIXED, &[]),
        off: (SET_VEHICLE_FIXED, &[]),
        keep: true,
    },
    Flag {
        id: "vehicle.always_clean",
        target: NativeTarget::Vehicle,
        on: (RESET_ALL_VEHICLE_DIRT, &[]),
        off: (RESET_ALL_VEHICLE_DIRT, &[]),
        keep: true,
    },
 // palmline's weapons anywhere, the selection half: weapons stay out
 // where the title would holster them.
    Flag {
        id: "weapons.anywhere",
        target: NativeTarget::Ped,
        on: (ENABLE_WEAPON_SELECTION, &[0]),
        off: (ENABLE_WEAPON_SELECTION, &[1]),
        keep: true,
    },
    Flag {
        id: "misc.radio_off",
        target: NativeTarget::Global,
        on: (TURN_PLAYER_RADIO_OFF, &[]),
        off: (TURN_PLAYER_RADIO_ON, &[]),
        keep: false,
    },
 // The [WIP] toggles: natives verified on CptnTrainer, kept up while on.
 // SET_ALL_RANDOM_PEDS_FLEE_THIS_FRAME takes no arguments — each call
 // scatters the crowd once, so the keep makes it a panic switch.
    Flag {
        id: "player.wip_panic",
        target: NativeTarget::Ped,
        on: (SET_ALL_RANDOM_PEDS_FLEE_THIS_FRAME, &[]),
        off: (SET_ALL_RANDOM_PEDS_FLEE_THIS_FRAME, &[]),
        keep: true,
    },
    Flag {
        id: "player.wip_regen",
        target: NativeTarget::Player,
        on: (SET_PLAYER_HEALTH_RECHARGE_MULTIPLIER, &[F10]),
        off: (SET_PLAYER_HEALTH_RECHARGE_MULTIPLIER, &[F1]),
        keep: true,
    },
    Flag {
        id: "vehicle.wip_tyres",
        target: NativeTarget::Vehicle,
        on: (SET_VEHICLE_TYRES_CAN_BURST, &[0]),
        off: (SET_VEHICLE_TYRES_CAN_BURST, &[1]),
        keep: true,
    },
 // Top speed x1.5 while on, back to x1.0 off: the modifier native as a
 // kept flag so the toggle holds it (kept up like the others).
    Flag {
        id: "vehicle.top_speed",
        target: NativeTarget::Vehicle,
        on: (MODIFY_VEHICLE_TOP_SPEED, &[F15]),
        off: (MODIFY_VEHICLE_TOP_SPEED, &[F1]),
        keep: true,
    },
];

/// The weapon catalog (CptnTrainer's `weapon_catalog.inc`): hash, name,
/// category. Names are the display names; the hash is the 32-bit key.
static WEAPONS: &[(u32, &str, u32)] = &[
    (0x63701876, "Duke 1922", 0),
    (0x29EB8AE0, "Fairview Kalinga .50", 0),
    (0xB46F4EFE, "Girardi ES18", 0),
    (0x362C337E, "Girardi ES9", 0),
    (0x5875B5DC, "Klose K17", 0),
    (0x58A6DAA2, "Klose K17 MCD", 0),
    (0x9FCAD864, "Schlamm DRX", 0),
    (0xA0F6D6A7, "Scorpio Nipper .38", 0),
    (0x63900E61, "Duke Mustang .357", 1),
    (0xB0942FB7, "Hawk & Little .38", 1),
    (0x796A1F2A, "Hawk & Little Morgan", 1),
    (0xA96D4140, "Scorpio Akulus", 1),
    (0x40C2BFB8, "Wortham WCR1", 1),
    (0x78F78BAD, "AdB PD-90", 2),
    (0x5EA6E528, "BZI Vatra", 2),
    (0x3B209582, "Deever Tech DSG", 2),
    (0x42A2194A, "Schlamm DW-9", 2),
    (0x9B877501, "Vom Feuer VF5", 2),
    (0xEDDA1BF8, "Vom Feuer VF5C", 2),
    (0x241C85A2, "Wortham W-10", 2),
    (0x817F229B, "Zhang Wu Type 9", 2),
    (0x73C0E6BD, "Fortune & Son Gorse 425", 3),
    (0xF238661C, "Fortune & Son Moreland 850", 3),
    (0x2E40179C, "Girardi AZ1200", 3),
    (0xA4C51AAE, "Girardi Super400", 3),
    (0x218CBD7D, "Girardi Verro", 3),
    (0x8A47693C, "Goodwin Comshot 12", 3),
    (0x62315124, "Kozlov KVGA-12", 3),
    (0x6EE185AC, "Mason & Keen Longshot", 3),
    (0xDD26FA33, "Mason & Keen Shortstraw", 3),
    (0x3A7F4DE1, "Shrewsbury Drifter", 3),
    (0xF6A49C8C, "Shrewsbury Hobo", 3),
    (0xD20C3144, "AdB FRA", 4),
    (0x298D4E30, "Duke 556", 4),
    (0x1CDD313E, "Hillinger Heathen", 4),
    (0x01B42DD9, "Kozlov Hind", 4),
    (0x5DD5E66D, "Kozlov KZ-59", 4),
    (0xB371B958, "Vom Feuer VF-G1", 4),
    (0xE685E32F, "Hawk & Little Mediator", 5),
    (0xACBF3E81, "Hillinger M306", 5),
    (0xCF339C0D, "Hillinger M306 TMR", 5),
    (0x77080F3E, "Wortham W-14", 5),
    (0x5694B416, "Wortham W-22", 5),
    (0xF6F083A9, "Fairview FF-50", 6),
    (0x2F824957, "Fairview FF-SR", 6),
    (0x13A8DC79, "Fortune & Son Laird 350", 6),
    (0x3DB03763, "Shrewsbury SM-69", 6),
    (0xC4E9D4ED, "Shrewsbury SMS-01", 6),
    (0xD1882243, "AdB M350", 7),
    (0xF2FB85F4, "Goodwin LMG 6", 7),
    (0x9C7767FE, "Arras Bullhead", 8),
    (0x7115D13A, "Deever Tech GLR40", 8),
    (0x1FEF3CBD, "Hauners H-AT", 8),
    (0x9A605B86, "Hillinger Boomer", 8),
    (0x82ACE2D4, "Flash Grenade", 9),
    (0xC24E18BF, "Frag Grenade", 9),
    (0x517AB3F0, "Molotov", 9),
    (0x25EAE03C, "Sticky Bomb", 9),
    (0xCECD88AB, "Arras Flasher", 10),
    (0xF591E1D5, "Coil Shocker", 10),
    (0xA856495A, "Aluminum Bat", 11),
    (0x29E48687, "Baseball Bat", 11),
    (0x304358ED, "Baton", 11),
    (0xE9578D10, "Brass Knuckles", 11),
    (0x8D6185FC, "Bushcraft Knife", 11),
    (0x98E79C22, "Chef's Knife", 11),
    (0xF59F9D17, "Claw Hammer", 11),
    (0xD5B28DE0, "Cleaver", 11),
    (0x92B24A47, "Club Hammer", 11),
    (0x4969611C, "Combat Knife", 11),
    (0xD39BACD9, "Crowbar", 11),
    (0xEC26DA4A, "Diving Knife", 11),
    (0xBB98E9A9, "EDC Knife", 11),
    (0x1F1A340C, "Fillet Knife", 11),
    (0x6B992EEE, "Hunting Knife", 11),
    (0xED6E6008, "Machete", 11),
    (0x72E7B75C, "Mallet", 11),
    (0x2EDAFB4B, "Pipe", 11),
    (0xDC972F17, "Pipe Wrench", 11),
    (0x25DCBACC, "Pool Cue", 11),
    (0xFB1F3128, "Shovel", 11),
    (0x027DF103, "Sledgehammer", 11),
    (0x44B3E022, "Spade", 11),
    (0xA17B7528, "Survival Knife", 11),
    (0x3DEF9F33, "Switchblade", 11),
    (0xC64CC482, "Torque Wrench", 11),
    (0x8A545EC9, "Vegetable Knife", 11),
    (0x6531E559, "Wrench", 11),
    (0x665A20B5, "Basketball", 12),
    (0x0208AC5F, "Driver", 12),
    (0xB77A8708, "Easter Egg", 12),
    (0x300AEA9F, "Football", 12),
    (0x2B14D923, "Iron", 12),
    (0x9BFBEA47, "Mini Football", 12),
    (0x74FBF8D2, "Mini Putter", 12),
    (0x1D1EABBB, "Putter", 12),
    (0x7B806ACE, "Tennis Racket", 12),
    (0xC35C9BF1, "Volleyball", 12),
    (0x6D3C24F6, "Wedge", 12),
    (0x48281305, "Wheee Disc", 12),
    (0x9B1C613C, "Binoculars", 13),
    (0xA6023444, "Camera", 13),
    (0xCCCA787D, "Fishing Rod", 13),
    (0xEBA4BBDE, "Flashlight", 13),
    (0xA2FB1CAE, "Gas Can", 13),
    (0xD17E2826, "Metal Detector", 13),
];

/// The weapon catalog for the menu's Weapons pages (`tree::weapon_pages`):
/// (key, display name, category 0-13, `weapon_catalog.inc` order).
pub(crate) fn weapon_catalog() -> &'static [(u32, &'static str, u32)] {
    WEAPONS
}

/// The weapon's loadout group and the title's slot cap for it: the
/// sidearm group (pistols and revolvers) holds two, the long-gun group
/// (SMGs through special) holds two on the shoulder, and the melee
/// group — blades, sports gear and equipment — holds one. `None` for
/// a hash outside the catalog.
fn weapon_loadout(weapon: u32) -> Option<(usize, usize)> {
    let category = WEAPONS.iter().find(|&&(h, _, _)| h == weapon)?.2;
    Some(match category {
        0 | 1 => (0, 2),
        2..=10 => (1, 2),
        11..=13 => (2, 1),
        _ => return None,
    })
}

/// The menu's one-shot native actions (not kept up): repair, clean, flip.
const ONESHOTS: &[&str] = &[
    "vehicle.repair",
    "vehicle.clean",
    "vehicle.flip",
    "player.armour",
    "player.drunk",
    "weapons.max_ammo",
    "vehicle.launch",
    "vehicle.engine_repair",
];

/// The natives an item needs, all found in this executable: a flag's on
/// and off calls plus its target's, or a one-shot's.
fn natives_found(game: &Game, id: &str) -> Result<(), String> {
    let (target, mut needed) = if let Some(f) = flag(id) {
        (f.target, vec![f.on.0, f.off.0])
    } else {
        let (t, hash, _) = oneshot(id).ok_or_else(|| format!("{id}: not a native item"))?;
        (t, vec![hash])
    };
    needed.extend(match target {
        NativeTarget::Ped => vec![PLAYER_PED_ID],
        NativeTarget::Player => vec![GET_PLAYER_INDEX],
        NativeTarget::Vehicle => vec![GET_PLAYERS_LAST_VEHICLE],
        NativeTarget::Global => vec![],
    });
    if matches!(target, NativeTarget::Player) && !scriptthread::open() {
        return Err("Not ready: the game's script threads are not hooked. Player-targeted native actions are disabled to avoid an unsafe call.".into());
    }
    needed
        .iter()
        .all(|&hash| game.natives.find(hash).is_some())
        .then_some(())
        .ok_or_else(|| {
            "Not in this executable: the title's natives for it were not found.".to_owned()
        })
}

/// A one-shot action's target, native and arguments (after the target's
/// slots).
fn oneshot(id: &str) -> Option<(NativeTarget, u64, &'static [u64])> {
    Some(match id {
        "vehicle.repair" => (NativeTarget::Vehicle, SET_VEHICLE_FIXED, &[]),
        "vehicle.clean" => (NativeTarget::Vehicle, SET_VEHICLE_DIRT_LEVEL, &[F0]),
        "vehicle.flip" => (NativeTarget::Vehicle, PLACE_ENTITY_ON_GROUND_PROPERLY, &[1]),
        "player.armour" => (NativeTarget::Ped, SET_PED_ARMOUR, &[100]),
        "player.drunk" => (NativeTarget::Ped, SET_PED_DRUNKNESS, &[1, F1]),
        "weapons.max_ammo" => (NativeTarget::Ped, REFILL_AMMO_IN_CURRENT_PED_WEAPON, &[]),
        "vehicle.launch" => (NativeTarget::Vehicle, SET_VEHICLE_FORWARD_SPEED, &[F30, 0]),
        "vehicle.engine_repair" => (NativeTarget::Vehicle, SET_VEHICLE_ENGINE_HEALTH, &[F1000]),
        _ => return None,
    })
}

/// A flag by its menu id.
fn flag(id: &str) -> Option<&'static Flag> {
    FLAGS.iter().find(|f| f.id == id)
}

/// The most argument slots a native call passes.
const NATIVE_SLOTS: usize = 32;

/// A native's call context as its handler reads it ([`natives`]): the
/// argument slots, where the results go, and the argument count (a negative
/// one sends the handler down its error block); room after it for fields
/// some handlers may use. After kylepelham/El1xr's `modmenu/natives.rs`
/// (GPL-3.0).
#[repr(C)]
struct CallContext {
    args: *mut u64,
    ret: *mut u64,
    count: i32,
    rest: [u32; 23],
}

/// Argument or result slots, 16-byte aligned: a vector is four packed
/// floats in two slots, which a handler may move with aligned loads and
/// stores.
#[repr(C, align(16))]
struct Slots([u64; NATIVE_SLOTS]);

/// Calls the native handler at `entry` with `args` (at most
/// [`NATIVE_SLOTS`]); its first four result slots.
///
/// # Safety
/// `entry` is a native handler of the title ([`natives::scan`]), called on
/// a title thread with the arguments that native takes.
pub(super) unsafe fn call_native(entry: usize, args: &[u64]) -> [u64; 4] {
    let mut slots = Slots([0; NATIVE_SLOTS]);
    let n = args.len().min(NATIVE_SLOTS);
    slots.0[..n].copy_from_slice(&args[..n]);
    let mut ret = Slots([0; NATIVE_SLOTS]);
    let mut context = CallContext {
        args: slots.0.as_mut_ptr(),
        ret: ret.0.as_mut_ptr(),
        count: n as i32,
        rest: [0; 23],
    };
 // SAFETY: the caller's contract: a handler, which takes one call context.
    let handler: unsafe extern "win64" fn(*mut CallContext) = unsafe { std::mem::transmute(entry) };
 // SAFETY: as above; the context and its slots live through the call.
    unsafe { handler(&mut context) };
    [ret.0[0], ret.0[1], ret.0[2], ret.0[3]]
}

/// A cash reward entry of the title's inventory grant request.
#[repr(C)]
struct CashReward {
    hash: u32,
    amount: f32,
    flags: u32,
}

/// The title's inventory grant request, as its worker reads it
/// (CptnTrainer's `RewardRequest`, 0x40 bytes).
#[repr(C)]
struct RewardRequest {
    vtable: usize,
    context: u64,
    type_: u32,
    flags: u32,
    reason: u32,
    reserved: u32,
    capacity: u32,
    count: u32,
    rewards: *mut CashReward,
    extra_capacity: u32,
    extra_count: u32,
    extra: *mut core::ffi::c_void,
}

/// The cash grant in flight: the player's ped reference, the inventory
/// owner and what is left of the amount, verified against the balance
/// each frame until it catches up.
struct Cash {
    ped: [u64; 2],
    inventory: usize,
    remaining: i64,
    expected: i64,
    submitted: std::time::Instant,
    transaction: u32,
}

/// The title's weapon inventory request, as its worker reads it
/// (CptnTrainer's `WeaponInventoryRequest`, 0x90 bytes).
#[repr(C, align(16))]
struct WeaponInventoryRequest {
    reserved: [u8; 0x28],
    inventory_slot_override: u64,
    context: [u8; 0x34],
    weapon: u32,
    source_context: u32,
    source_inventory: u32,
    reason: u32,
    ammo_quantity: u32,
    slot_key: u32,
    reserved_after_slot: u32,
    flags: [u8; 8],
}

/// The callback storage the weapon submit may write: three optional
/// callbacks, 16-byte aligned as the title expects.
#[repr(C, align(16))]
struct WeaponCallbacks {
    slots: [u64; 13],
}

/// The weapon grant in flight: the ped's reference, the weapon's hash,
/// when the wait runs out, and the inventory request's state. The
/// request goes out a few ticks after the slot clears — the title
/// frees a removed weapon's slot on its own update, not in the same
/// call. A refusal fails the grant on the spot: no room is no room,
/// and the user drops a weapon and asks again.
struct WeaponAcq {
    ped: [u64; 2],
    weapon: u32,
    deadline: u64,
 /// First frame the request may be submitted.
    submit_at: u64,
 /// Frame of the last submit (retry spacing for a swallowed
 /// request), 0 = none yet.
    last_try: u64,
 /// The inventory request was accepted; now waiting for the ped to
 /// own the weapon.
    submitted: bool,
 /// The weapon a superseded grant asked for: its title-side request
 /// may still land — removed if it does while this grant runs.
    stale: Option<u32>,
}

/// The weapon grant in flight, if any.
static WEAPON_ACQ: Mutex<Option<WeaponAcq>> = Mutex::new(None);
/// The body-switch's weapon carry-over (menyoo's behaviour): the hashes
/// the player held when they left their last body, waiting to be handed
/// to the new one, one acquisition at a time.
static WEAPON_CARRY: Mutex<Vec<u32>> = Mutex::new(Vec::new());

/// The cash grant in flight, if any. Only the title's thread touches it
/// (the deferred work), but the menu may ask whether one is running.
static CASH: Mutex<Option<Cash>> = Mutex::new(None);

/// A criminal record change in flight (CptnTrainer's `records`).
struct CriminalRecord {
    target: i32,
    steps: u32,
    fallback: bool,
    started: u64,
    due: u64,
}

/// The criminal record changes in flight, one per character.
static CRIMINAL_RECORDS: Mutex<[Option<CriminalRecord>; 2]> = Mutex::new([None, None]);

/// Where a vehicle cheat's handler at `at` calls, if it is one: `sub rsp,
/// 28h; the read, imm64` (the model's key), then `call rel32` (`code` from
/// `at` on, 19 bytes or more).
fn spawn_call_target(code: &[u8], at: usize) -> Option<usize> {
    let code = code.get(..19)?;
    if code[..6] != [0x48, 0x83, 0xEC, 0x28, 0x48, 0xB9] || code[14] != 0xE8 {
        return None;
    }
    let rel = i32::from_le_bytes(code[15..19].try_into().ok()?);
    (at + 19).checked_add_signed(rel as isize)
}

/// The names the menu's weather choices are looked up by in the title's
/// table of weather types (which holds the hashes of its types' names,
/// loaded from the title's data), in the order of the menu's list. Only
/// the ones the title is known to answer: SMOG and BROKEN named
/// nothing it has.
pub const WEATHER_NAMES: [&str; 5] = ["SUNNY", "CLOUDS", "OVERCAST", "RAIN", "THUNDER"];

/// The menu's vehicle items, in the order of the title's nine vehicle
/// cheats (7 to 15). Which vehicle each cheat holds is not known: the
/// labels are the menu's, the order is the table's.
const SPAWNS: [&str; 9] = [
    "spawn.sports",
    "spawn.super",
    "spawn.muscle",
    "spawn.suv",
    "spawn.offroad",
    "spawn.bike",
    "spawn.boat",
    "spawn.heli",
    "spawn.plane",
];
/// The title's cheat for health and armour, and the first of its vehicle
/// cheats.
const CHEAT_HEALTH: u32 = 2;
const CHEAT_VEHICLES: u32 = 7;
/// The cheat that spawns the Sanchez Cross motorcycle (found by trying
/// the table's numbers).
const CHEAT_SANCHES: u32 = 14;

/// Where an index is in a list of hashes.
fn index_of(hashes: &[u32], hash: u32) -> Option<usize> {
    hashes.iter().position(|h| *h == hash)
}

/// One command of `CPTNTRAINER_GAME_ACTIONS_RUN`. A weather name is given back
/// as text: only the running title has the table it is looked up in.
#[derive(Debug, PartialEq)]
enum Command {
    Do(Request),
    WeatherNamed(String),
}

fn parse_command(text: &str) -> Result<Command, String> {
    let mut words = text.split_whitespace();
    let name = words.next().ok_or("an empty command")?;
    let rest: Vec<&str> = words.collect();
    let int = |i: usize| -> Result<i32, String> {
        let word = rest
            .get(i)
            .ok_or_else(|| format!("{name}: a number is missing"))?;
        word.parse::<i32>()
            .map_err(|_| format!("{name}: {word} is not a number"))
    };
    let float = |i: usize| -> Result<f32, String> {
        let word = rest
            .get(i)
            .ok_or_else(|| format!("{name}: a number is missing"))?;
        word.parse::<f32>()
            .ok()
            .filter(|v| v.is_finite())
            .ok_or_else(|| format!("{name}: {word} is not a number"))
    };
    Ok(Command::Do(match name {
        "info" => Request::Info,
 // "moneydump" => Request::MoneyDump,
        "cheat" => Request::Cheat(u32::try_from(int(0)?).map_err(|_| "cheat: a number from 0 on")?),
        "wanted" => Request::Wanted(int(0)?),
        "time" => Request::Time {
            hour: int(0)?,
            minute: if rest.len() > 1 { int(1)? } else { 0 },
            second: if rest.len() > 2 { int(2)? } else { 0 },
        },
        "hours" => Request::Hours(int(0)?),
        "pause" => Request::ClockPaused(int(0)? != 0),
        "weather" => match rest.first().copied() {
            Some("free") => Request::WeatherFree,
            Some("freeze") => Request::WeatherFreeze,
            Some(word) => match word.parse::<u32>() {
                Ok(index) => Request::Weather(index),
                Err(_) => return Ok(Command::WeatherNamed(word.to_owned())),
            },
            None => return Err("weather: a type's number or name, or free".into()),
        },
        "nudge" => Request::Warp {
            to: [float(0)?, float(1)?, float(2)?],
            relative: true,
            frames: if rest.len() > 3 {
                int(3)?.clamp(1, 600) as u32
            } else {
                30
            },
        },
        "spawn" => {
            let word = rest.first().ok_or("spawn: a model's name or 0x key")?;
            Request::Spawn(match word.strip_prefix("0x") {
                Some(hex) => u64::from_str_radix(hex, 16)
                    .map_err(|_| format!("spawn: {word} is not a key"))?,
                None => model_key(word),
            })
        }
        "god" => Request::God(int(0)? != 0),
        "teleport" => Request::Teleport {
            to: [float(0)?, float(1)?, float(2)?],
        },
        "lift" => Request::Lift(float(0)?),
        "native" => {
            let slot = |word: &str| -> Result<u64, String> {
                match word.strip_prefix("0x") {
                    Some(hex) => u64::from_str_radix(hex, 16).ok(),
                    None => word.parse::<i64>().ok().map(|v| v as u64),
                }
                .ok_or_else(|| format!("native: {word} is not a number"))
            };
            let hash = rest
                .first()
                .ok_or("native: a hash (0x...) and its arguments")?;
            if !hash.starts_with("0x") {
                return Err(format!("native: {hash} is not a 0x hash"));
            }
            let args = rest[1..]
                .iter()
                .map(|w| slot(w))
                .collect::<Result<Vec<u64>, String>>()?;
            if args.len() > NATIVE_SLOTS {
                return Err(format!("native: at most {NATIVE_SLOTS} arguments"));
            }
            Request::Native {
                hash: slot(hash)?,
                args,
            }
        }
        "cash" => {
            let word = rest.first().ok_or("cash: an amount")?;
            let amount = word
                .parse::<i64>()
                .map_err(|_| format!("cash: {word} is not a number"))?;
            Request::AddCash(amount)
        }
        "noclip" => Request::Noclip(int(0)? != 0),
        "attributes" => {
            let character =
                usize::try_from(int(0)?).map_err(|_| "attributes: a character 0 or 1")?;
            if character > 1 {
                return Err("attributes: a character 0 or 1".into());
            }
            let mut ranks = [0i32; 4];
            for i in 0..4 {
                ranks[i] = int(1 + i)?.clamp(0, 100);
            }
            Request::Attributes { character, ranks }
        }
        "relationship" => Request::Relationship(int(0)?.clamp(0, 100)),
        "criminal" => {
            let character = usize::try_from(int(0)?).map_err(|_| "criminal: a character 0 or 1")?;
            if character > 1 {
                return Err("criminal: a character 0 or 1".into());
            }
            Request::Criminal {
                character,
                level: int(1)?.clamp(0, 3),
            }
        }
        "weapon" => {
            let word = rest.first().ok_or("weapon: a 0x hash or a name")?;
            if let Some(hex) = word.strip_prefix("0x") {
                let hash = u32::from_str_radix(hex, 16)
                    .map_err(|_| format!("weapon: {word} is not a hash"))?;
                Request::AcquireWeapon(hash)
            } else {
                let needle = word.to_lowercase();
                let found = WEAPONS
                    .iter()
                    .find(|(_, name, _)| name.to_lowercase().contains(&needle));
                match found {
                    Some((hash, _, _)) => Request::AcquireWeapon(*hash),
                    None => return Err(format!("weapon: no weapon matches {word}")),
                }
            }
        }
        _ => return Err(format!("{name}: not a command")),
    }))
}

/// `CPTNTRAINER_GAME_ACTIONS_RUN`: `<seconds>:<command>` parts between `;`, in
/// the order given.
fn parse_script(text: &str) -> Result<Vec<(f32, Command)>, String> {
    text.split(';')
        .map(str::trim)
        .filter(|part| !part.is_empty())
        .map(|part| {
            let (at, command) = part
                .split_once(':')
                .ok_or_else(|| format!("{part}: expected <seconds>:<command>"))?;
            let at = at
                .trim()
                .parse::<f32>()
                .ok()
                .filter(|s| s.is_finite() && *s >= 0.0);
            Ok((
                at.ok_or_else(|| format!("{part}: the seconds do not read"))?,
                parse_command(command)?,
            ))
        })
        .collect()
}

fn valid_time(hour: i32, minute: i32, second: i32) -> bool {
    (0..24).contains(&hour) && (0..60).contains(&minute) && (0..60).contains(&second)
}

/// The trainer's folder: `%LOCALAPPDATA%\CptnTrainer\` — the
/// teleport spot files (`vp_*.txt`, `vice.txt`) live there.
fn out_dir() -> PathBuf {
    crate::settings::dir()
}

/// The trainer's log: `CptnTrainer.log` in its folder, where the DLL
/// reports too (the injector's own lines go to the same file).
fn log_file() -> PathBuf {
    crate::settings::log_file()
}

/// `HH:MM:SS.mmm` of the wall clock, for the log lines' timer.
fn stamp() -> String {
    let t = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default();
    let s = t.as_secs();
    format!(
        "{:02}:{:02}:{:02}.{:03}",
        s / 3600 % 24,
        s / 60 % 60,
        s % 60,
        t.subsec_millis()
    )
}

/// A line for the console and the log file. `CPTNTRAINER_LOG=off` (the
/// launcher's "no log at all") or the menu's Logs toggle off silences both.
pub(super) fn log(line: &str) {
    use std::io::Write as _;
    static OFF: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *OFF.get_or_init(|| {
        std::env::var("CPTNTRAINER_LOG").is_ok_and(|v| v.eq_ignore_ascii_case("off"))
    }) || !crate::settings::logs_on()
    {
        return;
    }
    eprintln!("CptnTrainer: game actions: {line}");
    let file = log_file();
    if let Some(dir) = file.parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    if let Ok(mut file) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(file)
    {
        let _ = writeln!(file, "{} {}", stamp(), line);
    }
}

/// For the driver's own lines (sites, start): same file and console.
pub(super) fn log_pub(line: &str) {
    log(line);
}

fn thread_id() -> u64 {
    unsafe extern "system" {
        fn GetCurrentThreadId() -> u32;
    }
 // SAFETY: a call without arguments or conditions.
    u64::from(unsafe { GetCurrentThreadId() })
}

/// The PC's local hour, minute and second.
fn local_time() -> (i32, i32, i32) {
    unsafe extern "system" {
        fn GetLocalTime(time: *mut [u16; 8]);
    }
    let mut time = [0u16; 8];
 // SAFETY: fills the eight words of a SYSTEMTIME.
    unsafe { GetLocalTime(&mut time) };
    (i32::from(time[4]), i32::from(time[5]), i32::from(time[6]))
}

fn read_u32(address: usize) -> Option<u32> {
    mem::read_u32(address)
}

fn read_vector(address: usize) -> Option<[f32; 3]> {
    let b = mem::read_vec(address, 12)?;
    let v: [f32; 3] =
        std::array::from_fn(|i| f32::from_le_bytes(b[i * 4..i * 4 + 4].try_into().unwrap()));
    v.iter()
        .all(|c| c.is_finite() && c.abs() < 1.0e6)
        .then_some(v)
}

/// What the weather state holds.
struct Weather {
    hashes: Vec<u32>,
    prev: u32,
    next: u32,
    forced: u32,
}

const CHEAT_SITES: &[Site] = &[Site::CheatDispatch, Site::CheatTable, Site::PlayerPed];
const WANTED_SITES: &[Site] = &[
    Site::WantedSet,
    Site::WantedGet,
    Site::WantedLevelAt,
    Site::PlayerPed,
];
const CLOCK_SITES: &[Site] = &[Site::ClockSet, Site::ClockTime];
const PAUSE_SITES: &[Site] = &[Site::ClockPaused];
const WEATHER_SITES: &[Site] = &[
    Site::WeatherForce,
    Site::WeatherClear,
    Site::Weather,
    Site::WeatherPrev,
    Site::WeatherNext,
    Site::WeatherForced,
    Site::WeatherTypes,
];

impl Game {
 /// The site's address in this run.
    fn at(&self, site: Site) -> Option<usize> {
        self.sites.get(site).map(|rva| self.base + rva)
    }

 /// The player's ped, when there is one.
    fn ped(&self) -> Option<usize> {
        let ped = mem::read_u64(self.at(Site::PlayerPed)?)? as usize;
        (ped > 0x10000).then_some(ped)
    }

    fn position(&self) -> Option<[f32; 3]> {
        read_vector(self.ped()? + places::ENTITY_POSITION_AT)
    }

    fn forward(&self) -> Option<[f32; 3]> {
        read_vector(self.ped()? + places::ENTITY_FORWARD_AT)
    }

 /// Hour, minute, second.
    fn clock(&self) -> Option<(i32, i32, i32)> {
        let b = mem::read_vec(self.at(Site::ClockTime)?, 12)?;
        let n = |i: usize| i32::from_le_bytes(b[i * 4..i * 4 + 4].try_into().unwrap());
        valid_time(n(0), n(1), n(2)).then(|| (n(0), n(1), n(2)))
    }

    fn weather(&self) -> Option<Weather> {
        let count = read_u32(self.at(Site::Weather)?)? as usize;
        let types = mem::read_u64(self.at(Site::WeatherTypes)?)? as usize;
 // A table that is not loaded yet, or is not one.
        if count == 0 || count > 256 || types < 0x10000 {
            return None;
        }
        let hashes = (0..count)
            .map(|i| read_u32(types + i * places::WEATHER_TYPE_STRIDE))
            .collect::<Option<Vec<u32>>>()?;
        Some(Weather {
            hashes,
            prev: read_u32(self.at(Site::WeatherPrev)?)?,
            next: read_u32(self.at(Site::WeatherNext)?)?,
            forced: read_u32(self.at(Site::WeatherForced)?)?,
        })
    }

 /// Whether what `sites` name was found and the title's update runs.
    fn ready(&self, sites: &[Site], needs_player: bool) -> Result<(), String> {
        if BROKEN.load(Ordering::Relaxed) {
            return Err(
                "Stopped: the trainer's own work in the title failed once (see the log).".into(),
            );
        }
        if !self.sites.has(sites) {
            return Err(
                "Not in this executable: the title's code for it was not found (another build)."
                    .into(),
            );
        }
        if FRAMES.load(Ordering::Relaxed) == 0 {
            return Err("Not yet: the title's update has not run (still loading).".into());
        }
        if needs_player && self.ped().is_none() {
            return Err("Not yet: there is no player in the world.".into());
        }
        Ok(())
    }

 /// The wanted level of the ped at `ped`.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn wanted_level(&self, ped: usize) -> Option<i32> {
        let get: unsafe extern "win64" fn(u32) -> usize =
 // SAFETY: the address of the title's function, found by its pattern.
            unsafe { std::mem::transmute(self.at(Site::WantedGet)?) };
        let id = read_u32(ped + places::ENTITY_ID_AT)?;
 // SAFETY: the title's own lookup, called as the title's wanted-level function calls it.
        let state = unsafe { get(id) };
        if state < 0x10000 {
            return None;
        }
        read_u32(state + self.sites.get(Site::WantedLevelAt)?).map(|level| level as i32)
    }

 /// Does one request.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn perform(&self, request: &Request, frame: u64) -> Result<String, String> {
        let missing = "the title's code for it was not found";
        match *request {
            Request::Cheat(number) => {
                if number >= places::CHEATS {
                    return Err(format!(
                        "cheat {number}: the title's table has {} cheats",
                        places::CHEATS
                    ));
                }
                let (Some(dispatch), Some(table)) =
                    (self.at(Site::CheatDispatch), self.at(Site::CheatTable))
                else {
                    return Err(missing.into());
                };
 // The table's entry is a function of the title, or the table is not what it was taken for.
                let handler = mem::read_u64(table + number as usize * 8).unwrap_or(0) as usize;
                if !(self.base..self.base + self.size).contains(&handler) {
                    return Err(format!(
                        "cheat {number}: the table's entry is not code of the title"
                    ));
                }
                let dispatch: unsafe extern "win64" fn(*const u32) =
 // SAFETY: the address of the title's dispatcher, found by its pattern.
                    unsafe { std::mem::transmute(dispatch) };
 // SAFETY: what the title does with a typed cheat: the dispatcher with the cheat's number.
                unsafe { dispatch(&number) };
 // The class cheats' drops get the roster spawn's live-state
 // clean-up too: locks and wanted state are cleared.
                if (CHEAT_VEHICLES..CHEAT_VEHICLES + SPAWNS.len() as u32).contains(&number) {
                    SPAWN_CLEAN
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .push(frame + 90);
                }
                Ok(format!("cheat {number} run by the title"))
            }
            Request::Wanted(level) => {
                let level = level.clamp(0, 6);
                let ped = self.ped().ok_or("no player")?;
                let Some(set) = self.at(Site::WantedSet) else {
                    return Err(missing.into());
                };
 // The ceiling follows the slider: six stars needs the
 // cap raised first (palmline's SET_MAX_WANTED_LEVEL),
 // anything lower puts the game's own five back. The cap's
 // valid range is 0-6 — the old formula passed 10 for the
 // sixth star, which the title rejected and the star never
 // came up. The raise is then kept up in the work tick,
 // because the title restores its own cap on wanted-state
 // changes.
                let cap = if level >= 6 { 6 } else { 5 };
                let native_here = self.natives.find(SET_MAX_WANTED_LEVEL).is_some();
                if native_here {
 // SAFETY: forwarded from this function's contract.
                    let _ = unsafe { self.native(SET_MAX_WANTED_LEVEL, &[cap]) };
                }
 // The ceiling is also a plain global (palmline reads it
 // there): written directly, because the native's write
 // does not always land and the sixth star stayed locked.
                let _ = mem::write(
                    self.base + MAX_WANTED_GLOBAL_RVA,
                    &(cap as i32).to_le_bytes(),
                );
 // The readback decides where a missing sixth star lives:
 // native missing or global not holding the write means
 // the addresses are wrong for this build, a held cap with
 // a falling level means the title itself clamps.
                if level >= 6 {
                    let back = mem::read_u32(self.base + MAX_WANTED_GLOBAL_RVA)
                        .map(|v| v as i32)
                        .unwrap_or(-1);
                    log(&format!(
                        "wanted cap: native found={native_here}, global wrote {cap}, reads back {back}"
                    ));
                }
                WANTED_CAP.store(if level >= 6 { 6 } else { -1 }, Ordering::Relaxed);
 // SAFETY: forwarded from this function's contract.
                let now =
                    unsafe { self.wanted_level(ped) }.ok_or("the player has no wanted state")?;
                if now == level {
                    return Ok(format!("wanted level already {level}"));
                }
                let set: unsafe extern "win64" fn(usize, i32, u32, u32, u32) =
 // SAFETY: the address of the title's function, found by its pattern.
                    unsafe { std::mem::transmute(set) };
 // The flags the title's own two cheats pass: (0, 1, 1) to raise, (1, 1, 1) to lower.
 // SAFETY: the title's function with the player's ped, as its cheats call it.
                unsafe { set(ped, level, u32::from(level < now), 1, 1) };
 // And the title's own native for it, which the wanted
 // cheats of the earlier games call.
                if self.natives.find(SET_WANTED_LEVEL_FOR_PED).is_some() {
 // SAFETY: forwarded from this function's contract.
                    let _ = unsafe {
                        self.native_on(NativeTarget::Ped, SET_WANTED_LEVEL_FOR_PED, &[level as u64])
                    };
                }
 // Cleared, the HUD kept its stars (run d179): the native that resets the ped's wanted state too.
                if level == 0 && self.natives.find(CLEAR_PLAYER_WANTED_LEVEL).is_some() {
 // SAFETY: forwarded from this function's contract; PLAYER_PED_ID takes no arguments, and
 // CLEAR_PLAYER_WANTED_LEVEL the reference's two slots.
                    if let Ok(me) = unsafe { self.native(PLAYER_PED_ID, &[]) }
                        && me[0] != 0
                    {
                        let _ = unsafe { self.native(CLEAR_PLAYER_WANTED_LEVEL, &[me[0], me[1]]) };
                    }
                }
 // SAFETY: forwarded from this function's contract.
                let after = unsafe { self.wanted_level(ped) }.unwrap_or(-1);
                WANTED.store(after, Ordering::Relaxed);
                Ok(format!("wanted level {now} -> {level} asked, now {after}"))
            }
            Request::Time {
                hour,
                minute,
                second,
            } => {
                if !valid_time(hour, minute, second) {
                    return Err(format!("{hour}:{minute}:{second} is not a time of day"));
                }
                let Some(set) = self.at(Site::ClockSet) else {
                    return Err(missing.into());
                };
                let before = self.clock();
                let set: unsafe extern "win64" fn(i32, i32, i32) =
 // SAFETY: the address of the title's function, found by its pattern.
                    unsafe { std::mem::transmute(set) };
 // SAFETY: the title's own setter of the time of day, three numbers in range.
                unsafe { set(hour, minute, second) };
                Ok(format!("time {before:?} -> {:?}", self.clock()))
            }
            Request::Hour(hour) => {
                let (_, minute, _) = self.clock().ok_or("the clock does not read")?;
 // SAFETY: forwarded from this function's contract.
                unsafe {
                    self.perform(
                        &Request::Time {
                            hour,
                            minute,
                            second: 0,
                        },
                        frame,
                    )
                }
            }
            Request::Hours(by) => {
                let (hour, minute, second) = self.clock().ok_or("the clock does not read")?;
                let hour = (hour + by).rem_euclid(24);
 // SAFETY: forwarded from this function's contract.
                unsafe {
                    self.perform(
                        &Request::Time {
                            hour,
                            minute,
                            second,
                        },
                        frame,
                    )
                }
            }
            Request::ClockPaused(paused) => {
                let at = self.at(Site::ClockPaused).ok_or(missing)?;
                let _ = at;
 // The pause is the time written back on every work pass:
 // the title's own clock setter holds it on the hour it
 // was paused at.
                if paused {
                    let (hour, minute, second) = self.clock().ok_or("the clock does not read")?;
                    *CLOCK_FREEZE.lock().unwrap_or_else(|e| e.into_inner()) =
                        Some((hour, minute, second));
                } else {
                    *CLOCK_FREEZE.lock().unwrap_or_else(|e| e.into_inner()) = None;
                }
                Ok(format!(
                    "clock {}",
                    if paused { "stopped" } else { "running" }
                ))
            }
            Request::Weather(index) => {
                let weather = self.weather().ok_or("the weather table does not read")?;
                if index as usize >= weather.hashes.len() {
                    return Err(format!(
                        "weather {index}: the title has {} types",
                        weather.hashes.len()
                    ));
                }
                let Some(force) = self.at(Site::WeatherForce) else {
                    return Err(missing.into());
                };
                let force: unsafe extern "win64" fn(u32, u32) =
 // SAFETY: the address of the title's function, found by its pattern.
                    unsafe { std::mem::transmute(force) };
 // SAFETY: the title's own function, with a type index below its count and no flag.
                unsafe { force(index, 0) };
                let after = self.weather().map(|w| (w.prev, w.next, w.forced as i32));
                Ok(format!(
                    "weather type {index} forced (was {} -> {}), now {after:?}",
                    weather.prev, weather.next
                ))
            }
            Request::WeatherFreeze => {
                let weather = self.weather().ok_or("the weather table does not read")?;
 // SAFETY: forwarded from this function's contract.
                unsafe { self.perform(&Request::Weather(weather.next), frame) }
            }
            Request::WeatherFree => {
                let Some(clear) = self.at(Site::WeatherClear) else {
                    return Err(missing.into());
                };
                let clear: unsafe extern "win64" fn() =
 // SAFETY: the address of the title's function, found by its pattern.
                    unsafe { std::mem::transmute(clear) };
 // SAFETY: the title's own function, which takes nothing.
                unsafe { clear() };
                Ok("weather runs again".into())
            }
            Request::Warp {
                to,
                relative,
                frames,
            } => {
                if !warp_allowed() {
                    return Err("moving the ped is an experiment: CPTNTRAINER_GAME_ACTIONS_WARP=1 allows it".into());
                }
                let here = self.position().ok_or("no player")?;
                let to = if relative {
                    [here[0] + to[0], here[1] + to[1], here[2] + to[2]]
                } else {
                    to
                };
                *WARP.lock().unwrap_or_else(|e| e.into_inner()) = Some((to, frames.max(1)));
                Ok(format!(
                    "ped at {here:?}: its position is written as {to:?} for {frames} frames"
                ))
            }
            Request::Spawn(key) => {
                self.ped().ok_or("no player")?;
 // The spawn call below runs synchronously on the
 // title's own thread: asked too close together — the
 // same model twice in a second, a spam of picks — the
 // title's spawn function can block and freeze the
 // whole game. One ask per ~45 frames (~2 s at 24 fps)
 // keeps it a click, not a machine-gun.
                let last = LAST_SPAWN_CALL.swap(frame, Ordering::Relaxed);
                if last != 0 && frame > last && frame - last < 45 {
                    return Err("a spawn was just asked — wait a moment".into());
                }
 // The title's own spawn call first — synchronous, the
 // vehicle is made the same update and the settle below
 // puts it on a free spot at the class's own reach.
 // CptnTrainer's creation request stays the fallback for
 // a build whose cheat table yields no spawn function.
                let spawn = match self.spawn_function() {
                    Ok(spawn) => spawn,
                    Err(why) => {
                        if let Some(line) = unsafe { self.vehicle_spawn_begin(key, frame) }? {
                            return Ok(line);
                        }
                        return Err(why);
                    }
                };
 // The vehicle already closest of the spawned model is
 // remembered first: the settle must never pick it (the
 // player's own car, a parked one) instead of the fresh
 // spawn.
 // SAFETY: forwarded from this function's contract; the
 // player's place, then the closest vehicle of the model.
                let ignore = (|| -> Option<u64> {
                    let me = unsafe { self.native(PLAYER_PED_ID, &[]) }.ok()?;
                    if me[0] == 0 {
                        return None;
                    }
                    let here =
                        unsafe { self.native(GET_ENTITY_COORDS, &[me[0], me[1], 1]) }.ok()?;
                    let (x, y, z) = (
                        f32::from_bits(here[0] as u32),
                        f32::from_bits((here[0] >> 32) as u32),
                        f32::from_bits(here[1] as u32),
                    );
                    let [xb, yb, zb] = [x, y, z].map(f32::to_bits);
                    let pos = [u64::from(xb) | u64::from(yb) << 32, u64::from(zb)];
                    unsafe {
                        self.native(
                            GET_CLOSEST_VEHICLE,
                            &[pos[0], pos[1], 150.0f32.to_bits() as u64, key, 0],
                        )
                    }
                    .ok()
                    .map(|v| v[0])
                    .filter(|&h| h != 0)
                })();
                let call: unsafe extern "win64" fn(u64) -> u64 =
 // SAFETY: the function the title's vehicle cheats call, taken from their code.
                    unsafe { std::mem::transmute(spawn) };
 // The pool's slots as they stand before the call: the
 // settle's diff names the vehicle the spawn made even
 // when the closest search cannot (a same-model car
 // nearer, or a drop past its radius).
                let snap =
                    self.vehicle_pool()
                        .and_then(|(storage, stride, slots_addr, capacity)| {
                            self.pool_slots(capacity, slots_addr)
                                .map(|before| SpawnSnap {
                                    storage,
                                    stride,
                                    slots_addr,
                                    capacity,
                                    before,
                                    born: frame,
                                })
                        });
 // SAFETY: what the title's vehicle cheats do on this thread: the spawn with a model's key.
                let answer = unsafe { call(key) };
 // A few seconds on, the vehicle it made has its live locks
 // and wanted state cleared (see `work`), then the settle
 // finds it and puts it on a free spot at the class's
 // reach — 4 m ahead for cars, motos and bikes, further
 // for the bigger classes — retiring earlier spawns
 // nearby and waking its physics. Like the settles,
 // only the latest spawn keeps its clean-up: piled-up
 // cleans would strip whatever vehicle is closest —
 // the player's own car included.
                {
                    let mut cleans = SPAWN_CLEAN.lock().unwrap_or_else(|e| e.into_inner());
                    cleans.clear();
                    cleans.push(frame + 90);
                }
 // A newer spawn supersedes the pending settles: only
 // the latest pick is teleported in — stale settles
 // would fight over the same closest vehicle, none
 // would finish, and the pile-up is what crashes the
 // game at the end.
                {
                    let mut pending = SPAWN_SETTLE.lock().unwrap_or_else(|e| e.into_inner());
                    pending.clear();
                    pending.push((frame + 8, 40, ignore.unwrap_or(0), answer, key, snap));
                }
                Ok(format!(
                    "vehicle {key:#018x} asked of the title's spawn (+{:#x}), answered {answer:#x}",
                    spawn - self.base,
                ))
            }
            Request::God(on) => {
                GOD.store(on, Ordering::Relaxed);
                GOD_AT.store(frame, Ordering::Relaxed);
 // SAFETY: forwarded from this function's contract; PLAYER_PED_ID takes no arguments.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player reference".into());
                }
 // SAFETY: as above; SET_ENTITY_INVINCIBLE with the reference's two slots and on or off.
                unsafe { self.native(SET_ENTITY_INVINCIBLE, &[me[0], me[1], u64::from(on)]) }?;
                Ok(format!(
                    "god mode {} (the player's reference {:#x} {:#x})",
                    if on { "on" } else { "off" },
                    me[0],
                    me[1]
                ))
            }
            Request::Teleport { to } => {
 // The occupied vehicle when there is one, else the ped
 // (CptnTrainer's teleport choice).
 // SAFETY: forwarded from this function's contract.
                let target = unsafe { self.noclip_target() }.ok_or("no player reference")?;
                let mut to = to;
 // A spot file gives no height (z = 0): ask the title for
 // the ground under the spot and stand on it; when the
 // ground is not streamed yet the ped is put at least 20 m
 // up (never underground) and the deferred ground snap,
 // retried while the area loads, sets it down.
                let mut needs_snap = false;
                if to[2].abs() < 0.5 {
                    needs_snap = true;
                    SNAP_LEFT.store(16, Ordering::Relaxed);
                    SNAP_AT.store(frame + 45, Ordering::Relaxed);
 // The spot's collision is asked for first: the
 // ground query below — and the snap's retries —
 // find the terrain only once it has streamed in,
 // not the void under the map.
                    let [x0, y0, z0] = to.map(f32::to_bits);
                    let spot = [u64::from(x0) | u64::from(y0) << 32, u64::from(z0)];
 // SAFETY: as above; both take the place's two slots.
                    let _ = unsafe { self.native(REQUEST_COLLISION_AT_COORD, &spot) };
 // SAFETY: as above; the sphere's place, its radius
 // and the control flags.
                    let _ = unsafe {
                        self.native(
                            LOAD_SCENE_START_SPHERE,
                            &[spot[0], spot[1], 500.0f32.to_bits() as u64, 0],
                        )
                    };
                    *SNAP_XY.lock().unwrap_or_else(|e| e.into_inner()) = Some((to[0], to[1]));
                    let [x, y, _] = to.map(f32::to_bits);
                    let mut ground = [0u64; 2];
                    let mut normal = [0u64; 2];
 // The spot's z is a placeholder (0): the ground is
 // asked for from high above, or the query looks under
 // the map and finds nothing.
                    let args = [
                        u64::from(x) | u64::from(y) << 32,
                        3000.0f32.to_bits() as u64,
                        std::ptr::from_mut(&mut ground).cast::<u8>() as usize as u64,
                        std::ptr::from_mut(&mut normal).cast::<u8>() as usize as u64,
                    ];
 // SAFETY: as above; the native writes two Vector3s
 // through the two pointers, each buffer 16 bytes.
                    if let Ok(out) = unsafe { self.native(GET_GROUND_Z_AND_NORMAL, &args) }
                        && out[0] != 0
                    {
 // z is the third float: the low half of the
 // second slot, as the coords are packed. An
 // exact 0.0 is the failed query's leftover, not
 // a place — sea level is never exactly zero.
                        let gz = f32::from_bits(ground[1] as u32);
                        if gz.is_finite() && gz.abs() > 0.01 && gz.abs() < 1.0e5 {
                            to[2] = gz + 0.5;
                        }
                    }
                    if to[2].abs() < 0.5 {
 // No ground answered (the area is not streamed):
 // 20 m up, the snap retries set the ped down.
                        to[2] = 20.0;
                    }
                }
                let [x, y, z] = to.map(f32::to_bits);
                let place = [u64::from(x) | u64::from(y) << 32, u64::from(z)];
 // The three axis flags off and the area cleared, as the studio's earlier games' trainers call it
 // (what the flags do here is not checked); the last float 0.
 // SAFETY: as above; SET_ENTITY_COORDS with its nine slots.
                unsafe {
                    self.native(
                        SET_ENTITY_COORDS,
                        &[target[0], target[1], place[0], place[1], 0, 0, 0, 1, 0],
                    )
                }?;
 // A spot file gives no height (z = 0): once the ground has
 // had time to stream in, set the ped back on it (retried).
                if needs_snap {
                    SNAP_LEFT.store(8, Ordering::Relaxed);
                    SNAP_AT.store(frame + 45, Ordering::Relaxed);
                }
 // SAFETY: forwarded from this function's contract.
                let world = unsafe { self.world_position() };
                Ok(format!(
                    "the player set at ({:.1}, {:.1}, {:.1}); now at {world:?} in the world ({:?} as the ped keeps it)",
                    to[0],
                    to[1],
                    to[2],
                    self.position()
                ))
            }
            Request::Waypoint => {
 // SAFETY: forwarded from this function's contract; both take no arguments.
                let (active, coords) = unsafe {
                    (
                        self.native(IS_WAYPOINT_ACTIVE, &[]),
                        self.native(GET_ACTIVE_WAYPOINT_COORDS, &[]),
                    )
                };
                if active.is_ok_and(|out| out[0] == 0) {
                    return Err("no waypoint is set on the map".into());
                }
                let out =
                    coords.map_err(|why| format!("the waypoint's place does not read: {why}"))?;
                let to = [out[0] as u32, (out[0] >> 32) as u32, out[1] as u32].map(f32::from_bits);
                if !to.iter().all(|c| c.is_finite() && c.abs() < 1.0e6) {
                    return Err(format!("the waypoint's place does not read: {to:?}"));
                }
 // SAFETY: forwarded from this function's contract.
                unsafe { self.perform(&Request::Teleport { to }, frame) }
            }
            Request::Lift(by) => {
 // SAFETY: forwarded from this function's contract.
                let [x, y, z] = unsafe { self.world_position() }
                    .ok_or("the player's place in the world does not read")?;
 // SAFETY: as above.
                unsafe { self.perform(&Request::Teleport { to: [x, y, z + by] }, frame) }
            }
            Request::PlayNearest => {
 // palmline's play-as-nearest: the guards, the closest
 // valid ped within 10 m, the switch.
 // SAFETY: forwarded from this function's contract.
                unsafe { self.swap_guard()? };
 // SAFETY: as above.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player reference".into());
                }
                let ped_ptr = mem::read_u64(self.base + LOCAL_PED_RVA)
                    .filter(|&p| p > 0x10000)
                    .ok_or("no local ped pointer")? as usize;
                let Some(at) = self.entity_pos(ped_ptr) else {
                    return Err("the local ped has no position".into());
                };
                let Some((storage, stride, slots_addr, capacity)) = self.pool_at(PED_POOL_RVA)
                else {
                    return Err("the ped pool does not read".into());
                };
                let Some(slots) = self.pool_slots(capacity, slots_addr) else {
                    return Err("the ped pool does not read".into());
                };
                let mut near: Vec<(f32, usize)> = Vec::new();
                for (i, &slot) in slots.iter().enumerate() {
                    if (slot & 0x1FFFF) != 0x1FFFF {
                        continue;
                    }
                    let entity = storage + i * stride as usize;
                    if entity == ped_ptr {
                        continue;
                    }
                    let Some(pos) = self.entity_pos(entity) else {
                        continue;
                    };
                    let d = (pos[0] - at[0]).hypot(pos[1] - at[1]);
                    if d < 10.0 {
                        near.push((d, entity));
                    }
                }
                near.sort_by(|a, b| a.0.total_cmp(&b.0));
                let yes = |hash: u64, args: &[u64]| -> bool {
 // SAFETY: as above.
                    unsafe { self.native(hash, args) }.is_ok_and(|r| r[0] & 0xff != 0)
                };
 // palmline's filter: exists, alive, human, not a story
 // character — nearest first.
                let mut picked = None;
                for (_, entity) in near {
                    let p = unsafe { self.entity_guid(entity) };
                    if p[0] == 0
                        || !yes(DOES_ENTITY_EXIST, &p)
                        || yes(IS_PED_DEAD_OR_DYING, &[p[0], p[1], 1])
                        || !yes(IS_PED_HUMAN, &p)
                    {
                        continue;
                    }
 // SAFETY: as above; the persistent-character lookup.
                    let story =
                        unsafe { self.native(GET_PERSCHAR_INDEX_FROM_PED_INDEX, &[p[0], p[1]]) }
                            .ok()
                            .filter(|r| r[0] != 0)
                            .and_then(|i| {
                                unsafe { self.native(GET_PERSCHAR_INFO_HASH, &[i[0], i[1]]) }.ok()
                            })
                            .is_some_and(|r| r[0] as u32 != 0);
                    if !story {
                        picked = Some((p, entity));
                        break;
                    }
                }
                let Some((p, entity)) = picked else {
                    return Err("nobody within 10 m".into());
                };
 // Save only the model of the NPC being taken over. No
 // nearby ped handles or other world entities are stored.
                let model = ped_model_key(entity);
                if let Some(why) = unsafe { self.swap_busy([me[0], me[1]]) } {
                    return Err(why.into());
                }
 // SAFETY: as above.
                if unsafe { self.become_ped([me[0], me[1]], p) } {
                    if let Some(model) = model {
                        save_body(Some(model));
                    } else {
                        log(
                            "body switch: model key could not be read; auto-restore kept its previous model",
                        );
                    }
                    let mut orig = SWAP_ORIGINAL.lock().unwrap_or_else(|e| e.into_inner());
                    if orig.is_none() {
                        *orig = Some([me[0], me[1]]);
                    }
                    drop(orig);
                    Ok("You are them now (Back to yourself to return).".into())
                } else {
                    Err("the game did not switch".into())
                }
            }
            Request::BackToMe => {
                let own = (*SWAP_ORIGINAL.lock().unwrap_or_else(|e| e.into_inner()))
                    .ok_or("you are yourself")?;
                let yes = |hash: u64, args: &[u64]| -> bool {
 // SAFETY: forwarded from this function's contract.
                    unsafe { self.native(hash, args) }.is_ok_and(|r| r[0] & 0xff != 0)
                };
                if !yes(DOES_ENTITY_EXIST, &own) {
                    *SWAP_ORIGINAL.lock().unwrap_or_else(|e| e.into_inner()) = None;
                    return Err("your own ped is gone".into());
                }
 // SAFETY: as above.
                unsafe { self.swap_guard()? };
 // SAFETY: as above.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player reference".into());
                }
                if let Some(why) = unsafe { self.swap_busy([me[0], me[1]]) } {
                    return Err(why.into());
                }
 // SAFETY: as above.
                if unsafe { self.become_ped([me[0], me[1]], own) } {
                    *SWAP_ORIGINAL.lock().unwrap_or_else(|e| e.into_inner()) = None;
                    save_body(None);
                    Ok("Back to yourself.".into())
                } else {
                    Err("the game did not switch".into())
                }
            }
            Request::TeleportObjective => {
 // palmline's route end: the first mission GPS slot with
 // a route, its end point — then the teleport's own way.
                let yes = |s: u64| {
 // SAFETY: forwarded from this function's contract.
                    unsafe { self.native(HAS_ROUTE_IN_GPS_SLOT, &[s]) }
                        .is_ok_and(|r| r[0] & 0xff != 0)
                };
                let Some(slot) = [1u64, 2, 3].into_iter().find(|&s| yes(s)) else {
                    return Err("no mission route — start a mission first".into());
                };
                let mut dist = u64::from((-0.001f32).to_bits());
                let mut at = [0u64; 4];
                let mut dir = [0u64; 4];
 // SAFETY: as above; the native writes the distance, the
 // end point and the direction through the three pointers,
 // each buffer 16 bytes and more.
                let out = unsafe {
                    self.native(
                        GET_ROUTE_END,
                        &[
                            slot,
                            std::ptr::from_mut(&mut dist).cast::<u8>() as usize as u64,
                            std::ptr::from_mut(&mut at).cast::<u8>() as usize as u64,
                            std::ptr::from_mut(&mut dir).cast::<u8>() as usize as u64,
                            1,
                        ],
                    )
                }?;
                let _ = out;
 // palmline's unpacking: x, y and z as the Vector3 slots
 // hold them, low half first.
                let v = [
                    f32::from_bits(at[0] as u32),
                    f32::from_bits((at[0] >> 32) as u32),
                    f32::from_bits(at[1] as u32),
                ];
                if !v.iter().all(|c| c.is_finite()) || v == [0.0; 3] {
                    return Err("the mission route gave no end point".into());
                }
 // SAFETY: as above; the teleport's own handling from here.
                unsafe { self.perform(&Request::Teleport { to: v }, frame) }
            }
            Request::NukeWaypoint => {
 // palmline's nuke: never closer than 150 m, the centre
 // and eight around at 15 m, type 55 at scale 10.
 // SAFETY: forwarded from this function's contract.
                let active =
                    unsafe { self.native(IS_WAYPOINT_ACTIVE, &[]) }.is_ok_and(|r| r[0] & 0xff != 0);
                if !active {
                    return Err("no waypoint set on the map".into());
                }
 // SAFETY: as above.
                let wp = unsafe { self.native(GET_ACTIVE_WAYPOINT_COORDS, &[]) }?;
                let (x, y) = (
                    f32::from_bits(wp[0] as u32),
                    f32::from_bits((wp[0] >> 32) as u32),
                );
                if !x.is_finite() || !y.is_finite() {
                    return Err("the waypoint gave no position".into());
                }
                let ped_ptr = mem::read_u64(self.base + LOCAL_PED_RVA)
                    .filter(|&p| p > 0x10000)
                    .ok_or("no local ped pointer")? as usize;
                let Some(p) = self.entity_pos(ped_ptr) else {
                    return Err("the local ped has no position".into());
                };
                let d = (x - p[0]).hypot(y - p[1]);
                if d < 150.0 {
                    return Err(format!(
                        "the waypoint is only {d:.0} m away (at least 150 m)"
                    ));
                }
 // The ground at the waypoint when it answers, else the
 // player's own height: the explosions are forgiving.
                let mut ground = [0u64; 2];
                let mut normal = [0u64; 2];
                let xy = u64::from(x.to_bits()) | u64::from(y.to_bits()) << 32;
 // SAFETY: as above; the query writes two Vector3s
 // through the two pointers, each buffer 16 bytes.
                let hit = unsafe {
                    self.native(
                        GET_GROUND_Z_AND_NORMAL,
                        &[
                            xy,
                            u64::from(3000.0f32.to_bits()),
                            std::ptr::from_mut(&mut ground).cast::<u8>() as usize as u64,
                            normal.as_mut_ptr() as u64,
                        ],
                    )
                };
                let gz = f32::from_bits(ground[1] as u32);
                let z = if hit.is_ok() && gz.is_finite() && gz.abs() > 0.01 && gz.abs() < 1.0e5 {
                    gz
                } else {
                    p[2]
                };
                let mut boom = 0;
                for k in 0..9u32 {
                    let (sx, sy) = if k == 0 {
                        (x, y)
                    } else {
                        let (s, c) = ((k - 1) as f32 * std::f32::consts::FRAC_PI_4).sin_cos();
                        (x + 15.0 * c, y + 15.0 * s)
                    };
                    let at_xy = u64::from(sx.to_bits()) | u64::from(sy.to_bits()) << 32;
 // SAFETY: as above; palmline's exact slot list.
                    if unsafe {
                        self.native(
                            ADD_EXPLOSION,
                            &[
                                at_xy,
                                u64::from(z.to_bits()),
                                55,
                                u64::from(10.0f32.to_bits()),
                                1,
                                0,
                                u64::from(1.0f32.to_bits()),
                            ],
                        )
                    }
                    .is_ok()
                    {
                        boom += 1;
                    }
                }
                Ok(format!(
                    "boom at the waypoint, {d:.0} m away ({boom} explosions)"
                ))
            }
            Request::NudgeForward | Request::NudgeUp => {
 // palmline's nudges: the camera's yaw for forward,
 // straight up for the other — the teleport path takes
 // the vehicle along.
                let ped_ptr = mem::read_u64(self.base + LOCAL_PED_RVA)
                    .filter(|&p| p > 0x10000)
                    .ok_or("no local ped pointer")? as usize;
                let Some(p) = self.entity_pos(ped_ptr) else {
                    return Err("the local ped has no position".into());
                };
                let to = if matches!(*request, Request::NudgeUp) {
                    [p[0], p[1], p[2] + 20.0]
                } else {
 // SAFETY: forwarded from this function's contract;
 // the camera rotation is a vector.
                    let yaw = unsafe { self.native(GET_GAMEPLAY_CAM_ROT, &[2]) }
                        .ok()
                        .map(|r| f32::from_bits(r[1] as u32).to_radians())
                        .unwrap_or(0.0);
                    [p[0] + 50.0 * yaw.sin(), p[1] + 50.0 * yaw.cos(), p[2]]
                };
 // SAFETY: as above; the teleport's own path.
                unsafe { self.perform(&Request::Teleport { to }, frame) }
            }
            Request::BringNearestVehicle => {
 // palmline's bring-nearest: the closest vehicle within
 // 60 m put 3 m ahead of the player, on its wheels.
                let ped_ptr = mem::read_u64(self.base + LOCAL_PED_RVA)
                    .filter(|&p| p > 0x10000)
                    .ok_or("no local ped pointer")? as usize;
                let Some(at) = self.entity_pos(ped_ptr) else {
                    return Err("the local ped has no position".into());
                };
                let Some((storage, stride, slots_addr, capacity)) = self.pool_at(VEHICLE_POOL_RVA)
                else {
                    return Err("the vehicle pool does not read".into());
                };
                let Some(slots) = self.pool_slots(capacity, slots_addr) else {
                    return Err("the vehicle pool does not read".into());
                };
                let mut best: Option<(f32, [u64; 2])> = None;
                for (i, &slot) in slots.iter().enumerate() {
                    if (slot & 0x1FFFF) != 0x1FFFF {
                        continue;
                    }
                    let entity = storage + i * stride as usize;
                    let Some(pos) = self.entity_pos(entity) else {
                        continue;
                    };
                    let d = (pos[0] - at[0]).hypot(pos[1] - at[1]);
                    if d >= 60.0 || best.is_some_and(|(bd, _)| d >= bd) {
                        continue;
                    }
 // SAFETY: forwarded from this function's contract.
                    let h = unsafe { self.entity_guid(entity) };
                    if h[0] == 0 {
                        continue;
                    }
 // Not the one the player sits in.
 // SAFETY: as above.
                    let me = unsafe { self.native(PLAYER_PED_ID, &[]) }
                        .ok()
                        .filter(|r| r[0] != 0);
                    if let Some(me) = me {
 // SAFETY: as above.
                        if let Ok(own) =
                            unsafe { self.native(GET_VEHICLE_PED_IS_IN, &[me[0], me[1], 0]) }
                        {
                            if own[0] == h[0] && own[1] == h[1] {
                                continue;
                            }
                        }
                    }
                    best = Some((d, h));
                }
                let Some((d, h)) = best else {
                    return Err("no vehicle within 60 m".into());
                };
 // 3 m ahead, the camera's yaw — palmline's drop.
 // SAFETY: as above.
                let yaw = unsafe { self.native(GET_GAMEPLAY_CAM_ROT, &[2]) }
                    .ok()
                    .map(|r| f32::from_bits(r[1] as u32).to_radians())
                    .unwrap_or(0.0);
                let to = [
                    at[0] + 3.0 * yaw.sin(),
                    at[1] + 3.0 * yaw.cos(),
                    at[2] + 0.5,
                ];
                let xy = u64::from(to[0].to_bits()) | (u64::from(to[1].to_bits()) << 32);
 // SAFETY: as above; SET_ENTITY_COORDS takes the packed place.
                let _ = unsafe {
                    self.native(
                        SET_ENTITY_COORDS,
                        &[h[0], h[1], xy, u64::from(to[2].to_bits()), 0, 0, 0, 1, 0],
                    )
                };
 // SAFETY: as above; palmline puts it on its wheels.
                let _ = unsafe { self.native(SET_ON_GROUND_PROPERLY, &[h[0], h[1]]) };
                Ok(format!(
                    "The nearest vehicle ({d:.0} m away) is in front of you."
                ))
            }
            Request::EnterLastSpawn => {
                let last = SPAWNED
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .last()
                    .map(|&(v, _, _)| v);
                let Some(veh) = last else {
                    return Err("no spawned vehicle tracked".into());
                };
 // SAFETY: forwarded from this function's contract.
                let alive = unsafe { self.native(DOES_ENTITY_EXIST, &[veh[0], veh[1]]) }
                    .is_ok_and(|r| r[0] & 0xff != 0);
                if !alive {
                    return Err("the last spawned vehicle is gone".into());
                }
 // SAFETY: as above.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player reference".into());
                }
 // palmline's escort call: the driver seat, warp flag.
 // SAFETY: as above; TASK_ENTER_VEHICLE's palmline arguments.
                let _ = unsafe {
                    self.native(
                        TASK_ENTER_VEHICLE,
                        &[
                            me[0],
                            me[1],
                            veh[0],
                            veh[1],
                            20000,
                            0xffff_ffff,
                            2.0f32.to_bits() as u64,
                            1,
                        ],
                    )
                };
                Ok("You are at the wheel of the last spawn.".into())
            }
            Request::PlaySaved => {
                let model = (*BODY_SAVED.lock().unwrap_or_else(|e| e.into_inner()))
                    .ok_or("no saved body: play as someone first")?;
                if !scriptthread::open() {
                    return Err("the title's script threads are not hooked: no spawning".into());
                }
 // SAFETY: forwarded from this function's contract.
                let valid = [IS_MODEL_VALID, IS_MODEL_A_PED].iter().all(|&id| {
                    unsafe { self.native(id, &[model]) }.is_ok_and(|r| r[0] & 0xff != 0)
                });
                if !valid {
                    return Err("the saved body's model is not valid here".into());
                }
                let ped_ptr = mem::read_u64(self.base + LOCAL_PED_RVA)
                    .filter(|&p| p > 0x10000)
                    .ok_or("no local ped pointer")? as usize;
                let Some(p) = self.entity_pos(ped_ptr) else {
                    return Err("the local ped has no position".into());
                };
                Self::post_ped_spawn(model, 0, p, frame, 4, true);
                Ok("The saved body is on the way; you take it when it lands.".into())
            }
            Request::SaveCharacterSlot(slot) => {
                let i = slot.min(9);
                if SWAP_ORIGINAL
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .is_none()
                {
                    return Err(
                        "Play as a person first; only the character you control can be saved here."
                            .into(),
                    );
                }
                let ped = self.ped().ok_or("no current player character")?;
                let model =
                    ped_model_key(ped).ok_or("could not read the current character model")?;
                let valid = [IS_MODEL_VALID, IS_MODEL_A_PED].iter().all(|&id| {
 // SAFETY: both title natives accept one model key.
                    unsafe { self.native(id, &[model]) }.is_ok_and(|r| r[0] & 0xff != 0)
                });
                if !valid {
                    return Err(
                        "the current character model is not valid in this game build".into(),
                    );
                }
                *PED_SLOTS[i].lock().unwrap_or_else(|e| e.into_inner()) = Some(model);
                write_key(&format!("ped{}", i + 1), format!("{model:x}"));
                let name = PED_NAMES[i]
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .clone();
                Ok(if name.is_empty() {
                    format!("Character slot {} saved.", i + 1)
                } else {
                    format!("Character slot {} ({name}) saved.", i + 1)
                })
            }
            Request::PlayCharacterSlot(slot) => {
                let i = slot.min(9);
                let model = (*PED_SLOTS[i].lock().unwrap_or_else(|e| e.into_inner()))
                    .ok_or_else(|| format!("character slot {} is empty", i + 1))?;
                if !scriptthread::open() {
                    return Err("the title's script threads are not hooked: no spawning".into());
                }
                let valid = [IS_MODEL_VALID, IS_MODEL_A_PED].iter().all(|&id| {
 // SAFETY: both title natives accept one model key.
                    unsafe { self.native(id, &[model]) }.is_ok_and(|r| r[0] & 0xff != 0)
                });
                if !valid {
                    return Err("the saved character model is not valid in this game build".into());
                }
                let ped = self.ped().ok_or("no current player character")?;
                let at = self
                    .entity_pos(ped)
                    .ok_or("the current character has no position")?;
                Self::post_ped_spawn(model, 0, at, frame, 4, false);
                Ok(format!(
                    "Character slot {} is loading; you take it when ready.",
                    i + 1
                ))
            }
            Request::SpawnModel(model) => {
                let entry = crate::peds::find(model).ok_or("unknown character model")?;
                if !scriptthread::open() {
                    return Err(
                        "the title's script threads are not hooked: no spawning".into(),
                    );
                }
                let valid = [IS_MODEL_VALID, IS_MODEL_A_PED].iter().all(|&id| {
 // SAFETY: both title natives accept one full-width model key.
                    unsafe { self.native(id, &[model]) }.is_ok_and(|r| r[0] & 0xff != 0)
                });
                if !valid {
                    return Err("this model is not valid in this game build".into());
                }
                let ped = self.ped().ok_or("no current player character")?;
                let at = self
                    .entity_pos(ped)
                    .ok_or("the current character has no position")?;
 // Kind 0 lands in the plain-NPC arm: no bodyguard setup,
 // no switch — the spawn walks its own life.
                Self::post_ped_spawn(model, 0, at, frame, 0, false);
                Ok(format!("{} is spawning nearby.", entry.name))
            }
            Request::PlayModel(model) => {
                let entry = crate::peds::find(model).ok_or("unknown character model")?;
                if !scriptthread::open() {
                    return Err(
                        "the title's script threads are not hooked: no model switching".into(),
                    );
                }
                let valid = [IS_MODEL_VALID, IS_MODEL_A_PED].iter().all(|&id| {
 // SAFETY: both title natives accept one full-width model key.
                    unsafe { self.native(id, &[model]) }.is_ok_and(|r| r[0] & 0xff != 0)
                });
                if !valid {
                    return Err(format!("the game rejected the model {}", entry.name));
                }
                let ped = self.ped().ok_or("no current player character")?;
                let at = self
                    .entity_pos(ped)
                    .ok_or("the current character has no position")?;
                Self::post_ped_spawn(model, 0, at, frame, 4, false);
                Ok(format!(
                    "{} is loading; you take it when ready.",
                    entry.name
                ))
            }
            Request::RemoveLastSpawn => {
 // palmline's remove-last: the newest spawn the tracker
 // still holds, retired wherever it now is.
                let last = SPAWNED
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .last()
                    .map(|&(v, h, r)| (v, h, r));
                let Some((veh, _, _)) = last else {
                    return Err("no spawned vehicle tracked".into());
                };
 // SAFETY: forwarded from this function's contract.
                let gone = unsafe { self.retire_spawn(veh) };
                if gone {
                    SPAWNED.lock().unwrap_or_else(|e| e.into_inner()).pop();
                    Ok("The last spawned vehicle is gone.".into())
                } else {
                    Err("the last spawned vehicle would not retire".into())
                }
            }
            Request::RemoveAllSpawns => {
                let all: Vec<[u64; 2]> = SPAWNED
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .iter()
                    .map(|&(v, _, _)| v)
                    .collect();
                if all.is_empty() {
                    return Err("no spawned vehicles tracked".into());
                }
                let mut gone = 0;
                for veh in &all {
 // SAFETY: forwarded from this function's contract.
                    if unsafe { self.retire_spawn(*veh) } {
                        gone += 1;
                    }
                }
                SPAWNED
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .retain(|&(v, _, _)| !all.contains(&v) || gone == 0);
                SPAWNED.lock().unwrap_or_else(|e| e.into_inner()).clear();
                Ok(format!("{gone} spawned vehicle(s) removed."))
            }
            Request::SaveSlot(i) => {
 // palmline's multi-slot save: the player's place and
 // facing, written through to the settings file.
                let ped_ptr = mem::read_u64(self.base + LOCAL_PED_RVA)
                    .filter(|&p| p > 0x10000)
                    .ok_or("no local ped pointer")? as usize;
                let Some(p) = self.entity_pos(ped_ptr) else {
                    return Err("the local ped has no position".into());
                };
                let heading = mem::read_vec(ped_ptr + 0x50, 8)
                    .map(|b| f32::from_le_bytes(b[4..8].try_into().unwrap_or([0; 4])))
                    .unwrap_or(0.0);
                let at = [p[0], p[1], p[2], heading];
                *POS_SLOTS[i].lock().unwrap_or_else(|e| e.into_inner()) = Some(at);
                write_pos_slot(i, at);
                Ok(format!(
                    "Slot {} saved — {:.0}, {:.0}, {:.0}.",
                    i + 1,
                    p[0],
                    p[1],
                    p[2]
                ))
            }
            Request::TeleportSlot(i) => {
                let at = *POS_SLOTS[i].lock().unwrap_or_else(|e| e.into_inner());
                let Some(at) = at else {
                    return Err(format!("slot {} is empty — save into it first", i + 1));
                };
 // The teleport's own path: the occupied vehicle comes
 // along, the ground snap covers the landing.
 // SAFETY: forwarded from this function's contract.
                unsafe {
                    self.perform(
                        &Request::Teleport {
                            to: [at[0], at[1], at[2]],
                        },
                        frame,
                    )
                }
            }
            Request::SkipCheckpoint => {
 // palmline's mission skip: the script event submitted
 // inside a thread whose program owns the event type —
 // the payload's first slot is the stage-skip code, the
 // player bitmask its target.
                if !scriptthread::open() {
                    return Err("the title's script threads are not hooked".into());
                }
                scriptthread::post(Want::OwnsType(MISSION_EVENT_TYPE), move |ctx| {
                    let result: Result<&str, &str> = (|| {
                        let block = ctx.script_block().ok_or("no script block in this thread")?;
                        let prog =
                            script_program(block).ok_or("the script program did not answer")?;
                        let rec = type_record(prog, MISSION_EVENT_TYPE)
                            .ok_or("no event type in this script program")?;
                        let mut payload = [0u64; 0x1b0 / 8];
                        payload[0] = u64::from(SKIP_STAGE);
                        let tyo = [0u64, 0, rec as u64];
                        let player = ctx.native(GET_PLAYER_INDEX, &[]).map_or(0, |r| r[0]);
                        let mut bits = 1u64 << (player & 63);
                        ctx.native(
                            SUBMIT_SCRIPT_EVENT,
                            &[
                                payload.as_ptr() as u64,
                                tyo.as_ptr() as u64,
                                std::ptr::from_mut(&mut bits).cast::<u8>() as usize as u64,
                            ],
                        )
                        .ok_or("the submit command is not bound")?;
                        Ok("the stage skip is in")
                    })();
                    match result {
                        Ok(s) => log(&format!("mission: {s}")),
                        Err(e) => log(&format!("mission: skip failed: {e}")),
                    }
                });
                Ok("Asked the title to skip — the mission jumps when a script takes it.".into())
            }
            Request::SpawnGuards(count) => {
 // The bodyguards are the nearest real people, converted:
 // palmline spawns theirs through the script tasks, which
 // only answer on the game's own script threads — the
 // title's main thread, where the trainer's hook runs,
 // never sees the tasks complete. Conversion needs no
 // spawning at all: the crowd is already here.
 // SAFETY: forwarded from this function's contract.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player reference".into());
                }
                let ped_ptr = mem::read_u64(self.base + LOCAL_PED_RVA)
                    .filter(|&p| p > 0x10000)
                    .ok_or("no local ped pointer")? as usize;
                let Some(at) = self.entity_pos(ped_ptr) else {
                    return Err("the local ped has no position".into());
                };
                let Some((storage, stride, slots_addr, capacity)) = self.pool_at(PED_POOL_RVA)
                else {
                    return Err("the ped pool does not read".into());
                };
                let Some(slots) = self.pool_slots(capacity, slots_addr) else {
                    return Err("the ped pool does not read".into());
                };
 // Nearest first within 30 m: exists, alive, human, not a
 // player, not a mission entity — palmline's filter, and
 // not already one of ours.
                let mut near: Vec<(f32, [u64; 2])> = Vec::new();
                let ours: Vec<[u64; 2]> = GUARDS_LIST
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .clone();
                let yes = |hash: u64, args: &[u64]| -> bool {
 // SAFETY: as above.
                    unsafe { self.native(hash, args) }.is_ok_and(|r| r[0] & 0xff != 0)
                };
                for (i, &slot) in slots.iter().enumerate() {
                    if (slot & 0x1FFFF) != 0x1FFFF {
                        continue;
                    }
                    let entity = storage + i * stride as usize;
                    if entity == ped_ptr {
                        continue;
                    }
                    let Some(pos) = self.entity_pos(entity) else {
                        continue;
                    };
                    let d = (pos[0] - at[0]).hypot(pos[1] - at[1]);
                    if d >= 30.0 {
                        continue;
                    }
                    let h = unsafe { self.entity_guid(entity) };
                    if h[0] == 0 || [h[0], h[1]] == [me[0], me[1]] || ours.contains(&[h[0], h[1]]) {
                        continue;
                    }
                    if !yes(DOES_ENTITY_EXIST, &[h[0], h[1]])
                        || yes(IS_PED_DEAD_OR_DYING, &[h[0], h[1], 1])
                        || !yes(IS_PED_HUMAN, &[h[0], h[1]])
                        || yes(IS_PED_A_PLAYER, &[h[0], h[1]])
                        || yes(IS_ENTITY_A_MISSION_ENTITY, &[h[0], h[1]])
                    {
                        continue;
                    }
                    near.push((d, [h[0], h[1]]));
                }
                near.sort_by(|a, b| a.0.total_cmp(&b.0));
                if near.is_empty() {
                    return Err("nobody near enough to recruit (30 m)".into());
                }
 // palmline's squad semantics: recruiting replaces — the
 // standing guards are dismissed first, so picking a new
 // count never stacks or blocks.
                let old_guards =
                    std::mem::take(&mut *GUARDS_LIST.lock().unwrap_or_else(|e| e.into_inner()));
                if !old_guards.is_empty() && scriptthread::open() {
                    scriptthread::post(Want::Any, move |ctx| {
                        let me = ctx
                            .native(PLAYER_PED_ID, &[])
                            .map_or([0, 0], |r| [r[0], r[1]]);
                        for ped in old_guards {
                            let exists = ctx
                                .native(DOES_ENTITY_EXIST, &[ped[0], ped[1]])
                                .is_some_and(|r| r[0] & 0xff != 0);
                            if !exists {
                                continue;
                            }
                            ctx.native(GROUP_REMOVE, &[me[0], me[1], ped[0], ped[1], 1, 1]);
                            ctx.native(GUARD_TASKS_CLEAR, &[ped[0], ped[1], 0xE0D2_835F]);
                            ctx.native(GUARD_RESET, &[ped[0], ped[1], 0]);
                            ctx.native(SET_ENTITY_AS_MISSION_ENTITY, &[ped[0], ped[1], 1, 1]);
                            let mut e = ped;
                            ctx.native(
                                DELETE_PED,
                                &[std::ptr::from_mut(&mut e).cast::<u8>() as usize as u64],
                            );
                        }
                    });
                }
                let mut made = 0;
                for (_, h) in near.into_iter().take(count) {
 // SAFETY: as above; palmline's exact configuration.
                    unsafe { self.setup_guard(h) };
                    GUARDS_LIST
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .push(h);
                    made += 1;
                }
                Ok(format!(
                    "{made} bodyguard(s) recruited — they follow you, into the car too."
                ))
            }
            Request::SpawnPeds { model, count, kind } => {
 // palmline's validity gate: a model that is a ped here.
 // SAFETY: forwarded from this function's contract.
                let valid = [IS_MODEL_VALID, IS_MODEL_A_PED].iter().all(|&id| {
                    unsafe { self.native(id, &[model]) }.is_ok_and(|r| r[0] & 0xff != 0)
                });
                if !valid {
                    return Err("not a valid person here".into());
                }
                if !scriptthread::open() {
                    return Err("the title's script threads are not hooked — no spawning".into());
                }
                let ped_ptr = mem::read_u64(self.base + LOCAL_PED_RVA)
                    .filter(|&p| p > 0x10000)
                    .ok_or("no local ped pointer")? as usize;
                let Some(p) = self.entity_pos(ped_ptr) else {
                    return Err("the local ped has no position".into());
                };
                for i in 0..count {
                    Self::post_ped_spawn(model, i, p, frame, kind, false);
                }
                if kind == 3 {
                    Ok(format!(
                        "{count} enemy(ies) on the way — they come for you."
                    ))
                } else {
                    Ok(format!("{count} person(s) on the way."))
                }
            }
            Request::SpawnCopyNearest => {
                let Some(model) = self.nearest_ped_model() else {
                    return Err("nobody near enough to copy".into());
                };
 // palmline's validity gate, as the spawner's own.
 // SAFETY: forwarded from this function's contract.
                let valid = [IS_MODEL_VALID, IS_MODEL_A_PED].iter().all(|&id| {
                    unsafe { self.native(id, &[model]) }.is_ok_and(|r| r[0] & 0xff != 0)
                });
                if !valid {
                    return Err("the nearest one's model is not valid here".into());
                }
                if !scriptthread::open() {
                    return Err("the title's script threads are not hooked — no spawning".into());
                }
                let ped_ptr = mem::read_u64(self.base + LOCAL_PED_RVA)
                    .filter(|&p| p > 0x10000)
                    .ok_or("no local ped pointer")? as usize;
                let Some(p) = self.entity_pos(ped_ptr) else {
                    return Err("the local ped has no position".into());
                };
                Self::post_ped_spawn(model, 0, p, frame, 2, false);
                Ok("A copy of the nearest person is on the way.".into())
            }
            Request::DismissGuards => {
                let list =
                    std::mem::take(&mut *GUARDS_LIST.lock().unwrap_or_else(|e| e.into_inner()));
                if list.is_empty() {
                    return Err("no bodyguards out".into());
                }
 // palmline's dismissal is a script-thread affair: the
 // ungroup, the task clear and the delete only bite from
 // the title's own scripts — the main-thread delete the
 // trainer first had left every guard standing.
                if !scriptthread::open() {
                    GUARDS_LIST
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .extend(list);
                    return Err(
                        "the title's script threads are not hooked — cannot dismiss".into()
                    );
                }
                let n = list.len();
                scriptthread::post(Want::Any, move |ctx| {
                    let me = ctx
                        .native(PLAYER_PED_ID, &[])
                        .map_or([0, 0], |r| [r[0], r[1]]);
                    let mut gone = 0usize;
                    for ped in list {
                        let exists = ctx
                            .native(DOES_ENTITY_EXIST, &[ped[0], ped[1]])
                            .is_some_and(|r| r[0] & 0xff != 0);
                        if !exists {
                            continue;
                        }
 // palmline's exact sequence: out of the player's
 // group, tasks cleared, reset, mission entity,
 // delete by guid pointer.
                        ctx.native(GROUP_REMOVE, &[me[0], me[1], ped[0], ped[1], 1, 1]);
                        ctx.native(GUARD_TASKS_CLEAR, &[ped[0], ped[1], 0xE0D2_835F]);
                        ctx.native(GUARD_RESET, &[ped[0], ped[1], 0]);
                        ctx.native(SET_ENTITY_AS_MISSION_ENTITY, &[ped[0], ped[1], 1, 1]);
                        let mut e = ped;
                        ctx.native(
                            DELETE_PED,
                            &[std::ptr::from_mut(&mut e).cast::<u8>() as usize as u64],
                        );
                        gone += 1;
                    }
                    log(&format!("guards: {gone} dismissed on the script thread"));
                });
                Ok(format!("{n} bodyguard(s) dismissed."))
            }
            Request::MakeMine => {
 // palmline's claim: the car the player is in, else the
 // closest one — the guid kept for the recall.
 // SAFETY: forwarded from this function's contract.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player reference".into());
                }
 // SAFETY: as above; the occupied car first, the closest
 // within 40 m else.
                let v = unsafe { self.player_vehicle(&me) }?;
                *MY_CAR.lock().unwrap_or_else(|e| e.into_inner()) = Some(v);
                Ok("This vehicle is yours now — Bring my vehicle recalls it.".into())
            }
            Request::BringMine => {
                let v = (*MY_CAR.lock().unwrap_or_else(|e| e.into_inner()))
                    .ok_or("no vehicle is yours yet — Make this vehicle mine first")?;
 // SAFETY: forwarded from this function's contract.
                let exists = unsafe { self.native(DOES_ENTITY_EXIST, &[v[0], v[1]]) }
                    .is_ok_and(|r| r[0] & 0xff != 0);
                if !exists {
                    *MY_CAR.lock().unwrap_or_else(|e| e.into_inner()) = None;
                    return Err("your vehicle is gone — the title reclaimed it".into());
                }
                let ped_ptr = mem::read_u64(self.base + LOCAL_PED_RVA)
                    .filter(|&p| p > 0x10000)
                    .ok_or("no local ped pointer")? as usize;
                let Some(p) = self.entity_pos(ped_ptr) else {
                    return Err("the local ped has no position".into());
                };
 // palmline's spot: five meters ahead, the facing read
 // from the ped's own memory at +0x50.
                let rot = mem::read_vec(ped_ptr + 0x50, 8)
                    .map(|b| {
                        let x = f32::from_le_bytes(b[0..4].try_into().unwrap_or([0; 4]));
                        let y = f32::from_le_bytes(b[4..8].try_into().unwrap_or([0; 4]));
 // palmline normalizes the facing before scaling —
 // the raw vector is not always unit length.
                        let len = x.hypot(y);
                        if len > 0.001 {
                            [x / len, y / len]
                        } else {
                            [0.0, 1.0]
                        }
                    })
                    .unwrap_or([0.0, 1.0]);
                let to = [p[0] + rot[0] * 5.0, p[1] + rot[1] * 5.0, p[2] + 0.5];
 // Already here? palmline refuses the pointless move —
 // the car's place straight from the title, one call.
 // SAFETY: as above; the coordinates native with its flag.
                if let Ok(q) = unsafe { self.native(GET_ENTITY_COORDS, &[v[0], v[1], 0]) } {
                    let (qx, qy) = (
                        f32::from_bits(q[0] as u32),
                        f32::from_bits((q[0] >> 32) as u32),
                    );
                    if qx.is_finite() && (qx - p[0]).hypot(qy - p[1]) < 8.0 {
                        return Err("your car is right here".into());
                    }
                }
                let [x, y, z] = to.map(f32::to_bits);
                let place = [u64::from(x) | u64::from(y) << 32, u64::from(z)];
 // SAFETY: as above; the same nine-slot form the teleports use.
                unsafe {
                    self.native(
                        SET_ENTITY_COORDS,
                        &[v[0], v[1], place[0], place[1], 0, 0, 0, 1, 0],
                    )
                }?;
 // SAFETY: as above; palmline's settling on the wheels.
                let _ = unsafe { self.native(SET_ON_GROUND_PROPERLY, &[v[0], v[1], 0, 0, 0]) };
                Ok("Your car is here.".into())
            }
            Request::ForgetMine => {
                if MY_CAR
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .take()
                    .is_some()
                {
                    Ok("The vehicle is no longer yours.".into())
                } else {
                    Err("no vehicle is yours yet".into())
                }
            }
            Request::RemoveTracker => {
 // SAFETY: forwarded from this function's contract.
                unsafe { self.remove_tracker_near(4.0) }.map(|removed| {
                    if removed == 1 {
                        "Tracker removed — the car is yours to keep or sell.".into()
                    } else {
                        format!("{removed} tracker mods removed.")
                    }
                })
            }
            Request::VehicleEngine => {
 // palmline's engine flip: its state read, then set the
 // other way.
 // SAFETY: forwarded from this function's contract.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player reference".into());
                }
 // SAFETY: as above.
                let veh = unsafe { self.player_vehicle(&me)? };
 // SAFETY: as above.
                let on = unsafe { self.native(IS_VEHICLE_ENGINE_ON, &[veh[0], veh[1]]) }
                    .is_ok_and(|r| r[0] & 0xff != 0);
 // SAFETY: as above; palmline's slots, the no-delay flag kept.
                let _ = unsafe {
                    self.native(
                        SET_VEHICLE_ENGINE_ON,
                        &[veh[0], veh[1], u64::from(!on), 1, u64::from(on)],
                    )
                };
                Ok(if on {
                    "Engine off.".into()
                } else {
                    "Engine on.".into()
                })
            }
            Request::VehicleDoors => {
 // palmline's doors: one open door shuts them all,
 // otherwise every door opens.
 // SAFETY: forwarded from this function's contract.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player reference".into());
                }
 // SAFETY: as above.
                let veh = unsafe { self.player_vehicle(&me)? };
                let open = (0..6).any(|d| {
 // SAFETY: as above.
                    unsafe { self.native(GET_VEHICLE_DOOR_ANGLE_RATIO, &[veh[0], veh[1], d]) }
                        .is_ok_and(|r| f32::from_bits(r[0] as u32) > 0.1)
                });
                if open {
 // SAFETY: as above.
                    let _ = unsafe { self.native(SET_VEHICLE_DOORS_SHUT, &[veh[0], veh[1], 0]) };
                    Ok("Doors shut.".into())
                } else {
                    for d in 0..6 {
 // SAFETY: as above.
                        let _ = unsafe {
                            self.native(SET_VEHICLE_DOOR_OPEN, &[veh[0], veh[1], d, 0, 0])
                        };
                    }
                    Ok("Doors open.".into())
                }
            }
            Request::VehicleLights => {
 // palmline's lights cycle: as the game has them, forced
 // on, forced off.
 // SAFETY: forwarded from this function's contract.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player reference".into());
                }
 // SAFETY: as above.
                let veh = unsafe { self.player_vehicle(&me)? };
                let k = (LIGHT_MODE.load(Ordering::Relaxed) + 1) % 3;
 // SAFETY: as above; palmline's values (0 game, 2 on, 1 off).
                let _ =
                    unsafe { self.native(SET_VEHICLE_LIGHTS, &[veh[0], veh[1], [0u64, 2, 1][k]]) };
                LIGHT_MODE.store(k, Ordering::Relaxed);
                Ok(format!(
                    "Lights {}.",
                    ["as the game has them", "forced on", "forced off"][k]
                ))
            }
            Request::VehicleHazards(on) => {
 // SAFETY: forwarded from this function's contract.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player reference".into());
                }
 // SAFETY: as above.
                let veh = unsafe { self.player_vehicle(&me)? };
                for side in [0u64, 1] {
 // SAFETY: as above; palmline's two indicator sides.
                    let _ = unsafe {
                        self.native(
                            SET_VEHICLE_INDICATOR_LIGHTS,
                            &[veh[0], veh[1], side, u64::from(on)],
                        )
                    };
                }
                HAZARDS.store(on, Ordering::Relaxed);
                Ok(format!("Hazard lights {}.", if on { "on" } else { "off" }))
            }
            Request::Autopilot(on) => {
 // SAFETY: forwarded from this function's contract.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player reference".into());
                }
                if !on {
 // SAFETY: as above; palmline's task clear stops the driving.
                    let _ = unsafe { self.native(CLEAR_PED_TASKS, &[me[0], me[1], 1, 0]) };
                    AUTOPILOT.store(false, Ordering::Relaxed);
                    return Ok("Autopilot off.".into());
                }
 // palmline's autopilot: the waypoint's place, the car the
 // player is using, the driving task at 30 m/s careful.
 // SAFETY: as above; both take no arguments.
                let (active, coords) = unsafe {
                    (
                        self.native(IS_WAYPOINT_ACTIVE, &[]),
                        self.native(GET_ACTIVE_WAYPOINT_COORDS, &[]),
                    )
                };
                if active.is_ok_and(|out| out[0] == 0) {
                    return Err("no waypoint is set on the map".into());
                }
                let out =
                    coords.map_err(|why| format!("the waypoint's place does not read: {why}"))?;
                let to = [out[0] as u32, (out[0] >> 32) as u32, out[1] as u32].map(f32::from_bits);
                if !to.iter().all(|c| c.is_finite() && c.abs() < 1.0e6) {
                    return Err(format!("the waypoint's place does not read: {to:?}"));
                }
 // SAFETY: as above; GET_VEHICLE_PED_IS_USING takes the
 // ped's slots and a flag.
                let veh = unsafe { self.native(GET_VEHICLE_PED_IS_USING, &[me[0], me[1], 0]) }
                    .ok()
                    .filter(|r| r[0] != 0)
                    .ok_or("get in a car first")?;
                let xy = u64::from(to[0].to_bits()) | (u64::from(to[1].to_bits()) << 32);
                let z = u64::from(to[2].to_bits());
                let f = |x: f32| u64::from(x.to_bits());
 // SAFETY: as above; palmline's exact argument list.
                let _ = unsafe {
                    self.native(
                        TASK_VEHICLE_DRIVE_TO_DESTINATION,
                        &[
                            me[0],
                            me[1],
                            veh[0],
                            veh[1],
                            xy,
                            z,
                            f(AUTOPILOT_SPEED),
                            AUTOPILOT_STYLE,
                            1,
                            f(4.0),
                            f(5.0),
                            0,
                            0,
                        ],
                    )
                };
                AUTOPILOT.store(true, Ordering::Relaxed);
                Ok(format!(
                    "Driving you to the waypoint ({:.0}, {:.0}).",
                    to[0], to[1]
                ))
            }
            Request::VehicleClean => {
 // SAFETY: as above; the player's ped, then its vehicle
 // (the last one, else the closest within 40 m).
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player reference".into());
                }
 // SAFETY: as above; the vehicle calls take the ped's
 // and the vehicle's slots.
                let veh = unsafe { self.player_vehicle(&me)? };
                unsafe { self.strip_vehicle(veh, [me[0], me[1]]) }
            }
            Request::Native { hash, ref args } => {
 // SAFETY: forwarded from this function's contract; the arguments are the asker's.
                let out = unsafe { self.native(hash, args) }?;
                Ok(format!("native {hash:#018x} {args:x?}: {out:x?}"))
            }
            Request::Flag { id } => {
                let f = flag(id).ok_or_else(|| format!("{id}: not a flag"))?;
                let on = FLAGS_ON
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .contains(id);
                let (hash, args) = if on { f.on } else { f.off };
 // The player-index natives (explosive / fire ammo, regen)
 // are palmline's: run inside a script thread with
 // GET_PLAYER_INDEX's index — called from the main thread
 // with another index they took the game down.
                if matches!(f.target, NativeTarget::Player) {
                    if !scriptthread::open() {
                        return Err("needs the game's script threads, not hooked yet".into());
                    }
                    scriptthread::post(Want::Any, move |ctx| {
                        if let Some(p) = ctx.native(GET_PLAYER_INDEX, &[]) {
                            let mut full = vec![p[0]];
                            full.extend_from_slice(args);
                            let _ = ctx.native(hash, &full);
                        }
                    });
                    return Ok(format!(
                        "{id} {} (script thread)",
                        if on { "on" } else { "off" }
                    ));
                }
 // palmline's see-through off is the title's own reset,
 // not a forced 255.
                if id == "player.see_through" && !on {
 // SAFETY: forwarded from this function's contract.
                    return unsafe { self.native_on(f.target, RESET_ENTITY_ALPHA, &[]) }
                        .map(|_| format!("{id} off"));
                }
 // palmline's weapons anywhere runs on a script thread
 // like every native of theirs, and only re-enables the
 // selection when the title disabled it — the main-thread
 // call the trainer first made never bit.
                if id == "weapons.anywhere" && on {
                    if !scriptthread::open() {
                        return Err("needs the game's script threads, not hooked yet".into());
                    }
                    scriptthread::post(Want::Any, move |ctx| {
                        let Some(me) = ctx.native(PLAYER_PED_ID, &[]) else { return };
                        let disabled = ctx
                            .native(IS_WEAPON_SELECTION_DISABLED, &[me[0], me[1], 0])
                            .is_some_and(|r| r[0] & 0xff != 0);
                        if disabled {
                            let _ = ctx.native(ENABLE_WEAPON_SELECTION, &[me[0], me[1], 0]);
                        }
 // palmline's ARMED half the trainer missed:
 // selection alone leaves the trigger locked in
 // restricted areas — firing is re-enabled too.
                        if let Some(p) = ctx.native(GET_PLAYER_INDEX, &[]) {
                            let _ = ctx.native(DISABLE_PLAYER_FIRING, &[p[0], 0]);
                        }
                    });
                    return Ok(format!("{id} on (script thread)"));
                }
 // SAFETY: forwarded from this function's contract.
                unsafe { self.native_on(f.target, hash, args) }?;
 // "Ignored by all" for invisible too — the wanted level
 // is frozen so the law never answers, and the stars
 // already up are cleared while it is on. Invisible is
 // the ghost mode: unseen, ignored, unwanted. Noiseless
 // is only its own flag — SET_EVERYONE_IGNORE_PLAYER —
 // nobody reacts, but the law still can.
                if id == "player.invisible" {
                    let on_u = u64::from(on);
 // SAFETY: as above; it takes the ped's slots.
                    let _ =
                        unsafe { self.native_on(f.target, SET_EVERYONE_IGNORE_PLAYER, &[on_u]) };
 // SAFETY: as above; it takes the ped's slots.
                    let _ = unsafe {
                        self.native_on(f.target, SET_DISABLE_PLAYER_WANTED_LEVEL, &[on_u])
                    };
                    if on {
 // SAFETY: as above; CLEAR_PLAYER_WANTED_LEVEL takes
 // only the ped's slots.
                        let _ = unsafe { self.native_on(f.target, CLEAR_PLAYER_WANTED_LEVEL, &[]) };
                    }
                }
 // vehicle.god marks the vehicle itself invincible and
 // keeps its engine and body health topped up: the damage
 // switch alone left the engine's life falling, and a
 // vehicle made after the toggle got neither.
                if id == "vehicle.god" {
                    let on_u = u64::from(on);
                    let no_u = u64::from(!on);
                    for (hash, args) in [
                        (SET_ENTITY_INVINCIBLE, vec![on_u]),
                        (SET_VEHICLE_ENGINE_CAN_DEGRADE, vec![no_u]),
                        (SET_VEHICLE_PARTS_DAMAGE_ENABLED, vec![no_u]),
                        (SET_DISABLE_VEHICLE_PETROL_TANK_DAMAGE, vec![on_u]),
                    ] {
 // SAFETY: as above; each takes the vehicle's slots then its own.
                        let _ = unsafe { self.native_on(f.target, hash, &args) };
                    }
                    if on {
                        for (hash, hp) in [
                            (SET_VEHICLE_ENGINE_HEALTH, F1000),
                            (SET_VEHICLE_BODY_HEALTH, F1000),
                            (SET_VEHICLE_PETROL_TANK_HEALTH, F1000),
                        ] {
 // SAFETY: as above; a float health.
                            let _ = unsafe { self.native_on(f.target, hash, &[hp]) };
                        }
                    }
                }
                Ok(format!(
                    "{id} {} ({hash:#018x} on {:?})",
                    if on { "on" } else { "off" },
                    f.target
                ))
            }
            Request::NativeOn {
                target,
                hash,
                ref args,
            } => {
 // SAFETY: forwarded from this function's contract.
                let out = unsafe { self.native_on(target, hash, args) }?;
                Ok(format!(
                    "native {hash:#018x} on {target:?} {args:x?}: {out:x?}"
                ))
            }
            Request::Vignette => {
 // SAFETY: forwarded from this function's contract.
                unsafe { self.vignette_off() };
                Ok("zeroed the animpostfx stacks' strength".into())
            }
            Request::RevealMap => {
 // The whole fog at once first, for a build where the
 // title registers SET_MINIMAP_HIDE_FOW: one call and
 // the grid below is only the backup.
                let mut hid_all = false;
                if self.natives.find(SET_MINIMAP_HIDE_FOW).is_some() {
 // SAFETY: forwarded from this function's contract;
 // the toggle on.
                    hid_all = unsafe { self.native(SET_MINIMAP_HIDE_FOW, &[1]) }.is_ok();
                }
 // The CE table's fog reveal: the island's whole fog
 // grid at once — 305×305 cells of 128 m from
 // (-16384, -16384) on its single layer hash, at z = 0
 // exactly as the table writes it (the fog is flat).
                let mut grid = Vec::with_capacity(305 * 305);
                for gy in 0..305 {
                    for gx in 0..305 {
                        let (bx, by) = (
                            (-16384.0f32 + gx as f32 * 128.0).to_bits() as u64,
                            (-16384.0f32 + gy as f32 * 128.0).to_bits() as u64,
                        );
                        grid.push((bx | (by << 32), u64::from(0.0f32.to_bits())));
                    }
                }
                let total = grid.len();
                let passes = vec![RevealPass {
                    layer: FOW_LAYER_CE,
                    label: "ce",
                    points: grid.into(),
                    total,
                    done: 0,
                    failed: 0,
                }]
                .into();
 // The table's pace: 200 cells a tick, dripped 200 a
 // frame through `work`.
                *REVEAL.lock().unwrap_or_else(|e| e.into_inner()) = Reveal { passes };
                Ok(format!(
                    "map reveal{}: the CE grid's {} points on one layer, 200 a frame",
                    if hid_all { " (hide_fow called)" } else { "" },
                    305 * 305,
                ))
            }
            Request::AddCash(amount) => {
                self.ready(&[], true)?;
                unsafe { self.start_cash(amount, frame) }
            }
            Request::AddCashTo(total) => {
                self.ready(&[], true)?;
 // SAFETY: forwarded from this function's contract.
                unsafe { self.sync_cash(total, frame) }
            }
            Request::Noclip(on) => {
                self.ready(&[], true)?;
                NOCLIP.store(on, Ordering::Relaxed);
                if on {
                    NOCLIP_AT.store(0, Ordering::Relaxed);
                    *NOCLIP_POS.lock().unwrap_or_else(|e| e.into_inner()) = None;
                    Ok("noclip on".into())
                } else {
 // SAFETY: forwarded from this function's contract.
                    unsafe { self.noclip_restore(frame) }?;
                    *NOCLIP_TARGET.lock().unwrap_or_else(|e| e.into_inner()) = None;
                    *NOCLIP_POS.lock().unwrap_or_else(|e| e.into_inner()) = None;
                    Ok("noclip off".into())
                }
            }
            Request::Attributes { character, ranks } => {
                self.ready(&[], true)?;
                unsafe { self.set_attributes(character, ranks, frame) }
            }
            Request::Attribute {
                character,
                attribute,
                rank,
            } => {
                self.ready(&[], true)?;
 // SAFETY: forwarded from this function's contract.
                unsafe { self.set_attribute(character, attribute, rank) }.map(|()| {
                    format!("attribute {attribute} set to {rank} for character {character}")
                })
            }
            Request::Relationship(points) => {
                self.ready(&[], true)?;
                unsafe { self.set_relationship(points, frame) }
            }
            Request::Criminal { character, level } => {
                self.ready(&[], true)?;
                unsafe { self.set_criminal(character, level, frame) }
            }
            Request::AcquireWeapon(hash) => {
                self.ready(&[], true)?;
                unsafe { self.start_weapon(hash, frame) }
            }
            Request::CriminalStatus(mode) => {
                self.ready(&[], true)?;
 // SAFETY: forwarded from this function's contract.
                unsafe { self.set_criminal_status(mode) }
            }
            Request::ClearArea => {
                self.ready(&[], true)?;
 // SAFETY: forwarded from this function's contract.
                unsafe { self.clear_area() }
            }
            Request::TimeScale(rate) => {
                self.ready(&[], true)?;
 // SAFETY: forwarded from this function's contract; the
 // rate as f32 bits in the float's slot.
                unsafe { self.native(SET_TIME_SCALE, &[rate.to_bits() as u64]) }?;
                Ok(format!("time scale set to {rate}"))
            }
            Request::Info => Ok(unsafe { self.info(frame) }),
        }
    }

 /// The player's inventory owner, from the title's own function
 /// (CptnTrainer's `inventory`, RVA 0x02EDE700).
    fn inventory(&self) -> Option<usize> {
        let f: unsafe extern "win64" fn() -> usize =
 // SAFETY: the title's function at a verified offset of this build.
            unsafe { std::mem::transmute(self.base + 0x02EDE700) };
 // SAFETY: as above; it takes nothing and gives the owner pointer.
        let owner = unsafe { f() };
        (owner > 0x10000).then_some(owner)
    }

 /// The cash balance of an inventory owner (CptnTrainer's
 /// `cash_balance`, RVA 0x00B1EF00).
    fn cash_balance(&self, owner: usize) -> Option<i64> {
        self.currency_balance(owner, 0x96F2DE61)
    }

 /// Any currency balance of an inventory owner: the same title
 /// function `cash_balance` wraps, with the currency hash as the
 /// third argument (0x545AA73A is the bank).
    fn currency_balance(&self, owner: usize, currency: u32) -> Option<i64> {
        let f: unsafe extern "win64" fn(usize, u32, u32) -> i64 =
 // SAFETY: the title's function at a verified offset of this build.
            unsafe { std::mem::transmute(self.base + 0x00B1EF00) };
 // SAFETY: as above; a negative result means the query failed.
        let balance = unsafe { f(owner, 0x7C407083, currency) };
        (balance >= 0).then_some(balance)
    }

 /// Writes a currency balance through the title's stat setter
 /// (RVA 0x02EBFB70): the same descriptor table `cash_balance`
 /// reads, op `0xF6468BC0` in the transaction dispatcher.
 ///
 /// NOTE: the first argument must be the *resolved* stat context
 /// (what `0x144FA9690` produces from the inventory owner), not the
 /// raw owner — passing the owner crashed the title. Kept for when
 /// the resolution step is wired in.
    #[allow(dead_code)]
    fn set_currency(&self, owner: usize, currency: u32, value: i64) -> bool {
        let f: unsafe extern "win64" fn(usize, i32, u32) -> u8 =
 // SAFETY: the title's function at a verified offset of this build.
            unsafe { std::mem::transmute(self.base + 0x02EBFB70) };
 // SAFETY: as above; returns whether the write was accepted.
        unsafe {
            f(
                owner,
                value.clamp(i32::MIN as i64, i32::MAX as i64) as i32,
                currency,
            ) != 0
        }
    }

 /// Grants `amount` of cash through the title's inventory reward path
 /// (CptnTrainer's `grant_cash`, RVA 0x01BDFAB0).
    fn grant_cash(&self, owner: usize, amount: i64, transaction: &mut u32) -> bool {
        let mut reward = CashReward {
            hash: 0x64C35A35,
            amount: amount as f32,
            flags: 0,
        };
        let request = RewardRequest {
            vtable: self.base + 0x0670ED20,
            context: 0,
            type_: 0xBC9403C8,
            flags: 0,
            reason: 0xE9458527,
            reserved: 0,
            capacity: 1,
            count: 1,
            rewards: &mut reward,
            extra_capacity: 0,
            extra_count: 0,
            extra: core::ptr::null_mut(),
        };
        let f: unsafe extern "win64" fn(usize, *mut u32, *const RewardRequest, u8) =
 // SAFETY: the title's function at a verified offset of this build.
            unsafe { std::mem::transmute(self.base + 0x01BDFAB0) };
 // SAFETY: as above; the request and its reward live through the call.
        unsafe { f(owner, transaction, &request, 2) };
 // A failed transaction is marked with the value at this global.
        let invalid = mem::read_u32(self.base + 0x0AB3CD80).unwrap_or(0);
        *transaction != invalid
    }

 /// Submits the next batch of the cash grant in `cash`.
    fn submit_cash_batch(&self, cash: &mut Cash) -> bool {
        let Some(before) = self.cash_balance(cash.inventory) else {
            return false;
        };
        let amount = cash.remaining.min(100_000);
        if before > i64::MAX - amount {
            return false;
        }
        cash.expected = before + amount;
        if !self.grant_cash(cash.inventory, amount, &mut cash.transaction) {
            return false;
        }
        cash.remaining -= amount;
        cash.submitted = std::time::Instant::now();
        log(&format!(
            "cash batch {} of {} submitted (expected {})",
            cash.transaction, amount, cash.expected
        ));
        true
    }

 /// Dumps the title's hash→descriptor registries into the log: the
 /// stat table (+0xb0/+0xb8) and the reward table (+0x98/+0xa0) of
 /// the object the lookups share, for finding the bank write path.
 /// Entries are 0x20 bytes: hash at +0, descriptor pointer at +8.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.

 /// Syncs the wallet's cash to `total`: grants only the difference
 /// against the balance the title reports, so spending money and
 /// asking the same figure again tops up what is missing.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn sync_cash(&self, total: i64, frame: u64) -> Result<String, String> {
        if !(0..=10_000_000).contains(&total) {
            return Err("cash: a total from 0 to 10000000".into());
        }
        let owner = self
            .inventory()
            .ok_or("the player's inventory was not found")?;
        let before = self
            .cash_balance(owner)
            .ok_or("the cash balance could not be read")?;
        CASH_BAL.store(before, Ordering::Relaxed);
        let delta = total - before;
        if delta <= 0 {
            return Ok(format!("cash already at {before} (target {total})"));
        }
 // SAFETY: same contract as this function's.
        unsafe { self.start_cash(delta, frame) }
            .map(|msg| format!("cash {before} -> {total}: {msg}"))
    }

 /// Reads the bank balance, then tries the wallet write —
 /// whichever the title honours shows up in the after-read. The
 /// stat setter itself needs the resolved transaction context, not
 /// the raw inventory owner (calling it directly crashed the title).
 /// Starts a cash grant of `amount` through the title's inventory
 /// reward path (the CptnTrainer approach). The first batch is
 /// submitted now; [`Game::cash_tick`] finishes the rest.
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn start_cash(&self, amount: i64, _frame: u64) -> Result<String, String> {
        if !(1..=10_000_000).contains(&amount) {
            return Err("cash: an amount from 1 to 10000000".into());
        }
 // CptnTrainer's `cash_transactions_available`: the three title
 // functions must sit inside this image before they are called.
        if ![0x02EDE700usize, 0x00B1EF00, 0x01BDFAB0]
            .iter()
            .all(|&rva| (self.base..self.base + self.size).contains(&(self.base + rva)))
        {
            return Err("the title's cash functions were not found".into());
        }
        if CASH.lock().unwrap_or_else(|e| e.into_inner()).is_some() {
            return Err("a cash grant is already running".into());
        }
 // SAFETY: forwarded from this function's contract.
        let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
        if me[0] == 0 {
            return Err("no player reference".into());
        }
        let Some(inventory) = self.inventory() else {
            return Err("the title's inventory owner was not found".into());
        };
        let mut cash = Cash {
            ped: [me[0], me[1]],
            inventory,
            remaining: amount,
            expected: 0,
            submitted: std::time::Instant::now(),
            transaction: 0,
        };
        if !self.submit_cash_batch(&mut cash) {
            return Err("the title refused the first cash batch".into());
        }
        *CASH.lock().unwrap_or_else(|e| e.into_inner()) = Some(cash);
        Ok(format!("cash grant of {amount} started"))
    }

 /// Advances the cash grant in flight, one batch at a time.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn cash_tick(&self, frame: u64) {
        let mut guard = CASH.lock().unwrap_or_else(|e| e.into_inner());
        let Some(cash) = guard.as_mut() else { return };
 // SAFETY: forwarded from this function's contract.
        let same_ped = unsafe { self.native(PLAYER_PED_ID, &[]) }
            .map(|me| me[0] == cash.ped[0] && me[1] == cash.ped[1])
            .unwrap_or(false);
        if !same_ped || self.inventory() != Some(cash.inventory) {
            *guard = None;
            log(&format!("update {frame}: cash grant interrupted"));
            return;
        }
        let Some(balance) = self.cash_balance(cash.inventory) else {
            *guard = None;
            log(&format!("update {frame}: cash grant interrupted"));
            return;
        };
        CASH_BAL.store(balance, Ordering::Relaxed);
        if balance == cash.expected {
            if cash.remaining == 0 {
                *guard = None;
                log(&format!("update {frame}: cash grant complete"));
            } else if !self.submit_cash_batch(cash) {
                *guard = None;
                log(&format!("update {frame}: cash grant failed"));
            }
        } else if cash.submitted.elapsed().as_secs() > 10 {
            *guard = None;
            log(&format!("update {frame}: cash grant unconfirmed"));
        }
    }

 /// The entity noclip moves: the player's vehicle when occupied, else
 /// the ped (CptnTrainer's `current_vehicle` choice).
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn noclip_target(&self) -> Option<[u64; 2]> {
 // SAFETY: forwarded from this function's contract.
        let me = unsafe { self.native(PLAYER_PED_ID, &[]) }.ok()?;
        if me[0] == 0 {
            return None;
        }
        let ped = [me[0], me[1]];
 // SAFETY: as above; GET_VEHICLE_PED_IS_IN takes the ped's reference and a flag.
        if let Ok(veh) = unsafe { self.native(GET_VEHICLE_PED_IS_IN, &[ped[0], ped[1], 0]) }
            && veh[0] != 0
        {
            return Some([veh[0], veh[1]]);
        }
        Some(ped)
    }

 /// Puts the noclip target back: unfrozen, collision on, no velocity.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn noclip_restore(&self, _frame: u64) -> Result<(), String> {
        let Some(target) = (unsafe { self.noclip_target() }) else {
            return Err("no player".into());
        };
        for (hash, args) in [
            (FREEZE_ENTITY_POSITION, &[target[0], target[1], 0][..]),
            (SET_ENTITY_COLLISION, &[target[0], target[1], 1, 1][..]),
            (SET_ENTITY_VELOCITY, &[target[0], target[1], F0, F0][..]),
        ] {
 // SAFETY: forwarded from this function's contract.
            let _ = unsafe { self.native(hash, args) };
        }
        Ok(())
    }

 /// One noclip update: freeze, no collision, zero velocity, then move
 /// by the camera where the keys say (CptnTrainer's `noclip_tick`).
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn noclip_tick(&self, frame: u64) {
        if !NOCLIP.load(Ordering::Relaxed) {
            return;
        }
        let Some(target) = (unsafe { self.noclip_target() }) else {
            return;
        };
 // Entering or leaving a vehicle swaps the frozen entity: put
 // the previous one back first or it hangs frozen in the air.
        {
            let mut last = NOCLIP_TARGET.lock().unwrap_or_else(|e| e.into_inner());
            if *last != Some(target) {
                if let Some(old) = *last {
                    for (hash, args) in [
                        (FREEZE_ENTITY_POSITION, &[old[0], old[1], 0][..]),
                        (SET_ENTITY_COLLISION, &[old[0], old[1], 1, 1][..]),
                        (SET_ENTITY_VELOCITY, &[old[0], old[1], F0, F0][..]),
                    ] {
 // SAFETY: forwarded from this function's contract.
                        let _ = unsafe { self.native(hash, args) };
                    }
                }
                *last = Some(target);
 // The new target has its own spot — the stored fly
 // position belongs to the old one.
                *NOCLIP_POS.lock().unwrap_or_else(|e| e.into_inner()) = None;
            }
        }
        for (hash, args) in [
            (FREEZE_ENTITY_POSITION, &[target[0], target[1], 1][..]),
            (SET_ENTITY_COLLISION, &[target[0], target[1], 0, 1][..]),
            (SET_ENTITY_VELOCITY, &[target[0], target[1], F0, F0][..]),
        ] {
 // SAFETY: forwarded from this function's contract.
            let _ = unsafe { self.native(hash, args) };
        }
 // SAFETY: a Win32 call with no safety requirements.
        let now = unsafe { windows_sys::Win32::System::SystemInformation::GetTickCount64() };
        let last = NOCLIP_AT.swap(now, Ordering::Relaxed);
        let elapsed = if last == 0 {
            0.0
        } else {
            ((now - last) as f32 / 1000.0).min(0.05)
        };
        if elapsed <= 0.0 {
            return;
        }
        let key = |vk: i32| -> f32 {
 // SAFETY: a Win32 call with no safety requirements.
            if unsafe { windows_sys::Win32::UI::Input::KeyboardAndMouse::GetAsyncKeyState(vk) }
                as u16
                & 0x8000
                != 0
            {
                1.0
            } else {
                0.0
            }
        };
 // The pad's left stick adds to the keys: pushed up it goes
 // forward (XInput reports stick-up as +Y, hence +ly), pushed
 // sideways it strafes. The right stick stays camera-only — it
 // is not read here at all. The triggers still climb and sink.
        let mut pad_guard = NOCLIP_PAD
            .get_or_init(|| Mutex::new(crate::poll::Pads::default()))
            .lock()
            .unwrap_or_else(|e| e.into_inner());
 // XInput buttons: A ×10, B ×20, X ×5 — the pad's boost keys,
 // read on the same poll as the sticks.
        let buttons = pad_guard.buttons();
        let pad = pad_guard.sticks();
        let (lx, ly, _rx, _ry, lt, rt) = pad.unwrap_or((0.0, 0.0, 0.0, 0.0, 0.0, 0.0));
        let forward = (key(0x57) - key(0x53) + ly).clamp(-1.0, 1.0); // W - S, stick up
        let side = (key(0x44) - key(0x41) + lx).clamp(-1.0, 1.0); // D - A, stick right
        let up = (key(0x20) - key(0x11) + rt - lt).clamp(-1.0, 1.0); // Space - Ctrl, RT - LT
        let length = (forward * forward + side * side + up * up).sqrt();
 // The fly spot is ours, not the game's: physics contact can
 // still shove a frozen ped and the game falls back to gravity
 // the moment nothing drives the position — so it is kept here
 // and re-asserted every frame, idle included.
        let mut pos_guard = NOCLIP_POS.lock().unwrap_or_else(|e| e.into_inner());
        let position = match *pos_guard {
            Some(p) => p,
            None => {
 // SAFETY: forwarded from this function's contract.
                let Ok(pos) =
                    (unsafe { self.native(GET_ENTITY_COORDS, &[target[0], target[1], 1]) })
                else {
                    return;
                };
                let p = [pos[0] as u32, (pos[0] >> 32) as u32, pos[1] as u32].map(f32::from_bits);
                if !p.iter().all(|c| c.is_finite()) {
                    return;
                }
                *pos_guard = Some(p);
                p
            }
        };
        let mut to = position;
        if length > 0.0 {
 // SAFETY: forwarded from this function's contract.
            let Ok(rot) = (unsafe { self.native(GET_GAMEPLAY_CAM_ROT, &[2]) }) else {
                return;
            };
            let rotation =
                [rot[0] as u32, (rot[0] >> 32) as u32, rot[1] as u32].map(f32::from_bits);
            if !rotation.iter().all(|c| c.is_finite()) {
                return;
            }
            let speed = f32::from_bits(NOCLIP_SPEED.load(Ordering::Relaxed) as u32);
 // Boost: pad B ×20, A ×10, X ×5 (XInput_GAMEPAD_B 0x2000,
 // _A 0x1000, _X 0x4000); Shift stays the keyboard's ×3.
            let boost = if buttons & 0x2000 != 0 {
                20.0
            } else if buttons & 0x1000 != 0 {
                10.0
            } else if buttons & 0x4000 != 0 {
                5.0
            } else if key(0x10) != 0.0 {
                3.0
            } else {
                1.0
            };
            let step = speed * elapsed * boost / length;
            let (yaw, pitch) = (rotation[2], rotation[0]);
            to[0] += (-yaw.sin() * pitch.cos() * forward + yaw.cos() * side) * step;
            to[1] += (yaw.cos() * pitch.cos() * forward + yaw.sin() * side) * step;
            to[2] += (pitch.sin() * forward + up) * step;
        }
        let [x, y, z] = to.map(f32::to_bits);
        let place = [u64::from(x) | u64::from(y) << 32, u64::from(z)];
 // SAFETY: as above; MOVE_ENTITY with its eight slots: the entity,
 // the place, a zero rotation and its two flags (CptnTrainer).
        let _ = unsafe {
            self.native(
                MOVE_ENTITY,
                &[target[0], target[1], place[0], place[1], 0, 0, 1, 0],
            )
        };
        *pos_guard = Some(to);
        let _ = frame;
    }

 /// Sets the four attribute ranks of one character (CptnTrainer's
 /// `set_attributes`): the rank native twice (the second index is the
 /// paired statistic) and the stat native for both kinds.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn set_attributes(
        &self,
        character: usize,
        ranks: [i32; 4],
        _frame: u64,
    ) -> Result<String, String> {
        for attribute in 0..4 {
 // SAFETY: forwarded from this function's contract.
            unsafe { self.set_attribute(character, attribute, ranks[attribute]) }?;
        }
        Ok(format!("attributes set for character {character}"))
    }

 /// Sets one attribute rank of one character (CptnTrainer's
 /// `set_attributes`, one attribute): the rank native twice (the
 /// second index is the paired statistic) and the stat native for
 /// both kinds.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn set_attribute(
        &self,
        character: usize,
        attribute: usize,
        rank: i32,
    ) -> Result<(), String> {
        if attribute >= 4 {
            return Err(format!("attribute {attribute} out of range"));
        }
        let value = rank.clamp(0, 100) as u64;
 // SAFETY: forwarded from this function's contract.
        unsafe { self.native(RANK_SET, &[CHARACTERS[character], attribute as u64, value]) }?;
 // SAFETY: as above; the paired statistic's index is +30.
        unsafe {
            self.native(
                RANK_SET,
                &[CHARACTERS[character], (attribute + 30) as u64, value],
            )
        }?;
        for kind in [0xE118_B47Eu32, 0x87F4_1B44u32] {
 // StatId { kind, item, scope, index = -1 } as two slots.
            let id = [
                u64::from(kind) | u64::from(ATTRIBUTE_ITEMS[attribute]) << 32,
                u64::from(SCOPES[character]) | 0xFFFF_FFFF_0000_0000,
            ];
            let ptr = std::ptr::from_ref(&id).cast::<u8>() as usize as u64;
 // SAFETY: as above; stat_set takes the id's pointer and the value.
            let out = unsafe { self.native(STAT_SET, &[ptr, value]) }?;
            if out[0] == 0 {
                return Err(format!("stat_set refused attribute {attribute}"));
            }
        }
        Ok(())
    }

 /// The relationship object the title's workers use (CptnTrainer's
 /// `relationship`): a pointer at a fixed offset of the image.
    fn relationship_object(&self) -> Option<usize> {
        mem::read_u64(self.base + 0x0A94_B7A8)
            .map(|p| p as usize)
            .filter(|p| *p > 0x10000)
    }

 /// Writes the relationship points into the object and calls the
 /// title's relation native, restoring the object's bounds after
 /// (CptnTrainer's `submit_relationship`).
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn submit_relationship(&self, points: i32, object: usize) -> bool {
        let read_i32 = |at: usize| mem::read_u32(at).map(|v| v as i32);
        let (Some(high), Some(low), Some(blocked)) = (
            read_i32(object + 0x188),
            read_i32(object + 0x18C),
            mem::read_vec(object + 0x191, 1).map(|v| v[0]),
        ) else {
            return false;
        };
        let write_i32 = |at: usize, v: i32| mem::write(at, &v.to_le_bytes());
        write_i32(object + 0x188, high.max(points));
        write_i32(object + 0x18C, low.min(points));
        mem::write(object + 0x191, &[0]);
 // SAFETY: forwarded from this function's contract.
        let _ = unsafe { self.native(RELATION_SET, &[points as u64, 0]) };
        write_i32(object + 0x188, high);
        write_i32(object + 0x18C, low);
        mem::write(object + 0x191, &[blocked]);
        true
    }

 /// Sets the relationship grade through the title's native
 /// (CptnTrainer's `submit_grade`).
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn submit_grade(&self, grade: i32, object: usize) -> bool {
        let Some(blocked) = mem::read_vec(object + 0x191, 1).map(|v| v[0]) else {
            return false;
        };
        mem::write(object + 0x191, &[0]);
 // SAFETY: forwarded from this function's contract.
        let _ = unsafe { self.native(RELATION_GRADE, &[grade as u64]) };
        mem::write(object + 0x191, &[blocked]);
        true
    }

 /// Sets the relationship points and synchronizes the grade
 /// (CptnTrainer's `set_relationship`).
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn set_relationship(&self, points: i32, _frame: u64) -> Result<String, String> {
        let points = points.clamp(0, 100);
        let object = self
            .relationship_object()
            .ok_or("the relationship object was not found")?;
        if !unsafe { self.submit_relationship(points, object) } {
            return Err("the relationship points were refused".into());
        }
        let grade = if points < 21 {
            0
        } else if points < 61 {
            1
        } else if points < 86 {
            2
        } else {
            3
        };
        if !unsafe { self.submit_grade(grade, object) } {
            return Err("the relationship grade was refused".into());
        }
 // SAFETY: forwarded from this function's contract.
        let actual = unsafe { self.native(RELATION_GET, &[]) }
            .map(|out| f32::from_bits(out[0] as u32))
            .unwrap_or(f32::NAN);
        if actual.is_finite() && (actual - points as f32).abs() < 0.5 {
            Ok(format!("relationship set to {points}"))
        } else {
            Err(format!("relationship readback {actual} != {points}"))
        }
    }

 /// Starts a criminal record change (CptnTrainer's `set_criminal_record`).
 /// The staged transitions run on the title's thread in
 /// [`Game::criminal_tick`].
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn set_criminal(
        &self,
        character: usize,
        level: i32,
        frame: u64,
    ) -> Result<String, String> {
        let mut records = CRIMINAL_RECORDS.lock().unwrap_or_else(|e| e.into_inner());
        if records[character].is_some() {
            return Err("a criminal record change is already running".into());
        }
        records[character] = Some(CriminalRecord {
            target: level,
            steps: 0,
            fallback: false,
            started: frame,
            due: frame,
        });
        Ok(format!(
            "criminal record {level} queued for character {character}"
        ))
    }

 /// Advances the criminal record changes in flight (CptnTrainer's
 /// `tick` for records).
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn criminal_tick(&self, frame: u64) {
        let mut records = CRIMINAL_RECORDS.lock().unwrap_or_else(|e| e.into_inner());
        for character in 0..2 {
            let Some(record) = records[character].as_mut() else {
                continue;
            };
            if frame < record.due {
                continue;
            }
 // SAFETY: forwarded from this function's contract.
            let actual = unsafe { self.native(CRIMINAL_LEVEL, &[CHARACTERS[character]]) }
                .map(|out| out[0] as u32 as i32)
                .unwrap_or(-1);
 // The menu maps game values 2,4,5,7 to its four record levels.
            let mapped = match actual {
                2 => 0,
                4 => 1,
                5 => 2,
                7 => 3,
                _ => -1,
            };
            if mapped == record.target {
                records[character] = None;
                log(&format!(
                    "update {frame}: criminal record {character} applied"
                ));
            } else if mapped < 0 || record.fallback || frame - record.started > 1200 {
                records[character] = None;
                log(&format!(
                    "update {frame}: criminal record {character} unconfirmed (game enum {actual})"
                ));
            } else if record.steps >= 6 {
                let scores = [-85.0f32, -56.0, -26.0, 0.0];
                let bits = scores[record.target as usize].to_bits() as u64;
 // SAFETY: as above.
                let _ = unsafe { self.native(CRIMINAL_SCORE, &[CHARACTERS[character], bits]) };
                record.fallback = true;
                record.due = frame + 90;
            } else {
 // SAFETY: as above; the transition's action and an empty vector.
                if unsafe { self.native(CRIMINAL_STATE, &[CHARACTERS[character]]) }
                    .is_ok_and(|out| out[0] as u32 == 3)
                {
 // SAFETY: as above.
                    let _ = unsafe { self.native(CRIMINAL_RESET, &[CHARACTERS[character], 0]) };
                }
                let action = if mapped < record.target {
                    0xA03E_7082u64
                } else if actual == 4 {
                    0x6D99_37B9u64
                } else {
                    0x5BF3_1C91u64
                };
 // SAFETY: as above; the vector's two slots are zero.
                let _ = unsafe {
                    self.native(CRIMINAL_TRANSITION, &[CHARACTERS[character], action, 0, 0])
                };
                record.steps += 1;
                record.due = frame + 90;
            }
        }
    }

 /// One protagonist's criminal status write (the CE table's
 /// `st_apply_crim_one`): tier 6 means the hash is not a
 /// protagonist. Modes 1 and 4 try the fixed scores first; modes
 /// 2 and 3 bisect twice — the score is a step function of the
 /// tier. A miss restores the score the character came in with.
 /// Returns whether the hash is a protagonist.
 ///
 /// # Safety
 /// On the title's thread.
    unsafe fn crim_apply_one(&self, ch: u64, mode: usize) -> bool {
 // SAFETY: forwarded from the caller's contract.
        let Ok(out) = (unsafe { self.native(CRIMINAL_LEVEL, &[ch]) }) else {
            return false;
        };
        let tier = out[0] as u32 as i32;
        if tier == 6 {
            return false;
        }
 // The CE table's set_irredeemable (the same function hash as
 // CRIMINAL_RESET): the hold off before any score write.
 // SAFETY: as above; the character's hash and a zero flag.
        let _ = unsafe { self.native(CRIMINAL_RESET, &[ch, 0]) };
        let target = [2u32, 4, 5, 7][mode - 1];
        if tier as u32 == target {
            return true;
        }
 // SAFETY: as above; the score's f32 bits in the result slot.
        let orig = unsafe { self.native(TEMPERAMENT_SCORE_GET, &[ch]) }
            .map(|out| out[0])
            .unwrap_or(0);
        let set_score = |bits: u32| {
 // SAFETY: as above; the score as f32 bits.
            unsafe { self.native(CRIMINAL_SCORE, &[ch, u64::from(bits)]) }
        };
        let tier_now = || {
 // SAFETY: as above.
            unsafe { self.native(CRIMINAL_LEVEL, &[ch]) }
                .map(|out| out[0] as u32)
                .unwrap_or(u32::MAX)
        };
        let mut hit = false;
        match mode {
 // Psycho: -100 then -1000.
            1 => {
                for bits in [(-100.0f32).to_bits(), (-1000.0f32).to_bits()] {
                    let _ = set_score(bits);
                    if tier_now() == target {
                        hit = true;
                        break;
                    }
                }
            }
 // Professional: +100 then +1000.
            4 => {
                for bits in [(100.0f32).to_bits(), (1000.0f32).to_bits()] {
                    let _ = set_score(bits);
                    if tier_now() == target {
                        hit = true;
                        break;
                    }
                }
            }
 // Violent and Hardened: two bisect passes, as the CE
 // table's st_aco_mid — the first finds the bracket's
 // upper edge, the second refines inside it, then the
 // midpoint is tried once.
            _ => {
                let (mut lo, mut hi) = (-1000.0f32, 1000.0f32);
                for _ in 0..14 {
                    let mid = (lo + hi) * 0.5;
                    let _ = set_score(mid.to_bits());
                    if tier_now() >= target {
                        hi = mid;
                    } else {
                        lo = mid;
                    }
                }
                let edge = hi;
                let (mut lo2, mut hi2) = (edge, 1000.0f32);
                for _ in 0..14 {
                    let mid = (lo2 + hi2) * 0.5;
                    let _ = set_score(mid.to_bits());
                    if tier_now() > target {
                        hi2 = mid;
                    } else {
                        lo2 = mid;
                    }
                }
                let mid = (edge + lo2) * 0.5;
                let _ = set_score(mid.to_bits());
                hit = tier_now() == target;
            }
        }
        if !hit {
            let _ = set_score(orig as u32);
        }
        true
    }

 /// The CE table's criminal status (`st_apply_crim_all`): the asked
 /// mode's record tier is reached on the protagonists; mode 0 is
 /// "natural" and writes nothing, as the table's does.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn set_criminal_status(&self, mode: usize) -> Result<String, String> {
        if mode == 0 {
            return Ok("criminal status natural: nothing written".into());
        }
        if mode > 4 {
            return Err(format!("criminal status mode {mode}: not 0-4"));
        }
 // The CE table's st_apply_crim_all: the hashes come in pairs —
 // the first protagonist of each pair takes the mode, the
 // second is tried only when the first is not a protagonist.
        let mut touched = 0usize;
        for pair in [[0usize, 1usize], [2usize, 3usize]] {
            for &i in &pair {
                let ch = PROTAGONISTS[i];
 // SAFETY: forwarded from this function's contract.
                if unsafe { self.crim_apply_one(ch, mode) } {
                    touched += 1;
                    break;
                }
            }
        }
        Ok(format!(
            "criminal status mode {mode} asked on {touched} protagonists"
        ))
    }

 /// The table's clear area, ported call for call: the local ped's

/// palmline's freecam frame, exact — inside a script thread of the
/// title, where the camera natives are safe: birth at the gameplay
/// camera, rotation following it, the fly keys moving it while they
/// are held, the world streamed around it. palmline by worldsmithh,
/// GPL-3.0-or-later.
fn freecam_job(ctx: &scriptthread::Ctx) {
    FREECAM_QUEUED.store(false, Ordering::Relaxed);
 // A queued tick outlives its welcome: the toggle off destroyed the
 // camera already — running on would birth it again behind the
 // teardown's back. (The race before this guard: off, then a stale
 // tick, then a ghost scripted camera and a frozen player.)
    if !FREECAM_ON.load(Ordering::Relaxed) {
        return;
    }
    let nat = |hash: u64, args: &[u64]| ctx.native(hash, args);
    let Some(me) = nat(PLAYER_PED_ID, &[]).filter(|m| m[0] != 0) else {
        return;
    };
    let me = [me[0], me[1]];
    let mut cam = FREECAM_CAM.load(Ordering::Relaxed);
    if cam == 0 {
 // palmline's birth: at the gameplay camera, the entity frozen,
 // scripted rendering on.
        let Some(at) = nat(GET_GAMEPLAY_CAM_COORD, &[])
            .map(|r| [r[0] as u32, (r[0] >> 32) as u32, r[1] as u32].map(f32::from_bits))
            .filter(|at| at.iter().all(|c| c.is_finite() && c.abs() < 1.0e7))
        else {
            return;
        };
 // Step logging: the activation crash's last line names the
 // killing call. The raw return is logged whole — if the camera
 // is a two-slot reference like every entity of the title, the
 // second half is in r[1] and masking r[0] is the birth's bug.
        log("freecam: creating the camera");
        let raw = nat(CREATE_CAMERA, &[DEFAULT_SCRIPTED_CAMERA, 0]);
        log(&format!("freecam: create answered {raw:?}"));
        let created = raw.map_or(0, |r| r[0] & 0xffff_ffff);
        if created == 0 || created == 0xffff_ffff {
            FREECAM_ON.store(false, Ordering::Relaxed);
            log("freecam: the camera was not created, turned off");
            return;
        }
        cam = created;
        FREECAM_CAM.store(cam, Ordering::Relaxed);
        let veh = nat(GET_VEHICLE_PED_IS_IN, &[me[0], me[1], 0])
            .filter(|v| v[0] != 0)
            .map(|v| [v[0], v[1]]);
        let e = veh.unwrap_or(me);
        log("freecam: freezing the entity");
        nat(FREEZE_ENTITY_POSITION, &[e[0], e[1], 1]);
        *FREECAM_AT.lock().unwrap_or_else(|x| x.into_inner()) = (at, Some(e));
        let xy = u64::from(at[0].to_bits()) | (u64::from(at[1].to_bits()) << 32);
        log("freecam: placing the camera");
        nat(SET_CAM_COORD, &[cam, xy, u64::from(at[2].to_bits()), 0]);
        log("freecam: activating the camera");
        nat(SET_CAM_ACTIVE, &[cam, 1]);
        log("freecam: scripted rendering on");
        nat(RENDER_SCRIPT_CAMS, &[1, 0, 3000, 1, 0, 0]);
        log(&format!("freecam: camera {cam:#x} at {at:?}"));
    }
    let now = std::time::Instant::now();
    let dt = FREECAM_LAST
        .lock()
        .unwrap_or_else(|x| x.into_inner())
        .replace(now)
        .map_or(0.016, |t| (now - t).as_secs_f32())
        .min(0.1);
    let Some(rot) = nat(GET_GAMEPLAY_CAM_ROT, &[2]) else { return };
    let rotation = [rot[0] as u32, (rot[0] >> 32) as u32, rot[1] as u32].map(f32::from_bits);
    if !rotation.iter().all(|c| c.is_finite()) {
        return;
    }
 // No camera writes through the title's transitions: a cutscene or
 // a black screen is where scripted cameras are torn down behind
 // the trainer's back, and writing them then is what crashed. The
 // check comes before EVERY write of the frame — rotation included,
 // which the earlier order wrote through the transition.
    let transitioning = nat(IS_CUTSCENE_PLAYING, &[]).is_some_and(|r| r[0] & 0xff != 0)
        || nat(IS_SCREEN_FADED_OUT, &[]).is_some_and(|r| r[0] & 0xff != 0);
    if transitioning {
 // Mark the camera for re-birth: when the transition ends the
 // title has torn the scripted camera down, and writing the dead
 // handle next frame is the crash. The re-birth at the gameplay
 // camera is palmline's own recovery.
        if cam != 0 {
            FREECAM_CAM.store(0, Ordering::Relaxed);
            log("freecam: transition, the camera is reborn after it");
        }
        return;
    }
    if cam == 0 {
        return;
    }
    let rv = [
        u64::from(rotation[0].to_bits()) | (u64::from(rotation[1].to_bits()) << 32),
        u64::from(rotation[2].to_bits()),
    ];
    nat(SET_CAM_ROT, &[cam, rv[0], rv[1], 2, 0]);
    let menu_open = crate::is_open();
    let mut at = FREECAM_AT.lock().unwrap_or_else(|x| x.into_inner());
    let key = |vk: i32| -> f32 {
 // SAFETY: a Win32 call with no safety requirements.
        if unsafe { windows_sys::Win32::UI::Input::KeyboardAndMouse::GetAsyncKeyState(vk) } as u16
            & 0x8000
            != 0
        {
            1.0
        } else {
            0.0
        }
    };
    let (pitch, _, yaw) = (
        rotation[0].to_radians(),
        rotation[1].to_radians(),
        rotation[2].to_radians(),
    );
    let (fwd, right, up) = if menu_open {
        (0.0, 0.0, 0.0)
    } else {
        (
            key(0x57) - key(0x53),
            key(0x44) - key(0x41),
            key(0x20) - key(0x11),
        )
    };
    let step = f32::from_bits(FLY_SPEED.load(Ordering::Relaxed) as u32)
        * 4.0
        * dt
        * if key(0x10) != 0.0 { 3.0 } else { 1.0 };
    let f3 = [
        yaw.sin() * pitch.cos(),
        yaw.cos() * pitch.cos(),
        pitch.sin(),
    ];
    let r3 = [yaw.cos(), -yaw.sin(), 0.0];
    for i in 0..3 {
        at.0[i] += step * (f3[i] * fwd + r3[i] * right + if i == 2 { up } else { 0.0 });
    }
    if !at.0.iter().all(|c| c.is_finite() && c.abs() < 1.0e7) {
 // The fly math ran away — a non-finite camera place crashes the
 // renderer. The flight is over rather than the game.
        drop(at);
        FREECAM_ON.store(false, Ordering::Relaxed);
        log("freecam: non-finite camera place, turned off");
        return;
    }
    let xy = u64::from(at.0[0].to_bits()) | (u64::from(at.0[1].to_bits()) << 32);
    nat(SET_CAM_COORD, &[cam, xy, u64::from(at.0[2].to_bits()), 0]);
 // palmline keeps the world streamed around the camera.
    nat(SET_FOCUS_POS_AND_VEL, &[xy, u64::from(at.0[2].to_bits()), 0, 0]);
}

 /// palmline's freecam off: the scripted rendering and the camera
 /// destroyed, the focus cleared, the frozen entity released.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn freecam_off(&self) {
 // palmline runs every camera native on a script thread — the
 // main-thread calls the trainer first made took the game down.
        if scriptthread::open() {
            scriptthread::post(Want::Any, |ctx| {
                let cam = FREECAM_CAM.swap(0, Ordering::Relaxed);
                if cam != 0 {
                    ctx.native(RENDER_SCRIPT_CAMS, &[0, 0, 3000, 1, 0, 0]);
                    ctx.native(SET_CAM_ACTIVE, &[cam, 0]);
                    ctx.native(DESTROY_CAM, &[cam, 0]);
                    ctx.native(CLEAR_FOCUS, &[]);
                }
                if let Some(e) = FREECAM_AT
                    .lock()
                    .unwrap_or_else(|x| x.into_inner())
                    .1
                    .take()
                {
                    ctx.native(FREEZE_ENTITY_POSITION, &[e[0], e[1], 0]);
                }
            });
        } else {
            FREECAM_CAM.store(0, Ordering::Relaxed);
            FREECAM_AT.lock().unwrap_or_else(|x| x.into_inner()).1 = None;
        }
    }

 /// palmline's freecam, exact: a scripted camera born at the
 /// gameplay camera, following its rotation, moved with the fly
 /// keys while the menu is closed; the player (or his vehicle) is
 /// frozen for the flight.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn freecam_tick(&self) {
        if !FREECAM_ON.load(Ordering::Relaxed) {
            if FREECAM_CAM.load(Ordering::Relaxed) != 0 {
 // SAFETY: as above.
                unsafe { self.freecam_off() };
            }
            return;
        }
        if !scriptthread::open() {
            FREECAM_ON.store(false, Ordering::Relaxed);
            crate::knobs::show_notice("Freecam needs the game's script threads — not hooked yet.");
            log("freecam: turned off, the script threads are not hooked");
            return;
        }
 // palmline's architecture: every camera native inside a script
 // thread. One job in the queue at a time — the moves are
 // absolute, a skipped tick is no loss.
        if !FREECAM_QUEUED.swap(true, Ordering::Relaxed) {
            scriptthread::post(Want::Any, |ctx| Self::freecam_job(ctx));
        } else {
            FREECAM_QUEUED.store(true, Ordering::Relaxed);
        }
    }


 /// palmline's story characters killable: the peds nearby that are
 /// persistent characters get their protection flag lifted — the
 /// toggle off puts it back for every character it turned. Their
 /// exact chain: ped -> perschar index -> character hash -> flag.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn killable_tick(&self) {
        if !KILLABLE_ON.load(Ordering::Relaxed) {
 // palmline's restore: every character turned is protected
 // again, once, when the toggle goes off.
            let back =
                std::mem::take(&mut *KILLABLE_LIST.lock().unwrap_or_else(|e| e.into_inner()));
            for h in back {
 // SAFETY: forwarded from this method's contract.
                let _ = unsafe { self.native(SET_PERSCHAR_CAN_BE_KILLED, &[h, 0]) };
            }
            return;
        }
        let Some((storage, stride, slots_addr, capacity)) = self.pool_at(PED_POOL_RVA) else {
            return;
        };
        let Some(slots) = self.pool_slots(capacity, slots_addr) else {
            return;
        };
        let mut made = KILLABLE_LIST
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone();
        for (i, &slot) in slots.iter().enumerate() {
            if (slot & 0x1FFFF) != 0x1FFFF {
                continue;
            }
            let entity = storage + i * stride as usize;
 // SAFETY: forwarded from this method's contract; the guid
 // call on a live pool entity.
            let h = unsafe { self.entity_guid(entity) };
            if h[0] == 0 {
                continue;
            }
 // palmline's chain: the perschar index behind the ped,
 // then the character hash — zero means not a story ped.
 // SAFETY: as above.
            let story = unsafe { self.native(GET_PERSCHAR_INDEX_FROM_PED_INDEX, &[h[0], h[1]]) }
                .ok()
                .filter(|r| r[0] != 0)
                .and_then(|r| unsafe { self.native(GET_PERSCHAR_INFO_HASH, &[r[0], r[1]]) }.ok())
                .map_or(0, |r| r[0] & 0xffff_ffff);
            if story != 0 && !made.contains(&story) {
 // SAFETY: as above; palmline's flag lift.
                let _ = unsafe { self.native(SET_PERSCHAR_CAN_BE_KILLED, &[story, 1]) };
                made.push(story);
            }
        }
        *KILLABLE_LIST.lock().unwrap_or_else(|e| e.into_inner()) = made;
    }

 /// palmline's fly/jetpack, exact: gravity and ragdoll off while it
 /// is on, the camera rotation steers the velocity, W/S forward,
 /// D/A strafe, Space/Ctrl up and down, Shift a x3 boost — physics
 /// and collisions stay live, unlike noclip. In a car or with
 /// noclip on it stands down, as theirs does.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn fly_tick(&self, _frame: u64) {
        let on = FLY_ON.load(Ordering::Relaxed);
 // SAFETY: forwarded from this method's contract.
        let me = match unsafe { self.native(PLAYER_PED_ID, &[]) } {
            Ok(me) if me[0] != 0 => [me[0], me[1]],
            _ => {
                return;
            }
        };
        let restore = |pinned: bool| {
            if pinned {
 // SAFETY: as above; palmline's jet_off.
                let _ = unsafe { self.native(SET_PED_GRAVITY, &[me[0], me[1], 1]) };
 // SAFETY: as above.
                let _ = unsafe { self.native(SET_PED_CAN_RAGDOLL, &[me[0], me[1], 1]) };
            }
        };
        if !on {
            restore(FLY_PINNED.swap(false, Ordering::Relaxed));
            return;
        }
 // palmline's guard: not in a vehicle, not under noclip.
 // SAFETY: as above.
        let in_car = unsafe { self.native(GET_VEHICLE_PED_IS_IN, &[me[0], me[1], 0]) }
            .is_ok_and(|v| v[0] != 0);
        if in_car || NOCLIP.load(Ordering::Relaxed) {
            restore(FLY_PINNED.swap(false, Ordering::Relaxed));
            return;
        }
        if !FLY_PINNED.swap(true, Ordering::Relaxed) {
 // SAFETY: as above; the sticky pin, once per flight.
            let _ = unsafe { self.native(SET_PED_GRAVITY, &[me[0], me[1], 0]) };
 // SAFETY: as above.
            let _ = unsafe { self.native(SET_PED_CAN_RAGDOLL, &[me[0], me[1], 0]) };
        }
 // SAFETY: as above; the camera rotation is a vector.
        let Ok(rot) = (unsafe { self.native(GET_GAMEPLAY_CAM_ROT, &[2]) }) else {
            return;
        };
        let rotation = [rot[0] as u32, (rot[0] >> 32) as u32, rot[1] as u32].map(f32::from_bits);
        if !rotation.iter().all(|c| c.is_finite()) {
            return;
        }
        let key = |vk: i32| -> f32 {
 // SAFETY: a Win32 call with no safety requirements.
            if unsafe { windows_sys::Win32::UI::Input::KeyboardAndMouse::GetAsyncKeyState(vk) }
                as u16
                & 0x8000
                != 0
            {
                1.0
            } else {
                0.0
            }
        };
        let (pitch, _, yaw) = (
            rotation[0].to_radians(),
            rotation[1].to_radians(),
            rotation[2].to_radians(),
        );
        let (fwd, right, up) = (
            key(0x57) - key(0x53),
            key(0x44) - key(0x41),
            key(0x20) - key(0x11),
        );
        let speed = f32::from_bits(FLY_SPEED.load(Ordering::Relaxed) as u32)
            * if key(0x10) != 0.0 { 3.0 } else { 1.0 };
        let f3 = [
            yaw.sin() * pitch.cos(),
            yaw.cos() * pitch.cos(),
            pitch.sin(),
        ];
        let r3 = [yaw.cos(), -yaw.sin(), 0.0];
        let v: [f32; 3] = std::array::from_fn(|i| {
            speed * (f3[i] * fwd + r3[i] * right + if i == 2 { up } else { 0.0 })
        });
        if fwd != 0.0 {
 // SAFETY: as above; palmline faces the flight.
            let _ = unsafe {
                self.native(
                    SET_ENTITY_HEADING,
                    &[me[0], me[1], u64::from(yaw.to_degrees().to_bits())],
                )
            };
        }
 // palmline's vector packing: x/y in the low slot, z in the high.
        let xy = u64::from(v[0].to_bits()) | (u64::from(v[1].to_bits()) << 32);
 // SAFETY: as above; the velocity is a vector.
        let _ = unsafe {
            self.native(
                SET_ENTITY_VELOCITY,
                &[me[0], me[1], xy, u64::from(v[2].to_bits())],
            )
        };
    }

 /// palmline's spawn retirement, the spawn flow's own two-step:
 /// the delete native guesses first, the drop under the map when
 /// no guess is bound. True when the vehicle is as good as gone.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn retire_spawn(&self, veh: [u64; 2]) -> bool {
 // SAFETY: forwarded from this method's contract.
        let alive = unsafe { self.native(DOES_ENTITY_EXIST, &[veh[0], veh[1]]) }
            .is_ok_and(|r| r[0] & 0xff != 0);
        if !alive {
            return true;
        }
        for &hash in &DELETE_ENTITY {
            if self.natives.find(hash).is_none() {
                continue;
            }
 // SAFETY: as above; a delete guess takes the two slots.
            if unsafe { self.native(hash, &[veh[0], veh[1]]) }.is_ok() {
                return true;
            }
        }
 // SAFETY: as above; the drop retires it where the delete does
 // not reach.
        let Some(pos) = unsafe { self.native(GET_ENTITY_COORDS, &[veh[0], veh[1], 1]) }.ok() else {
            return false;
        };
        let xb = pos[0] as u32;
        let yb = (pos[0] >> 32) as u32;
        let zf = f32::from_bits(pos[1] as u32) - 500.0;
        let place = [
            u64::from(xb) | (u64::from(yb) << 32),
            u64::from(zf.to_bits()),
        ];
 // SAFETY: as above.
        let _ = unsafe {
            self.native(
                SET_ENTITY_COORDS,
                &[veh[0], veh[1], place[0], place[1], 0, 0, 0, 1, 0],
            )
        };
        true
    }

 /// palmline's continuous car care: the fix on a slow cadence, the
 /// clean every frame — both on the car the player is using.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn car_care_tick(&self, frame: u64) {
 // SAFETY: forwarded from this method's contract.
        let me = match unsafe { self.native(PLAYER_PED_ID, &[]) } {
            Ok(me) if me[0] != 0 => me,
            _ => return,
        };
 // SAFETY: as above; the reference is two slots.
        let car = match unsafe { self.native(GET_VEHICLE_PED_IS_USING, &[me[0], me[1]]) } {
            Ok(v) if v[0] != 0 => v,
            _ => return,
        };
        let god = FLAGS_ON
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .contains("vehicle.god");
        if (CAR_FIX_ON.load(Ordering::Relaxed) || god) && frame.is_multiple_of(60) {
 // SAFETY: as above; palmline's repair, once a second.
            let _ = unsafe { self.native(SET_VEHICLE_FIXED, &[car[0], car[1]]) };
        }
        if god && frame.is_multiple_of(60) {
 // Indestructible means showroom condition: the damage
 // switch alone left the engine's life falling and the body
 // denting, and a vehicle entered after the toggle never got
 // the invincible marks. Once a second, all of it back.
            for (hash, hp) in [
                (SET_VEHICLE_ENGINE_HEALTH, F1000),
                (SET_VEHICLE_BODY_HEALTH, F1000),
                (SET_VEHICLE_PETROL_TANK_HEALTH, F1000),
            ] {
 // SAFETY: as above; a float health.
                let _ = unsafe { self.native(hash, &[car[0], car[1], hp]) };
            }
            for (hash, arg) in [
                (SET_ENTITY_INVINCIBLE, 1u64),
                (SET_VEHICLE_ENGINE_CAN_DEGRADE, 0),
                (SET_VEHICLE_PARTS_DAMAGE_ENABLED, 0),
                (SET_DISABLE_VEHICLE_PETROL_TANK_DAMAGE, 1),
            ] {
 // SAFETY: as above; each takes the vehicle's slots then its own.
                let _ = unsafe { self.native(hash, &[car[0], car[1], arg]) };
            }
        }
        if CAR_CLEAN_ON.load(Ordering::Relaxed) || god {
 // SAFETY: as above; palmline's sticky clean.
            let _ = unsafe { self.native(RESET_ALL_VEHICLE_DIRT, &[car[0], car[1]]) };
 // SAFETY: as above.
            let _ = unsafe { self.native(REMOVE_DECALS_FROM_VEHICLE, &[car[0], car[1]]) };
            for id in [
                SET_VEHICLE_DIRT_LEVEL,
                SET_VEHICLE_MUD_LEVEL,
                SET_INTERIOR_DIRT_LEVEL,
                SET_VEHICLE_WET_LEVEL,
            ] {
 // SAFETY: as above; the level natives take the float bits.
                let _ = unsafe { self.native(id, &[car[0], car[1], F0]) };
            }
        }
    }

 /// palmline's scriptspawn machine, once a frame while jobs wait:
 /// the submits and the polls themselves run inside the title's
 /// script threads (posted with [`scriptthread::post`]) — this only
 /// collects their answers and configures the landed peds.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn spawn_poll(&self, frame: u64) {
        use std::sync::mpsc::TryRecvError;
        let mut jobs = SPAWN_JOBS.lock().unwrap_or_else(|e| e.into_inner());
        if jobs.is_empty() {
            return;
        }
        let mut keep = Vec::new();
        for job in std::mem::take(&mut *jobs) {
            let PedSpawnJob {
                state,
                kind,
                model,
                restore,
                frame0,
            } = job;
            if frame.wrapping_sub(frame0) > 300 {
                log("scriptspawn: a ped spawn timed out (300 frames)");
                if restore {
                    retry_saved_body(frame);
                }
                continue;
            }
            match state {
                SpawnState::Submitting(rx) => match rx.try_recv() {
                    Ok(Ok((holder, thread))) => {
                        keep.push(PedSpawnJob {
                            state: SpawnState::Polling {
                                holder,
                                thread,
                                waiting: None,
                            },
                            kind,
                            model,
                            restore,
                            frame0,
                        });
                    }
                    Ok(Err(e)) => {
                        log(&format!("scriptspawn: {e}"));
                        if restore {
                            retry_saved_body(frame);
                        }
                    }
                    Err(TryRecvError::Empty) => {
                        keep.push(PedSpawnJob {
                            state: SpawnState::Submitting(rx),
                            kind,
                            model,
                            restore,
                            frame0,
                        });
                    }
                    Err(TryRecvError::Disconnected) => {
                        log("scriptspawn: a submit never answered");
                        if restore {
                            retry_saved_body(frame);
                        }
                    }
                },
                SpawnState::Polling {
                    holder,
                    thread,
                    waiting,
                } => {
                    let mut waiting = waiting;
                    let mut landed = None;
                    let mut lost = false;
                    if let Some(rx) = &waiting {
                        match rx.try_recv() {
                            Ok(PollAnswer::Done(err, ped)) => landed = Some((err, ped)),
                            Ok(PollAnswer::NotYet) => waiting = None,
                            Err(TryRecvError::Empty) => {}
                            Err(TryRecvError::Disconnected) => {
                                waiting = None;
                                lost = true;
                            }
                        }
                    }
                    if let Some((err, ped)) = landed {
                        if err != 0 || ped[0] == 0 {
                            log(&format!(
                                "scriptspawn: the title refused the ped (error {err:#x})"
                            ));
                            if restore {
                                retry_saved_body(frame);
                            }
                        } else {
                            log(&format!("scriptspawn: ped {ped:x?} is in the world"));
                            match kind {
                                1 => {
 // SAFETY: forwarded from this method's contract.
                                    unsafe { self.setup_guard(ped) };
                                    GUARDS_LIST
                                        .lock()
                                        .unwrap_or_else(|e| e.into_inner())
                                        .push(ped);
                                }
                                3 => {
 // SAFETY: as above.
                                    unsafe { self.setup_enemy(ped) };
                                }
                                4 => {
 // The saved body: the player goes in, the
 // protagonist kept for Back to yourself.
 // SAFETY: as above.
                                    let me = unsafe { self.native(PLAYER_PED_ID, &[]) }
                                        .ok()
                                        .filter(|m| m[0] != 0);
 // SAFETY: as above.
                                    if let Some(me) = me
                                        && unsafe { self.swap_guard() }.is_ok()
                                        && unsafe { self.become_ped([me[0], me[1]], ped) }
                                    {
                                        let mut orig =
                                            SWAP_ORIGINAL.lock().unwrap_or_else(|e| e.into_inner());
                                        if orig.is_none() {
                                            *orig = Some([me[0], me[1]]);
                                        }
                                        save_body(Some(model));
                                        log("scriptspawn: the saved body is taken");
                                    } else {
 // This ped was created only for the failed
 // character switch; retire it before retrying.
                                        let _ = unsafe {
                                            self.native(
                                                SET_ENTITY_AS_MISSION_ENTITY,
                                                &[ped[0], ped[1], 1, 1],
                                            )
                                        };
                                        let mut failed = ped;
                                        let _ = unsafe {
                                            self.native(
                                                DELETE_PED,
                                                &[std::ptr::from_mut(&mut failed).cast::<u8>()
                                                    as usize
                                                    as u64],
                                            )
                                        };
                                        log(
                                            "scriptspawn: the saved body landed, the switch did not happen",
                                        );
                                        if restore {
                                            retry_saved_body(frame);
                                        }
                                    }
                                }
                                _ => {
 // SAFETY: as above.
                                    unsafe { self.setup_plain(ped) };
                                }
                            }
                        }
                        continue;
                    }
                    if lost {
                        log("scriptspawn: a poll never answered");
                        if restore {
                            retry_saved_body(frame);
                        }
                        continue;
                    }
                    if waiting.is_none() {
 // palmline's poll, posted to the owning thread:
 // a done task (status 5) gives up its entity
 // after the pin is released in there.
                        let (tx, rx) = std::sync::mpsc::channel();
                        scriptthread::post(Want::Thread(thread), move |ctx| {
                            let answer = (|| {
                                let block = ctx.script_block()?;
                                let at = resolve_task(block, holder[0] as u32)?;
                                let q = mem::read_vec(at, 0x40)?;
                                if q[0x12] != 5 {
                                    return Some(PollAnswer::NotYet);
                                }
                                let mut h = holder;
 // SAFETY: the title's own unpin at its
 // fixed place, palmline's exact use.
                                let unpin: unsafe extern "win64" fn(*mut u64) = unsafe {
                                    std::mem::transmute(ctx.base() + TASK_UNPIN_RVA as usize)
                                };
 // SAFETY: as above.
                                unsafe { unpin(h.as_mut_ptr()) };
                                let err =
                                    u64::from_le_bytes(q[0x20..0x28].try_into().unwrap_or([0; 8]));
                                let ped = [
                                    u64::from_le_bytes(q[0x28..0x30].try_into().unwrap_or([0; 8])),
                                    u64::from_le_bytes(q[0x30..0x38].try_into().unwrap_or([0; 8])),
                                ];
                                Some(PollAnswer::Done(err, ped))
                            })()
                            .unwrap_or(PollAnswer::NotYet);
                            let _ = tx.send(answer);
                        });
                        waiting = Some(rx);
                    }
                    keep.push(PedSpawnJob {
                        state: SpawnState::Polling {
                            holder,
                            thread,
                            waiting,
                        },
                        kind,
                        model,
                        restore,
                        frame0,
                    });
                }
            }
        }
        *jobs = keep;
    }

 /// palmline's ped creation, posted to a script thread whose
 /// program owns the ped task type: the token walk, the create
 /// command, the pin — nothing of it answers on the main thread,
 /// so nothing of it runs here. The job's channel lands in
 /// [`SPAWN_JOBS`] for the poll.
    fn post_ped_spawn(model: u64, i: usize, p: [f32; 3], frame: u64, kind: u8, restore: bool) {
        let (tx, rx) = std::sync::mpsc::channel();
        scriptthread::post(Want::OwnsType(PED_TASK), move |ctx| {
            let result = (|| {
                let block = ctx
                    .script_block()
                    .ok_or("no script block in the owning thread".to_string())?;
                let prog =
                    script_program(block).ok_or("the script program did not answer".to_string())?;
                let token = task_token(prog, PED_TASK)
                    .ok_or("no ped task type in this script program".to_string())?;
 // palmline's golden-angle ring around the player, the
 // ground probed at the spot so the ped does not land
 // under a slope or a not-yet-streamed floor.
                let a = i as f32 * 2.399_963;
                let r = 3.0 + (i as f32).sqrt();
                let (x, y) = (p[0] + r * a.cos(), p[1] + r * a.sin());
                let heading = a.to_degrees() + 90.0;
                let xy = u64::from(x.to_bits()) | (u64::from(y.to_bits()) << 32);
                let mut ground = [0u64; 2];
                let mut normal = [0u64; 2];
                let hit = ctx.native(
                    GET_GROUND_Z_AND_NORMAL,
                    &[
                        xy,
                        u64::from(3000.0f32.to_bits()),
                        std::ptr::from_mut(&mut ground).cast::<u8>() as usize as u64,
                        normal.as_mut_ptr() as u64,
                    ],
                );
                let gz = f32::from_bits(ground[1] as u32);
                let z = if hit.is_some() && gz.is_finite() && gz.abs() > 0.01 && gz.abs() < 1.0e5 {
                    gz + 1.0
                } else {
                    p[2] + 1.0
                };
 // palmline's exact cell list.
                let cells = [
                    model,
                    xy,
                    u64::from(z.to_bits()),
                    u64::from(heading.to_bits()),
                    0,
                    1,
                    0,
                    0,
                    0,
                    1,
                    0,
                    0,
                    u64::from(token),
                ];
                let ret = ctx
                    .native(CREATE_PED, &cells)
                    .ok_or("the create command is not bound here".to_string())?;
                let task = ret[0] as usize;
                if task == 0 || mem::read_u64(task).is_none() {
                    return Err("the create command gave no task".to_string());
                }
                let mut holder = [0u64; 4];
 // SAFETY: the title's own pin at its fixed place,
 // palmline's exact use; the holder outlives the call.
                let pin: unsafe extern "win64" fn(*mut u64, u64) =
                    unsafe { std::mem::transmute(ctx.base() + TASK_PIN_RVA as usize) };
 // SAFETY: as above.
                unsafe { pin(holder.as_mut_ptr(), task as u64) };
                if holder[0] as u32 == 0 {
                    return Err("could not hold the task".to_string());
                }
                let thread = ctx
                    .native(GET_ID_OF_THIS_THREAD, &[])
                    .map(|r| r[0] as u32)
                    .unwrap_or(0);
                Ok((holder, thread))
            })();
            let _ = tx.send(result);
        });
        SPAWN_JOBS
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(PedSpawnJob {
                state: SpawnState::Submitting(rx),
                kind,
                model,
                restore,
                frame0: frame,
            });
    }

 /// palmline's copy-nearest: the closest ped's model key, read from
 /// its memory (the model is at the entity's +0x20, key at +0x60).
    fn nearest_ped_model(&self) -> Option<u64> {
        let ped_ptr = mem::read_u64(self.base + LOCAL_PED_RVA).filter(|&p| p > 0x10000)? as usize;
        let at = self.entity_pos(ped_ptr)?;
        let (storage, stride, slots_addr, capacity) = self.pool_at(PED_POOL_RVA)?;
        let slots = self.pool_slots(capacity, slots_addr)?;
        let mut best: Option<(f32, u64)> = None;
        for (i, &slot) in slots.iter().enumerate() {
            if (slot & 0x1FFFF) != 0x1FFFF {
                continue;
            }
            let entity = storage + i * stride as usize;
            if entity == ped_ptr {
                continue;
            }
            let Some(pos) = self.entity_pos(entity) else {
                continue;
            };
            let d = (pos[0] - at[0]).hypot(pos[1] - at[1]);
            if d >= 60.0 || best.is_some_and(|(bd, _)| d >= bd) {
                continue;
            }
 // palmline's exact chain: the model pointer at +0x20, the
 // key at its +0x60.
            let Some(m) = mem::read_u64(entity + 0x20).filter(|&v| v > 0x10000) else {
                continue;
            };
            let Some(key) = mem::read_u64(m as usize + 0x60).filter(|&k| k != 0) else {
                continue;
            };
            best = Some((d, key));
        }
        best.map(|(_, k)| k)
    }

 /// palmline's plain spawn: the ped stands its ground (kept on
 /// task), a cop is armed — then let go, the world's own.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn setup_plain(&self, ped: [u64; 2]) {
 // SAFETY: forwarded from this method's contract.
        let _ = unsafe { self.native(0x09FD_360B_8BF3_4B0C, &[ped[0], ped[1], 1]) };
 // SAFETY: as above.
        let _ = unsafe { self.native(TASK_STAND_STILL, &[ped[0], ped[1], 0xffff_ffff]) };
 // SAFETY: as above.
        let _ = unsafe { self.native(0xF043_FD10_68E2_C789, &[ped[0], ped[1], 1]) };
        let mut gone = ped;
 // SAFETY: as above; the native takes the guid by pointer.
        let _ = unsafe {
            self.native(
                0xC9AB_631C_DA6A_22BD,
                &[std::ptr::from_mut(&mut gone).cast::<u8>() as usize as u64],
            )
        };
    }

 /// palmline's enemy: the assault loadout, then combat against the
 /// player — the arena improvised.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn setup_enemy(&self, ped: [u64; 2]) {
        let h = |s: &str| u64::from(joaat(s));
 // SAFETY: forwarded from this method's contract.
        let me = unsafe { self.native(PLAYER_PED_ID, &[]) }.map_or([0, 0], |r| [r[0], r[1]]);
 // SAFETY: as above.
        let _ = unsafe { self.native(0x09FD_360B_8BF3_4B0C, &[ped[0], ped[1], 1]) };
 // SAFETY: as above.
        let _ = unsafe {
            self.native(
                GIVE_WEAPON_COLLECTION,
                &[
                    ped[0],
                    ped[1],
                    h("lo_mission_default_assault"),
                    h("loadout"),
                ],
            )
        };
 // palmline's keep-task so the fight survives the spawn.
 // SAFETY: as above.
        let _ = unsafe {
            self.native(
                TASK_COMBAT_PED,
                &[ped[0], ped[1], me[0], me[1], 0, 0, 0xffff_ffff, 0],
            )
        };
 // SAFETY: as above.
        let _ = unsafe { self.native(0xF043_FD10_68E2_C789, &[ped[0], ped[1], 1]) };
        let mut gone = ped;
 // SAFETY: as above; the native takes the guid by pointer.
        let _ = unsafe {
            self.native(
                0xC9AB_631C_DA6A_22BD,
                &[std::ptr::from_mut(&mut gone).cast::<u8>() as usize as u64],
            )
        };
    }

 /// palmline's bodyguard configuration, exact: mission entity, the
 /// combat and accuracy strings, the player's own group joined —
 /// the group is what makes them follow, on foot and into cars —
 /// then armed with the assault loadout and let go.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn setup_guard(&self, ped: [u64; 2]) {
 // SAFETY: forwarded from this method's contract.
        let me = unsafe { self.native(PLAYER_PED_ID, &[]) }.map_or([0, 0], |r| [r[0], r[1]]);
        let e = |id: u64, rest: &[u64]| {
            let mut c = vec![ped[0], ped[1]];
            c.extend_from_slice(rest);
 // SAFETY: as above.
            let _ = unsafe { self.native(id, &c) };
        };
        let h = |s: &str| u64::from(joaat(s));
        let f = |x: f32| u64::from(x.to_bits());
 // palmline's unfreeze first: no waiting on the collision.
        e(0x09FD_360B_8BF3_4B0C, &[1]);
        e(0xF7D1_A791_23E6_3D77, &[1, 1]);
        e(0x3AF3_ADE1_3DC2_D490, &[0]);
        e(0xF06F_2889_9500_4337, &[0]);
        e(0x9BA0_14F6_206A_6627, &[4]);
        e(0x9B68_CBAF_97FB_C591, &[h("militaryaccuracy")]);
        e(0x6590_6998_C42C_E8FF, &[h("aggressive")]);
        e(0xC94D_0257_389D_D3F2, &[2]);
        e(0x6DD4_FCE4_5896_28AC, &[0, 0]);
        e(0xEE48_4EF5_2885_1B79, &[f(2.0)]);
        e(0x7D62_226D_37F5_8B53, &[h("rel_player_ally")]);
 // palmline's combat attributes: can use cover, not defensive.
        e(0xF86A_1FE6_6088_6B8C, &[7, 1]);
        e(0xF86A_1FE6_6088_6B8C, &[8, 0]);
        e(0x9268_240B_6075_56B2, &[0]);
        e(0x7407_071E_2640_1238, &[0]);
        for seg in 0..4u64 {
            e(0xEA8C_9C6A_E5A5_C392, &[seg, 1]);
        }
 // SAFETY: as above; the see-through-walls link to the player.
        let _ =
            unsafe { self.native(0xC753_288C_9B02_4633, &[me[0], me[1], ped[0], ped[1], 1, 0]) };
        e(0x5002_B783_FE5F_3AED, &[0xE0D2_835F]);
 // SAFETY: as above; the player's group index.
        let group = unsafe { self.native(0x4B18_598A_0E9D_1ECC, &[me[0], me[1]]) }
            .map_or([0, 0], |r| [r[0], r[1]]);
 // SAFETY: as above.
        let _ = unsafe { self.native(0x4E6F_915D_5756_A313, &[group[0], group[1], 1]) };
        e(0x4C0D_B9B8_D1D0_BDBF, &[group[0], group[1], 1]);
        e(0xBF11_3FA5_B6CE_F325, &[1]);
 // palmline's relationships: the player's allies hate the
 // player's enemies, both ways.
        for enemy in ["rel_player_enemy", "hates_player"] {
 // SAFETY: as above.
            let _ =
                unsafe { self.native(0xC8A5_C852_40DA_1476, &[5, h("rel_player_ally"), h(enemy)]) };
 // SAFETY: as above.
            let _ =
                unsafe { self.native(0xC8A5_C852_40DA_1476, &[5, h(enemy), h("rel_player_ally")]) };
        }
 // The armament: the assault loadout, the best weapon drawn.
 // SAFETY: as above.
        let _ = unsafe {
            self.native(
                GIVE_WEAPON_COLLECTION,
                &[
                    ped[0],
                    ped[1],
                    h("lo_mission_default_assault"),
                    h("loadout"),
                ],
            )
        };
 // SAFETY: as above.
        if let Some(w) = unsafe { self.native(0x7477_751D_7B7C_1671, &[ped[0], ped[1], 0, 1]) }
            .ok()
            .map(|r| r[0] & 0xffff_ffff)
            .filter(|&w| w != 0)
        {
 // SAFETY: as above.
            let _ =
                unsafe { self.native(0xAB68_83F3_5209_6D4D, &[ped[0], ped[1], w, 1, 0, 0, 0, 4]) };
        }
 // palmline's let-go: the ped is the world's now, the title
 // cleans it up when it is far.
        let mut gone = ped;
 // SAFETY: as above; the native takes the guid by pointer.
        let _ = unsafe {
            self.native(
                0xC9AB_631C_DA6A_22BD,
                &[std::ptr::from_mut(&mut gone).cast::<u8>() as usize as u64],
            )
        };
    }

 /// palmline's riot: every couple of seconds the people within 40 m
 /// — never the player, never a mission entity — are armed and set
 /// on each other, a dozen new rioters a pass; off, the turned ones
 /// are calmed. Chaos without a spawn: the crowd is the city's own.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn riot_tick(&self, frame: u64) {
        let on = RIOT_ON.load(Ordering::Relaxed);
        if !on {
 // The calm-down: palmline clears the combat task of every
 // ped it turned, once, when the toggle goes off.
            let calm = std::mem::take(&mut *RIOTERS.lock().unwrap_or_else(|e| e.into_inner()));
            for p in calm {
 // SAFETY: forwarded from this method's contract.
                if unsafe { self.native(DOES_ENTITY_EXIST, &[p[0], p[1]]) }
                    .is_ok_and(|r| r[0] & 0xff != 0)
                {
 // SAFETY: as above.
                    let _ = unsafe { self.native(CLEAR_PED_TASKS, &[p[0], p[1], 1, 0]) };
 // SAFETY: as above.
                    let _ = unsafe { self.native(SET_PED_KEEP_TASK, &[p[0], p[1], 0]) };
                }
            }
            return;
        }
        let Some(ped_ptr) = mem::read_u64(self.base + LOCAL_PED_RVA).filter(|&p| p > 0x10000)
        else {
            return;
        };
        let Some(at) = self.entity_pos(ped_ptr as usize) else {
            return;
        };
        let Some((storage, stride, slots_addr, capacity)) = self.pool_at(PED_POOL_RVA) else {
            return;
        };
        let Some(slots) = self.pool_slots(capacity, slots_addr) else {
            return;
        };
 // SAFETY: forwarded from this method's contract.
        let me = unsafe { self.native(PLAYER_PED_ID, &[]) }
            .ok()
            .filter(|r| r[0] != 0);
        let Some(me) = me else { return };
        let yes = |hash: u64, args: &[u64]| -> bool {
 // SAFETY: as above.
            unsafe { self.native(hash, args) }.is_ok_and(|r| r[0] & 0xff != 0)
        };
 // palmline's filter: exists, alive, human, not a player, within
 // 40 m, not a mission entity — the crowd.
        let mut crowd: Vec<[u64; 2]> = Vec::new();
        for (i, &slot) in slots.iter().enumerate() {
            if crowd.len() >= 64 {
                break;
            }
            if (slot & 0x1FFFF) != 0x1FFFF {
                continue;
            }
            let entity = storage + i * stride as usize;
            if entity == ped_ptr as usize {
                continue;
            }
            let Some(pos) = self.entity_pos(entity) else {
                continue;
            };
            if (pos[0] - at[0]).hypot(pos[1] - at[1]) >= 40.0 {
                continue;
            }
            let h = unsafe { self.entity_guid(entity) };
            if h[0] == 0 || [h[0], h[1]] == [me[0], me[1]] {
                continue;
            }
            if !yes(DOES_ENTITY_EXIST, &[h[0], h[1]])
                || yes(IS_PED_DEAD_OR_DYING, &[h[0], h[1], 1])
                || !yes(IS_PED_HUMAN, &[h[0], h[1]])
                || yes(IS_PED_A_PLAYER, &[h[0], h[1]])
                || yes(IS_ENTITY_A_MISSION_ENTITY, &[h[0], h[1]])
            {
                continue;
            }
            crowd.push(h);
        }
        if crowd.len() < 2 {
            return;
        }
 // palmline's pairing: each new rioter fights another of the
 // crowd, picked away from itself; a dozen new ones a pass.
        let old: Vec<[u64; 2]> = RIOTERS.lock().unwrap_or_else(|e| e.into_inner()).clone();
        let turn = frame as usize;
        let mut made = Vec::new();
        for (i, &h) in crowd
            .iter()
            .enumerate()
            .filter(|(_, h)| !old.contains(h))
            .take(12)
        {
            let t = crowd[(i + 1 + turn % (crowd.len() - 1)) % crowd.len()];
            let (lo, loadout) = (u64::from(joaat("lo_criminal")), u64::from(joaat("loadout")));
 // SAFETY: as above; palmline's exact armament and task.
            let _ = unsafe { self.native(GIVE_WEAPON_COLLECTION, &[h[0], h[1], lo, loadout]) };
 // SAFETY: as above.
            let _ = unsafe {
                self.native(
                    TASK_COMBAT_PED,
                    &[h[0], h[1], t[0], t[1], 0, 0, 0xffff_ffff, 0],
                )
            };
 // SAFETY: as above.
            let _ = unsafe { self.native(SET_PED_KEEP_TASK, &[h[0], h[1], 1]) };
            made.push(h);
        }
        if !made.is_empty() {
            let mut all = RIOTERS.lock().unwrap_or_else(|e| e.into_inner());
            all.extend(made);
 // palmline's cap: 200 tracked, the oldest forgotten.
            let extra = all.len().saturating_sub(200);
            all.drain(..extra);
        }
    }

 /// palmline's body-switch guards: no switch while one goes on, in
 /// a cutscene, on a mission's GPS route or in a car.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn swap_guard(&self) -> Result<(), String> {
        let yes = |hash: u64, args: &[u64]| -> bool {
 // SAFETY: forwarded from this function's contract.
            unsafe { self.native(hash, args) }.is_ok_and(|r| r[0] & 0xff != 0)
        };
        if yes(IS_PLAYER_SWITCH_IN_PROGRESS, &[]) || yes(CHARACTER_IS_SWITCHING, &[]) {
            return Err("a switch is already going on".into());
        }
        if yes(IS_CUTSCENE_PLAYING, &[]) || yes(IS_SCREEN_FADED_OUT, &[]) {
            return Err("not during a cutscene".into());
        }
 // palmline's mission slots: a route in one is a mission going on.
        if [1u64, 2, 3]
            .iter()
            .any(|&s| yes(HAS_ROUTE_IN_GPS_SLOT, &[s]))
        {
            return Err("not during a mission".into());
        }
 // SAFETY: as above.
        let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
        if me[0] != 0 {
 // SAFETY: as above.
            if unsafe { self.native(GET_VEHICLE_PED_IS_USING, &[me[0], me[1], 0]) }
                .is_ok_and(|r| r[0] != 0)
            {
                return Err("get out of the car first".into());
            }
        }
        Ok(())
    }

 /// palmline's become: the target stepped aside of the player, then
 /// the title's own player-to-ped switch; true when the ped answers
 /// as the player afterwards.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
 /// palmline's swap.rs busy(): every state in which a body change
 /// corrupts the title. In a vehicle is the crash the user hit —
 /// CHANGE_PLAYER_TO_PED while seated tears the possession state.
    unsafe fn swap_busy(&self, me: [u64; 2]) -> Option<&'static str> {
        let yes = |id: u64, args: &[u64]| {
 // SAFETY: forwarded from the caller's contract.
            unsafe { self.native(id, args) }.is_ok_and(|r| r[0] & 0xff != 0)
        };
        if yes(IS_PLAYER_SWITCH_IN_PROGRESS, &[]) || yes(CHARACTER_IS_SWITCHING, &[]) {
            return Some("a switch is already going on");
        }
        if yes(IS_CUTSCENE_PLAYING, &[]) || yes(IS_SCREEN_FADED_OUT, &[]) {
            return Some("not during a cutscene");
        }
 // SAFETY: as above; a nonzero first slot is a live vehicle.
        let in_car = unsafe { self.native(GET_VEHICLE_PED_IS_USING, &[me[0], me[1], 0]) }
            .is_ok_and(|r| r[0] != 0);
        if in_car {
            return Some("get out of the car first");
        }
        None
    }

    unsafe fn become_ped(&self, me: [u64; 2], p: [u64; 2]) -> bool {
 // SAFETY: same contract as the body below.
        if unsafe { self.swap_busy(me) }.is_some() {
            return false;
        }
 // palmline's side step: 1.5 m off the player's own position,
 // packed as the title's Vector3 slots are.
        let side_xy = u64::from(1.5f32.to_bits());
 // SAFETY: forwarded from this function's contract.
        if let Ok(w) = unsafe {
            self.native(
                GET_OFFSET_FROM_ENTITY_IN_WORLD_COORDS,
                &[me[0], me[1], side_xy, 0],
            )
        } {
 // SAFETY: as above; palmline's exact slot list.
            let _ = unsafe {
                self.native(
                    SET_ENTITY_COORDS,
                    &[
                        p[0],
                        p[1],
                        w[0],
                        w[1],
                        0,
                        1,
                        1,
                        0,
                        u64::from((-1.0f32).to_bits()),
                    ],
                )
            };
        }
 // menyoo's carry-over: the inventory leaves with the player.
 // Every catalogued weapon the departing body holds is queued
 // for the new one; the tick hands them over one by one.
        let owned: Vec<u32> = WEAPONS
            .iter()
            .filter(|&&(h, _, _)| unsafe { self.owns_weapon(me, h) })
            .map(|&(h, _, _)| h)
            .collect();
        *WEAPON_CARRY.lock().unwrap_or_else(|e| e.into_inner()) = owned;
 // SAFETY: as above; GET_PLAYER_INDEX takes no arguments.
        let player = unsafe { self.native(GET_PLAYER_INDEX, &[]) }.map_or(0, |r| r[0]);
 // SAFETY: as above.
        let _ = unsafe { self.native(CHANGE_PLAYER_TO_PED, &[player, p[0], p[1], 0, 0, 0]) };
 // SAFETY: as above.
        let ok = unsafe { self.native(PLAYER_PED_ID, &[]) }.is_ok_and(|r| [r[0], r[1]] == p);
        if ok {
 // The body just left kept the player's friendship — it
 // followed its old owner around like a bodyguard. Back to
 // plain-NPC life palmline-style: tasks cleared, blocking
 // off, the civilian relationship group and a wander.
 // A departed body whose model is Jason or Lucia is a
 // catalogue clone: left wandering it would stand there as a
 // double of the player's own lead. Clones are deleted —
 // but never the ORIGINAL body, which Back to yourself
 // still needs. Other bodies wander off as plain NPCs.
            let original = *SWAP_ORIGINAL.lock().unwrap_or_else(|e| e.into_inner());
            let clone = CURRENT_BODY_KEY
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .is_some_and(|k| is_protagonist_model(k))
                && original != Some(me);
            let v = u64::from(40000.0f32.to_bits());
 // SAFETY: as above; each takes the ped's two slots first.
            unsafe {
                if clone {
                    let _ = self.native(CLEAR_PED_TASKS, &[me[0], me[1], 1, 0]);
                    let _ = self.native(SET_ENTITY_AS_MISSION_ENTITY, &[me[0], me[1], 1, 1]);
                    let mut e = me;
                    let _ = self.native(
                        DELETE_PED,
                        &[std::ptr::from_mut(&mut e).cast::<u8>() as usize as u64],
                    );
                } else {
                    let _ = self.native(CLEAR_PED_TASKS, &[me[0], me[1], 1, 0]);
                    let _ = self.native(SET_BLOCKING_OF_NON_TEMPORARY_EVENTS, &[me[0], me[1], 0]);
                    let _ = self.native(SET_PED_RELATIONSHIP_GROUP_HASH, &[me[0], me[1], REL_CIVILIAN]);
                    let _ = self.native(TASK_WANDER_STANDARD, &[me[0], me[1], v, 0]);
                    let _ = self.native(SET_PED_KEEP_TASK, &[me[0], me[1], 1]);
                }
            }
        }
        ok
    }

 /// palmline's super strength: the melee target whose health drops
 /// to the player's damage is ragdolled away at 18 m/s and up at 7.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn strength_tick(&self) {
 // SAFETY: forwarded from this method's contract.
        let Ok(me) = (unsafe { self.native(PLAYER_PED_ID, &[]) }) else {
            return;
        };
        if me[0] == 0 {
            return;
        }
 // SAFETY: as above; the ped's melee lock-on target.
        let Some(t) = unsafe { self.native(GET_MELEE_TARGET_FOR_PED, &[me[0], me[1]]) }
            .ok()
            .map(|r| [r[0], r[1]])
            .filter(|t| t[0] != 0)
        else {
            return;
        };
 // SAFETY: as above.
        let hp =
            unsafe { self.native(GET_ENTITY_HEALTH, &[t[0], t[1]]) }.map_or(0, |r| r[0] as u32);
        let hit = {
            let mut s = STRUCK.lock().unwrap_or_else(|e| e.into_inner());
            let hit = s.0 == t && hp < s.1;
            *s = (t, hp);
            hit
        };
 // SAFETY: as above.
        if !hit
            || !unsafe {
                self.native(
                    HAS_ENTITY_BEEN_DAMAGED_BY_ENTITY,
                    &[t[0], t[1], me[0], me[1], 1, 1],
                )
            }
            .is_ok_and(|r| r[0] & 0xff != 0)
        {
            return;
        }
 // The push's direction: from the player to the target in the
 // plane, palmline's packing (x and y share a slot).
 // SAFETY: as above.
        let coords = |h: [u64; 2]| unsafe { self.native(GET_ENTITY_COORDS, &[h[0], h[1], 0]) }.ok();
        let (Some(a), Some(b)) = (coords([me[0], me[1]]), coords(t)) else {
            return;
        };
        let (dx, dy) = (
            f32::from_bits(b[0] as u32) - f32::from_bits(a[0] as u32),
            f32::from_bits((b[0] >> 32) as u32) - f32::from_bits((a[0] >> 32) as u32),
        );
        let n = dx.hypot(dy).max(0.01);
        let (vx, vy, vz) = (dx / n * PUSH, dy / n * PUSH, LIFT);
        let xy = u64::from(vx.to_bits()) | (u64::from(vy.to_bits()) << 32);
        let z = u64::from(vz.to_bits());
        for (hash, args) in [
            (SET_PED_CAN_RAGDOLL, &[t[0], t[1], 1][..]),
            (SET_ENTITY_VELOCITY, &[t[0], t[1], xy, z][..]),
            (
                APPLY_FORCE_TO_ENTITY_CENTER_OF_MASS,
                &[t[0], t[1], 1, xy, z, 0, 0, 1, 0][..],
            ),
        ] {
 // SAFETY: as above.
            let _ = unsafe { self.native(hash, args) };
        }
    }

 /// palmline's ESP scan: the pools' entities in range, projected by
 /// the camera matrix straight from the title's memory (their unpack
 /// and projection math), classified by the title's natives — police
 /// blue, hostile red, dead grey, vehicles amber, the rest white;
 /// the vehicle the player sits in is not drawn. At most 40 of each
 /// pool, nearest slots first.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn esp_scan(&self, mode: usize) -> Vec<EspMark> {
        let mut out: Vec<EspMark> = Vec::new();
 // The camera matrix and fov (palmline's layout: right, forward,
 // up, the packed position, the fov at +0x50), the aspect from
 // the render size.
        let Some(cb) = mem::read_vec(self.base + ESP_CAMERA_RVA, 0x54) else {
            return out;
        };
        let fov = f32::from_le_bytes(cb[0x50..0x54].try_into().unwrap());
        if !(1.0..170.0).contains(&fov) {
            return out;
        }
        let aspect = mem::read_vec(self.base + ESP_RENDER_SIZE_RVA, 8)
            .and_then(|b| {
                let w = i32::from_le_bytes(b[0..4].try_into().ok()?);
                let h = i32::from_le_bytes(b[4..8].try_into().ok()?);
                (w > 0 && h > 0).then(|| w as f32 / h as f32)
            })
            .unwrap_or(16.0 / 9.0);
        let (right, fwd, up) = (f3(&cb, 0), f3(&cb, 0x10), f3(&cb, 0x20));
        let cam_pos = unpack_pos(&cb, 0x30);
        let t = (fov.to_radians() / 2.0).tan();
        let project = |p: [f32; 3]| -> Option<(f32, f32)> {
            let d = sub3(p, cam_pos);
            let depth = dot3(d, fwd);
            (depth > 0.1).then(|| {
                (
                    0.5 + 0.5 * dot3(d, right) / (depth * t * aspect),
                    0.5 - 0.5 * dot3(d, up) / (depth * t),
                )
            })
        };
 // The local ped: its position centres the range; itself never drawn.
        let Some(ped_ptr) = mem::read_u64(self.base + LOCAL_PED_RVA).filter(|&p| p > 0x10000)
        else {
            return out;
        };
        let ped_ptr = ped_ptr as usize;
        let Some(at) = self.entity_pos(ped_ptr) else {
            return out;
        };
 // SAFETY: forwarded from this method's contract.
        let me = unsafe { self.native(PLAYER_PED_ID, &[]) }
            .ok()
            .filter(|r| r[0] != 0);
        let range = ESP_RANGES_M[ESP_RANGE.load(Ordering::Relaxed) % ESP_RANGES_M.len()];
        let r2 = range * range;
        for (rva, vehicle, bit) in [
            (PED_POOL_RVA, false, 1usize),
            (VEHICLE_POOL_RVA, true, 2usize),
        ] {
            if mode & bit == 0 {
                continue;
            }
            let Some((storage, stride, slots_addr, capacity)) = self.pool_at(rva) else {
                continue;
            };
            let Some(slots) = self.pool_slots(capacity, slots_addr) else {
                continue;
            };
            let mut taken = 0usize;
            for (i, &slot) in slots.iter().enumerate() {
                if taken >= 40 || out.len() >= 80 {
                    break;
                }
                if (slot & 0x1FFFF) != 0x1FFFF {
                    continue;
                }
                let entity = storage + i * stride as usize;
                if entity == ped_ptr {
                    continue;
                }
                let Some(pos) = self.entity_pos(entity) else {
                    continue;
                };
                let d = sub3(pos, at);
                let dist2 = dot3(d, d);
                if dist2 > r2 {
                    continue;
                }
 // The archetype and the rotation rows, one read covering
 // +0x20..+0x70; the bounding box is the archetype's.
                let Some(head) = mem::read_vec(entity + 0x20, 0x50) else {
                    continue;
                };
                let arch = u64::from_le_bytes(head[0..8].try_into().unwrap()) as usize;
                if arch < 0x10000 {
                    continue;
                }
                let rows = [f3(&head, 0x20), f3(&head, 0x30), f3(&head, 0x40)];
                let (mut lo, mut hi) = mem::read_vec(arch + 0x30, 0x1c)
                    .map_or(([-0.4, -0.4, -1.0], [0.4, 0.4, 1.0]), |bx| {
                        (f3(&bx, 0), f3(&bx, 0x10))
                    });
                if !(0..3).all(|i| {
                    lo[i].is_finite() && hi[i].is_finite() && lo[i] < hi[i] && hi[i] - lo[i] < 60.0
                }) {
                    (lo, hi) = ([-0.4, -0.4, -1.0], [0.4, 0.4, 1.0]);
                }
                if !vehicle {
                    (lo[0], hi[0], lo[1], hi[1]) = (-0.3, 0.3, -0.25, 0.25);
                }
 // palmline's screen box: the eight corners through the
 // entity's rotation, projected; one behind the camera
 // drops the entity.
                let (mut l, mut tt, mut r, mut b) = (f32::MAX, f32::MAX, f32::MIN, f32::MIN);
                let mut projected = true;
                for k in 0..8 {
                    let o = [
                        if k & 1 == 0 { lo[0] } else { hi[0] },
                        if k & 2 == 0 { lo[1] } else { hi[1] },
                        if k & 4 == 0 { lo[2] } else { hi[2] },
                    ];
                    let p: [f32; 3] = std::array::from_fn(|i| {
                        pos[i] + rows[0][i] * o[0] + rows[1][i] * o[1] + rows[2][i] * o[2]
                    });
                    let Some((x, y)) = project(p) else {
                        projected = false;
                        break;
                    };
                    l = l.min(x);
                    tt = tt.min(y);
                    r = r.max(x);
                    b = b.max(y);
                }
                if !projected || !(r > 0.0 && b > 0.0 && l < 1.0 && tt < 1.0 && r - l < 1.0) {
                    continue;
                }
 // The classification: the entity's guid for the natives,
 // palmline's tags — a vehicle's police and mine, a ped's
 // dead first, then hostile (in combat with the player or
 // hate-level relationship) and cop.
                let h = unsafe { self.entity_guid(entity) };
                let yes = |hash: u64, args: &[u64]| -> bool {
 // SAFETY: forwarded from this method's contract; the
 // natives take the entity references they read.
                    unsafe { self.native(hash, args) }.is_ok_and(|r| r[0] & 0xff != 0)
                };
                let mut tag = 0u8;
                let mut mine = false;
                if let Some(me) = me {
                    if vehicle {
                        if yes(IS_LAW_ENFORCEMENT_VEHICLE, &[h[0], h[1]]) {
                            tag |= ESP_POLICE;
                        }
                        mine = yes(IS_PED_IN_VEHICLE, &[me[0], me[1], h[0], h[1], 0, 0, 0]);
                    } else if yes(IS_PED_DEAD_OR_DYING, &[h[0], h[1], 1]) {
                        tag |= ESP_DEAD;
                    } else {
 // SAFETY: as above.
                        let hostile = yes(IS_PED_IN_COMBAT, &[h[0], h[1], me[0], me[1]])
                            || unsafe {
                                self.native(
                                    GET_RELATIONSHIP_BETWEEN_PEDS,
                                    &[h[0], h[1], me[0], me[1]],
                                )
                            }
                            .is_ok_and(|r| r[0] as u32 == 5);
                        if hostile {
                            tag |= ESP_HOSTILE;
                        }
                        if yes(IS_PED_A_COP, &[h[0], h[1]]) {
                            tag |= ESP_POLICE;
                        }
                    }
                }
                if mine {
                    continue;
                }
 // palmline's colours: dead grey, police blue, hostile
 // red, vehicles amber, the rest white.
                let colour = if tag & ESP_DEAD != 0 {
                    [0x8a, 0x8a, 0x8a]
                } else if tag & ESP_POLICE != 0 {
                    [0x3c, 0x8c, 0xff]
                } else if tag & ESP_HOSTILE != 0 {
                    [0xff, 0x30, 0x30]
                } else if vehicle {
                    [0xff, 0xb0, 0x20]
                } else {
                    [0xff, 0xff, 0xff]
                };
                let mut label = format!("{:.0} m", dist2.sqrt());
                for (bit, name) in [
                    (ESP_POLICE, " police"),
                    (ESP_HOSTILE, " hostile"),
                    (ESP_DEAD, " dead"),
                ] {
                    if tag & bit != 0 {
                        label += name;
                    }
                }
 // The vehicle's name under the distance when the model
 // hash is the catalog's (palmline's second line).
                let mut sub = String::new();
                if vehicle {
                    static NAMES: OnceLock<std::collections::HashMap<u64, &'static str>> =
                        OnceLock::new();
                    let names = NAMES.get_or_init(|| {
                        crate::vehicles::VEHICLES
                            .iter()
                            .map(|v| (u64::from(joaat(v.model)), v.name))
                            .collect()
                    });
                    if let Some(hash) = mem::read_u64(arch + 0x60)
                        && let Some(name) = names.get(&hash)
                    {
                        sub = (*name).to_owned();
                    }
                }
                out.push(EspMark {
                    x: l,
                    y: tt,
                    w: r - l,
                    h: b - tt,
                    colour,
                    label,
                    sub,
                });
                taken += 1;
            }
        }
        out
    }

 /// grid position is the centre; the vehicle pool gives up to 30
 /// ambient cars and the ped pool up to 10 ambient peds inside the
 /// radius — same +0xE8 nibble filter, same script-owner and
 /// non-random-occupant checks, same delete functions. No native
 /// is called per entity: positions come from the sector grid.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn clear_area(&self) -> Result<String, String> {
        let radius = f32::from_bits(CLEAR_RADIUS.load(Ordering::Relaxed) as u32);
        let r2 = radius * radius;
 // The local ped's entity pointer — the table's `[addr_local_ped]`
 // dereference — and its grid position as the centre.
        let ped_ptr = mem::read_u64(self.base + LOCAL_PED_RVA)
            .filter(|&p| p > 0x10000)
            .ok_or("no local ped pointer")? as usize;
        let Some([x, y, z]) = self.entity_pos(ped_ptr) else {
            return Err("the local ped has no position".into());
        };
 // The car the player sits in keeps its guid for the skip; the
 // ped's own natives answer it (best effort: no vehicle, no skip).
        let mut skip = [0u64; 2];
 // SAFETY: forwarded from this function's contract.
        if let Ok(me) = unsafe { self.native(PLAYER_PED_ID, &[]) }
            && me[0] != 0
 // SAFETY: as above; GET_VEHICLE_PED_IS_IN takes the ped's
 // reference and a flag.
            && let Ok(v) = unsafe { self.native(GET_VEHICLE_PED_IS_IN, &[me[0], me[1], 0]) }
            && v[0] != 0
        {
            skip = [v[0], v[1]];
        }
 // The table's own functions, at their table offsets — each is
 // only called when its address lands inside the image.
        let in_image = |rva: usize| {
            let at = self.base + rva;
            at >= self.base && at < self.base + self.size
        };
        let owner: Option<unsafe extern "win64" fn(usize) -> usize> =
            in_image(ENT_SCRIPT_OWNER_RVA)
                .then(|| unsafe { std::mem::transmute(self.base + ENT_SCRIPT_OWNER_RVA) });
        let nonrand: Option<unsafe extern "win64" fn(u32) -> u64> = in_image(VEH_NONRAND_OCC_RVA)
            .then(|| unsafe { std::mem::transmute(self.base + VEH_NONRAND_OCC_RVA) });
        let veh_delete: Option<unsafe extern "win64" fn(usize, u64)> = in_image(VEH_DELETE_RVA)
            .then(|| unsafe { std::mem::transmute(self.base + VEH_DELETE_RVA) });
        let can_delete: Option<
            unsafe extern "win64" fn(usize, u64, u64, u64, u64, u64, u64) -> u64,
        > = in_image(PED_CAN_DELETE_RVA)
            .then(|| unsafe { std::mem::transmute(self.base + PED_CAN_DELETE_RVA) });
        let ped_delete: Option<unsafe extern "win64" fn(usize, u64)> = in_image(PED_DELETE_RVA)
            .then(|| unsafe { std::mem::transmute(self.base + PED_DELETE_RVA) });
        const MASK: u32 = 0x1FFFF;
 // The rejection counts per gate, logged at the end: a sweep that
 // deletes nothing says exactly which filter ate every entity.
        let mut gate_flags = 0u32;
        let mut gate_owner = 0u32;
        let mut gate_candel = 0u32;
        let mut gate_seen = 0u32;
        let sweep = |rva: usize,
                     max: u32,
                     is_vehicle: bool,
                     gate_flags: &mut u32,
                     gate_owner: &mut u32,
                     gate_candel: &mut u32,
                     gate_seen: &mut u32|
         -> u32 {
            let Some((storage, stride, slots_addr, capacity)) = self.pool_at(rva) else {
                return 0;
            };
            let Some(slots) = self.pool_slots(capacity, slots_addr) else {
                return 0;
            };
            let mut done = 0u32;
            for (i, &slot) in slots.iter().enumerate() {
                if done >= max {
                    break;
                }
                if (slot & MASK) != MASK {
                    continue;
                }
                let entity = storage + i * stride as usize;
 // palmline's ambient filter: +0xE8 bits 18-21 in
 // 1..=5 — script-owned or mission entities stay.
                let Some(flags) = mem::read_u32(entity + 0xE8) else {
                    continue;
                };
                if !((1..=5).contains(&((flags >> 18) & 0xF))) {
                    *gate_flags += 1;
                    continue;
                }
                *gate_seen += 1;
                if entity == ped_ptr {
                    continue;
                }
                let Some([vx, vy, vz]) = self.entity_pos(entity) else {
                    continue;
                };
                let dx = vx - x;
                let dy = vy - y;
                let dz = vz - z;
                if dx * dx + dy * dy + dz * dz > r2 {
                    continue;
                }
 // The slot must still hold the same value before the
 // entity is used.
                if mem::read_u32(slots_addr + i * 4) != Some(slot) {
                    continue;
                }
 // No script owner, and for vehicles no non-random
 // occupancy — the table's two guards.
                if let Some(f) = owner
 // SAFETY: the title's own function on a live pool
 // entity that passed every check above.
                    && unsafe { f(entity) } != 0
                {
                    *gate_owner += 1;
                    continue;
                }
                if is_vehicle
                    && let (Some(f), Some(slot_id)) = (nonrand, mem::read_u32(entity + 0x9C))
 // SAFETY: as above; the occupancy word's reader.
                    && (unsafe { f(slot_id) } & 0xFF) != 0
                {
                    continue;
                }
                if is_vehicle {
 // The player's own car is found by guid — the one
 // native pair it takes, only for survivors.
                    if skip[0] != 0 {
 // SAFETY: as above; the guid call on a live
 // pool entity.
                        let guid = unsafe { self.entity_guid(entity) };
                        if guid == skip {
                            continue;
                        }
                    }
                    if let Some(f) = veh_delete {
 // SAFETY: as above; the table's delete(entity, 0).
                        unsafe { f(entity, 0) };
                        done += 1;
                    }
                } else {
 // palmline's smart sweep: our own bodyguards are
 // spared — the conversion made them mission-free,
 // so the table's own filters would not save them.
                    {
                        let guards = GUARDS_LIST.lock().unwrap_or_else(|e| e.into_inner());
                        if !guards.is_empty() {
 // SAFETY: as above; the guid call on a live
 // pool entity.
                            let guid = unsafe { self.entity_guid(entity) };
                            if guards.contains(&guid) {
                                continue;
                            }
                        }
                    }
                    let ok = match can_delete {
                        Some(f) => {
 // SAFETY: as above; the table's
 // can_delete(entity, 0, 0, 0, 0, 0, 0).
                            (unsafe { f(entity, 0, 0, 0, 0, 0, 0) } & 0xFF) != 0
                        }
                        None => true,
                    };
                    if !ok {
                        *gate_candel += 1;
                        continue;
                    }
                    if let Some(f) = ped_delete {
 // SAFETY: as above; the table's delete(entity, 0).
                        unsafe { f(entity, 0) };
                        done += 1;
                    }
                }
            }
            done
        };
        let vehicles = sweep(
            VEHICLE_POOL_RVA,
            30,
            true,
            &mut gate_flags,
            &mut gate_owner,
            &mut gate_candel,
            &mut gate_seen,
        );
        let peds = sweep(
            PED_POOL_RVA,
            10,
            false,
            &mut gate_flags,
            &mut gate_owner,
            &mut gate_candel,
            &mut gate_seen,
        );
 // The table never calls CLEAR_AREA — kept as a best-effort
 // extra only (it may not even be registered on this build).
        let xy = u64::from(x.to_bits()) | (u64::from(y.to_bits()) << 32);
        let _ = unsafe {
            self.native(
                CLEAR_AREA,
                &[xy, u64::from(z.to_bits()), u64::from(radius.to_bits()), 0],
            )
        };
        log(&format!(
            "clear area: {vehicles} vehicles, {peds} peds deleted within {radius:.0} m (past flags {gate_seen}, dropped: flags {gate_flags}, owner {gate_owner}, can-delete {gate_candel})"
        ));
        Ok(format!(
            "cleared the area within {radius:.0} m ({vehicles} vehicles, {peds} peds)"
        ))
    }

 /// The weapon damage multiplier's kept-up state (the CE table's):
 /// every 30 frames the weapon in hand is read; a change restores
 /// the previous weapon's modifier to 1.0 and sets the new one's to
 /// the asked multiplier. Off restores the last weapon once.
 ///
 /// # Safety
 /// On the title's thread, from `work`.
    unsafe fn weapon_dmg_tick(&self, frame: u64) {
        let last = WPN_DMG_LAST.load(Ordering::Relaxed);
        if !WPN_DMG_ON.load(Ordering::Relaxed) {
            if last == 0 {
                return;
            }
            WPN_DMG_LAST.store(0, Ordering::Relaxed);
 // SAFETY: forwarded from this function's contract; the
 // weapon's own modifier back to the title's 1.0.
            if let Ok(me) = (unsafe { self.native(PLAYER_PED_ID, &[]) })
                && me[0] != 0
            {
                let _ =
                    unsafe { self.native(SET_WEAPON_DAMAGE_MODIFIER, &[me[0], me[1], last, F1]) };
            }
            return;
        }
        if !frame.is_multiple_of(30) {
            return;
        }
 // SAFETY: as above; PLAYER_PED_ID's reference.
        let Ok(me) = (unsafe { self.native(PLAYER_PED_ID, &[]) }) else {
            return;
        };
        if me[0] == 0 {
            return;
        }
 // SAFETY: as above; the weapon hash lands in WPN_HASH_OUT
 // through the pointer slot, slot index 0, dead check on — the
 // CE table's own argument layout.
        let out = unsafe {
            self.native(
                GET_CURRENT_PED_WEAPON,
                &[
                    me[0],
                    me[1],
                    &WPN_HASH_OUT as *const AtomicU64 as usize as u64,
                    0,
                    1,
                ],
            )
        };
        let Ok(out) = out else { return };
        if out[0] == 0 {
            return;
        }
        let cur = WPN_HASH_OUT.load(Ordering::Relaxed) & 0xFFFF_FFFF;
        if cur == 0 || cur == last {
            return;
        }
        if last != 0 {
 // SAFETY: as above; the previous weapon back to 1.0.
            let _ = unsafe { self.native(SET_WEAPON_DAMAGE_MODIFIER, &[me[0], me[1], last, F1]) };
        }
        let mult = f32::from_bits(WPN_DMG_MULT.load(Ordering::Relaxed) as u32);
 // SAFETY: as above; the weapon in hand at the asked multiplier.
        let _ = unsafe {
            self.native(
                SET_WEAPON_DAMAGE_MODIFIER,
                &[me[0], me[1], cur, u64::from(mult.to_bits())],
            )
        };
        WPN_DMG_LAST.store(cur, Ordering::Relaxed);
    }

 /// Whether the ped has the weapon (CptnTrainer's `owns_weapon`).
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn owns_weapon(&self, ped: [u64; 2], weapon: u32) -> bool {
 // SAFETY: forwarded from this function's contract.
        unsafe {
            self.native(
                HAS_PED_GOT_WEAPON,
                &[ped[0], ped[1], u64::from(weapon), 0, 0],
            )
        }
        .map(|out| out[0] as u8 != 0)
        .unwrap_or(false)
    }

 /// Submits the weapon inventory request (CptnTrainer's
 /// `submit_weapon_acquisition`).
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn submit_weapon_acquisition(&self, ped: [u64; 2], weapon: u32, slot_id: u32) -> bool {
        let Some(invalid) = mem::read_u32(self.base + 0x0AB3_CD80) else {
            return false;
        };
        let resolve_ped: unsafe extern "win64" fn(*const u64) -> usize =
 // SAFETY: the title's function at a verified offset of this build.
            unsafe { std::mem::transmute(self.base + 0x0526_E340) };
        let get_inventory: unsafe extern "win64" fn(u32) -> usize =
 // SAFETY: as above.
            unsafe { std::mem::transmute(self.base + 0x004D_D470) };
 // SAFETY: as above; the ped's reference is two slots.
        let entity = unsafe { resolve_ped(ped.as_ptr()) };
        if entity == 0 {
            return false;
        }
        let Some(entity_id) = mem::read_u32(entity + 0x9C) else {
            return false;
        };
 // SAFETY: as above.
        let inventory = unsafe { get_inventory(entity_id) };
        if inventory == 0 {
            return false;
        }
        let mut request = WeaponInventoryRequest {
            reserved: [0; 0x28],
 // Flag byte at +0x28, slot id at +0x2c: the disassembly of
 // the submit reads the low byte as the override's on-switch
 // and the high dword as the slot the item is forced into —
 // what the PS5 menu calls rewriting the inventory id. A
 // slot id of 0 turns the override off: the title picks the
 // slot itself, a request form the forced slots cannot be.
            inventory_slot_override: if slot_id == 0 {
                0
            } else {
                (u64::from(slot_id) << 32) | 1
            },
            context: [0; 0x34],
            weapon,
            source_context: 0,
            source_inventory: 0,
            reason: 0xE519_1663,
 // A zero quantity handed the weapon over empty — the
 // body-switch carry-over in particular arrived with no
 // rounds at all. 9999 is the title-side clamp's problem,
 // not ours.
            ammo_quantity: 9999,
            slot_key: 0xA121_2100,
            reserved_after_slot: 0,
            flags: [0; 8],
        };
        let mut callback = WeaponCallbacks { slots: [0; 13] };
        let mut transaction = invalid;
        let submit: unsafe extern "win64" fn(usize, *mut u32, *mut WeaponInventoryRequest, *mut u64) =
 // SAFETY: as above.
            unsafe { std::mem::transmute(self.base + 0x02EE_4C60) };
 // SAFETY: as above; the request and callback live through the call.
        unsafe {
            submit(
                inventory + 0x190,
                &mut transaction,
                &mut request,
                callback.slots.as_mut_ptr(),
            )
        };
        transaction != invalid
    }

 /// Starts a weapon grant (CptnTrainer's `acquire_weapon`).
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn start_weapon(&self, weapon: u32, frame: u64) -> Result<String, String> {
 // No queue: a new pick supersedes the grant still in flight —
 // the latest choice wins. Asking for the weapon already on its
 // way is a no-op: owns_weapon cannot see the pending request,
 // so a second grant would file a duplicate.
        let (superseded, stale) = {
            let slot = WEAPON_ACQ.lock().unwrap_or_else(|e| e.into_inner());
            match slot.as_ref() {
                Some(acq) if acq.weapon == weapon => {
                    return Ok(format!("weapon {weapon:#010x} already held"));
                }
                Some(acq) => (true, Some(acq.weapon)),
                None => (false, None),
            }
        };
        if superseded {
            log(&format!("update {frame}: previous weapon grant superseded"));
        }
 // SAFETY: forwarded from this function's contract.
        let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
        if me[0] == 0 {
            return Err("no player reference".into());
        }
        let ped = [me[0], me[1]];
 // SAFETY: as above; IS_WEAPON_VALID takes the weapon's hash.
        if unsafe { self.native(IS_WEAPON_VALID, &[u64::from(weapon)]) }
            .map(|out| out[0] == 0)
            .unwrap_or(true)
        {
            return Err("not a valid weapon".into());
        }
 // SAFETY: as above; HAS_PED_GOT_WEAPON's ped, weapon hash and
 // three slots. Already holding it means no request at all —
 // the title would file a second copy in another slot.
        if unsafe { self.owns_weapon(ped, weapon) } {
            return Ok(format!("weapon {weapon:#010x} already held"));
        }
 // The title's weapon slots are per loadout group — two
 // sidearms, two long guns, one melee — and a full group makes
 // the request refused. Only the target's group is trimmed, one
 // slot made room; the other groups' weapons stay.
        if let Some((group, cap)) = weapon_loadout(weapon) {
            let held: Vec<u32> = WEAPONS
                .iter()
                .filter(|&&(h, _, _)| {
                    h != weapon
                        && weapon_loadout(h).is_some_and(|(g, _)| g == group)
 // SAFETY: as above; HAS_PED_GOT_WEAPON's ped,
 // weapon hash and three slots.
                        && unsafe { self.owns_weapon(ped, h) }
                })
                .map(|&(h, _, _)| h)
                .collect();
            let after = held.len() + 1;
            let excess = after.saturating_sub(cap);
            for owned in held.into_iter().take(excess) {
 // SAFETY: as above; REMOVE_WEAPON_FROM_PED's ped (two
 // slots), the weapon's hash and a flag. A form the
 // title does not know is logged, not fatal.
                match unsafe {
                    self.native(
                        REMOVE_WEAPON_FROM_PED,
                        &[ped[0], ped[1], u64::from(owned), 0],
                    )
                } {
                    Ok(_) => log(&format!("weapon slot clear {owned:#010x}: removed")),
                    Err(why) => log(&format!("weapon slot clear {owned:#010x}: {why}")),
                }
            }
        }
        *WEAPON_ACQ.lock().unwrap_or_else(|e| e.into_inner()) = Some(WeaponAcq {
            ped,
            weapon,
            deadline: frame + 120,
 // The title frees a removed weapon's slot on its own
 // update: give it a few ticks before the request goes out.
            submit_at: frame + 8,
            last_try: 0,
            submitted: false,
            stale,
        });
        Ok(format!("weapon {weapon:#010x} requested"))
    }

 /// Advances the weapon grant in flight (CptnTrainer's
 /// `tick_weapon_acquisition`).
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn weapon_tick(&self, frame: u64) {
        let mut guard = WEAPON_ACQ.lock().unwrap_or_else(|e| e.into_inner());
        let Some(acq) = guard.as_mut() else { return };
        let ped = acq.ped;
        let weapon = acq.weapon;
        let deadline = acq.deadline;
 // SAFETY: forwarded from this function's contract.
        let same_ped = unsafe { self.native(PLAYER_PED_ID, &[]) }
            .map(|me| me[0] == ped[0] && me[1] == ped[1])
            .unwrap_or(false);
 // SAFETY: as above.
        let exists = unsafe { self.native(DOES_ENTITY_EXIST, &[ped[0], ped[1]]) }
            .map(|out| out[0] != 0)
            .unwrap_or(false);
        if !same_ped || !exists {
            *guard = None;
            log(&format!("update {frame}: weapon grant interrupted"));
            return;
        }
        if !acq.submitted {
            if frame < acq.submit_at {
                return;
            }
            if acq.last_try != 0 && frame < acq.last_try + 15 {
                return;
            }
            acq.last_try = frame;
 // SAFETY: as above; the inventory request's slots were all
 // answered when the grant started. Slot 1 is the override
 // the title's own equip flow passes.
            if unsafe { self.submit_weapon_acquisition(ped, weapon, 1) } {
                acq.submitted = true;
            } else {
 // The title refused the request outright — no room in
 // the loadout. Fail now and say so; the user drops a
 // weapon and asks again.
                *guard = None;
                log(&format!("update {frame}: weapon {weapon:#010x} refused"));
                crate::knobs::show_notice("Drop a Weapon first and try again.");
                return;
            }
        }
 // A superseded grant's request may still land: the weapon it
 // asked for is not wanted — take it back off if it appears.
        if let Some(stale) = acq.stale
 // SAFETY: as above; HAS_PED_GOT_WEAPON's slots.
            && unsafe { self.owns_weapon(ped, stale) }
        {
 // SAFETY: as above; REMOVE_WEAPON_FROM_PED's slots.
            let _ = unsafe {
                self.native(
                    REMOVE_WEAPON_FROM_PED,
                    &[ped[0], ped[1], u64::from(stale), 0],
                )
            };
            acq.stale = None;
            log(&format!(
                "update {frame}: superseded weapon {stale:#010x} removed"
            ));
        }
        if unsafe { self.owns_weapon(ped, weapon) } {
            *guard = None;
            log(&format!("update {frame}: weapon {weapon:#010x} acquired"));
        } else if frame >= deadline {
            *guard = None;
            log(&format!(
                "update {frame}: weapon {weapon:#010x} unconfirmed"
            ));
            crate::knobs::show_notice("Drop a Weapon first and try again.");
        } else if frame >= acq.last_try + 40 {
 // Accepted but never confirmed: the request may have been
 // swallowed — submit it again. The wait is generous: a
 // title-side queue slower than this would already have
 // landed the first request, and a second one files a
 // duplicate.
            acq.submitted = false;
            log(&format!(
                "update {frame}: weapon {weapon:#010x} unconfirmed, resubmitting"
            ));
        }
    }

 /// The player's place in the world ([`GET_ENTITY_COORDS`] on
 /// PLAYER_PED_ID's reference).
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn world_position(&self) -> Option<[f32; 3]> {
 // SAFETY: forwarded from this function's contract; PLAYER_PED_ID takes no arguments.
        let me = unsafe { self.native(PLAYER_PED_ID, &[]) }.ok()?;
        if me[0] == 0 {
            return None;
        }
 // SAFETY: as above; GET_ENTITY_COORDS with the reference's two slots and its flag.
        let out = unsafe { self.native(GET_ENTITY_COORDS, &[me[0], me[1], 1]) }.ok()?;
        let place = [out[0] as u32, (out[0] >> 32) as u32, out[1] as u32].map(f32::from_bits);
        place
            .iter()
            .all(|c| c.is_finite() && c.abs() < 1.0e6)
            .then_some(place)
    }

 /// Zeroes the strength of every animpostfx stack the title lists (the
 /// "no vignette" experiment): the stacks by index, each non-zero hash
 /// set to strength 0.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn vignette_off(&self) {
        for i in 0..128u64 {
 // SAFETY: forwarded from this function's contract.
            let Ok(out) = (unsafe { self.native(ANIMPOSTFX_GET_STACKHASH, &[i]) }) else {
                return;
            };
            if out[0] == 0 {
                continue;
            }
 // SAFETY: as above; the stack's hash and a strength of 0.
            let _ = unsafe { self.native(SET_ANIMPOSTFX_STRENGTH, &[out[0], F0]) };
        }
    }

 /// Calls the native `hash` on `target` with `args` after the target's
 /// own slots: the ped's or the vehicle's reference (two slots), the
 /// player's index (one), or nothing.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call, with the arguments
 /// that native takes.
    unsafe fn native_on(
        &self,
        target: NativeTarget,
        hash: u64,
        args: &[u64],
    ) -> Result<[u64; 4], String> {
        let mut full = Vec::with_capacity(args.len() + 2);
        match target {
            NativeTarget::Ped => {
 // SAFETY: forwarded from this function's contract; PLAYER_PED_ID takes no arguments.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player reference".into());
                }
                full.extend_from_slice(&[me[0], me[1]]);
            }
            NativeTarget::Player => {
 // SAFETY: as above; GET_PLAYER_INDEX — palmline's exact
 // native for these slots, the one every player-indexed
 // call there reads. (The PLAYER_ID hash once used here
 // is in none of the references; an index it misread
 // crashed the player-targeted setters.)
                let index = unsafe { self.native(GET_PLAYER_INDEX, &[]) }?;
                full.push(index[0]);
            }
            NativeTarget::Vehicle => {
 // SAFETY: as above; GET_PLAYERS_LAST_VEHICLE takes no arguments.
                let vehicle = unsafe { self.native(GET_PLAYERS_LAST_VEHICLE, &[]) }?;
                if vehicle[0] == 0 {
                    return Err("the player is not in or near a vehicle".into());
                }
                full.extend_from_slice(&[vehicle[0], vehicle[1]]);
            }
            NativeTarget::Global => {}
        }
        full.extend_from_slice(args);
 // SAFETY: forwarded from this function's contract.
        unsafe { self.native(hash, &full) }
    }

 /// palmline's tracker removal on the closest vehicle within `radius`
 /// metres of the player (the "Remove tracker" item asks within 4 m, the
 /// spawn clean-up within its own reach); how many tracker defs it took
 /// out.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call: it calls the title's
 /// own vehicle mod functions.
    unsafe fn remove_tracker_near(&self, radius: f32) -> Result<usize, String> {
 // palmline's tracker removal (worldsmith by worldsmithh,
 // GPL-3.0-or-later): the closest vehicle's component mod
 // list walked, every tracker def taken out by the title's
 // own removal, the look rebuilt so the change shows. The
 // resolvers are the larp build's, byte-verified — another
 // build no-ops with the reason in the log.
        static MODS_OK: OnceLock<bool> = OnceLock::new();
        let ok = *MODS_OK.get_or_init(|| {
            let mut code = [0u8; 8];
            mem::read(self.base + VEH_COMP_OF, &mut code)
                && code == VEH_COMP_OF_CODE
                && mem::read(self.base + VEH_MOD_REMOVE, &mut code)
                && code == VEH_MOD_REMOVE_CODE
                && mem::read(self.base + VEH_MOD_REBUILD, &mut code)
                && code == VEH_MOD_REBUILD_CODE
        });
        if !ok {
            return Err(
                "not this build: the title's vehicle mod functions were not recognized"
                    .into(),
            );
        }
        let ped_ptr = mem::read_u64(self.base + LOCAL_PED_RVA)
            .filter(|&p| p > 0x10000)
            .ok_or("no local ped pointer")? as usize;
        let Some(at) = self.entity_pos(ped_ptr) else {
            return Err("the local ped has no position".into());
        };
        let Some((storage, stride, slots_addr, capacity)) = self.pool_at(VEHICLE_POOL_RVA)
        else {
            return Err("the vehicle pool does not read".into());
        };
        let Some(slots) = self.pool_slots(capacity, slots_addr) else {
            return Err("the vehicle pool does not read".into());
        };
 // palmline's nearest: the car the player sits in or stands
 // next to (4 m), or a fresh spawn within `radius`.
        let mut best: Option<(f32, usize)> = None;
        for (i, &slot) in slots.iter().enumerate() {
            if (slot & 0x1FFFF) != 0x1FFFF {
                continue;
            }
            let entity = storage + i * stride as usize;
            let Some(pos) = self.entity_pos(entity) else {
                continue;
            };
            let d = (pos[0] - at[0]).hypot(pos[1] - at[1]);
            if d < radius && best.is_none_or(|(bd, _)| d < bd) {
                best = Some((d, entity));
            }
        }
        let Some((_, veh)) = best else {
            return Err("get in or next to a car first".into());
        };
        let id = mem::read_u32(veh + 0x9C).ok_or("the vehicle has no id")?;
 // SAFETY: the byte-verified component resolver of the
 // title, called on its own thread with the entity id.
        let comp = unsafe {
            let f: unsafe extern "win64" fn(u32) -> usize =
                std::mem::transmute(self.base + VEH_COMP_OF);
            f(id)
        };
        if comp < 0x1_0000 {
            return Err("the vehicle's component did not resolve".into());
        }
        let (n, list) = (
            mem::read_u32(comp + 0x304).unwrap_or(0).min(512),
            mem::read_u64(comp + 0x308).unwrap_or(0),
        );
        if list < 0x1_0000 {
            return Err("the vehicle's mod list did not read".into());
        }
 // A def is the tracker's when its item is the advanced
 // tracker or its removal key is the tracker slot — the
 // slot lookup of the larp build is a verified identity,
 // so the def's key IS the slot.
        let mut removed = 0usize;
        for i in 0..u64::from(n) {
            let Some(d) = mem::read_u64((list + 8 * i) as usize).filter(|&d| d > 0x10000)
            else {
                continue;
            };
            let item = mem::read_u32(d as usize + 0x20).unwrap_or(0);
            let key = mem::read_u64(d as usize + 0x10)
                .filter(|&k| k > 0x10000)
                .and_then(|k| mem::read_u32(k as usize + 0xC))
                .unwrap_or(0);
            if key == 0 || (item != ADVANCED_TRACKER && key != TRACKER_SLOT) {
                continue;
            }
 // SAFETY: the byte-verified removal of the title, with
 // the def's own key as palmline resolves it.
            unsafe {
                let f: unsafe extern "win64" fn(usize, u32) =
                    std::mem::transmute(self.base + VEH_MOD_REMOVE);
                f(comp, key);
            }
            removed += 1;
        }
        if removed == 0 {
            return Err("this car has no tracker".into());
        }
 // SAFETY: the byte-verified rebuild, palmline's slots.
        unsafe {
            let f: unsafe extern "win64" fn(usize, usize, u32, usize) -> usize =
                std::mem::transmute(self.base + VEH_MOD_REBUILD);
            f(comp + 0x10, veh, 0xB, comp + 0x60);
        }
        log(&format!(
            "remove tracker on {veh:#x}: {removed} removed, list now {}",
            mem::read_u32(comp + 0x304).unwrap_or(0)
        ));
        Ok(removed)
    }

 /// Clear a live vehicle's locks, stolen/wanted state, alarm and map markers.
 /// The anti-theft tracker is taken out apart ([`Self::remove_tracker_near`]).
 /// `veh` and `ped` are entity references (two slots each).
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn strip_vehicle(&self, veh: [u64; 2], ped: [u64; 2]) -> Result<String, String> {
        for (hash, args) in [
            (SET_VEHICLE_DOORS_LOCKED, [veh[0], veh[1], 1].as_slice()),
            (
                SET_VEHICLE_DOORS_LOCKED_FOR_ALL_PLAYERS,
                [veh[0], veh[1], 0].as_slice(),
            ),
            (
                SET_VEHICLE_DOORS_LOCKED_FOR_PED,
                [veh[0], veh[1], ped[0], ped[1], 0].as_slice(),
            ),
            (
                SET_VEHICLE_INFLUENCES_WANTED_LEVEL,
                [veh[0], veh[1], 0].as_slice(),
            ),
            (SET_VEHICLE_IS_STOLEN, [veh[0], veh[1], 0].as_slice()),
            (SET_VEHICLE_ALARM, [veh[0], veh[1], 0].as_slice()),
        ] {
 // Logged before the call: these are guessed hashes, and a
 // wrong one can take the game down — the log's last line
 // names the culprit.
            log(&format!(
                "spawn strip: trying {hash:#018x} ({} args)",
                args.len()
            ));
 // SAFETY: forwarded from this function's contract; a failed
 // guess (a form the title does not know) is logged, not fatal.
            if let Err(why) = unsafe { self.native(hash, args) } {
                log(&format!("strip {hash:#018x}: {why}"));
            }
        }
 // The vehicle's own blip, when it has one.
 // SAFETY: as above; GET_BLIP_FROM_ENTITY with a zero hash asks
 // for whatever blip the entity carries.
        log("spawn strip: blip probes");
        if let Ok(blip) = unsafe { self.native(GET_BLIP_FROM_ENTITY, &[veh[0], veh[1], 0]) }
            && blip[0] != 0
        {
            log(&format!("spawn strip: blip {:#x} — removing", blip[0]));
 // SAFETY: as above; REMOVE_BLIP takes the blip's handle.
            let _ = unsafe { self.native(REMOVE_BLIP, &[blip[0]]) };
        }
 // SAFETY: as above; _REMOVE_COP_BLIP_FROM_PED takes the ped.
        let _ = unsafe { self.native(REMOVE_COP_BLIP_FROM_PED, &[ped[0], ped[1]]) };
        log("spawn strip: cop blip done");
        log("spawn strip: done");
        Ok(format!("live vehicle {:#x} {:#x} cleaned", veh[0], veh[1]))
    }

 /// The vehicle the player is in, else the one it last drove, else
 /// the closest within 40 m — the reference (two slots) the vehicle
 /// calls take. `me` is PLAYER_PED_ID's answer.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn player_vehicle(&self, me: &[u64; 4]) -> Result<[u64; 2], String> {
 // SAFETY: forwarded from this function's contract; the vehicle
 // the ped sits in answers first — "last vehicle" would keep
 // naming an earlier car while the player is inside another.
        if let Ok(in_it) = unsafe { self.native(GET_VEHICLE_PED_IS_IN, &[me[0], me[1], 0]) }
            && in_it[0] != 0
        {
            return Ok([in_it[0], in_it[1]]);
        }
 // SAFETY: as above; GET_ENTITY_COORDS takes the ped's slots and
 // a flag, answering a Vector3 in two result slots.
        let here = unsafe { self.native(GET_ENTITY_COORDS, &[me[0], me[1], 1]) }?;
        let (x, y) = (
            f32::from_bits(here[0] as u32),
            f32::from_bits((here[0] >> 32) as u32),
        );
        let z = f32::from_bits(here[1] as u32);
        let [xb, yb, zb] = [x, y, z].map(f32::to_bits);
        let pos = [u64::from(xb) | u64::from(yb) << 32, u64::from(zb)];
 // SAFETY: as above; GET_CLOSEST_VEHICLE takes the position's
 // two slots, a radius and two flags. The nearest car wins over
 // "last vehicle": the one under the player's eyes is the one
 // a dump or a strip means.
        let near = unsafe {
            self.native(
                GET_CLOSEST_VEHICLE,
                &[pos[0], pos[1], 40.0f32.to_bits() as u64, 0, 0],
            )
        }?;
        if near[0] != 0 {
            return Ok([near[0], near[1]]);
        }
 // SAFETY: as above; GET_PLAYERS_LAST_VEHICLE takes no slots.
        let last = unsafe { self.native(GET_PLAYERS_LAST_VEHICLE, &[])? };
        if last[0] != 0 {
            return Ok([last[0], last[1]]);
        }
        Err("no vehicle near the player".into())
    }

 /// Remembers a spawned vehicle's reference, place and reach: a
 /// later spawn at the same spot retires it
 /// ([`Self::retire_spawned`]).
    fn note_spawned(&self, veh: [u64; 2], at: [f32; 3], reach: f32) {
        let Ok(mut spawned) = SPAWNED.lock() else {
            return;
        };
        spawned.retain(|(g, _, _)| *g != veh);
        spawned.push((veh, at, reach));
        if spawned.len() > 32 {
            spawned.remove(0);
        }
    }

 /// Retires the tracked spawns sitting where `at` is, `keep` aside:
 /// the earlier spawn at the same spot disappears when a new one
 /// lands. Only a vehicle still within reach of the new spot is
 /// touched — one driven off, or a recycled reference, stays — and
 /// a spawn never retires one much bigger than itself: a car landing
 /// near a parked plane does not delete the plane.
 ///
 /// # Safety
 /// On the title's thread; each native called is one this image
 /// answered before.
    unsafe fn retire_spawned(&self, keep: [u64; 2], at: [f32; 3], reach: f32) {
        let mut victims = Vec::new();
        {
            let Ok(mut spawned) = SPAWNED.lock() else {
                return;
            };
            let mut i = 0;
            while i < spawned.len() {
                let (g, p, r) = spawned[i];
                let near = g != keep && r <= reach + 2.0 && {
                    let dx = p[0] - at[0];
                    let dy = p[1] - at[1];
                    let dz = p[2] - at[2];
 // The fan of candidate spots spreads further
 // than the drop distance: a spawn counts as
 // "the same place" out to the fan's reach.
                    dx * dx + dy * dy + dz * dz < 400.0
                };
                if near {
                    victims.push(spawned.remove(i));
                } else {
                    i += 1;
                }
            }
        }
        for (veh, home, _) in victims {
 // Still there and still where it spawned — a driven-off or
 // recycled reference is not ours to retire.
 // SAFETY: as above; DOES_ENTITY_EXIST takes the two slots.
            let there = unsafe { self.native(DOES_ENTITY_EXIST, &[veh[0], veh[1]]) }
                .map(|out| out.first().copied().unwrap_or(0) != 0)
                .unwrap_or(false);
            if !there {
                log(&format!(
                    "spawn: earlier spawn {:#x} {:#x} already gone",
                    veh[0], veh[1]
                ));
                continue;
            }
 // SAFETY: as above; GET_ENTITY_COORDS takes the two slots
 // and a flag, answering the place as two packed floats.
            let near = unsafe { self.native(GET_ENTITY_COORDS, &[veh[0], veh[1], 1]) }
                .map(|c| {
                    let (cx, cy, cz) = (
                        f32::from_bits(c[0] as u32),
                        f32::from_bits((c[0] >> 32) as u32),
                        f32::from_bits(c[1] as u32),
                    );
 // Still where it spawned — its own drop place, not
 // the new spawn's: a vehicle parked at the fan's
 // edge is still ours to retire, one driven off is
 // not.
                    let dx = cx - home[0];
                    let dy = cy - home[1];
                    let dz = cz - home[2];
                    dx.is_finite()
                        && dy.is_finite()
                        && dz.is_finite()
                        && dx * dx + dy * dy + dz * dz < 225.0
                })
                .unwrap_or(false);
            if !near {
                log(&format!(
                    "spawn: earlier spawn {:#x} {:#x} drove off — kept",
                    veh[0], veh[1]
                ));
                continue;
            }
            let mut gone = false;
            for &hash in &DELETE_ENTITY {
                if self.natives.find(hash).is_none() {
                    continue;
                }
                log(&format!(
                    "spawn retire: {:#x} {:#x} trying delete {hash:#018x}",
                    veh[0], veh[1]
                ));
 // SAFETY: as above; a delete guess takes the two slots.
                if unsafe { self.native(hash, &[veh[0], veh[1]]) }.is_ok() {
                    gone = true;
                    break;
                }
            }
            if !gone {
 // SAFETY: as above; SET_ENTITY_COORDS takes the place as
 // two packed floats, like the settle's drops.
                let [xb, yb, zb] = [at[0], at[1], at[2] - 500.0].map(f32::to_bits);
                let place = [u64::from(xb) | (u64::from(yb) << 32), u64::from(zb)];
                let _ = unsafe {
                    self.native(
                        SET_ENTITY_COORDS,
                        &[veh[0], veh[1], place[0], place[1], 0, 0, 0, 1, 0],
                    )
                };
            }
            log(&format!(
                "spawn: retired the earlier spawn {:#x} {:#x} ({})",
                veh[0],
                veh[1],
                if gone {
                    "deleted"
                } else {
                    "dropped under the map"
                }
            ));
        }
    }

 /// Wakes a freshly placed vehicle's physics: collision on and a
 /// small downward velocity, so a spawned or settled vehicle drops
 /// onto the ground instead of hanging where it was put until the
 /// player bumps it.
 ///
 /// # Safety
 /// On the title's thread; both natives were answered before on
 /// this image.
    unsafe fn wake_vehicle(&self, veh: [u64; 2]) {
 // The creation worker can leave a fresh vehicle frozen or
 // asleep: unfreeze it, collision on, a small downward velocity
 // so it drops the last metre onto the ground. Each candidate
 // native that this image knows is tried; the ones it does not
 // have answer an error, ignored.
        let mut woke = Vec::new();
        for (hash, args) in [
            (FREEZE_ENTITY_POSITION, [veh[0], veh[1], 0].as_slice()),
            (SET_ENTITY_COLLISION, [veh[0], veh[1], 1, 1].as_slice()),
            (
                SET_ENTITY_VELOCITY,
                [veh[0], veh[1], 0, (-1.0f32).to_bits() as u64].as_slice(),
            ),
        ] {
            log(&format!(
                "spawn: waking {:#x} {:#x} trying {hash:#018x}",
                veh[0], veh[1]
            ));
 // SAFETY: forwarded from this function's contract; a form
 // the title does not know changes nothing.
            if unsafe { self.native(hash, args) }.is_ok() {
                woke.push(hash);
            }
        }
        if !woke.is_empty() {
            log(&format!(
                "spawn: woke vehicle {:#x} {:#x} ({woke:x?})",
                veh[0], veh[1]
            ));
        }
    }

 /// Freezes a freshly placed vehicle where it is and queues its
 /// physics wake ~15 frames on. The dense-area crash this prevents:
 /// the drop, the collision on and the physics activation all in the
 /// one frame the area is still streaming the fresh model in — the
 /// freeze keeps the vehicle inert while the title catches up, and
 /// the wake then drops it onto the ground once it has.
 ///
 /// # Safety
 /// On the title's thread; the freeze native was answered before on
 /// this image.
    unsafe fn defer_wake(&self, veh: [u64; 2], frame: u64) {
 // SAFETY: forwarded from this function's contract; the freeze
 // on the vehicle's reference.
        let _ = unsafe { self.native(FREEZE_ENTITY_POSITION, &[veh[0], veh[1], 1]) };
        let mut wakes = SPAWN_WAKE.lock().unwrap_or_else(|e| e.into_inner());
 // One wake per vehicle: a re-settled spawn does not pile them.
        wakes.retain(|(_, v)| *v != veh);
        wakes.push((frame + 15, veh));
    }

 /// Whether this executable has the vehicle creation request's
 /// pieces (CptnTrainer's `vehicle_spawn::available`): the natives it
 /// asks and the two code addresses it calls directly, each checked
 /// to be committed executable memory of the image.
    fn vehicle_spawn_ready(&self) -> bool {
        const NEEDED: &[u64] = &[
            PLAYER_PED_ID,
            GET_ENTITY_COORDS,
            DOES_ENTITY_EXIST,
            ENTITY_MODEL,
            MODEL_IS_VALID,
            MODEL_IS_VEHICLE,
            MODEL_REQUEST,
            MODEL_LOADED,
            MODEL_RELEASE,
            COLLISION_REQUEST,
        ];
        NEEDED.iter().all(|hash| self.natives.find(*hash).is_some())
            && self.executable_code(VEHICLE_SPAWN_SUBMIT_RVA)
            && self.executable_code(ENTITY_GUID_RVA)
    }

 /// Whether `rva` into the image is committed executable memory —
 /// CptnTrainer's `executable`: a fixed offset only counts when this
 /// build really has code there.
    fn executable_code(&self, rva: usize) -> bool {
        use windows_sys::Win32::System::Memory::{
            MEM_COMMIT, MEMORY_BASIC_INFORMATION, PAGE_EXECUTE, PAGE_EXECUTE_READ,
            PAGE_EXECUTE_READWRITE, PAGE_EXECUTE_WRITECOPY, PAGE_GUARD, PAGE_NOACCESS,
            VirtualQuery,
        };
        let mut info: MEMORY_BASIC_INFORMATION = unsafe { std::mem::zeroed() };
 // SAFETY: `info` is a valid out-buffer of its own size; the
 // queried address need not be valid (the call answers 0 then).
        let got = unsafe {
            VirtualQuery(
                (self.base + rva) as *const _,
                &mut info,
                std::mem::size_of::<MEMORY_BASIC_INFORMATION>(),
            )
        };
        got != 0
            && info.State == MEM_COMMIT
            && info.AllocationBase == self.base as *mut _
            && info.Protect & (PAGE_GUARD | PAGE_NOACCESS) == 0
            && info.Protect
                & (PAGE_EXECUTE
                    | PAGE_EXECUTE_READ
                    | PAGE_EXECUTE_READWRITE
                    | PAGE_EXECUTE_WRITECOPY)
                != 0
    }

 /// Starts the creation request for the model `key` (CptnTrainer's
 /// `vehicle_spawn::spawn`): the model is asked for now, and
 /// [`Self::vehicle_spawn_tick`] submits the request once it is
 /// loaded and watches the pool for the vehicle it makes. `Ok(None)`
 /// when this executable lacks the request's pieces or the attempt
 /// fails — the caller falls back to the title's own spawn; `Err`
 /// only when a spawn is already on its way.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn vehicle_spawn_begin(&self, key: u64, frame: u64) -> Result<Option<String>, String> {
        if !self.vehicle_spawn_ready() {
            return Ok(None);
        }
        if VEHICLE_SPAWN
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .is_some()
        {
            return Err("a vehicle spawn is already on its way".into());
        }
 // SAFETY: as above; any failure inside falls back to the title's
 // own spawn, which reports its own errors.
        match unsafe { self.vehicle_spawn_begin_inner(key, frame) } {
            Ok(line) => Ok(Some(line)),
            Err(why) => {
                log(&format!(
                    "vehicle creation request not started: {why} — the title's spawn stands in"
                ));
                Ok(None)
            }
        }
    }

 /// [`Self::vehicle_spawn_begin`]'s attempt itself.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn vehicle_spawn_begin_inner(&self, key: u64, frame: u64) -> Result<String, String> {
 // SAFETY: forwarded from this function's contract.
        let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
        if me[0] == 0 {
            return Err("no player reference".into());
        }
        let ped = [me[0], me[1]];
 // The key must name a vehicle model, or the request is refused
 // later anyway — the title's own spawn is the fallback.
        for hash in [MODEL_IS_VALID, MODEL_IS_VEHICLE] {
 // SAFETY: as above; the model gates take the key alone.
            let ok = unsafe { self.native(hash, &[key]) }?;
            if ok[0] == 0 {
                return Err(format!(
                    "the key is no vehicle model ({hash:#018x} answered 0)"
                ));
            }
        }
 // SAFETY: as above; the player's place and heading.
        let here = unsafe { self.native(GET_ENTITY_COORDS, &[ped[0], ped[1], 1]) }?;
        let (x, y, z) = (
            f32::from_bits(here[0] as u32),
            f32::from_bits((here[0] >> 32) as u32),
            f32::from_bits(here[1] as u32),
        );
        if !(x.is_finite() && y.is_finite() && z.is_finite()) {
            return Err("the player's place is not a place".into());
        }
 // SAFETY: as above; the ped's heading for the request.
        let heading = unsafe { self.entity_heading(ped) };
 // Straight ahead at the kind's reach, one metre up: the
 // creation worker settles it on the ground itself.
        let reach = self.spawn_reach(key);
        let target = [
            x - heading.sin() * reach,
            y + heading.cos() * reach,
            z + 1.0,
        ];
 // SAFETY: as above; MODEL_REQUEST takes the key alone.
        unsafe { self.native(MODEL_REQUEST, &[key]) }?;
        *VEHICLE_SPAWN.lock().unwrap_or_else(|e| e.into_inner()) = Some(SpawnJob {
            ped,
            model: key,
            target,
            heading,
            reach,
            started: frame,
            submitted: 0,
            next_poll: frame,
            pool_storage: 0,
            pool_slots: 0,
            pool_capacity: 0,
            before: Vec::new(),
        });
        Ok(format!(
            "vehicle {key:#x}: creation requested at {target:?}, made a few frames on"
        ))
    }

 /// The ped's heading in radians for the request: the heading native
 /// when this build has it, else derived from the forward vector
 /// (`forward = (-sin h, cos h)`).
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn entity_heading(&self, ped: [u64; 2]) -> f32 {
 // SAFETY: forwarded from this function's contract; a missing or
 // failing native only means the fallback below is used.
        if self.natives.find(ENTITY_HEADING).is_some()
            && let Ok(out) = unsafe { self.native(ENTITY_HEADING, &[ped[0], ped[1]]) }
        {
            let h = f32::from_bits(out[0] as u32);
            if h.is_finite() {
 // The request's heading is radians; a build answering
 // degrees is turned, a radians answer kept.
                return if h.abs() > std::f32::consts::TAU {
                    h.to_radians()
                } else {
                    h
                };
            }
        }
 // SAFETY: as above; the forward vector is a Vector3 in two slots.
        if let Ok(fwd) = unsafe { self.native(GET_ENTITY_FORWARD_VECTOR, &[ped[0], ped[1]]) } {
            let (fx, fy) = (
                f32::from_bits(fwd[0] as u32),
                f32::from_bits((fwd[0] >> 32) as u32),
            );
            if fx.is_finite() && fy.is_finite() && (fx != 0.0 || fy != 0.0) {
                return (-fx).atan2(fy);
            }
        }
        0.0
    }

 /// How far ahead of the player a spawn of this model drops, by the
 /// roster's kind: cars and bikes close, the bigger classes further
 /// — a truck or a plane 4 m out sits inside the player and inside
 /// the spawn before it.
    fn spawn_reach(&self, key: u64) -> f32 {
        let kind = crate::vehicles::VEHICLES
            .iter()
            .find(|v| model_key(v.model) == key)
            .map(|v| v.kind);
        match kind {
            Some("Cars" | "Motorcycles & bicycles") => 4.0,
            Some("Trucks, vans & utility" | "Army & Emergency") => 8.0,
            Some("Boats") => 12.0,
            _ => 15.0,
        }
    }

 /// The creation request's state machine, one frame of it
 /// (CptnTrainer's `vehicle_spawn::tick`): waits for the model, submits
 /// the request once, then watches the pool for the vehicle it made —
 /// which is then stripped like every spawn.
 ///
 /// # Safety
 /// On the title's thread, from `work`.
    unsafe fn vehicle_spawn_tick(&self, frame: u64) {
        let mut slot = VEHICLE_SPAWN.lock().unwrap_or_else(|e| e.into_inner());
        let Some(job) = slot.take() else { return };
        match unsafe { self.vehicle_spawn_step(job, frame) } {
            SpawnStep::Active(next) => *slot = Some(next),
            SpawnStep::Done => {}
        }
    }

 /// One frame of [`Self::vehicle_spawn_tick`].
 ///
 /// # Safety
 /// On the title's thread, from `work`.
    unsafe fn vehicle_spawn_step(&self, mut job: SpawnJob, frame: u64) -> SpawnStep {
 /// CptnTrainer's limits: twenty seconds overall, a poll every
 /// ~100 ms of updates, a submit retry every ~250 ms. The poll
 /// is tighter than CptnTrainer's: the pool diff is one 64 KiB
 /// read, and halving the wait is what makes the spawn feel
 /// instant instead of a beat late.
        const TIMEOUT: u64 = 1200;
        const POLL: u64 = 3;
        const RETRY: u64 = 15;
        macro_rules! finish {
            ($why:expr) => {{
 // SAFETY: as above; MODEL_RELEASE takes the key alone.
                let _ = unsafe { self.native(MODEL_RELEASE, &[job.model]) };
                log(&format!("update {frame}: vehicle spawn: {}", $why));
                return SpawnStep::Done;
            }};
        }
 // The player the request was made for must still be there.
 // SAFETY: as above; PLAYER_PED_ID takes nothing.
        match unsafe { self.native(PLAYER_PED_ID, &[]) } {
            Ok(me) if me[0] != 0 && me[0] == job.ped[0] && me[1] == job.ped[1] => {}
            _ => finish!("the player is gone, request dropped"),
        }
        if frame >= job.started + TIMEOUT {
 // A submitted request may still have made its vehicle:
 // the clean-up covers it even though the watch ended.
            if job.submitted != 0 {
                SPAWN_CLEAN
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .push(frame + 30);
            }
            finish!("timed out");
        }
        if job.submitted == 0 {
 // SAFETY: as above; MODEL_LOADED takes the key alone. It is
 // checked every frame so the request goes out the frame the
 // model lands, not up to POLL frames later.
            let loaded = unsafe { self.native(MODEL_LOADED, &[job.model]) }
                .map(|out| out[0] != 0)
                .unwrap_or(false);
            if !loaded {
 // The spot's collision, asked for ahead of the drop on
 // the poll cadence while the model streams in.
                if frame >= job.next_poll {
                    job.next_poll = frame + POLL;
                    let [x, y, z] = job.target;
                    let xb = x.to_bits() as u64;
                    let yb = y.to_bits() as u64;
                    let zb = z.to_bits() as u64;
                    let pos = [xb | (yb << 32), zb];
 // SAFETY: as above; COLLISION_REQUEST takes the place's two slots.
                    let _ = unsafe { self.native(COLLISION_REQUEST, &pos) };
                }
                return SpawnStep::Active(job);
            }
 // A refused submit cools down on next_poll.
            if frame < job.next_poll {
                return SpawnStep::Active(job);
            }
            job.next_poll = frame + POLL;
            {
                let [x, y, z] = job.target;
                let xb = x.to_bits() as u64;
                let yb = y.to_bits() as u64;
                let zb = z.to_bits() as u64;
                let pos = [xb | (yb << 32), zb];
 // SAFETY: as above; COLLISION_REQUEST takes the place's two slots.
                let _ = unsafe { self.native(COLLISION_REQUEST, &pos) };
            }
            let Some((storage, _stride, slots_addr, capacity)) = self.vehicle_pool() else {
                finish!("the vehicle pool was not found");
            };
            let Some(before) = self.pool_slots(capacity, slots_addr) else {
                finish!("the vehicle pool's slots were not readable");
            };
            job.pool_storage = storage;
            job.pool_slots = slots_addr;
            job.pool_capacity = capacity;
            job.before = before;
 // The request, as the title's worker reads it.
            let mut request = SpawnRequest {
                model: job.model,
                random_type: 0,
                reserved0: 0,
                variation: 0,
                variation_hash: 0,
                region: -1,
                position: [job.target[0], job.target[1], job.target[2], 0.0],
                heading: 0.0,
                ground_offset: 0.0,
                flags: [0; 0x18],
                tuning: 0.0,
                placement_radius: (job.reach * 0.75).clamp(3.0, 12.0),
                reserved1: 0,
                mod_capacity: 9,
                mod_count: 0,
                mods: 0,
                inline_mods: [0; 9],
                reserved2: [0; 3],
                rotation: [0.0; 4],
                script_hash: 0,
                source_index: -1,
                extra_tuning: 0.0,
                reserved3: 0,
            };
 // SAFETY: `request` is a live local; the pointer names its
 // own inline mods, as the worker expects even empty.
            request.mods = std::ptr::addr_of!(request.inline_mods) as u64;
            request.flags[0x3A - 0x38] = 1;
            request.flags[0x45 - 0x38] = 1;
            request.heading = job.heading;
 // The submit: (request, callbacks, status) -> request id.
 // SAFETY: `request` outlives the call; the callbacks are
 // optional and left zeroed, as CptnTrainer leaves them.
            #[repr(align(16))]
            struct Callbacks([usize; 12]);
            let callbacks = Callbacks([0; 12]);
            let mut status = 0i32;
            let submit: unsafe extern "win64" fn(*mut SpawnRequest, *const usize, *mut i32) -> u32 =
 // SAFETY: checked executable by `vehicle_spawn_ready`.
                unsafe { std::mem::transmute(self.base + VEHICLE_SPAWN_SUBMIT_RVA) };
            let id = unsafe { submit(&mut request, callbacks.0.as_ptr(), &mut status) };
            if status == 1 && id == u32::MAX {
                job.next_poll = frame + RETRY;
                return SpawnStep::Active(job);
            }
            if status != 5 || id == u32::MAX {
                finish!(format!(
                    "the creation request was refused (status {status}, id {id})"
                ));
            }
            job.submitted = frame;
            log(&format!(
                "update {frame}: vehicle spawn: request {id} submitted for {:#x}",
                job.model
            ));
            return SpawnStep::Active(job);
        }
 // Submitted: the pool's diff names the vehicle it made, on the
 // poll cadence.
        if frame < job.next_poll {
            return SpawnStep::Active(job);
        }
        job.next_poll = frame + POLL;
        let (found, guid) = self.vehicle_spawn_find(&job);
        match found {
 // The request was accepted: whatever the watch concluded,
 // the vehicle it made still gets the clean-up.
            -1 | 2 => {
                SPAWN_CLEAN
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .push(frame + 30);
                finish!(match found {
                    -1 => "the vehicle pool changed under the request".to_string(),
                    _ => "more than one new matching vehicle: result ambiguous".to_string(),
                });
            }
            1 => {
 // The fresh vehicle, by its GUID: cleaned like every
 // spawn — doors unlocked, stolen/wanted flag cleared — and stood on
 // the ground properly.
 // SAFETY: as above; the strip's natives take the two slots.
                match unsafe { self.strip_vehicle(guid, job.ped) } {
                    Ok(line) => log(&format!("update {frame}: spawn clean-up: {line}")),
                    Err(why) => log(&format!("update {frame}: spawn clean-up: {why}")),
                }
 // SAFETY: as above; PLACE_ENTITY_ON_GROUND_PROPERLY takes
 // the reference's two slots and a flag.
                let _ =
                    unsafe { self.native(PLACE_ENTITY_ON_GROUND_PROPERLY, &[guid[0], guid[1], 1]) };
                self.note_spawned(guid, job.target, job.reach);
 // SAFETY: as above; every native it calls was answered
 // before on this image.
                unsafe { self.retire_spawned(guid, job.target, job.reach) };
                unsafe { self.defer_wake(guid, frame) };
 // SAFETY: as above; MODEL_RELEASE takes the key alone.
                let _ = unsafe { self.native(MODEL_RELEASE, &[job.model]) };
                log(&format!(
                    "update {frame}: vehicle spawn: {:#x} made at {:?} (guid {:#x} {:#x})",
                    job.model, job.target, guid[0], guid[1]
                ));
                SpawnStep::Done
            }
            _ => SpawnStep::Active(job),
        }
    }

 /// The vehicle pool's (storage, stride, slots address, capacity),
 /// checked as CptnTrainer's `pool()` checks it.
    fn vehicle_pool(&self) -> Option<(usize, u32, usize, u32)> {
        self.pool_at(VEHICLE_POOL_RVA)
    }

 /// A pool owner's (storage, stride, slots address, capacity) at the
 /// table's offset — the vehicle and ped pools share the layout.
    fn pool_at(&self, rva: usize) -> Option<(usize, u32, usize, u32)> {
        let owner = mem::read_u64(self.base + rva)? as usize;
        if owner == 0 {
            return None;
        }
        let storage = mem::read_u64(owner)? as usize;
        let stride = mem::read_u32(owner + 0x08)?;
        let capacity = mem::read_u32(owner + 0x0C)?;
        let slots = mem::read_u64(owner + 0x28)? as usize;
        let mask = mem::read_u32(owner + 0x30)?;
        (storage != 0
            && slots != 0
            && stride == 0x100
            && capacity > 0
            && capacity <= 16384
            && mask == 0x1FFFF)
            .then_some((storage, stride, slots, capacity))
    }

 /// The pool's slot values, one `u32` each.
    fn pool_slots(&self, capacity: u32, slots: usize) -> Option<Vec<u32>> {
        let mut buf = vec![0u8; capacity as usize * 4];
        if !mem::read(slots, &mut buf) {
            return None;
        }
        Some(
            buf.chunks_exact(4)
                .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
                .collect(),
        )
    }

 /// The entity's script GUID (Low, High) — the reference the natives
 /// take — from its pool address (CptnTrainer's `guid`, RVA
 /// [`ENTITY_GUID_RVA`]).
 ///
 /// # Safety
 /// On the title's thread; `entity` is a pool slot the caller just
 /// validated.
    unsafe fn entity_guid(&self, entity: usize) -> [u64; 2] {
 /// The GUID out-buffer, 16-byte aligned as the title's `scrGuid`.
        #[repr(align(16))]
        struct Out([u64; 2]);
        let mut out = Out([0; 2]);
        let guid: unsafe extern "win64" fn(usize, *mut u64, i32) =
 // SAFETY: checked executable by `vehicle_spawn_ready`.
            unsafe { std::mem::transmute(self.base + ENTITY_GUID_RVA) };
 // SAFETY: the title's own function on a live pool entity.
        unsafe { guid(entity, out.0.as_mut_ptr(), 2) };
        out.0
    }

 /// The entity's world position the table's way (`veh_get_pos`):
 /// the sector cells at +0x7C/+0x7E scaled by 32 over the origins
 /// at +0x70/+0x74, the height at +0x78 — one 16-byte read, no
 /// native call.
    fn entity_pos(&self, entity: usize) -> Option<[f32; 3]> {
        let b = mem::read_vec(entity + 0x70, 16)?;
        let f = |o: usize| f32::from_le_bytes(b[o..o + 4].try_into().unwrap());
        let cell = |o: usize| i16::from_le_bytes(b[o..o + 2].try_into().unwrap()) as f32;
        Some([
            cell(0x0C) * 32.0 + f(0x00),
            cell(0x0E) * 32.0 + f(0x04),
            f(0x08),
        ])
    }

 /// The pool diff for the submitted request (CptnTrainer's
 /// `find_result`): -1 the pool changed under us, 0 still waiting, 1
 /// one new vehicle of the model near the spot (its GUID in the
 /// answer), 2 ambiguous.
    fn vehicle_spawn_find(&self, job: &SpawnJob) -> (i32, [u64; 2]) {
        let Some((storage, stride, slots_addr, capacity)) = self.vehicle_pool() else {
            return (-1, [0; 2]);
        };
        if storage != job.pool_storage
            || slots_addr != job.pool_slots
            || capacity != job.pool_capacity
        {
            return (-1, [0; 2]);
        }
        let Some(after) = self.pool_slots(capacity, slots_addr) else {
            return (-1, [0; 2]);
        };
        let mut found = 0;
        let mut result = [0u64; 2];
        for (i, &slot) in after.iter().enumerate() {
            const MASK: u32 = 0x1FFFF;
            if slot == job.before[i] || (slot & MASK) != MASK {
                continue;
            }
            let entity = storage + i * stride as usize;
 // A vehicle's pool entry: type 2 at +0x30, its archetype at
 // +0x20, the model's key at archetype +0x60.
            let mut kind = [0u8; 1];
            if !mem::read(entity + 0x30, &mut kind) || kind[0] != 2 {
                continue;
            }
            let Some(archetype) = mem::read_u64(entity + 0x20) else {
                continue;
            };
            if archetype == 0 {
                continue;
            }
            let model = mem::read_u64(archetype as usize + 0x60).unwrap_or(0);
            if model != job.model {
                continue;
            }
 // The slot must still hold the same value: the entity was
 // not recycled since the snapshot — checked before the guid
 // call, which dereferences the entity.
            if mem::read_u32(slots_addr + i * 4) != Some(slot) {
                continue;
            }
 // SAFETY: on the title's thread; the entity passed every
 // check above and its slot was just read stable.
            let guid = unsafe { self.entity_guid(entity) };
            if guid == [0, 0] {
                continue;
            }
 // SAFETY: as above; DOES_ENTITY_EXIST takes the two slots.
            let exists = unsafe { self.native(DOES_ENTITY_EXIST, &[guid[0], guid[1]]) }
                .map(|out| out[0] != 0)
                .unwrap_or(false);
            if !exists {
                continue;
            }
 // SAFETY: as above; GET_ENTITY_COORDS takes the two slots
 // and a flag, answering a Vector3 in two result slots.
            let Ok(at) = (unsafe { self.native(GET_ENTITY_COORDS, &[guid[0], guid[1], 1]) }) else {
                continue;
            };
            let (ex, ey, ez) = (
                f32::from_bits(at[0] as u32),
                f32::from_bits((at[0] >> 32) as u32),
                f32::from_bits(at[1] as u32),
            );
            if !(ex.is_finite() && ey.is_finite() && ez.is_finite()) {
                continue;
            }
            let (dx, dy, dz) = (ex - job.target[0], ey - job.target[1], ez - job.target[2]);
            if dx * dx + dy * dy + dz * dz > 20.0 * 20.0 {
                continue;
            }
 // And still the same slot after the native calls: the
 // entity was not recycled meanwhile (CptnTrainer's check).
            if mem::read_u32(slots_addr + i * 4) != Some(slot) {
                continue;
            }
            result = guid;
            found += 1;
            if found > 1 {
                return (2, result);
            }
        }
        (found, result)
    }

 /// The vehicle a title spawn call just made, found by the pool
 /// diff the creation worker uses ([`Self::vehicle_spawn_find`]):
 /// a slot that was free in `snap` and holds a vehicle of `model`
 /// now. The settle's last resort — it sees the spawn at any
 /// distance and past identical models the closest-vehicle search
 /// cannot tell apart. Of several new matches the one nearest the
 /// player is taken; `ignore` (the closest of the model remembered
 /// before the call) is never it.
 ///
 /// # Safety
 /// On the title's thread, from `work`.
    fn spawn_pool_find(
        &self,
        snap: &SpawnSnap,
        model: u64,
        ignore: u64,
        px: f32,
        py: f32,
        pz: f32,
    ) -> Option<(u64, u64)> {
        let (storage, stride, slots_addr, capacity) = self.vehicle_pool()?;
        if storage != snap.storage
            || stride != snap.stride
            || slots_addr != snap.slots_addr
            || capacity != snap.capacity
        {
            return None;
        }
        let after = self.pool_slots(capacity, slots_addr)?;
        let mut best: Option<(u64, u64, f32)> = None;
        for (i, &slot) in after.iter().enumerate() {
            if i >= snap.before.len() {
                break;
            }
            const MASK: u32 = 0x1FFFF;
            if slot == snap.before[i] || (slot & MASK) != MASK {
                continue;
            }
            let entity = storage + i * stride as usize;
 // A vehicle's pool entry: type 2 at +0x30, its archetype at
 // +0x20, the model's key at archetype +0x60.
            let mut kind = [0u8; 1];
            if !mem::read(entity + 0x30, &mut kind) || kind[0] != 2 {
                continue;
            }
            let Some(archetype) = mem::read_u64(entity + 0x20) else {
                continue;
            };
            if archetype == 0 || mem::read_u64(archetype as usize + 0x60).unwrap_or(0) != model {
                continue;
            }
 // The slot must still hold the same value before the guid
 // call dereferences the entity.
            if mem::read_u32(slots_addr + i * 4) != Some(slot) {
                continue;
            }
 // SAFETY: on the title's thread; the entity passed every
 // check above and its slot was just read stable.
            let guid = unsafe { self.entity_guid(entity) };
            if guid == [0, 0] || guid[0] == ignore {
                continue;
            }
 // SAFETY: as above; DOES_ENTITY_EXIST takes the two slots.
            let exists = unsafe { self.native(DOES_ENTITY_EXIST, &[guid[0], guid[1]]) }
                .map(|out| out[0] != 0)
                .unwrap_or(false);
            if !exists {
                continue;
            }
 // SAFETY: as above; GET_ENTITY_COORDS takes the two slots
 // and a flag, answering a Vector3 in two result slots.
            let Ok(at) = (unsafe { self.native(GET_ENTITY_COORDS, &[guid[0], guid[1], 1]) }) else {
                continue;
            };
            let (ex, ey, ez) = (
                f32::from_bits(at[0] as u32),
                f32::from_bits((at[0] >> 32) as u32),
                f32::from_bits(at[1] as u32),
            );
            if !(ex.is_finite() && ey.is_finite() && ez.is_finite()) {
                continue;
            }
 // And still the same slot after the native calls.
            if mem::read_u32(slots_addr + i * 4) != Some(slot) {
                continue;
            }
            let d2 = (ex - px).powi(2) + (ey - py).powi(2) + (ez - pz).powi(2);
            if best.is_none_or(|(_, _, bd)| d2 < bd) {
                best = Some((guid[0], guid[1], d2));
            }
        }
        best.map(|(v0, v1, _)| (v0, v1))
    }

 /// Calls the native with `hash` ([`call_native`]); its first four
 /// result slots.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call, with the arguments
 /// that native takes.
    unsafe fn native(&self, hash: u64, args: &[u64]) -> Result<[u64; 4], String> {
        let rva = self
            .natives
            .find(hash)
            .ok_or_else(|| format!("native {hash:#018x}: not found in this executable"))?;
        if args.len() > NATIVE_SLOTS {
            return Err(format!(
                "native {hash:#018x}: at most {NATIVE_SLOTS} arguments"
            ));
        }
 // SAFETY: a handler the scan found in the image; the rest is the caller's contract.
        Ok(unsafe { call_native(self.base + rva as usize, args) })
    }

 /// The title's vehicle spawn: the function its vehicle cheats call with
 /// their model's key, read from their code through the cheat table
 /// ([`spawn_call_target`]). Every handler of that form must call the
 /// same function, inside the image, and there must be two or more of
 /// them, or the table is not what it was taken for.
    fn spawn_function(&self) -> Result<usize, String> {
        let table = self
            .at(Site::CheatTable)
            .ok_or("the title's cheat table was not found")?;
        let mut target = None;
        let mut seen = 0;
        for slot in 0..places::CHEATS as usize {
            let Some(handler) = mem::read_u64(table + slot * 8).map(|v| v as usize) else {
                continue;
            };
            if !(self.base..self.base + self.size).contains(&handler) {
                continue;
            }
            let Some(code) = mem::read_vec(handler, 19) else {
                continue;
            };
            let Some(to) = spawn_call_target(&code, handler) else {
                continue;
            };
            if target.is_some_and(|t| t != to) {
                return Err("the vehicle cheats call different functions".into());
            }
            target = Some(to);
            seen += 1;
        }
        match target {
            Some(to) if seen >= 2 && (self.base..self.base + self.size).contains(&to) => Ok(to),
            _ => Err(format!(
                "the title's vehicle spawn was not found ({seen} cheats of its form)"
            )),
        }
    }

 /// What the runtime sees of the title now.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn info(&self, frame: u64) -> String {
        use std::fmt::Write as _;
        let mut s = format!(
            "info at update {frame}: hook thread {}, work thread {}, work ran at once {} times and later {} times\n",
            HOOK_THREAD.load(Ordering::Relaxed),
            WORK_THREAD.load(Ordering::Relaxed),
            RAN_AT_ONCE.load(Ordering::Relaxed),
            RAN_LATER.load(Ordering::Relaxed),
        );
        let ped = self.ped();
 // SAFETY: forwarded from this function's contract.
        let world = unsafe { self.world_position() };
        let _ = writeln!(
            s,
            "  player ped {ped:x?}, in the world {world:?}, position as the ped keeps it {:?}, forward {:?}",
            self.position(),
            self.forward()
        );
 // The global the player hook reads: the vehicle the player is in, null on foot.
        let vehicle = self.at(Site::PlayerVehicle).and_then(mem::read_u64);
        let _ = writeln!(s, "  player's vehicle {vehicle:x?}");
 // SAFETY: forwarded from this function's contract.
        let wanted = ped.and_then(|ped| unsafe { self.wanted_level(ped) });
        let _ = writeln!(s, "  wanted level {wanted:?}, clock {:?}", self.clock());
        match self.weather() {
            Some(w) => {
                let names: Vec<String> = w
                    .hashes
                    .iter()
                    .map(|h| match WEATHER_NAMES.iter().find(|n| joaat(n) == *h) {
                        Some(name) => (*name).to_owned(),
                        None => format!("{h:08x}"),
                    })
                    .collect();
                let _ = writeln!(
                    s,
                    "  weather: {} types {names:?}, previous {}, next {}, forced {}",
                    w.hashes.len(),
                    w.prev,
                    w.next,
                    w.forced as i32
                );
            }
            None => s.push_str("  weather: the table does not read\n"),
        }
        if let Some(table) = self.at(Site::CheatTable) {
            let entries: Vec<String> = (0..places::CHEATS as usize)
                .map(|i| match mem::read_u64(table + i * 8) {
                    Some(v) if (self.base..self.base + self.size).contains(&(v as usize)) => {
                        format!("{:x}", v as usize - self.base)
                    }
                    Some(v) => format!("?{v:x}"),
                    None => "unreadable".into(),
                })
                .collect();
            let _ = writeln!(s, "  cheat handlers (offsets in the image): {entries:?}");
        }
        s.push_str(&format!("  not found: {:?}", self.sites.missing));
        s
    }

 /// Our work on the title's thread: what was asked, then what is kept
 /// up.
 ///
 /// # Safety
 /// On the title's thread, from the deferred call.
    unsafe fn work(&self) {
        let frame = FRAMES.load(Ordering::Relaxed);
 // The shutdown's drain, ahead of everything else — even of the
 // trainer's switch: `quit` asked for every kept-up cheat to be
 // turned off through the title before the hook comes down, so
 // god mode, invisibility and the rest do not stay on in a game
 // the trainer left. FLAGS_DRAINED lets `quit` go on once done.
        if FLAGS_DRAIN.swap(false, Ordering::Relaxed) {
            let on: Vec<&'static str> =
                std::mem::take(&mut *FLAGS_ON.lock().unwrap_or_else(|e| e.into_inner()))
                    .into_iter()
                    .collect();
            FLAGS_ANY.store(false, Ordering::Relaxed);
            for id in on {
 // SAFETY: forwarded from this function's contract; the id
 // is no longer in FLAGS_ON, so the flag's off calls run.
                match unsafe { self.perform(&Request::Flag { id }, frame) } {
                    Ok(_) => log(&format!("update {frame}: {id} turned off for the shutdown")),
                    Err(why) => log(&format!("update {frame}: {id} off for the shutdown: {why}")),
                }
            }
 // God mode and the kept-up switches the flags do not cover.
            if GOD.swap(false, Ordering::Relaxed)
 // SAFETY: as above; Request::God takes the off directly.
                && let Err(why) = unsafe { self.perform(&Request::God(false), frame) }
            {
                log(&format!(
                    "update {frame}: god mode off for the shutdown: {why}"
                ));
            }
            NO_TRAFFIC.store(false, Ordering::Relaxed);
            VIGNETTE_OFF.store(false, Ordering::Relaxed);
            FUEL_KEEP.store(false, Ordering::Relaxed);
            NEVER_WANTED.store(false, Ordering::Relaxed);
 // The kept-up states the flags do not cover: the weapon
 // damage multiplier's last weapon back to 1.0, the time
 // scale back to the title's own.
            WPN_DMG_ON.store(false, Ordering::Relaxed);
            SLOWMO_ON.store(false, Ordering::Relaxed);
 // SAFETY: as above; SET_TIME_SCALE's 1.0, then the weapon
 // tick's off path restores the modifier it set.
            let _ = unsafe { self.native(SET_TIME_SCALE, &[F1]) };
            unsafe { self.weapon_dmg_tick(frame) };
 // Vehicle spawn cleanup is one-shot and only changes live state.
            *CLOCK_FREEZE.lock().unwrap_or_else(|e| e.into_inner()) = None;
 // A creation request still on its way gives its model back.
            if let Some(job) = VEHICLE_SPAWN
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .take()
            {
 // SAFETY: as above; MODEL_RELEASE takes the key alone.
                let _ = unsafe { self.native(MODEL_RELEASE, &[job.model]) };
                log(&format!(
                    "update {frame}: vehicle spawn dropped for the shutdown"
                ));
            }
            FLAGS_DRAINED.store(true, Ordering::Relaxed);
            log(&format!("update {frame}: shutdown drain done"));
        }
 // The trainer's switch off: drop what was queued and keep nothing
 // up (god mode, never wanted, the clock sync).
        if !crate::trainer_enabled() {
            QUEUE.lock().unwrap_or_else(|e| e.into_inner()).clear();
            return;
        }
        let asked: Vec<Request> = QUEUE
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .drain(..)
            .collect();
        for request in asked {
 // SAFETY: forwarded from this function's contract.
            match unsafe { self.perform(&request, frame) } {
                Ok(line) => log(&format!("update {frame}: {line}")),
                Err(why) => log(&format!("update {frame}: {request:?} not done: {why}")),
            }
        }
 // SAFETY: forwarded from this function's contract.
        unsafe { self.cash_tick(frame) };
 // SAFETY: as above.
        unsafe { self.noclip_tick(frame) };
 // SAFETY: as above.
        unsafe { self.criminal_tick(frame) };
 // SAFETY: as above.
        unsafe { self.weapon_tick(frame) };
 // The body-switch carry-over's pump: no grant in flight, a
 // queue waiting — start the next weapon on the current body.
 // One acquisition at a time, the machinery's own pacing.
        if WEAPON_ACQ
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .is_none()
        {
            let next = {
                let mut carry = WEAPON_CARRY.lock().unwrap_or_else(|e| e.into_inner());
                if carry.is_empty() {
                    None
                } else {
                    Some(carry.remove(0))
                }
            };
            if let Some(weapon) = next {
 // SAFETY: forwarded from this function's contract.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }
                    .ok()
                    .filter(|m| m[0] != 0)
                    .map(|m| [m[0], m[1]]);
                if let Some(ped) = me {
 // Already holding it — a body the player returned
 // to — costs nothing, just skip.
                    if unsafe { self.owns_weapon(ped, weapon) } {
                        log(&format!("carry-over: {weapon:#010x} already held, skipped"));
                    } else {
                        log(&format!("carry-over: handing {weapon:#010x} to the new body"));
                        *WEAPON_ACQ.lock().unwrap_or_else(|e| e.into_inner()) =
                            Some(WeaponAcq {
                                ped,
                                weapon,
                                deadline: frame + 120,
                                submit_at: frame + 8,
                                last_try: 0,
                                submitted: false,
                                stale: None,
                            });
                    }
                } else {
 // No player ped this frame: put the weapon back and
 // wait for the next tick.
                    WEAPON_CARRY
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .insert(0, weapon);
                }
            }
        }
 // SAFETY: as above; the weapon damage multiplier's kept-up
 // state (the CE table's), ahead of the creation machine.
        unsafe { self.weapon_dmg_tick(frame) };
 // SAFETY: as above; slow motion re-asserted while on — the
 // title's own scripts can reset the time scale.
        if SLOWMO_ON.load(Ordering::Relaxed) && frame.is_multiple_of(60) {
            let rate = f32::from_bits(SLOWMO_RATE.load(Ordering::Relaxed) as u32);
 // SAFETY: as above; SET_TIME_SCALE's float slot.
            let _ = unsafe { self.native(SET_TIME_SCALE, &[rate.to_bits() as u64]) };
        }
        if FAST_RUN.load(Ordering::Relaxed) || RUN_HELD.try_lock().is_ok_and(|h| h.is_some()) {
            if frame.is_multiple_of(60) {
 // palmline's fast run: the component's multiplier slot
 // held at x1.5 once a second, the title's own value put
 // back when the toggle goes off. Another build no-ops.
                static RUN_OK: OnceLock<bool> = OnceLock::new();
                let ok = *RUN_OK.get_or_init(|| {
                    let mut code = [0u8; 8];
                    mem::read(self.base + PED_COMPONENT_51, &mut code)
                        && code == PED_COMPONENT_51_CODE
                });
                if ok {
                    let slot = self.ped().and_then(|ped| {
                        let mut idb = [0u8; 4];
                        mem::read(ped + 0x9C, &mut idb);
                        let id = u32::from_le_bytes(idb);
 // SAFETY: the verified component resolver of the
 // title, called on its own thread with the ped id.
                        let comp = unsafe {
                            let f: unsafe extern "win64" fn(u32) -> usize =
                                std::mem::transmute(self.base + PED_COMPONENT_51);
                            f(id)
                        };
                        (comp >= 0x1_0000).then_some(comp + RUN_MULTIPLIER)
                    });
                    if FAST_RUN.load(Ordering::Relaxed) {
                        if let Some(at) = slot {
                            let mut cur = [0u8; 4];
                            if mem::read(at, &mut cur) {
                                let now = f32::from_le_bytes(cur);
                                let mut held = RUN_HELD.lock().unwrap_or_else(|e| e.into_inner());
                                if held.is_none_or(|(a, _)| a != at) {
                                    *held = Some((at, now));
                                }
                                if now != FAST_RUN_MULT {
                                    mem::write(at, &FAST_RUN_MULT.to_le_bytes());
                                }
                            }
                        }
                    } else {
                        let mut held = RUN_HELD.lock().unwrap_or_else(|e| e.into_inner());
                        if let Some((at, old)) = *held {
                            if slot == Some(at) {
                                mem::write(at, &old.clamp(0.0, 2.0).to_le_bytes());
                            }
                            *held = None;
                        }
                    }
                }
            }
        }
        if SPAWN_JOBS.try_lock().is_ok_and(|j| !j.is_empty()) {
 // SAFETY: as above; the spawn tasks' completion poll.
            unsafe { self.spawn_poll(frame) };
        }
        if (RIOT_ON.load(Ordering::Relaxed) || RIOTERS.try_lock().is_ok_and(|r| !r.is_empty()))
            && frame.is_multiple_of(120)
        {
 // SAFETY: as above; palmline's chaos pass, every two seconds.
            unsafe { self.riot_tick(frame) };
        }
        if (CAR_FIX_ON.load(Ordering::Relaxed)
            || CAR_CLEAN_ON.load(Ordering::Relaxed)
            || FLAGS_ON
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .contains("vehicle.god"))
            && frame.is_multiple_of(4)
        {
 // SAFETY: as above; palmline's continuous car care.
            unsafe { self.car_care_tick(frame) };
        }
 // The saved body at start: once, ~10 s after the work loop is up
 // and the script threads are hooked.
        if frame.is_multiple_of(60)
            && RESTORE_AT.load(Ordering::Relaxed) != u64::MAX
            && BODY_SAVED.lock().is_ok_and(|b| b.is_some())
        {
            let at = RESTORE_AT.load(Ordering::Relaxed);
            if at == 0 {
                RESTORE_AT.store(frame + 600, Ordering::Relaxed);
            } else if at != u64::MAX && frame >= at && scriptthread::open() {
 // Readiness first: hooked script threads alone do not mean
 // the player is in the world — scripts start long before
 // the loading screens end, and spawning into a half-built
 // world takes the title down. Postpone (without spending a
 // retry) until every sign says in-game: a live ped with a
 // real position, no cutscene rolling, no fade-out black.
                let yes = |id: u64| {
 // SAFETY: both are zero-argument title predicates.
                    unsafe { self.native(id, &[]) }.is_ok_and(|r| r[0] & 0xff != 0)
                };
 // In a car or mid-switch the possession change tears
 // the title down (the crash palmline's busy() exists
 // for) — that is a postponement, never a retry.
                let in_car_or_switching = unsafe { self.native(PLAYER_PED_ID, &[]) }
                    .ok()
                    .filter(|r| r[0] != 0)
                    .is_none_or(|r| {
                        unsafe { self.native(GET_VEHICLE_PED_IS_USING, &[r[0], r[1], 0]) }
                            .is_ok_and(|v| v[0] != 0)
                            || yes(IS_PLAYER_SWITCH_IN_PROGRESS)
                            || yes(CHARACTER_IS_SWITCHING)
                    });
                let ready = mem::read_u64(self.base + LOCAL_PED_RVA)
                    .filter(|&p| p > 0x10000)
                    .and_then(|p| self.entity_pos(p as usize))
                    .is_some_and(|[x, y, z]| x * x + y * y + z * z > 1.0)
                    && !yes(IS_CUTSCENE_PLAYING)
                    && !yes(IS_SCREEN_FADED_OUT)
                    && !in_car_or_switching;
                if !ready {
                    RESTORE_AT.store(frame + 120, Ordering::Relaxed);
                } else {
                    RESTORE_AT.store(u64::MAX, Ordering::Relaxed);
 // SAFETY: as above; the deferred call's own request.
                    match unsafe { self.perform(&Request::PlaySaved, frame) } {
                        Ok(line) => log(&format!("restore body: {line}")),
                        Err(why) => {
                            log(&format!("restore body: {why}"));
                            retry_saved_body(frame);
                        }
                    }
                }
            }
        }
        if (FLY_ON.load(Ordering::Relaxed) || FLY_PINNED.load(Ordering::Relaxed))
            && frame.is_multiple_of(2)
        {
 // SAFETY: as above; palmline's fly.
            unsafe { self.fly_tick(frame) };
        }
        if FREECAM_ON.load(Ordering::Relaxed) || FREECAM_CAM.load(Ordering::Relaxed) != 0 {
 // SAFETY: as above; palmline's freecam.
            unsafe { self.freecam_tick() };
        }
        if (KILLABLE_ON.load(Ordering::Relaxed)
            || KILLABLE_LIST.try_lock().is_ok_and(|k| !k.is_empty()))
            && frame.is_multiple_of(120)
        {
 // SAFETY: as above; palmline's story-killable pass.
            unsafe { self.killable_tick() };
        }
        if FAIL_SKIP.load(Ordering::Relaxed) {
 // palmline's auto-skip: the player down or arrested arms
 // the window; once the fail fade is black, the menu-option
 // input is pulsed — the game's own skip (offered from the
 // third fail) takes it.
 // SAFETY: as above.
            let me = unsafe { self.native(PLAYER_PED_ID, &[]) }
                .ok()
                .filter(|r| r[0] != 0);
            let mut f = FAIL_ARMED.load(Ordering::Relaxed);
            if f != 0 && frame.wrapping_sub(f & !FAIL_FADED) > FAIL_WINDOW_FRAMES {
                f = 0;
            }
            if let Some(me) = me {
                let dead = unsafe { self.native(IS_PED_DEAD_OR_DYING, &[me[0], me[1], 1]) }
                    .is_ok_and(|r| r[0] & 0xff != 0);
                let busted = unsafe { self.native(IS_PLAYER_BEING_ARRESTED, &[me[0], me[1], 1]) }
                    .is_ok_and(|r| r[0] & 0xff != 0);
                if f == 0 {
                    if dead || busted {
                        f = frame;
                    }
                } else if f & FAIL_FADED == 0 {
                    let faded = unsafe { self.native(IS_SCREEN_FADED_OUT, &[]) }
                        .is_ok_and(|r| r[0] & 0xff != 0);
                    if faded {
                        f |= FAIL_FADED;
                    }
                }
                if f & FAIL_FADED != 0 {
 // palmline's pulse, at the frame rate: the option
 // held 12 frames in 30, the slot alternating.
                    let t = frame.wrapping_sub(f & !FAIL_FADED) % 60;
                    if t % 30 < 12 {
                        let slot = if t < 30 { 0 } else { 2 };
                        let _ = unsafe {
                            self.native(
                                SET_CONTROL_VALUE_NEXT_FRAME,
                                &[slot, INPUT_GAME_MENU_OPTION, u64::from(1.0f32.to_bits())],
                            )
                        };
                    }
                }
            }
            FAIL_ARMED.store(f, Ordering::Relaxed);
        }
        if SUPER_STRENGTH.load(Ordering::Relaxed) {
 // SAFETY: as above; palmline's melee hit watch, every update.
            unsafe { self.strength_tick() };
        }
        if ESP_MODE.load(Ordering::Relaxed) != 0 && frame.is_multiple_of(6) {
 // palmline's ESP: the scan's snapshot for the hud thread,
 // ten times a second.
 // SAFETY: as above.
            let marks = unsafe { self.esp_scan(ESP_MODE.load(Ordering::Relaxed)) };
            *ESP_MARKS.lock().unwrap_or_else(|e| e.into_inner()) = marks;
        }
        if SPEEDO_ON.load(Ordering::Relaxed) {
 // palmline's speedometer: the entity-speed native on the
 // vehicle the player is using, every update; the dial's top
 // and the first-person check once a second.
 // SAFETY: as above; the natives take the entity references
 // they read and nothing outlives the call.
            let me = unsafe { self.native(PLAYER_PED_ID, &[]) }
                .ok()
                .filter(|r| r[0] != 0);
            let veh = me.and_then(|me| {
                unsafe { self.native(GET_VEHICLE_PED_IS_USING, &[me[0], me[1], 0]) }
                    .ok()
                    .filter(|r| r[0] != 0)
            });
            let speed = veh
                .and_then(|veh| unsafe { self.native(GET_ENTITY_SPEED, &[veh[0], veh[1]]) }.ok())
                .map(|r| f32::from_bits(r[0] as u32));
            SPEEDO_SPEED.store(speed.unwrap_or(f32::NAN).to_bits(), Ordering::Relaxed);
            let vehicle_id = veh.map_or(0, |v| v[0] ^ v[1].rotate_left(17));
            let changed_vehicle = SPEEDO_VEHICLE.swap(vehicle_id, Ordering::Relaxed) != vehicle_id;
            if changed_vehicle || frame.is_multiple_of(60) {
                if let Some(veh) = veh
                    && let Ok(r) =
                        unsafe { self.native(GET_VEHICLE_ESTIMATED_MAX_SPEED, &[veh[0], veh[1]]) }
                {
                    SPEEDO_TOP.store(r[0] as u32, Ordering::Relaxed);
                }
            }
            if frame.is_multiple_of(60) {
                if let Ok(r) = unsafe { self.native(IS_FIRST_PERSON_CAMERA_ACTIVE, &[1, 0, 0]) } {
                    SPEEDO_FP.store(r[0] & 0xff != 0, Ordering::Relaxed);
                }
            }
        }
        if NO_BARS.load(Ordering::Relaxed) {
 // palmline's verification, once: the kill switch's write in
 // the title's own letterbox-off routine proves both RVAs.
            static NO_BARS_OK: OnceLock<bool> = OnceLock::new();
            let ok = *NO_BARS_OK.get_or_init(|| {
                let mut code = [0u8; 8];
                mem::read(self.base + LETTERBOX_OFF, &mut code)
                    && code[..2] == [0xC6, 0x05]
                    && code[6..] == [1, 0xC3]
                    && (LETTERBOX_OFF + 7).wrapping_add_signed(i32::from_le_bytes([
                        code[2], code[3], code[4], code[5],
                    ]) as isize)
                        == LETTERBOX_KILL
            });
            if ok {
                mem::write(self.base + LETTERBOX_KILL, &[1]);
            }
        }
        if HIDE_HUD.load(Ordering::Relaxed) {
 // SAFETY: as above; a this-frame native, given every update.
            let _ = unsafe { self.native(PHOTO_MODE_THIS_FRAME, &[]) };
        }
        if SKIP_CUTSCENES.load(Ordering::Relaxed) {
 // palmline's skip: hold the skip input while a cutscene plays,
 // 120 frames on and 30 off, never behind a black screen, and
 // give up on one that will not go after 600 frames.
            let playing =
                unsafe { self.native(IS_CUTSCENE_PLAYING, &[]) }.is_ok_and(|r| r[0] & 0xff != 0);
            if !playing {
                SCENE_FIRST.store(0, Ordering::Relaxed);
                SCENE_GAVE_UP.store(false, Ordering::Relaxed);
            } else {
                let first = match SCENE_FIRST.load(Ordering::Relaxed) {
                    0 => {
                        SCENE_FIRST.store(frame, Ordering::Relaxed);
                        frame
                    }
                    t => t,
                };
                let held = frame - first;
                let faded = unsafe { self.native(IS_SCREEN_FADED_OUT, &[]) }
                    .is_ok_and(|r| r[0] & 0xff != 0);
                let press = !faded && held < 600 && held % 150 < 120;
                if press {
                    let _ = unsafe {
                        self.native(SET_CONTROL_VALUE_NEXT_FRAME, &[0, INPUT_SKIP_CUTSCENE, F1])
                    };
                } else if held >= 600 && !SCENE_GAVE_UP.swap(true, Ordering::Relaxed) {
                    log(&format!(
                        "update {frame}: cutscene did not skip in 600 frames, leaving it alone"
                    ));
                }
            }
        }
 // SAFETY: as above; the creation request's state machine.
        unsafe { self.vehicle_spawn_tick(frame) };
        let never = NEVER_WANTED.load(Ordering::Relaxed);
        if (SAMPLE.swap(false, Ordering::Relaxed) || never)
            && self.sites.has(WANTED_SITES)
            && let Some(ped) = self.ped()
        {
 // SAFETY: forwarded from this function's contract.
            let level = unsafe { self.wanted_level(ped) }.unwrap_or(-1);
            WANTED.store(level, Ordering::Relaxed);
            if never && level > 0 {
 // SAFETY: forwarded from this function's contract.
                if let Err(why) = unsafe { self.perform(&Request::Wanted(0), frame) } {
                    log(&format!("update {frame}: never wanted: {why}"));
                }
            }
        }
 // The wanted ceiling, kept up palmline-fashion: never wanted
 // pins it at 0, the slider's sixth star at 6, and the title's
 // own re-asserts are overwritten — the cap does not survive a
 // wanted-state change otherwise. Handed back once when the
 // enforcement ends.
        if frame.is_multiple_of(30)
            && self.natives.find(SET_MAX_WANTED_LEVEL).is_some()
        {
            let want = if never {
                0
            } else {
                WANTED_CAP.load(Ordering::Relaxed)
            };
            let was = CAP_WAS.load(Ordering::Relaxed);
            if want >= 0 {
 // SAFETY: forwarded from this function's contract; one
 // global write twice a second, as palmline's tick does.
                let _ = unsafe { self.native(SET_MAX_WANTED_LEVEL, &[want as u64]) };
                let _ = mem::write(
                    self.base + MAX_WANTED_GLOBAL_RVA,
                    &(want as i32).to_le_bytes(),
                );
                CAP_WAS.store(want, Ordering::Relaxed);
            } else if want < 0 && was == 0 {
 // Never wanted is off: hand the ceiling back at once
 // (palmline's own restore), or the level can never rise.
 // SAFETY: as above.
                let _ = unsafe { self.native(SET_MAX_WANTED_LEVEL, &[6]) };
                CAP_WAS.store(-1, Ordering::Relaxed);
            } else if want < 0 && was != -1 {
                CAP_WAS.store(-1, Ordering::Relaxed);
            }
        }
        if MONEY_SAMPLE.swap(false, Ordering::Relaxed)
            && let Ok(me) = unsafe { self.native(PLAYER_PED_ID, &[]) }
            && me[0] != 0
            && let Ok(out) = unsafe { self.native(GET_PED_MONEY, &[me[0], me[1]]) }
        {
            MONEY.store(i64::from(out[0] as u32 as i32), Ordering::Relaxed);
        }
 // The bank balance from the title's stat engine, read on this
 // thread when the menu asks for `player.bank`'s value.
        if BANK_SAMPLE.swap(false, Ordering::Relaxed)
            && let Some(owner) = self.inventory()
            && let Some(bank) = self.currency_balance(owner, 0x545AA73A)
        {
            BANK.store(bank, Ordering::Relaxed);
        }
 // Same for the cash on hand (hash 0x96F2DE61), for `player.cash`.
        if CASH_SAMPLE.swap(false, Ordering::Relaxed)
            && let Some(owner) = self.inventory()
            && let Some(cash) = self.cash_balance(owner)
        {
            CASH_BAL.store(cash, Ordering::Relaxed);
        }
 // Infinite fuel and nitro: the tank's fraction, its floor and the
 // nitro level are set back to full, so neither runs out.
        if FUEL_KEEP.load(Ordering::Relaxed) && frame.is_multiple_of(30) {
            for (hash, args) in [
                (SET_MIN_FUEL_LEVEL, &[F1][..]),
                (SET_PETROL_LEVEL_FRACTION, &[F1][..]),
                (SET_NITROUS_LEVEL, &[F1][..]),
            ] {
 // SAFETY: forwarded from this function's contract; on foot
 // the vehicle lookup fails and the call is skipped.
                let _ = unsafe { self.native_on(NativeTarget::Vehicle, hash, args) };
            }
        }
 // Nitro: the mod part goes on the vehicle the player is in —
 // again whenever the vehicle changes, so a freshly spawned or
 // entered one gets it — and the nitro is kept charged while the
 // toggle is on. Off does nothing: the vehicle keeps its own.
        if NITRO.load(Ordering::Relaxed)
            && let Ok(veh) = unsafe { self.native(GET_PLAYERS_LAST_VEHICLE, &[]) }
            && veh[0] != 0
        {
            let pair = [veh[0], veh[1]];
            if *NITRO_VEH.lock().unwrap_or_else(|e| e.into_inner()) != Some(pair) {
 // SAFETY: forwarded from this function's contract; the
 // mod part on the vehicle's two-slot reference.
                let _ = unsafe { self.native(VEHICLE_MOD_ADD, &[veh[0], veh[1], NITRO_PART]) };
                *NITRO_VEH.lock().unwrap_or_else(|e| e.into_inner()) = Some(pair);
                log(&format!("update {frame}: nitro mod installed"));
            }
 // SAFETY: as above; the nitro level on the same reference.
            let _ = unsafe { self.native(SET_NITROUS_LEVEL, &[veh[0], veh[1], F1]) };
        }
 // The player's place in the world is kept fresh only while the
 // menu is open: nothing runs for it before the trainer is used.
        if WORLD_ON.load(Ordering::Relaxed)
            && crate::is_open()
            && frame >= WORLD_AT.load(Ordering::Relaxed) + WORLD_EVERY
        {
            WORLD_AT.store(frame, Ordering::Relaxed);
 // SAFETY: forwarded from this function's contract.
            if let Some(place) = unsafe { self.world_position() } {
                *WORLD.lock().unwrap_or_else(|e| e.into_inner()) = Some(place);
            }
        }
        if GOD.load(Ordering::Relaxed) && frame >= GOD_AT.load(Ordering::Relaxed) + GOD_EVERY {
 // SAFETY: forwarded from this function's contract.
            if let Err(why) = unsafe { self.perform(&Request::God(true), frame) } {
                log(&format!("update {frame}: god mode kept up: {why}"));
            }
        }
 // The menu's flags that ask to be kept up: given to the title
 // again, so a ped or vehicle made anew gets them.
        if FLAGS_ANY.load(Ordering::Relaxed)
            && frame >= FLAGS_AT.load(Ordering::Relaxed) + GOD_EVERY
        {
            let on: Vec<&'static str> = FLAGS_ON
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .iter()
                .copied()
                .filter(|id| flag(id).is_some_and(|f| f.keep))
                .collect();
            for id in on {
 // SAFETY: forwarded from this function's contract.
                if let Err(why) = unsafe { self.perform(&Request::Flag { id }, frame) } {
                    log(&format!("update {frame}: {id} kept up: {why}"));
                }
            }
 // Stored after the calls, as the world's own place is: until
 // then the condition above stays true and the calls would run
 // every update.
            FLAGS_AT.store(frame, Ordering::Relaxed);
        }
 // No traffic: the "this frame" densities at zero, every update.
        if NO_TRAFFIC.load(Ordering::Relaxed) {
            for hash in [
                SET_VEHICLE_DENSITY_MULTIPLIER_THIS_FRAME,
                SET_RANDOM_VEHICLE_DENSITY_MULTIPLIER_THIS_FRAME,
                SET_PARKED_VEHICLE_DENSITY_MULTIPLIER_THIS_FRAME,
            ] {
 // SAFETY: forwarded from this function's contract; a float multiplier of 0.
                if let Err(why) = unsafe { self.native(hash, &[F0]) } {
                    log(&format!("update {frame}: no traffic: {why}"));
                }
            }
        }
 // No vignette: the stacks' strengths are zeroed again now and then,
 // as the title may play them back.
        if VIGNETTE_OFF.load(Ordering::Relaxed) && frame.is_multiple_of(240) {
 // SAFETY: forwarded from this function's contract.
            unsafe { self.vignette_off() };
        }
 // The clock pause: the frozen time of day written back through
 // the title's own setter, so the game clock loops on that hour.
        if let Some((hour, minute, second)) =
            *CLOCK_FREEZE.lock().unwrap_or_else(|e| e.into_inner())
            && let Some(set) = self.at(Site::ClockSet)
        {
            let set: unsafe extern "win64" fn(i32, i32, i32) =
 // SAFETY: the address of the title's function, found by its pattern.
                unsafe { std::mem::transmute(set) };
 // SAFETY: the title's own setter of the time of day.
            unsafe { set(hour, minute, second) };
        }
 // Spawns' live-state clean-up, a few seconds on each: the vehicle
 // the spawn made (the closest one) has its locks and wanted state cleared.
        let due: Vec<u64> = {
            let mut pending = SPAWN_CLEAN.lock().unwrap_or_else(|e| e.into_inner());
            let (ready, keep): (Vec<_>, Vec<_>) = pending.drain(..).partition(|at| frame >= *at);
            *pending = keep;
            ready
        };
        for _ in due {
            let cleaned = (|| -> Result<Option<String>, String> {
 // SAFETY: as above; the player's place, the closest
 // vehicle within 40 m of it, then the strip.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player".into());
                }
                let here = unsafe { self.native(GET_ENTITY_COORDS, &[me[0], me[1], 1]) }?;
                let (x, y) = (
                    f32::from_bits(here[0] as u32),
                    f32::from_bits((here[0] >> 32) as u32),
                );
                let z = f32::from_bits(here[1] as u32);
                let [xb, yb, zb] = [x, y, z].map(f32::to_bits);
                let pos = [u64::from(xb) | u64::from(yb) << 32, u64::from(zb)];
                let veh = unsafe {
                    self.native(
                        GET_CLOSEST_VEHICLE,
                        &[pos[0], pos[1], 40.0f32.to_bits() as u64, 0, 0],
                    )
                }?;
                if veh[0] == 0 {
                    return Ok(None);
                }
 // SAFETY: as above; the strip's natives take the two
 // references' slots.
                let line = unsafe { self.strip_vehicle([veh[0], veh[1]], [me[0], me[1]]) }?;
 // The spawned car is the player's: its tracker goes too, the
 // closest vehicle within the settle's reach (none on a car
 // that came without one, which is not an error here).
                let tracker = match unsafe { self.remove_tracker_near(SPAWN_TRACKER_REACH) } {
                    Ok(n) => format!("{n} tracker mods removed"),
                    Err(why) => format!("tracker: {why}"),
                };
                Ok(Some(format!("{line}; {tracker}")))
            })();
            match cleaned {
                Ok(Some(line)) => log(&format!("update {frame}: spawn clean-up: {line}")),
                Ok(None) => {}
                Err(why) => log(&format!("update {frame}: spawn clean-up: {why}")),
            }
        }
 // A spawn's settle: the vehicle the title dropped is found again
 // and put down in front of the player, at the player's own
 // height + 0.1 m — the ground query kept answering the void's
 // z 0.0 and the car flew forever. The spawn call's own answer
 // is tried as the fresh vehicle's handle first; else the
 // closest vehicle within 150 m, never the one remembered before
 // the spawn.
        let settle: Vec<(u64, u8, u64, u64, u64, Option<SpawnSnap>)> = {
            let mut pending = SPAWN_SETTLE.lock().unwrap_or_else(|e| e.into_inner());
            let (ready, keep): (Vec<_>, Vec<_>) = pending
                .drain(..)
                .partition(|(at, _, _, _, _, _)| frame >= *at);
            *pending = keep;
            ready
        };
        for (_, tries, ignore, answer, model, snap) in settle {
            let snapped = (|| -> Result<Option<String>, String> {
 // SAFETY: as above; the player's place and way forward.
                let me = unsafe { self.native(PLAYER_PED_ID, &[]) }?;
                if me[0] == 0 {
                    return Err("no player".into());
                }
                let here = unsafe { self.native(GET_ENTITY_COORDS, &[me[0], me[1], 1]) }?;
                let (px, py, pz) = (
                    f32::from_bits(here[0] as u32),
                    f32::from_bits((here[0] >> 32) as u32),
                    f32::from_bits(here[1] as u32),
                );
                let fwd = unsafe { self.native(GET_ENTITY_FORWARD_VECTOR, &[me[0], me[1]]) }?;
                let (fx, fy) = (
                    f32::from_bits(fwd[0] as u32),
                    f32::from_bits((fwd[0] >> 32) as u32),
                );
 // A free spot ahead — the same fan the creation request
 // uses, so a settled spawn never lands on the one before
 // it — at the player's height + 0.1 m.
 // Straight ahead at the kind's reach — no spot search:
 // the vehicle lands where the player faces and the
 // wake drops it onto the ground.
                let reach = self.spawn_reach(model);
                let [tx, ty, tz] = [px + fx * reach, py + fy * reach, pz + 1.0];
                log(&format!(
                    "update {frame}: spawn settle: spot {tx:.1} {ty:.1} {tz:.1}"
                ));
 // The fresh vehicle: the spawn's answer when it names a
 // live entity near the player, else the closest within
 // 150 m that is not the one remembered before the spawn.
                let mut veh: Option<(u64, u64, &'static str)> = None;
                if answer != 0 {
                    log(&format!(
                        "update {frame}: spawn settle: trying the answer {answer:#x}"
                    ));
 // SAFETY: as above; the answer tried as a reference.
                    if let Ok(exists) =
                        unsafe { self.native(DOES_ENTITY_EXIST, &[answer, 0]) }
                        && exists[0] != 0
 // A stale or foreign answer can name anything:
 // only a place near the player is taken, else
 // the closest vehicle is tried instead.
                        && let Ok(at) =
                            unsafe { self.native(GET_ENTITY_COORDS, &[answer, 0, 1]) }
                    {
                        let (ax, ay, az) = (
                            f32::from_bits(at[0] as u32),
                            f32::from_bits((at[0] >> 32) as u32),
                            f32::from_bits(at[1] as u32),
                        );
                        let d2 = (ax - px).powi(2) + (ay - py).powi(2) + (az - pz).powi(2);
                        if ax.is_finite() && ay.is_finite() && az.is_finite() && d2 < 250.0 * 250.0
                        {
                            veh = Some((answer, 0, "the spawn's answer"));
                        }
                    }
                }
                if veh.is_none() {
                    let [xb, yb, zb] = [px, py, pz].map(f32::to_bits);
                    let pos = [u64::from(xb) | u64::from(yb) << 32, u64::from(zb)];
 // SAFETY: as above; GET_CLOSEST_VEHICLE's place two
 // slots, a radius, a model hash and flags. The model's
 // key filters the search first (its Hash64 is the
 // same murmur key the spawn cheats use); when that
 // finds nothing — a hash-domain miss — the closest of
 // any model is tried and proven by GET_ENTITY_MODEL,
 // so traffic can still never be taken for the spawn.
                    for (filter, which) in
                        [(model, "the closest"), (0, "the closest, model proven")]
                    {
                        log(&format!(
                            "update {frame}: spawn settle: closest search ({which})"
                        ));
 // SAFETY: as above.
                        let near = unsafe {
                            self.native(
                                GET_CLOSEST_VEHICLE,
                                &[pos[0], pos[1], 150.0f32.to_bits() as u64, filter, 0],
                            )
                        }?;
                        if near[0] == 0 || near[0] == ignore {
                            continue;
                        }
                        log(&format!(
                            "update {frame}: spawn settle: closest gave {:#x} {:#x}, proving model",
                            near[0], near[1]
                        ));
 // SAFETY: as above; GET_ENTITY_MODEL's reference
 // two slots, answering the model's key.
                        let proven = unsafe { self.native(ENTITY_MODEL, &[near[0], near[1]]) }?;
                        if proven[0] != model {
                            continue;
                        }
                        veh = Some((near[0], near[1], which));
                        break;
                    }
 // The pool diff, last resort: the vehicle the call
 // made is the slot that was free before it — found
 // at any distance, past identical models the
 // closest search cannot tell apart. It sees the
 // slot the moment it fills — before the title has
 // finished standing the entity up — so a fresh
 // find waits a few frames: teleporting a
 // half-made entity is what crashes the game.
                    if veh.is_none()
                        && let Some(s) = snap.as_ref()
                    {
                        log(&format!("update {frame}: spawn settle: pool diff search"));
                        if let Some((v0, v1)) = self.spawn_pool_find(s, model, ignore, px, py, pz) {
                            if frame < s.born + 16 {
                                return Err("the fresh spawn is still settling".into());
                            }
                            veh = Some((v0, v1, "the pool diff"));
                        }
                    }
                    if veh.is_none() {
                        return Err("no vehicle of the model near the player yet".into());
                    }
                }
                let (v0, v1, which) = veh.unwrap();
                log(&format!(
                    "update {frame}: spawn settle: vehicle {v0:#x} {v1:#x} ({which}) found"
                ));
 // The search proved the entity a moment ago, but the
 // title can retire it in between: a coord read or a
 // teleport on a dead reference is what takes the game
 // down — check it is still there first.
                let alive = unsafe { self.native(DOES_ENTITY_EXIST, &[v0, v1]) }
                    .map(|out| out[0] != 0)
                    .unwrap_or(false);
                if !alive {
                    return Err("the found vehicle was already gone".into());
                }
                let at = unsafe { self.native(GET_ENTITY_COORDS, &[v0, v1, 1]) }?;
                let (vx, vy, vz) = (
                    f32::from_bits(at[0] as u32),
                    f32::from_bits((at[0] >> 32) as u32),
                    f32::from_bits(at[1] as u32),
                );
                log(&format!(
                    "update {frame}: spawn settle: vehicle at {vx:.1} {vy:.1} {vz:.1}"
                ));
                let (dx, dy, dz) = (vx - tx, vy - ty, vz - tz);
                if dx * dx + dy * dy + dz * dz < 4.0 {
                    log(&format!(
                        "update {frame}: spawn settle: already in place — retiring old spawns"
                    ));
                    self.note_spawned([v0, v1], [tx, ty, tz], reach);
 // SAFETY: as above; every native it calls was
 // answered before on this image.
                    unsafe { self.retire_spawned([v0, v1], [tx, ty, tz], reach) };
                    unsafe { self.defer_wake([v0, v1], frame) };
                    return Ok(Some(format!(
                        "vehicle {v0:#x} {v1:#x} ({which}) already in place"
                    )));
                }
                let [txb, tyb, tzb] = [tx, ty, tz].map(f32::to_bits);
                let place = [u64::from(txb) | u64::from(tyb) << 32, u64::from(tzb)];
                log(&format!(
                    "update {frame}: spawn settle: teleporting {v0:#x} {v1:#x} to {tx:.1} {ty:.1} {tz:.1}"
                ));
 // Retire the earlier spawns BEFORE the drop: the new
 // vehicle lands on the same spot — teleporting onto a
 // car still parked there is a physics explosion, the
 // crash this ordering prevents.
 // SAFETY: as above; every native it calls was answered
 // before on this image.
                unsafe { self.retire_spawned([v0, v1], [tx, ty, tz], reach) };
                log(&format!("update {frame}: spawn settle: old spawns retired"));
 // SAFETY: as above; SET_ENTITY_COORDS' nine slots on the
 // vehicle's reference.
                unsafe {
                    self.native(
                        SET_ENTITY_COORDS,
                        &[v0, v1, place[0], place[1], 0, 0, 0, 1, 0],
                    )
                }?;
                log(&format!(
                    "update {frame}: spawn settle: teleported to {tx:.1} {ty:.1} {tz:.1}"
                ));
                self.note_spawned([v0, v1], [tx, ty, tz], reach);
                unsafe { self.defer_wake([v0, v1], frame) };
                Ok(Some(format!(
                    "vehicle {v0:#x} {v1:#x} ({which}) set 4 m ahead at z {tz:.1}"
                )))
            })();
            match snapped {
                Ok(Some(line)) => log(&format!("update {frame}: spawn settle: {line}")),
                Ok(None) => {}
                Err(why) => {
 // No vehicle found yet: a few more tries, then the
 // spawn is left as the title dropped it.
                    if tries > 1 {
                        SPAWN_SETTLE
                            .lock()
                            .unwrap_or_else(|e| e.into_inner())
                            .push((frame + 8, tries - 1, ignore, answer, model, snap));
                    } else {
                        log(&format!("update {frame}: spawn settle: {why}"));
                    }
                }
            }
        }
 // The deferred physics wakes: a vehicle settled frozen some 15
 // frames ago is unfrozen now the area has streamed it in — a
 // dead reference (the title retired it in between) is dropped,
 // never woken.
        {
            let due: Vec<[u64; 2]> = {
                let mut wakes = SPAWN_WAKE.lock().unwrap_or_else(|e| e.into_inner());
                let (ready, keep): (Vec<_>, Vec<_>) =
                    wakes.drain(..).partition(|(at, _)| frame >= *at);
                *wakes = keep;
                ready.into_iter().map(|(_, veh)| veh).collect()
            };
            for veh in due {
 // SAFETY: as above; DOES_ENTITY_EXIST before the wake's
 // natives touch the reference.
                let alive = unsafe { self.native(DOES_ENTITY_EXIST, &[veh[0], veh[1]]) }
                    .map(|out| out[0] != 0)
                    .unwrap_or(false);
                if alive {
 // SAFETY: as above; the wake's natives were answered
 // before on this image.
                    unsafe { self.wake_vehicle(veh) };
                }
            }
        }
 // The fog reveal's drip: the table's 200 cells a tick, sent
 // as batches until the queued grid is all asked — one FoW
 // layer's pass at a time, the updates gate kept open for the
 // whole drip.
        {
            let mut reveal = REVEAL.lock().unwrap_or_else(|e| e.into_inner());
            let mut finished = None;
            if let Some(pass) = reveal.passes.front_mut() {
 // The updates gate opens once per pass, not every
 // frame: `done` is still 0 only before the first
 // batch lands.
                if pass.done == 0 {
 // SAFETY: forwarded from this function's contract;
 // the toggle and this pass's layer hash.
                    let _ = unsafe { self.native(SET_MINIMAP_FOW_SHOULD_UPDATE, &[1, pass.layer]) };
                }
 // The table's pace: 200 cells a tick — the drip goes
 // the same count a frame.
                let mut batch = Vec::with_capacity(200);
                for _ in 0..200 {
                    match pass.points.pop_front() {
                        Some(p) => batch.push(p),
                        None => break,
                    }
                }
                for (pos, z) in batch {
 // The table's skip: a cell the fog already shows
 // is not asked again — most of the grid is open
 // on a repeat reveal, and the skip is what keeps
 // those fast.
                    if self.natives.find(GET_MINIMAP_IS_FOW_REVEALED).is_some() {
 // SAFETY: forwarded from this function's
 // contract; same argument shape as the reveal.
                        let open = unsafe {
                            self.native(GET_MINIMAP_IS_FOW_REVEALED, &[pos, z, pass.layer])
                        }
                        .map(|out| out.first().copied().unwrap_or(0) != 0)
                        .unwrap_or(false);
                        if open {
                            pass.done += 1;
                            continue;
                        }
                    }
 // SAFETY: forwarded from this function's contract;
 // the reveal's pos two slots and the FoW layer hash.
                    match unsafe {
                        self.native(SET_MINIMAP_FOW_REVEAL_COORDINATE, &[pos, z, pass.layer])
                    } {
                        Ok(_) => pass.done += 1,
                        Err(_) => pass.failed += 1,
                    }
                }
                if pass.points.is_empty() {
                    finished = Some((pass.layer, pass.label, pass.done, pass.total, pass.failed));
                }
            }
            if let Some((layer, label, done, total, failed)) = finished {
                reveal.passes.pop_front();
                log(&format!(
                    "update {frame}: fog pass {label} (layer {layer:#x}): {done} of {total} points, {failed} failed"
                ));
                if reveal.passes.is_empty() {
                    log(&format!(
                        "update {frame}: map reveal done: every layer tried"
                    ));
                }
            }
        }
        if CLOCK_SYNC.load(Ordering::Relaxed) && self.sites.has(CLOCK_SITES) {
            let (hour, minute, second) = local_time();
            if self
                .clock()
                .is_some_and(|(h, m, _)| (h, m) != (hour, minute))
            {
 // SAFETY: forwarded from this function's contract.
                let _ = unsafe {
                    self.perform(
                        &Request::Time {
                            hour,
                            minute,
                            second,
                        },
                        frame,
                    )
                };
            }
        }
 // A teleport whose spot gave no height (z = 0): set the ped back
 // on the ground once the area has had time to stream in; the
 // ground takes a few tries when the spot is far off.
        let snap = SNAP_AT.load(Ordering::Relaxed);
        if snap != 0 && frame >= snap {
            SNAP_AT.store(0, Ordering::Relaxed);
            let left = SNAP_LEFT.load(Ordering::Relaxed);
            if left > 1 {
                SNAP_LEFT.store(left - 1, Ordering::Relaxed);
                SNAP_AT.store(frame + 45, Ordering::Relaxed);
            }
 // The ground again: the spot's collision has had time to
 // stream in, so the query that failed at teleport time can
 // hit now and set the ped down exactly.
            let xy = *SNAP_XY.lock().unwrap_or_else(|e| e.into_inner());
            let mut landed = false;
            if let Some((x, y)) = xy {
 // The area keeps streaming in while the retries run:
 // the collision and a scene sphere are asked for again
 // at every attempt, not only once at teleport time.
                let [xb0, yb0, zb0] = [x, y, 0.0].map(f32::to_bits);
                let spot = [u64::from(xb0) | u64::from(yb0) << 32, u64::from(zb0)];
 // SAFETY: forwarded from this function's contract; both
 // take the place's two slots.
                let _ = unsafe { self.native(REQUEST_COLLISION_AT_COORD, &spot) };
                let _ = unsafe {
                    self.native(
                        LOAD_SCENE_START_SPHERE,
                        &[spot[0], spot[1], 500.0f32.to_bits() as u64, 0],
                    )
                };
                let [xb, yb, _] = [x, y, 0.0].map(f32::to_bits);
                let mut ground = [0u64; 2];
                let mut normal = [0u64; 2];
                let args = [
                    u64::from(xb) | u64::from(yb) << 32,
                    3000.0f32.to_bits() as u64,
                    std::ptr::from_mut(&mut ground).cast::<u8>() as usize as u64,
                    std::ptr::from_mut(&mut normal).cast::<u8>() as usize as u64,
                ];
 // SAFETY: forwarded from this function's contract; the
 // native writes two Vector3s through the two pointers.
                let gz = unsafe { self.native(GET_GROUND_Z_AND_NORMAL, &args) }
                    .ok()
                    .filter(|out| out[0] != 0)
                    .map(|_| f32::from_bits(ground[1] as u32))
 // Exact 0.0 is the failed query's leftover, never a
 // ground — the retry keeps going instead.
                    .filter(|g| g.is_finite() && g.abs() > 0.01 && g.abs() < 1.0e5);
                if let Some(gz) = gz {
 // SAFETY: as above; the ped's two slots and the
 // place's, as the teleport writes them.
                    if let Ok(me) = unsafe { self.native(PLAYER_PED_ID, &[]) }
                        && me[0] != 0
                    {
                        let [xa, ya, za] = [x, y, gz + 0.5].map(f32::to_bits);
                        let place = [u64::from(xa) | u64::from(ya) << 32, u64::from(za)];
 // SAFETY: as above; SET_ENTITY_COORDS' nine slots.
                        let _ = unsafe {
                            self.native(
                                SET_ENTITY_COORDS,
                                &[me[0], me[1], place[0], place[1], 0, 0, 0, 1, 0],
                            )
                        };
                        landed = true;
                        log(&format!(
                            "update {frame}: ground snap set the ped at z {gz:.1}"
                        ));
                    }
                }
            }
            if !landed {
 // SAFETY: forwarded from this function's contract.
                if let Err(why) = unsafe {
                    self.perform(
                        &Request::NativeOn {
                            target: NativeTarget::Ped,
                            hash: PLACE_ENTITY_ON_GROUND_PROPERLY,
                            args: vec![1],
                        },
                        frame,
                    )
                } {
                    log(&format!("update {frame}: ground snap: {why}"));
                }
            }
            if left <= 1 {
                *SNAP_XY.lock().unwrap_or_else(|e| e.into_inner()) = None;
 // SAFETY: as above; the scene load is let go.
                let _ = unsafe { self.native(LOAD_SCENE_STOP, &[]) };
            }
        }
        let mut warp = WARP.lock().unwrap_or_else(|e| e.into_inner());
        if let Some((to, left)) = *warp {
            let mut bytes = [0u8; 12];
            for (i, v) in to.iter().enumerate() {
                bytes[i * 4..i * 4 + 4].copy_from_slice(&v.to_le_bytes());
            }
            let written = self
                .ped()
                .is_some_and(|ped| mem::write(ped + places::ENTITY_POSITION_AT, &bytes));
            if left <= 1 || !written {
                log(&format!(
                    "update {frame}: position write ended (written {written}); the ped is at {:?}",
                    self.position()
                ));
                *warp = None;
            } else {
                *warp = Some((to, left - 1));
            }
        }
    }
}

fn warp_allowed() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("CPTNTRAINER_GAME_ACTIONS_WARP").is_some_and(|v| v == "1"))
}

/// Whether the title's thread has something of ours to do this frame.
fn work_waits(frame: u64) -> bool {
 // The shutdown's drain outranks the trainer's switch: uninject turns
 // the switch off before it asks, and the kept-up cheats still owe the
 // title their off calls.
    if FLAGS_DRAIN.load(Ordering::Relaxed) {
        return true;
    }
 // The trainer's switch off: nothing is deferred, so the title pays
 // nothing for us.
    if !crate::trainer_enabled() {
        return false;
    }
 // Never waits for the menu's thread: a queue it holds now is looked at
 // next frame.
    let asked = QUEUE.try_lock().is_ok_and(|q| !q.is_empty());
    asked
 // The shutdown's drain must run even with nothing else pending.
        || FLAGS_DRAIN.load(Ordering::Relaxed)
        || SAMPLE.load(Ordering::Relaxed)
        || WARP.try_lock().is_ok_and(|w| w.is_some())
 // What is kept up is looked at twice a second or so.
        || (frame.is_multiple_of(30) && (NEVER_WANTED.load(Ordering::Relaxed) || CLOCK_SYNC.load(Ordering::Relaxed) || WANTED_CAP.load(Ordering::Relaxed) >= 0 || CAP_WAS.load(Ordering::Relaxed) >= 0))
        || (GOD.load(Ordering::Relaxed) && frame >= GOD_AT.load(Ordering::Relaxed) + GOD_EVERY)
        || SNAP_AT.load(Ordering::Relaxed) != 0
        || (FLAGS_ANY.load(Ordering::Relaxed) && frame >= FLAGS_AT.load(Ordering::Relaxed) + GOD_EVERY)
 // No traffic's densities are "this frame" natives: every update.
        || NO_TRAFFIC.load(Ordering::Relaxed)
        || (WORLD_ON.load(Ordering::Relaxed) && crate::is_open() && frame >= WORLD_AT.load(Ordering::Relaxed) + WORLD_EVERY)
 // A spawn's clean-up is due, or the clock is frozen on its hour.
        || SPAWN_CLEAN.try_lock().is_ok_and(|c| !c.is_empty())
        || SPAWN_SETTLE.try_lock().is_ok_and(|c| !c.is_empty())
        || SPAWN_WAKE.try_lock().is_ok_and(|c| !c.is_empty())
        || REVEAL.try_lock().is_ok_and(|r| !r.passes.is_empty())
 // The CE ports' kept-up states: the weapon damage multiplier
 // polls the weapon in hand, slow motion re-asserts the scale.
        || WPN_DMG_ON.load(Ordering::Relaxed)
        || WPN_DMG_LAST.load(Ordering::Relaxed) != 0
        || SLOWMO_ON.load(Ordering::Relaxed)
        || SKIP_CUTSCENES.load(Ordering::Relaxed)
        || HIDE_HUD.load(Ordering::Relaxed)
        || NO_BARS.load(Ordering::Relaxed)
        || FAST_RUN.load(Ordering::Relaxed)
        || RUN_HELD.try_lock().is_ok_and(|h| h.is_some())
        || SPEEDO_ON.load(Ordering::Relaxed)
        || ESP_MODE.load(Ordering::Relaxed) != 0
        || SUPER_STRENGTH.load(Ordering::Relaxed)
        || FAIL_SKIP.load(Ordering::Relaxed)
        || RIOT_ON.load(Ordering::Relaxed)
        || RIOTERS.try_lock().is_ok_and(|r| !r.is_empty())
        || SPAWN_JOBS.try_lock().is_ok_and(|j| !j.is_empty())
        || NITRO.load(Ordering::Relaxed)
        || CLOCK_FREEZE.try_lock().is_ok_and(|c| c.is_some())
 // The CptnTrainer ports' asynchronous work: noclip moves every
 // update, and the cash/weapon/criminal grants advance per frame.
        || NOCLIP.load(Ordering::Relaxed)
        || CASH.try_lock().is_ok_and(|c| c.is_some())
        || VEHICLE_SPAWN.try_lock().is_ok_and(|s| s.is_some())
        || WEAPON_ACQ.try_lock().is_ok_and(|w| w.is_some())
        || CRIMINAL_RECORDS.try_lock().is_ok_and(|r| r.iter().any(|x| x.is_some()))
 // A saved body must wake the deferred worker after injection,
 // even when the player left every toggle off. Check once a second.
        || (frame.is_multiple_of(60)
            && RESTORE_AT.load(Ordering::Relaxed) != u64::MAX
            && BODY_SAVED.try_lock().is_ok_and(|body| body.is_some()))
}

/// How many of the title's updates apart god mode is given to the player
/// again while it is on.
const GOD_EVERY: u64 = 60;

/// The title's update step calls this in place of its cheat input
/// function.
pub(super) extern "win64" fn frame_hook() {
    let Some(game) = GAME.get() else { return };
 // SAFETY: the title's own function, called where the title called it,
 // with what it takes: nothing.
    unsafe { (game.cheats_update)() };
    let frame = FRAMES.fetch_add(1, Ordering::Relaxed) + 1;
 // The title's update step is its frame: the FPS panel counts it.
    crate::knobs::note_frame();
    if BROKEN.load(Ordering::Relaxed) || quit_requested() || !work_waits(frame) {
        return;
    }
    HOOK_THREAD.store(thread_id(), Ordering::Relaxed);
 // The closure's words point into the never-freed page when it could
 // be made: the title's queue may hold the entry past our unload.
    let page = closure_page();
    let closure = if page != 0 {
 // SAFETY: the trampolines are executable code of ours, made for
 // exactly these signatures.
        unsafe {
            Closure {
                data: TICKET.as_ptr().cast(),
                call: std::mem::transmute::<usize, unsafe extern "win64" fn(*mut u32)>(
                    page + CLOSURE_CALL,
                ),
                copy: std::mem::transmute::<usize, unsafe extern "win64" fn(*mut u32, *const u32)>(
                    page + CLOSURE_COPY,
                ),
                drop: std::mem::transmute::<usize, unsafe extern "win64" fn(*mut u32)>(
                    page + CLOSURE_DROP,
                ),
            }
        }
    } else {
        Closure {
            data: TICKET.as_ptr().cast(),
            call: deferred,
            copy: copy_ticket,
            drop: drop_ticket,
        }
    };
    IN_HOOK.store(true, Ordering::Relaxed);
 // SAFETY: the title's deferred call, as its cheat input function calls
 // it for a typed cheat: the cheats' queue and a closure of four words,
 // which it copies before it returns.
    unsafe { (game.defer)(places::CHEAT_QUEUE, &closure) };
    IN_HOOK.store(false, Ordering::Relaxed);
}

/// What the title's queue calls: at once when the thread is not inside a
/// parallel update, else at the queue's next point of rest.
unsafe extern "win64" fn deferred(_ticket: *mut u32) {
    if quit_requested() {
        return;
    }
    let Some(game) = GAME.get() else { return };
    if IN_HOOK.load(Ordering::Relaxed) {
        RAN_AT_ONCE.fetch_add(1, Ordering::Relaxed);
    } else {
        RAN_LATER.fetch_add(1, Ordering::Relaxed);
    }
    WORK_THREAD.store(thread_id(), Ordering::Relaxed);
 // SAFETY: this is the deferred call, on the title's thread.
    if let Err(panic) = catch_unwind(AssertUnwindSafe(|| unsafe { game.work() })) {
        BROKEN.store(true, Ordering::Relaxed);
        let why = panic
            .downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| panic.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "non-string panic".into());
        log(&format!("work panicked: {why}"));
        eprintln!(
            "CptnTrainer: game actions: the trainer's work in the title failed; nothing more is done there"
        );
    }
}

/// Copies the closure's argument into the title's queue.
unsafe extern "win64" fn copy_ticket(to: *mut u32, from: *const u32) {
    if !to.is_null() && !from.is_null() {
 // SAFETY: the queue's storage for one entry and our ticket: four bytes each.
        unsafe { to.write_unaligned(from.read_unaligned()) };
    }
}

unsafe extern "win64" fn drop_ticket(_ticket: *mut u32) {}

fn ask(request: Request) {
    if !crate::trainer_enabled() {
        return;
    }
    QUEUE
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .push_back(request);
}

/// Where the player's ped is, when the game actions are on and there is
/// one: its place in the world when the natives for it were found (read on
/// the title's thread, the last one read; `None` until then), as the
/// teleport takes it; else the place as the ped keeps it (the title's own
/// global, which its own position function reads). Never one of them for
/// the other.
pub fn position() -> Option<[f32; 3]> {
    if !crate::trainer_enabled() {
        return None;
    }
    let game = GAME.get()?;
    if WORLD_ON.load(Ordering::Relaxed) {
        return *WORLD.lock().unwrap_or_else(|e| e.into_inner());
    }
    game.position()
}

/// The horizontal direction the ped faces, as a unit vector.
pub fn heading() -> Option<[f32; 2]> {
    if !crate::trainer_enabled() {
        return None;
    }
    let v = GAME.get()?.forward()?;
    let len = (v[0] * v[0] + v[1] * v[1]).sqrt();
    (len > 1.0e-3).then(|| [v[0] / len, v[1] / len])
}

/// A teleport through the game actions: the title's own (SET_ENTITY_COORDS)
/// when its natives were found, else the experiment of writing the ped's
/// position (`CPTNTRAINER_GAME_ACTIONS_WARP=1`); `None` when neither can be
/// done.
pub fn warp(to: [f32; 3], hold_ms: u32) -> Option<Result<String, String>> {
    if !crate::trainer_enabled() {
        return None;
    }
    let game = GAME.get()?;
    if [PLAYER_PED_ID, SET_ENTITY_COORDS]
        .iter()
        .all(|&hash| game.natives.find(hash).is_some())
    {
        return Some(game.ready(&[], true).map(|()| {
            ask(Request::Teleport { to });
            format!(
                "asked the title to set the player at ({:.1}, {:.1}, {:.1})",
                to[0], to[1], to[2]
            )
        }));
    }
    if !warp_allowed() {
        return None;
    }
    Some(game.ready(&[Site::PlayerPed], true).map(|()| {
 // About 30 updates a second.
        ask(Request::Warp { to, relative: false, frames: (hold_ms / 33).clamp(1, 600) });
        format!("asked the title's thread to write the ped's position ({:.1}, {:.1}, {:.1}); an experiment", to[0], to[1], to[2])
    }))
}

/// The reason every game item gives while the trainer's switch is off.
const TRAINER_OFF: &str =
    "The trainer is off: Settings > Trainer actions, or CPTNTRAINER_TRAINER=OFF.";

fn available(id: &str) -> Option<Result<(), String>> {
    if !crate::trainer_enabled() {
        return Some(Err(TRAINER_OFF.into()));
    }
    let game = GAME.get()?;
    let answer = match id {
        "player.heal" => game.ready(CHEAT_SITES, true),
        "player.god" => game.ready(&[], true).and_then(|()| {
            [PLAYER_PED_ID, SET_ENTITY_INVINCIBLE]
                .iter()
                .all(|&hash| game.natives.find(hash).is_some())
                .then_some(())
                .ok_or_else(|| {
                    "Not in this executable: the title's natives for it were not found.".to_owned()
                })
        }),
        id if SPAWNS.contains(&id) => game.ready(CHEAT_SITES, true),
        "player.wanted" | "player.clear_wanted" | "player.never_wanted" => {
            game.ready(WANTED_SITES, true)
        }
        id if CRASHED.contains(&id) => Err("Disabled: it crashes the game on this build.".into()),
        id if flag(id).is_some() || ONESHOTS.contains(&id) => {
            game.ready(&[], true).and_then(|()| natives_found(game, id))
        }
 // The money rows never scan on render: the item is always
 // pressable and the (heavy) memory search runs only when the
 // command is applied — see the apply arms below.
        "player.cash" | "player.bank" => Ok(()),
 // The Give Item money rows are technique probes: each reports
 // its own misses when pressed, so nothing greys out up front.
        id if id.starts_with("give.") => Ok(()),
        "player.money" => [SET_PED_MONEY, GET_PED_MONEY, PLAYER_PED_ID]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            }),
 // Same for the legacy live-vehicle cleanup id; it only needs the
 // player's side and does not edit a saved garage record.
        "vehicle.remove_tracer" => [PLAYER_PED_ID, GET_ENTITY_COORDS]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            }),
        "vehicle.fuel" => [
            SET_MIN_FUEL_LEVEL,
            SET_PETROL_LEVEL_FRACTION,
            SET_NITROUS_LEVEL,
            GET_PLAYERS_LAST_VEHICLE,
        ]
        .iter()
        .all(|&hash| game.natives.find(hash).is_some())
        .then_some(())
        .ok_or_else(|| {
            "Not in this executable: the title's natives for it were not found.".to_owned()
        }),
        "vehicle.nitro" => [VEHICLE_MOD_ADD, SET_NITROUS_LEVEL, GET_PLAYERS_LAST_VEHICLE]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            }),
        "teleport.waypoint" => [
            IS_WAYPOINT_ACTIVE,
            GET_ACTIVE_WAYPOINT_COORDS,
            PLAYER_PED_ID,
            SET_ENTITY_COORDS,
        ]
        .iter()
        .all(|&hash| game.natives.find(hash).is_some())
        .then_some(())
        .ok_or_else(|| {
            "Not in this executable: the title's natives for it were not found.".to_owned()
        }),
        "spawn.cheat" | "spawn.sanchez" => game.ready(CHEAT_SITES, true),
        id if id.starts_with("spawn.model.") => game.ready(CHEAT_SITES, true),
        "display.no_vignette" => [ANIMPOSTFX_GET_STACKHASH, SET_ANIMPOSTFX_STRENGTH]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            }),
        "world.no_traffic" => [
            SET_VEHICLE_DENSITY_MULTIPLIER_THIS_FRAME,
            SET_RANDOM_VEHICLE_DENSITY_MULTIPLIER_THIS_FRAME,
            SET_PARKED_VEHICLE_DENSITY_MULTIPLIER_THIS_FRAME,
        ]
        .iter()
        .all(|&hash| game.natives.find(hash).is_some())
        .then_some(())
        .ok_or_else(|| {
            "Not in this executable: the title's natives for it were not found.".to_owned()
        }),
        "time.hour" | "time.forward" | "time.back" | "time.system" => {
            game.ready(CLOCK_SITES, false)
        }
        "time.paused" => game.ready(PAUSE_SITES, false),
        "weather.type" | "weather.freeze" => game.ready(WEATHER_SITES, false).and_then(|()| {
            game.weather()
                .map(|_| ())
                .ok_or_else(|| "Not yet: the title's weather types are not loaded.".to_owned())
        }),
 // The fog reveal needs the player's place for its height and
 // the fog-of-war natives themselves.
        "world.reveal_map" => [
            PLAYER_PED_ID,
            GET_ENTITY_COORDS,
            SET_MINIMAP_FOW_REVEAL_COORDINATE,
        ]
        .iter()
        .all(|&hash| game.natives.find(hash).is_some())
        .then_some(())
        .ok_or_else(|| {
            "Not in this executable: the title's natives for it were not found.".to_owned()
        }),
 // Toggles with no backend on this build: shown greyed, not
 // silently flipping.
        "vehicle.spawn_inside" | "weapons.explosive_melee" | "world.blackout" => {
            Err("Not wired on this build.".into())
        }

 // functions must sit inside this image.
        "gm.noclip" => [
            FREEZE_ENTITY_POSITION,
            SET_ENTITY_COLLISION,
            SET_ENTITY_VELOCITY,
            GET_GAMEPLAY_CAM_ROT,
            MOVE_ENTITY,
            GET_ENTITY_COORDS,
            PLAYER_PED_ID,
            GET_VEHICLE_PED_IS_IN,
        ]
        .iter()
        .all(|&hash| game.natives.find(hash).is_some())
        .then_some(())
        .ok_or_else(|| {
            "Not in this executable: the title's natives for it were not found.".to_owned()
        }),
        "gm.relationship" => [RELATION_SET, RELATION_GRADE, RELATION_GET]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            }),
        id if gm_attr(id).is_some() => [RANK_SET, STAT_SET]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            }),
        id if gm_weapon(id).is_some() => [DOES_ENTITY_EXIST, HAS_PED_GOT_WEAPON, IS_WEAPON_VALID]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            }),
 // The CE table's criminal status: the natives it calls are
 // unnamed and may not all be registered — the item stays
 // usable and a missing one answers with its own error instead
 // of greying the whole row out.
        "gm.crim_status" => game.ready(&[], true),
        "weapons.dmg_mult" | "weapons.dmg_mult_mult" => game.ready(&[], true).and_then(|()| {
            [
                PLAYER_PED_ID,
                GET_CURRENT_PED_WEAPON,
                SET_WEAPON_DAMAGE_MODIFIER,
            ]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            })
        }),
        "world.slow_motion" | "world.slowmo_scale" => game.ready(&[], true).and_then(|()| {
            game.natives
                .find(SET_TIME_SCALE)
                .is_some()
                .then_some(())
                .ok_or_else(|| {
                    "Not in this executable: the title's natives for it were not found.".to_owned()
                })
        }),
        "world.clear_area" | "world.clear_radius" => game.ready(&[], true).and_then(|()| {
 // The table's own pass deletes out of the vehicle pool —
 // CLEAR_AREA itself may not be registered, so it is only
 // an extra: the item needs the ped's place and at least
 // one way to remove an entity.
            let base = [PLAYER_PED_ID, GET_ENTITY_COORDS]
                .iter()
                .all(|&hash| game.natives.find(hash).is_some());
            let deleter = game.natives.find(CLEAR_AREA).is_some()
                || DELETE_ENTITY
                    .iter()
                    .any(|&hash| game.natives.find(hash).is_some());
            (base && deleter).then_some(()).ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            })
        }),
 // The palmline ports' memory-driven toggles: the work loop's
 // own verification no-ops them on another build, so the cheat
 // thread alone decides.
        "player.fast_run" | "misc.no_black_bars" => game.ready(&[], true),
 // A pure settings toggle: no native, no hook — it must never be
 // greyed, or the saved body can neither be armed nor erased.
        "people.save_bodyswap" => Ok(()),
        "misc.hide_hud" => game.ready(&[], true).and_then(|()| {
            game.natives
                .find(PHOTO_MODE_THIS_FRAME)
                .is_some()
                .then_some(())
                .ok_or_else(|| {
                    "Not in this executable: the title's natives for it were not found.".to_owned()
                })
        }),
        "misc.skip_cutscenes" => game.ready(&[], true).and_then(|()| {
            [
                IS_CUTSCENE_PLAYING,
                IS_SCREEN_FADED_OUT,
                SET_CONTROL_VALUE_NEXT_FRAME,
            ]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            })
        }),
        "vehicle.speedo" => game.ready(&[], true).and_then(|()| {
            [PLAYER_PED_ID, GET_VEHICLE_PED_IS_USING, GET_ENTITY_SPEED]
                .iter()
                .all(|&hash| game.natives.find(hash).is_some())
                .then_some(())
                .ok_or_else(|| {
                    "Not in this executable: the title's natives for it were not found.".to_owned()
                })
        }),
        "display.esp" | "display.esp_range" => game.ready(&[], true).and_then(|()| {
            [
                PLAYER_PED_ID,
                IS_PED_DEAD_OR_DYING,
                IS_PED_A_COP,
                IS_PED_IN_COMBAT,
                IS_LAW_ENFORCEMENT_VEHICLE,
                IS_PED_IN_VEHICLE,
            ]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            })
        }),
        "player.super_strength" => game.ready(&[], true).and_then(|()| {
            [
                PLAYER_PED_ID,
                GET_MELEE_TARGET_FOR_PED,
                GET_ENTITY_HEALTH,
                HAS_ENTITY_BEEN_DAMAGED_BY_ENTITY,
                GET_ENTITY_COORDS,
                SET_PED_CAN_RAGDOLL,
                SET_ENTITY_VELOCITY,
                APPLY_FORCE_TO_ENTITY_CENTER_OF_MASS,
            ]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            })
        }),
        "vehicle.autopilot" => game.ready(&[], true).and_then(|()| {
            [
                PLAYER_PED_ID,
                GET_VEHICLE_PED_IS_USING,
                IS_WAYPOINT_ACTIVE,
                GET_ACTIVE_WAYPOINT_COORDS,
                TASK_VEHICLE_DRIVE_TO_DESTINATION,
                CLEAR_PED_TASKS,
            ]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            })
        }),
        "vehicle.auto_repair" | "vehicle.always_clean" => game.ready(&[], true),
        "player.fly" | "player.fly_speed" => game.ready(&[], true),
        "people.story_killable" => game.ready(&[], true),
        "teleport.slot_rename" => game.ready(&[], true),
        "people.slot_save" => game.ready(&[], true).and_then(|()| {
            SWAP_ORIGINAL
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .is_some()
                .then_some(())
                .ok_or_else(|| {
                    "Play as a person first; only the character you control can be saved here."
                        .to_owned()
                })
        }),
        "people.slot_rename" => game.ready(&[], true),
        id if id.starts_with("people.spawnped_") => {
            if catalog_spawn_key(id).is_none() {
                Err("This model is not in the built-in character catalog.".into())
            } else {
                game.ready(&[], true).and_then(|()| {
                    if !scriptthread::open() {
                        return Err(
                            "The title's script threads are not ready for spawning.".into(),
                        );
                    }
                    [IS_MODEL_VALID, IS_MODEL_A_PED]
                        .iter()
                        .all(|&hash| game.natives.find(hash).is_some())
                        .then_some(())
                        .ok_or_else(|| {
                            "Not in this executable: the title's model checks were not found."
                                .to_owned()
                        })
                })
            }
        }
        id if id.starts_with("people.model_") => {
            if catalog_model_key(id).is_none() {
                Err("This model is not in the built-in character catalog.".into())
            } else {
                game.ready(&[], true).and_then(|()| {
                    if !scriptthread::open() {
                        return Err(
                            "The title's script threads are not ready for model changes.".into(),
                        );
                    }
                    [IS_MODEL_VALID, IS_MODEL_A_PED]
                        .iter()
                        .all(|&hash| game.natives.find(hash).is_some())
                        .then_some(())
                        .ok_or_else(|| {
                            "Not in this executable: the title's model checks were not found."
                                .to_owned()
                        })
                })
            }
        }
        id if slot_of(id).is_some_and(|(position, _)| !position) => {
            let (_, i) = slot_of(id).expect("the character slot was matched");
            if PED_SLOTS[i]
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .is_none()
            {
                Err("This character slot is empty. Save a character here first.".into())
            } else {
                game.ready(&[], true)
            }
        }
        "camera.freecam" => game.ready(&[], true),
        "preset.drive" | "preset.chaos" | "preset.calm" => game.ready(&[], true),
        "vehicle.remove_last_spawn" | "vehicle.remove_all_spawns" => game.ready(&[], true),
        "teleport.forward50"
        | "teleport.up20"
        | "vehicle.bring_nearest"
        | "vehicle.enter_last_spawn" => game.ready(&[], true),
        "vehicle.engine" | "vehicle.doors" | "vehicle.lights" | "vehicle.hazards" => {
            game.ready(&[], true).and_then(|()| {
                [
                    PLAYER_PED_ID,
                    GET_VEHICLE_PED_IS_IN,
                    SET_VEHICLE_ENGINE_ON,
                    IS_VEHICLE_ENGINE_ON,
                    SET_VEHICLE_LIGHTS,
                    SET_VEHICLE_INDICATOR_LIGHTS,
                    SET_VEHICLE_DOOR_OPEN,
                    SET_VEHICLE_DOORS_SHUT,
                    GET_VEHICLE_DOOR_ANGLE_RATIO,
                ]
                .iter()
                .all(|&hash| game.natives.find(hash).is_some())
                .then_some(())
                .ok_or_else(|| {
                    "Not in this executable: the title's natives for it were not found.".to_owned()
                })
            })
        }
        "misc.auto_skip" => game.ready(&[], true).and_then(|()| {
            [
                PLAYER_PED_ID,
                IS_PED_DEAD_OR_DYING,
                IS_PLAYER_BEING_ARRESTED,
                IS_SCREEN_FADED_OUT,
                SET_CONTROL_VALUE_NEXT_FRAME,
            ]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            })
        }),
        "teleport.slot" | "teleport.slot_save" | "teleport.slot1" | "teleport.slot2"
        | "teleport.slot3" | "teleport.slot4" | "teleport.slot5" | "teleport.slot6"
        | "teleport.slot7" | "teleport.slot8" | "teleport.slot9" | "teleport.slot10" => {
            game.ready(&[], true)
        }
        "teleport.objective" => game.ready(&[], true).and_then(|()| {
            [
                HAS_ROUTE_IN_GPS_SLOT,
                GET_ROUTE_END,
                PLAYER_PED_ID,
                SET_ENTITY_COORDS,
            ]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            })
        }),
        "world.nuke" => game.ready(&[], true).and_then(|()| {
            [
                IS_WAYPOINT_ACTIVE,
                GET_ACTIVE_WAYPOINT_COORDS,
                ADD_EXPLOSION,
            ]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            })
        }),
        "vehicle.make_mine" | "vehicle.bring_mine" | "vehicle.forget_mine"
        | "vehicle.remove_tracker" => {
            game.ready(&[], true).and_then(|()| {
                [
                    PLAYER_PED_ID,
                    DOES_ENTITY_EXIST,
                    SET_ENTITY_COORDS,
                    SET_ON_GROUND_PROPERLY,
                    GET_VEHICLE_PED_IS_IN,
                ]
                .iter()
                .all(|&hash| game.natives.find(hash).is_some())
                .then_some(())
                .ok_or_else(|| {
                    "Not in this executable: the title's natives for it were not found.".to_owned()
                })
            })
        }
        "misc.skip_checkpoint" => game.ready(&[], true).and_then(|()| {
            [GET_PLAYER_INDEX, SUBMIT_SCRIPT_EVENT]
                .iter()
                .all(|&hash| game.natives.find(hash).is_some())
                .then_some(())
                .ok_or_else(|| {
                    "Not in this executable: the title's natives for it were not found.".to_owned()
                })
        }),
        "people.spawn_copy"
        | "people.spawn_mandy"
        | "people.spawn_vicki"
        | "people.spawn_enemy"
        | "people.guards"
        | "people.guards_count"
        | "people.guards_dismiss" => game.ready(&[], true).and_then(|()| {
            [
                PLAYER_PED_ID,
                CREATE_PED,
                DOES_ENTITY_EXIST,
                DELETE_PED,
                GIVE_WEAPON_COLLECTION,
            ]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            })
        }),
        "people.riot" => game.ready(&[], true).and_then(|()| {
            [
                PLAYER_PED_ID,
                DOES_ENTITY_EXIST,
                IS_PED_DEAD_OR_DYING,
                IS_PED_HUMAN,
                IS_PED_A_PLAYER,
                IS_ENTITY_A_MISSION_ENTITY,
                GIVE_WEAPON_COLLECTION,
                TASK_COMBAT_PED,
                SET_PED_KEEP_TASK,
                CLEAR_PED_TASKS,
            ]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            })
        }),
        "people.play_nearest" | "people.back_to_me" => game.ready(&[], true).and_then(|()| {
            [
                PLAYER_PED_ID,
                GET_PLAYER_INDEX,
                CHANGE_PLAYER_TO_PED,
                IS_PLAYER_SWITCH_IN_PROGRESS,
                CHARACTER_IS_SWITCHING,
                IS_CUTSCENE_PLAYING,
                IS_SCREEN_FADED_OUT,
                HAS_ROUTE_IN_GPS_SLOT,
                GET_VEHICLE_PED_IS_USING,
                DOES_ENTITY_EXIST,
                IS_PED_DEAD_OR_DYING,
                IS_PED_HUMAN,
                GET_OFFSET_FROM_ENTITY_IN_WORLD_COORDS,
                GET_PERSCHAR_INDEX_FROM_PED_INDEX,
                GET_PERSCHAR_INFO_HASH,
            ]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some())
            .then_some(())
            .ok_or_else(|| {
                "Not in this executable: the title's natives for it were not found.".to_owned()
            })
        }),
        _ => return None,
    };
 // Every game item needs the player's ped in the world: on the
 // loading screens and menus they all grey out, whatever their
 // own checks said.
    if answer.is_ok() && game.ped().is_none() {
        return Some(Err("Not yet: there is no player in the world.".into()));
    }
    Some(answer)
}

/// Left/Right on a money item: the wallet's scan runs here so the
/// arrows have a real value to move from — Enter still writes it.
fn wake(id: &str) {
    if matches!(id, "player.cash" | "player.bank") {
    }
}

fn value(id: &str) -> Option<Value> {
    if !crate::trainer_enabled() {
        return Some(Value::None);
    }
    let game = GAME.get()?;
    Some(match id {
        "player.wanted" => {
 // Read on the title's thread at its next update; shown from then on.
            SAMPLE.store(true, Ordering::Relaxed);
            Value::Number(f64::from(WANTED.load(Ordering::Relaxed).max(0)))
        }
        "player.never_wanted" => Value::Bool(NEVER_WANTED.load(Ordering::Relaxed)),
        "player.god" => Value::Bool(GOD.load(Ordering::Relaxed)),
 // 0 until the wallet's scan has run (on the press): a Number
 // the Left/Right scroll can draft from — "--" would leave the
 // arrows dead before the first Enter.
        "player.cash" => {
 // Read on the title's thread at its next update; the
 // memory-scan wallet answers only when it has found the
 // object.
            CASH_SAMPLE.store(true, Ordering::Relaxed);
            let stat = CASH_BAL.load(Ordering::Relaxed);
            if stat >= 0 {
                Value::Number(stat as f64)
            } else {
                Value::Number(0.0)
            }
        }
        "player.bank" => {
 // Read on the title's thread at its next update; shown from
 // then on. The memory-scan wallet answers only when it has
 // found the object.
            BANK_SAMPLE.store(true, Ordering::Relaxed);
            let stat = BANK.load(Ordering::Relaxed);
            if stat >= 0 {
                Value::Number(stat as f64)
            } else {
                Value::Number(0.0)
            }
        }
        id if flag(id).is_some() => Value::Bool(
            FLAGS_ON
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .contains(id),
        ),
        "player.money" => {
 // Read on the title's thread at its next update; shown from then on.
            MONEY_SAMPLE.store(true, Ordering::Relaxed);
            Value::Number(MONEY.load(Ordering::Relaxed).max(0) as f64)
        }
        "vehicle.fuel" => Value::Bool(FUEL_KEEP.load(Ordering::Relaxed)),
        "vehicle.nitro" => Value::Bool(NITRO.load(Ordering::Relaxed)),
        "display.no_vignette" => Value::Bool(VIGNETTE_OFF.load(Ordering::Relaxed)),
        "spawn.cheat" => Value::Number(SPAWN_CHEAT.load(Ordering::Relaxed).max(0) as f64),
        "world.no_traffic" => Value::Bool(NO_TRAFFIC.load(Ordering::Relaxed)),
        "teleport.slot" => Value::Number(SLOT_INDEX.load(Ordering::Relaxed) as f64 + 1.0),
        "time.hour" => Value::Number(f64::from(game.clock().map_or(0, |(hour, _, _)| hour))),
        "time.paused" => Value::Bool(
            CLOCK_FREEZE
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .is_some(),
        ),
        "time.system" => Value::Bool(CLOCK_SYNC.load(Ordering::Relaxed)),
        "people.save_bodyswap" => Value::Bool(SAVE_BODY_SWAP.load(Ordering::Relaxed)),
        "weather.type" => {
            let shown = game.weather().and_then(|w| {
                let hash = *w.hashes.get(w.next as usize)?;
                WEATHER_NAMES.iter().position(|name| joaat(name) == hash)
            });
            Value::Index(shown.unwrap_or(0))
        }
        "weather.freeze" => Value::Bool(game.weather().is_some_and(|w| w.forced != u32::MAX)),
 // CptnTrainer
        "gm.noclip" => Value::Bool(NOCLIP.load(Ordering::Relaxed)),
        "gm.relationship" => Value::Number(GM_RELATIONSHIP.load(Ordering::Relaxed).max(0) as f64),
        id if gm_attr(id).is_some() => {
            let idx = gm_attr_index(id).unwrap_or(0);
            Value::Number(GM_ATTRS[idx].load(Ordering::Relaxed).max(0) as f64)
        }
        "gm.crim_status" => Value::Index(CRIM_STATUS.load(Ordering::Relaxed)),
 // The one-button rows: the value shown is what Enter (or the
 // arrows, for the live ones) applies.
        "weapons.dmg_mult" => Value::Number(if WPN_DMG_ON.load(Ordering::Relaxed) {
            f64::from(f32::from_bits(WPN_DMG_MULT.load(Ordering::Relaxed) as u32))
        } else {
            1.0
        }),
        "people.guards" => Value::Index(GUARD_COUNT.load(Ordering::Relaxed) % GUARD_SIZES.len()),
        "teleport.slot_save" | "teleport.slot_rename" => {
            Value::Number(SLOT_INDEX.load(Ordering::Relaxed) as f64 + 1.0)
        }
        "people.slot_save" | "people.slot_rename" => {
            Value::Number(PED_SLOT_INDEX.load(Ordering::Relaxed) as f64 + 1.0)
        }
        "world.clear_area" => Value::Number(f64::from(f32::from_bits(
            CLEAR_RADIUS.load(Ordering::Relaxed) as u32,
        ))),
        "player.fly" => Value::Index(if FLY_ON.load(Ordering::Relaxed) {
            let v = f32::from_bits(FLY_SPEED.load(Ordering::Relaxed) as u32);
            FLY_STEPS
                .iter()
                .enumerate()
                .min_by(|a, b| (a.1 - v).abs().total_cmp(&(b.1 - v).abs()))
                .map_or(2, |(i, _)| i + 1)
        } else {
            0
        }),
        "weapons.dmg_mult_mult" => Value::Number(f64::from(f32::from_bits(
            WPN_DMG_MULT.load(Ordering::Relaxed) as u32,
        ))),
        "player.fast_run" => Value::Bool(FAST_RUN.load(Ordering::Relaxed)),
        "vehicle.speedo" => Value::Bool(SPEEDO_ON.load(Ordering::Relaxed)),
        "player.super_strength" => Value::Bool(SUPER_STRENGTH.load(Ordering::Relaxed)),
        "misc.auto_skip" => Value::Bool(FAIL_SKIP.load(Ordering::Relaxed)),
        "people.riot" => Value::Bool(RIOT_ON.load(Ordering::Relaxed)),
        "vehicle.auto_repair" => Value::Bool(CAR_FIX_ON.load(Ordering::Relaxed)),
        "vehicle.always_clean" => Value::Bool(CAR_CLEAN_ON.load(Ordering::Relaxed)),
        "player.fly_speed" => {
            Value::Number(f32::from_bits(FLY_SPEED.load(Ordering::Relaxed) as u32) as f64)
        }
        "people.story_killable" => Value::Bool(KILLABLE_ON.load(Ordering::Relaxed)),
        "camera.freecam" => Value::Bool(FREECAM_ON.load(Ordering::Relaxed)),
        "people.guards_count" => Value::Index(GUARD_COUNT.load(Ordering::Relaxed)),
        "vehicle.hazards" => Value::Bool(HAZARDS.load(Ordering::Relaxed)),
        "vehicle.autopilot" => Value::Bool(AUTOPILOT.load(Ordering::Relaxed)),
        "display.esp" => Value::Index(ESP_MODE.load(Ordering::Relaxed) % 4),
        "display.esp_range" => Value::Index(ESP_RANGE.load(Ordering::Relaxed) % ESP_RANGES_M.len()),
        "misc.no_black_bars" => Value::Bool(NO_BARS.load(Ordering::Relaxed)),
        "misc.hide_hud" => Value::Bool(HIDE_HUD.load(Ordering::Relaxed)),
        "misc.skip_cutscenes" => Value::Bool(SKIP_CUTSCENES.load(Ordering::Relaxed)),
        "world.slow_motion" => Value::Number(if SLOWMO_ON.load(Ordering::Relaxed) {
            f64::from(f32::from_bits(SLOWMO_SCALE.load(Ordering::Relaxed) as u32))
        } else {
            1.0
        }),
        "world.slowmo_scale" => Value::Number(f64::from(f32::from_bits(
            SLOWMO_SCALE.load(Ordering::Relaxed) as u32,
        ))),
        "world.clear_radius" => Value::Number(f64::from(f32::from_bits(
            CLEAR_RADIUS.load(Ordering::Relaxed) as u32,
        ))),
        _ => return None,
    })
}

// CptnTrainer: the menu ids' argument decoding. Weapon items carry the
// catalog key in their id (`gm.weapon_<key as 8 hex digits>`), built by
// `tree::weapon_pages`.
fn gm_weapon(id: &str) -> Option<u32> {
    u32::from_str_radix(id.strip_prefix("gm.weapon_")?, 16).ok()
}

fn gm_attr(id: &str) -> Option<(usize, usize)> {
    let rest = id.strip_prefix("gm.attr_")?;
    let (c, a) = rest.split_once('_')?;
    Some((c.parse().ok()?, a.parse().ok()?))
}

/// `gm.attr_<character>_<attribute>` as an index into [`GM_ATTRS`].
fn gm_attr_index(id: &str) -> Option<usize> {
    let (c, a) = gm_attr(id)?;
    (c < 2 && a < 4).then_some(c * 4 + a)
}

fn apply(id: &str, value: Value) -> Option<Result<Option<String>, String>> {
    if !crate::trainer_enabled() {
        return Some(Err(TRAINER_OFF.into()));
    }
    let game = GAME.get()?;
    let asked = |request: Request, line: String| -> Result<Option<String>, String> {
        ask(request);
        Ok(Some(line))
    };
 // spawn.model.<name>: the title's own spawn with the name's key.
    if let Some(name) = id.strip_prefix("spawn.model.") {
        return Some(asked(
            Request::Spawn(model_key(name)),
            format!("Asked the title's spawn for the model \"{name}\"."),
        ));
    }
    Some(match (id, value) {
        ("player.heal", _) => asked(
            Request::Cheat(CHEAT_HEALTH),
            "Asked the title for its own health cheat.".into(),
        ),
        (id, _) if SPAWNS.contains(&id) => {
            let number = CHEAT_VEHICLES + SPAWNS.iter().position(|s| *s == id).unwrap_or(0) as u32;
            asked(
                Request::Cheat(number),
                format!(
                    "Asked the title for its vehicle cheat {number}. Which vehicle each of the nine holds is not known yet."
                ),
            )
        }
        ("player.wanted", Value::Number(level)) => {
            let level = level.round().clamp(0.0, 6.0) as i32;
 // Shown at once; the title's answer replaces it at its next update.
            WANTED.store(level, Ordering::Relaxed);
            asked(
                Request::Wanted(level),
                format!("Asked for wanted level {level}."),
            )
        }
        ("player.clear_wanted", _) => asked(
            Request::Wanted(0),
            "Asked for the wanted level to be cleared.".into(),
        ),
        ("player.cash", Value::Number(amount)) => {
            let amount = amount.round().clamp(0.0, 10_000_000.0) as i64;
 // Top the wallet up to this total through the title's
 // reward path (the same sync "Current Cash" grants with,
 // but absolute: only the missing difference is granted).
            asked(
                Request::AddCashTo(amount),
                format!("Asked to sync the cash to {amount}."),
            )
        }
        ("player.god", Value::Bool(on)) => {
 // Shown at once; kept up on the title's thread while on.
            GOD.store(on, Ordering::Relaxed);
            asked(
                Request::God(on),
                if on { "God mode on" } else { "God mode off." }.into(),
            )
        }
        (id, Value::Bool(on)) if flag(id).is_some() => {
 // Shown at once; `work` gives a kept flag to the title again.
            let fid = flag(id).map(|f| f.id).expect("a flag");
            let mut on_set = FLAGS_ON.lock().unwrap_or_else(|e| e.into_inner());
            if on {
                on_set.insert(fid);
            } else {
                on_set.remove(fid);
            }
            FLAGS_ANY.store(!on_set.is_empty(), Ordering::Relaxed);
            drop(on_set);
            asked(
                Request::Flag { id: fid },
                format!("{id} {}.", if on { "on" } else { "off" }),
            )
        }
        (id, _) if ONESHOTS.contains(&id) => {
            let Some((target, hash, args)) = oneshot(id) else {
                return Some(Err(format!("{id}: not a native item")));
            };
            asked(
                Request::NativeOn {
                    target,
                    hash,
                    args: args.to_vec(),
                },
                format!("Asked the title for {id}."),
            )
        }
        ("player.money", Value::Number(amount)) => {
            let amount = amount.round().clamp(0.0, i32::MAX as f64) as u64;
            asked(
                Request::NativeOn {
                    target: NativeTarget::Ped,
                    hash: SET_PED_MONEY,
                    args: vec![amount],
                },
                format!("Asked the title to set the money to {amount}."),
            )
        }
 // The Give Item money rows: one distinct technique each, every
 // attempt's answers going to the log. Tech 1 is the ped's own
 // purse through the verified PED natives.

 // REMOVED ALL MONEY FONCTION, THEY DONT WORK
        ("world.reveal_map", _) => asked(
            Request::RevealMap,
            "Asked to reveal the map's fog of war.".into(),
        ),
        ("gm.crim_status", Value::Index(mode)) => {
            let mode = (mode as usize).min(4);
            CRIM_STATUS.store(mode, Ordering::Relaxed);
            asked(
                Request::CriminalStatus(mode),
                format!("Asked for criminal status mode {mode}."),
            )
        }
        ("weapons.dmg_mult", Value::Number(v)) => {
            if v <= 1.0 {
                return apply("weapons.dmg_mult", Value::Bool(false));
            }
            let _ = apply("weapons.dmg_mult_mult", Value::Number(v));
            return apply("weapons.dmg_mult", Value::Bool(true));
        }
        ("world.slow_motion", Value::Number(v)) => {
            if v >= 1.0 {
                return apply("world.slow_motion", Value::Bool(false));
            }
            let _ = apply("world.slowmo_scale", Value::Number(v));
            return apply("world.slow_motion", Value::Bool(true));
        }
        ("world.clear_area", Value::Number(v)) => {
            let _ = apply("world.clear_radius", Value::Number(v));
            return apply("world.clear_area", Value::None);
        }
        ("player.fly", Value::Index(i)) => {
            if i == 0 {
                return apply("player.fly", Value::Bool(false));
            }
            let speed = FLY_STEPS[(i - 1).min(FLY_STEPS.len() - 1)];
            let _ = apply("player.fly_speed", Value::Number(f64::from(speed)));
            return apply("player.fly", Value::Bool(true));
        }
        ("people.guards", Value::Index(i)) => {
            let _ = apply("people.guards_count", Value::Index(i % GUARD_SIZES.len()));
            return apply("people.guards", Value::None);
        }
        ("teleport.slot_save", Value::Number(n)) => {
            let _ = apply("teleport.slot", Value::Number(n));
            return apply("teleport.slot_save", Value::None);
        }
        ("people.slot_save", Value::Number(n)) => {
            PED_SLOT_INDEX.store((n as usize).clamp(1, 10) - 1, Ordering::Relaxed);
            return apply("people.slot_save", Value::None);
        }
        ("people.slot_rename", Value::Number(n)) => {
            PED_SLOT_INDEX.store((n as usize).clamp(1, 10) - 1, Ordering::Relaxed);
            Ok(None)
        }
        ("teleport.slot_rename", Value::Number(n)) => {
            let _ = apply("teleport.slot", Value::Number(n));
            Ok(None)
        }
        ("weapons.dmg_mult", Value::Bool(on)) => {
            WPN_DMG_ON.store(on, Ordering::Relaxed);
            Ok(Some(if on {
                "Weapon damage multiplier on: the weapon in hand hits at the asked multiple; a weapon change restores the old one.".into()
            } else {
                "Weapon damage multiplier off: the weapon's modifier is back to 1.0.".into()
            }))
        }
        ("weapons.dmg_mult_mult", Value::Number(v)) => {
            let m = (v.round().clamp(1.0, 100.0)) as u32;
            WPN_DMG_MULT.store((m as f32).to_bits() as u64, Ordering::Relaxed);
            Ok(Some(format!("Weapon damage multiplier set to {m}x.")))
        }
        ("player.fast_run", Value::Bool(on)) => {
            FAST_RUN.store(on, Ordering::Relaxed);
            crate::settings::save_current();
            Ok(Some(if on {
                "Fast run on: sprint up to half again as fast.".into()
            } else {
                "Fast run off.".into()
            }))
        }
        ("vehicle.speedo", Value::Bool(on)) => {
            set_speedo(on);
            crate::settings::save_current();
            Ok(Some(if on {
                "Speedometer on: the vehicle's speed shows at the bottom of the screen.".into()
            } else {
                "Speedometer off.".into()
            }))
        }
        ("display.esp", Value::Index(i)) => {
            let (_, range) = esp_state();
            set_esp(i, range);
            crate::settings::save_current();
            Ok(Some(if i % 4 == 0 {
                "ESP off.".into()
            } else {
                "ESP on: entities show through walls — police blue, hostile red, dead grey, vehicles amber.".into()
            }))
        }
        ("display.esp_range", Value::Index(i)) => {
            let (mode, _) = esp_state();
            set_esp(mode, i);
            crate::settings::save_current();
            Ok(None)
        }
        ("player.super_strength", Value::Bool(on)) => {
            SUPER_STRENGTH.store(on, Ordering::Relaxed);
            crate::settings::save_current();
            Ok(Some(if on {
                "Super strength on: your punches launch people.".into()
            } else {
                "Super strength off.".into()
            }))
        }
        ("misc.auto_skip", Value::Bool(on)) => {
            FAIL_SKIP.store(on, Ordering::Relaxed);
            if !on {
                FAIL_ARMED.store(0, Ordering::Relaxed);
            }
            crate::settings::save_current();
            Ok(Some(if on {
                "Auto-skip on: when you go down, the fail screen's skip is pressed for you.".into()
            } else {
                "Auto-skip off.".into()
            }))
        }
        ("people.story_killable", Value::Bool(on)) => {
            KILLABLE_ON.store(on, Ordering::Relaxed);
            Ok(Some(if on {
                "Story characters can now be killed — their protection is lifted around you (palmline's).".into()
            } else {
                "Story characters protected again.".into()
            }))
        }
        ("player.fly", Value::Bool(on)) => {
            FLY_ON.store(on, Ordering::Relaxed);
            Ok(Some(if on {
                "Fly on: W/S forward, A/D strafe, Space/Ctrl up and down, Shift x3 — collisions stay live (palmline's jetpack).".into()
            } else {
                "Fly off.".into()
            }))
        }
        ("player.fly_speed", Value::Number(n)) => {
            FLY_SPEED.store(
                (n as f32).clamp(4.0, 90.0).to_bits() as u64,
                Ordering::Relaxed,
            );
            crate::settings::save_current();
            Ok(None)
        }
        ("vehicle.auto_repair", Value::Bool(on)) => {
            CAR_FIX_ON.store(on, Ordering::Relaxed);
            crate::settings::save_current();
            Ok(Some(if on {
                "Auto-repair on: the car is fixed every second (palmline's).".into()
            } else {
                "Auto-repair off.".into()
            }))
        }
        ("vehicle.always_clean", Value::Bool(on)) => {
            CAR_CLEAN_ON.store(on, Ordering::Relaxed);
            crate::settings::save_current();
            Ok(Some(if on {
                "Always clean on: dirt, mud, wet and decals are held at zero (palmline's).".into()
            } else {
                "Always clean off.".into()
            }))
        }
        ("people.riot", Value::Bool(on)) => {
            RIOT_ON.store(on, Ordering::Relaxed);
            Ok(Some(if on {
                "Riot on: the people around you arm themselves and fight each other.".into()
            } else {
                "Riot off: the turned ones calm down.".into()
            }))
        }
        ("vehicle.engine", _) => asked(
            Request::VehicleEngine,
            "Asked the title to flip the engine.".into(),
        ),
        ("vehicle.doors", _) => asked(
            Request::VehicleDoors,
            "Asked the title for the doors.".into(),
        ),
        ("vehicle.lights", _) => asked(
            Request::VehicleLights,
            "Asked the title to cycle the lights.".into(),
        ),
        ("vehicle.hazards", Value::Bool(on)) => asked(
            Request::VehicleHazards(on),
            if on {
                "Hazard lights on.".into()
            } else {
                "Hazard lights off.".into()
            },
        ),
        ("vehicle.autopilot", Value::Bool(on)) => asked(
            Request::Autopilot(on),
            if on {
                "Asked the title to drive you to the waypoint.".into()
            } else {
                "Autopilot off.".into()
            },
        ),
        ("people.play_nearest", _) => asked(
            Request::PlayNearest,
            "Asked the title to make you the nearest person.".into(),
        ),
        ("people.back_to_me", _) => asked(
            Request::BackToMe,
            "Asked the title to make you yourself again.".into(),
        ),
        ("people.slot_save", _) => asked(
            Request::SaveCharacterSlot(PED_SLOT_INDEX.load(Ordering::Relaxed)),
            format!(
                "Saving the current character to slot {}.",
                PED_SLOT_INDEX.load(Ordering::Relaxed) + 1
            ),
        ),
        (
            id @ ("people.slot1" | "people.slot2" | "people.slot3" | "people.slot4"
            | "people.slot5" | "people.slot6" | "people.slot7" | "people.slot8"
            | "people.slot9" | "people.slot10"),
            _,
        ) => {
            let (_, i) = slot_of(id).expect("a character slot row has a slot index");
            asked(
                Request::PlayCharacterSlot(i),
                format!("Loading character slot {}.", i + 1),
            )
        }
        (id, _) if id.starts_with("people.spawnped_") => {
            let Some(model) = catalog_spawn_key(id) else {
                return Some(Err(
                    "This model is not in the built-in character catalog.".into()
                ));
            };
            let name = crate::peds::find(model).map_or("character", |entry| entry.name);
            asked(
                Request::SpawnModel(model),
                format!("Spawning {name} nearby."),
            )
        }
        (id, _) if id.starts_with("people.model_") => {
            let Some(model) = catalog_model_key(id) else {
                return Some(Err(
                    "This model is not in the built-in character catalog.".into()
                ));
            };
            let name = crate::peds::find(model).map_or("character", |entry| entry.name);
            asked(
                Request::PlayModel(model),
                format!("Loading {name}; you become it when ready."),
            )
        }
        ("people.guards", _) => {
            let count = GUARD_SIZES[GUARD_COUNT.load(Ordering::Relaxed) % GUARD_SIZES.len()];
            asked(
                Request::SpawnGuards(count),
                format!("Asked the title for {count} bodyguard(s)."),
            )
        }
        ("people.guards_count", Value::Index(i)) => {
            GUARD_COUNT.store(i, Ordering::Relaxed);
            crate::settings::save_current();
            Ok(None)
        }
        ("people.guards_dismiss", _) => asked(
            Request::DismissGuards,
            "Asked the title to dismiss the bodyguards.".into(),
        ),
        ("people.spawn_copy", _) => asked(
            Request::SpawnCopyNearest,
            "Asked the title for a copy of the nearest person.".into(),
        ),
        ("people.spawn_mandy", _) => asked(
            Request::SpawnPeds {
                model: MANDY_MODEL,
                count: 1,
                kind: 2,
            },
            "Asked the title for Mandy.".into(),
        ),
        ("people.spawn_vicki", _) => asked(
            Request::SpawnPeds {
                model: VICKI_MODEL,
                count: 1,
                kind: 2,
            },
            "Asked the title for Vicki.".into(),
        ),
        ("people.spawn_enemy", _) => asked(
            Request::SpawnPeds {
                model: SOLDIER_MODEL,
                count: 1,
                kind: 3,
            },
            "Asked the title for an enemy.".into(),
        ),
        ("misc.skip_checkpoint", _) => asked(
            Request::SkipCheckpoint,
            "Asked the title to skip to the next checkpoint.".into(),
        ),
        ("vehicle.make_mine", _) => asked(
            Request::MakeMine,
            "Asked the title to make this vehicle yours.".into(),
        ),
        ("vehicle.bring_mine", _) => asked(
            Request::BringMine,
            "Asked the title to bring your vehicle.".into(),
        ),
        ("vehicle.remove_tracker", _) => asked(
            Request::RemoveTracker,
            "Asked the title to strip the tracker.".into(),
        ),
        ("vehicle.forget_mine", _) => asked(
            Request::ForgetMine,
            "Asked the title to forget your vehicle.".into(),
        ),
        ("teleport.objective", _) => asked(
            Request::TeleportObjective,
            "Asked the title to take you to the mission objective.".into(),
        ),
        ("preset.drive" | "preset.chaos" | "preset.calm", _) => {
 // palmline's presets, exact bundles: Drive keeps the car
 // whole and the police off, Chaos arms the riot, Calm
 // settles everything back. Each member is applied through
 // the menu's own path — no duplicated logic.
            let bundles: &[(&str, bool)] = match id {
                "preset.drive" => &[
                    ("vehicle.god", true),
                    ("vehicle.auto_repair", true),
                    ("player.never_wanted", true),
                ],
                "preset.chaos" => &[
                    ("people.riot", true),
                    ("weapons.explosive_ammo", true),
                    ("weapons.no_reload", true),
                ],
                _ => &[
                    ("vehicle.god", false),
                    ("vehicle.auto_repair", false),
                    ("player.never_wanted", false),
                    ("people.riot", false),
                    ("weapons.explosive_ammo", false),
                    ("weapons.no_reload", false),
                ],
            };
            let mut done = 0;
            let mut failed = Vec::new();
            for &(member, want) in bundles {
                if available(member).is_some_and(|answer| answer.is_err()) {
                    failed.push(member);
                    continue;
                }
                match apply(member, Value::Bool(want)) {
                    Some(Ok(_)) => done += 1,
                    _ => failed.push(member),
                }
            }
            let name = id.strip_prefix("preset.").unwrap_or(id);
            if failed.is_empty() {
                Ok(Some(format!("{name} preset applied ({done} settings).")))
            } else {
                Err(format!(
                    "{name} partly applied — failed: {}",
                    failed.join(", ")
                ))
            }
        }
        ("teleport.slot", Value::Number(n)) => {
            let i = (n as usize).clamp(1, 10) - 1;
            SLOT_INDEX.store(i, Ordering::Relaxed);
            Ok(None)
        }
        ("teleport.slot_save", _) => asked(
            Request::SaveSlot(SLOT_INDEX.load(Ordering::Relaxed)),
            format!(
                "Saving position to slot {}.",
                SLOT_INDEX.load(Ordering::Relaxed) + 1
            )
            .into(),
        ),
        ("camera.freecam", Value::Bool(on)) => {
            FREECAM_ON.store(on, Ordering::Relaxed);
            Ok(Some(if on {
                "Freecam on: the player freezes, WASD + Space/Ctrl fly the camera, Shift x3 — the look follows your mouse (palmline's).".into()
            } else {
                "Freecam off.".into()
            }))
        }
        ("vehicle.remove_last_spawn", _) => asked(
            Request::RemoveLastSpawn,
            "Asked the title to remove the last spawn.".into(),
        ),
        ("teleport.forward50", _) => {
            asked(Request::NudgeForward, "Asked to jump 50 m forward.".into())
        }
        ("teleport.up20", _) => asked(Request::NudgeUp, "Asked to jump 20 m up.".into()),
        ("vehicle.bring_nearest", _) => asked(
            Request::BringNearestVehicle,
            "Asked the title to bring the nearest vehicle.".into(),
        ),
        ("vehicle.enter_last_spawn", _) => asked(
            Request::EnterLastSpawn,
            "Asked the title to seat you in the last spawn.".into(),
        ),
        ("vehicle.remove_all_spawns", _) => asked(
            Request::RemoveAllSpawns,
            "Asked the title to remove every spawn.".into(),
        ),
        ("teleport.slot1", _) => asked(Request::TeleportSlot(0), "Asked to jump to slot 1.".into()),
        ("teleport.slot2", _) => asked(Request::TeleportSlot(1), "Asked to jump to slot 2.".into()),
        ("teleport.slot3", _) => asked(Request::TeleportSlot(2), "Asked to jump to slot 3.".into()),
        ("teleport.slot4", _) => asked(Request::TeleportSlot(3), "Asked to jump to slot 4.".into()),
        ("teleport.slot5", _) => asked(Request::TeleportSlot(4), "Asked to jump to slot 5.".into()),
        ("teleport.slot6", _) => asked(Request::TeleportSlot(5), "Asked to jump to slot 6.".into()),
        ("teleport.slot7", _) => asked(Request::TeleportSlot(6), "Asked to jump to slot 7.".into()),
        ("teleport.slot8", _) => asked(Request::TeleportSlot(7), "Asked to jump to slot 8.".into()),
        ("teleport.slot9", _) => asked(Request::TeleportSlot(8), "Asked to jump to slot 9.".into()),
        ("teleport.slot10", _) => {
            asked(Request::TeleportSlot(9), "Asked to jump to slot 10.".into())
        }
        ("world.nuke", _) => asked(
            Request::NukeWaypoint,
            "Asked the title to flatten the waypoint.".into(),
        ),
        ("misc.no_black_bars", Value::Bool(on)) => {
            NO_BARS.store(on, Ordering::Relaxed);
            crate::settings::save_current();
            Ok(Some(if on {
                "No black bars on: cinematics play without the letterbox strips.".into()
            } else {
                "No black bars off.".into()
            }))
        }
        ("misc.hide_hud", Value::Bool(on)) => {
            HIDE_HUD.store(on, Ordering::Relaxed);
            crate::settings::save_current();
            Ok(Some(if on {
                "Hide HUD on: the game's interface is not drawn. The menu still is.".into()
            } else {
                "Hide HUD off.".into()
            }))
        }
        ("misc.skip_cutscenes", Value::Bool(on)) => {
            SKIP_CUTSCENES.store(on, Ordering::Relaxed);
            if !on {
                SCENE_FIRST.store(0, Ordering::Relaxed);
                SCENE_GAVE_UP.store(false, Ordering::Relaxed);
            }
            crate::settings::save_current();
            Ok(Some(if on {
                "Skip cutscenes on: the skip input is held for you while one plays.".into()
            } else {
                "Skip cutscenes off.".into()
            }))
        }
        ("world.slow_motion", Value::Bool(on)) => {
            SLOWMO_ON.store(on, Ordering::Relaxed);
            let rate: f32 = if on {
                f32::from_bits(SLOWMO_SCALE.load(Ordering::Relaxed) as u32)
            } else {
                1.0
            };
            SLOWMO_RATE.store(rate.to_bits() as u64, Ordering::Relaxed);
            asked(
                Request::TimeScale(rate),
                if on {
                    format!("Slow motion on: the time scale runs at {rate:.2}.")
                } else {
                    "Slow motion off.".into()
                },
            )
        }
        ("world.slowmo_scale", Value::Number(v)) => {
 // The CE table's `w_slowmo_scale`: clamped 0.05..1.0; while
 // Slow motion is on the new rate applies at the next pulse.
            let scale = v.clamp(0.05, 1.0) as f32;
            SLOWMO_SCALE.store(scale.to_bits() as u64, Ordering::Relaxed);
            if SLOWMO_ON.load(Ordering::Relaxed) {
                SLOWMO_RATE.store(scale.to_bits() as u64, Ordering::Relaxed);
            }
            Ok(Some(format!("Slow motion scale set to {scale:.2}.")))
        }
        ("world.clear_radius", Value::Number(v)) => {
            let r = (v.round().clamp(5.0, 120.0)) as u32;
            CLEAR_RADIUS.store((r as f32).to_bits() as u64, Ordering::Relaxed);
            Ok(Some(format!("Clear area radius set to {r} m.")))
        }
        ("world.clear_area", _) => asked(
            Request::ClearArea,
            "Asked to clear the area around the player.".into(),
        ),
        ("vehicle.remove_tracer", _) => asked(
            Request::VehicleClean,
            "Asked to clear the live vehicle's stolen/wanted state and remove its map markers."
                .into(),
        ),
        ("teleport.waypoint", _) => asked(Request::Waypoint, "Asked for the waypoint.".into()),
        ("vehicle.fuel", Value::Bool(on)) => {
            FUEL_KEEP.store(on, Ordering::Relaxed);
            Ok(Some(if on {
                "Infinite fuel and nitro: the tank and the nitro are kept full.".into()
            } else {
                "Fuel and nitro run as the title has them.".into()
            }))
        }
        ("vehicle.nitro", Value::Bool(on)) => {
            NITRO.store(on, Ordering::Relaxed);
            if !on {
 // The vehicle keeps its mod: nothing is taken off, the
 // next vehicle simply does not get it either.
                *NITRO_VEH.lock().unwrap_or_else(|e| e.into_inner()) = None;
            }
            Ok(Some(if on {
                "Nitro: the mod is installed on the vehicle and kept charged; each new vehicle gets it.".into()
            } else {
                "Nitro left as each vehicle came with it.".into()
            }))
        }
        ("spawn.cheat", Value::Number(n)) => {
            let number = (n.round() as i64).clamp(0, 350) as u32;
            SPAWN_CHEAT.store(i64::from(number), Ordering::Relaxed);
            asked(
                Request::Cheat(number),
                format!(
                    "Asked the title for its cheat {number}. Which vehicle each holds is not known yet."
                ),
            )
        }
        ("spawn.sanchez", _) => asked(
            Request::Cheat(CHEAT_SANCHES),
            "Asked the title for its cheat 14 — the Sanchez Cross.".into(),
        ),
        ("display.no_vignette", Value::Bool(on)) => {
            VIGNETTE_OFF.store(on, Ordering::Relaxed);
            if on {
                asked(
                    Request::Vignette,
                    "No vignette: the animpostfx stacks' strength is zeroed.".into(),
                )
            } else {
                Ok(Some("Vignette effects run as the title has them.".into()))
            }
        }
        ("world.no_traffic", Value::Bool(on)) => {
            NO_TRAFFIC.store(on, Ordering::Relaxed);
            Ok(Some(if on {
                "No traffic: the title's density is held at zero every update.".into()
            } else {
                "Traffic runs again.".into()
            }))
        }
        ("player.never_wanted", Value::Bool(on)) => {
            NEVER_WANTED.store(on, Ordering::Relaxed);
            Ok(Some(
                if on {
                    "The wanted level is cleared whenever it rises."
                } else {
                    "The wanted level is the title's again."
                }
                .into(),
            ))
        }
        ("time.hour", Value::Number(hour)) => {
            let hour = (hour.round() as i32).rem_euclid(24);
            asked(Request::Hour(hour), format!("Asked for {hour}:00."))
        }
        ("time.forward", _) => asked(Request::Hours(1), "Asked for an hour on.".into()),
        ("time.back", _) => asked(Request::Hours(-1), "Asked for an hour back.".into()),
        ("time.paused", Value::Bool(on)) => asked(
            Request::ClockPaused(on),
            if on {
                "Asked for the clock to stop."
            } else {
                "Asked for the clock to run."
            }
            .into(),
        ),
        ("people.save_bodyswap", Value::Bool(on)) => {
            SAVE_BODY_SWAP.store(on, Ordering::Relaxed);
            if !on {
 // No stale body may come back next session: the key
 // leaves the file the moment the saving stops.
                write_key("player_body", String::new());
                *BODY_SAVED.lock().unwrap_or_else(|e| e.into_inner()) = None;
            }
            Ok(Some(
                if on {
                    "Body swaps are saved and come back next session."
                } else {
                    "Body swaps are not saved anymore."
                }
                .into(),
            ))
        }
        ("time.system", Value::Bool(on)) => {
            CLOCK_SYNC.store(on, Ordering::Relaxed);
            Ok(Some(
                if on {
                    "The time of day follows the PC's clock."
                } else {
                    "The time of day is the title's again."
                }
                .into(),
            ))
        }
        ("weather.type", Value::Index(choice)) => {
            let Some(name) = WEATHER_NAMES.get(choice) else {
                return Some(Err("No such weather.".into()));
            };
            match game
                .weather()
                .map(|w| (index_of(&w.hashes, joaat(name)), w.hashes.len()))
            {
                Some((Some(index), _)) => {
                    asked(Request::Weather(index as u32), format!("Asked for {name}."))
                }
                Some((None, count)) => Err(format!(
                    "The title has no weather type named {name} (it has {count} types)."
                )),
                None => Err("The title's weather types are not loaded.".into()),
            }
        }
        ("weather.freeze", Value::Bool(on)) => asked(
            if on {
                Request::WeatherFreeze
            } else {
                Request::WeatherFree
            },
            if on {
                "Asked for the weather to stay as it is."
            } else {
                "Asked for the weather to run again."
            }
            .into(),
        ),
 // CptnTrainer
        ("gm.info", _) => asked(Request::Info, "Asked for the runtime info.".into()),
        ("gm.noclip", Value::Bool(on)) => {
            NOCLIP.store(on, Ordering::Relaxed);
            asked(
                Request::Noclip(on),
                if on { "Noclip on." } else { "Noclip off." }.into(),
            )
        }

        ("gm.relationship", Value::Number(points)) => {
            let points = points.round().clamp(0.0, 100.0) as i32;
            GM_RELATIONSHIP.store(i64::from(points), Ordering::Relaxed);
            asked(
                Request::Relationship(points),
                format!("Asked for relationship {points}."),
            )
        }
        (id, Value::Number(rank)) if gm_attr(id).is_some() => {
            let Some((character, attribute)) = gm_attr(id) else {
                return None;
            };
            let rank = rank.round().clamp(0.0, 100.0) as i32;
            if let Some(idx) = gm_attr_index(id) {
                GM_ATTRS[idx].store(i64::from(rank), Ordering::Relaxed);
            }
            asked(
                Request::Attribute {
                    character,
                    attribute,
                    rank,
                },
                format!("Asked for {id} = {rank}."),
            )
        }
        (id, _) if gm_weapon(id).is_some() => {
            let hash = gm_weapon(id).expect("checked above");
            asked(Request::AcquireWeapon(hash), format!("Asked for {id}."))
        }
        _ => return None,
    })
}

/// Runs `CPTNTRAINER_GAME_ACTIONS_RUN` on a thread of its own, which only
/// queues.
fn run_script(script: Vec<(f32, Command)>) {
    let spawned = std::thread::Builder::new()
        .name("CptnTrainer-game-actions".into())
        .spawn(move || {
            let start = std::time::Instant::now();
            for (at, command) in script {
                let wait = Duration::from_secs_f32(at).saturating_sub(start.elapsed());
 // In slices, so a shutdown does not wait out a long script.
                let mut left = wait;
                while !left.is_zero() && !quit_requested() {
                    let step = left.min(Duration::from_millis(50));
                    std::thread::sleep(step);
                    left -= step;
                }
                if quit_requested() {
                    return;
                }
                let request = match command {
                    Command::Do(request) => request,
                    Command::WeatherNamed(name) => {
                        let found = GAME
                            .get()
                            .and_then(Game::weather)
                            .and_then(|w| index_of(&w.hashes, joaat(&name)));
                        match found {
                            Some(index) => Request::Weather(index as u32),
                            None => {
                                log(&format!(
                                    "at {at} s: the title has no weather type named {name}"
                                ));
                                continue;
                            }
                        }
                    }
                };
                log(&format!(
                    "at {at} s: asking {request:?} (updates so far: {})",
                    FRAMES.load(Ordering::Relaxed)
                ));
                ask(request);
            }
        });
    match spawned {
        Ok(thread) => {
            *SCRIPT_THREAD.lock().unwrap_or_else(|e| e.into_inner()) = Some(thread);
        }
        Err(_) => log("the script's thread could not be started"),
    }
}

/// The rest of the install: the actions, when the hook is in. `base` and
/// `info` are the title's mapped image, `sites` what the patterns found,
/// `hooked` whether the call site was rewritten.
///
/// # Safety
/// `base` is the title's executable `info` describes, mapped, and its code
/// may run: only reads of it are done here, and the hook was already made.
pub(super) unsafe fn start(base: usize, info: &Image, sites: Sites, hooked: Result<(), String>) {
 // The found config, first thing in the log every run: which port's
 // image, its build, and what the patterns and the natives scan gave.
    log(&format!(
        "config: module {} @ {base:#x} ({}), title build {}",
        super::module_name().unwrap_or_else(|| "?".into()),
        info.size_of_image,
        super::title_build().unwrap_or_else(|| "?".into()),
    ));
    log(&format!(
        "config: sites {}/{} found",
        sites.count(),
        places::SITES
    ));
    for line in &sites.missing {
        log(&format!("config:   not found: {line}"));
    }
    if let Err(why) = &hooked {
        log(&format!("config: hook off: {why}"));
    }
    if hooked.is_err() {
        return;
    }
    let (Some(update), Some(defer)) = (sites.get(Site::CheatsUpdate), sites.get(Site::Defer))
    else {
        return;
    };
 // SAFETY: the natives' scan reads the image's code and its unwind
 // table; none of it is written.
    let natives = unsafe { natives::find(base, info) };
 // palmline's script thread hook: the creation natives and the
 // script events find their caller's script through the thread's
 // TLS — they answer nothing on the main thread this loop runs on,
 // so the spawns and the checkpoint skip post their work there.
 // SAFETY: the image is mapped, nothing else is hooked yet.
    if unsafe { !scriptthread::install(base, natives.clone()) } {
        log("config: script thread hook off — the script spawns will not answer");
    }
    let game = Game {
        base,
        size: info.size_of_image as usize,
 // SAFETY: the addresses of the title's functions, found by their patterns.
        cheats_update: unsafe {
            std::mem::transmute::<usize, unsafe extern "win64" fn()>(base + update)
        },
 // SAFETY: as above.
        defer: unsafe {
            std::mem::transmute::<usize, unsafe extern "win64" fn(u32, *const Closure)>(
                base + defer,
            )
        },
        sites,
        natives,
    };
    log(&format!(
        "config: natives: {} found by their handlers ({} hashes at two handlers, {} shapes outside a function)",
        game.natives.len(),
        game.natives.repeated,
        game.natives.unplaced
    ));
    WORLD_ON.store(
        [PLAYER_PED_ID, GET_ENTITY_COORDS]
            .iter()
            .all(|&hash| game.natives.find(hash).is_some()),
        Ordering::Relaxed,
    );
    log(&format!(
        "config: on ({}=0 turns it off): the title's cheat update is hooked; {} of {} things found",
        places::ENV,
        game.sites.count(),
        places::SITES,
    ));
    if GAME.set(game).is_err() {
        return;
    }
    crate::knobs::provide_game(crate::knobs::GameHook {
        available,
        value,
        apply,
        wake,
    });
    provide_player();
    if let Ok(text) = std::env::var("CPTNTRAINER_GAME_ACTIONS_RUN") {
        match parse_script(&text) {
            Ok(script) => run_script(script),
            Err(why) => eprintln!(
                "CptnTrainer: game actions   CPTNTRAINER_GAME_ACTIONS_RUN not used: {why}"
            ),
        }
    }
}

/// The menu's Teleport page and `leonida.teleport`-style asks: the player's
/// position, heading and moves, through the game actions (the title's own
/// natives when they were found, the ped-position write experiment when
/// allowed). Set once the game actions are in.
fn provide_player() {
    crate::knobs::provide_player(crate::knobs::PlayerHook {
        ready: || {
            let game = GAME
                .get()
                .ok_or_else(|| crate::knobs::NO_PLAYER.to_string())?;
            game.ready(&[Site::PlayerPed], true)
        },
        position: || {
            GAME.get()
                .and_then(|_| position())
                .ok_or_else(|| "The player's position is not known yet.".to_string())
        },
        heading,
        teleport: |to, hold_ms| {
            warp(to, hold_ms).ok_or_else(|| {
                "Moving the player is not available: the title's natives for it were not found, and CPTNTRAINER_GAME_ACTIONS_WARP=1 allows the position write experiment.".to_string()
            })?
        },
        place: |name| {
 // The cities' places, measured in game (metres).
            const CITIES: &[(&str, [f32; 3])] = &[
                ("mount_kalaga", [-4023.0, 7205.6, 65.7]),
                ("grassrivers", [-4901.0, -2512.8, 2.8]),
                ("ambrosia", [-2878.4, 4182.5, 23.7]),
                ("leonida_key", [-2888.6, -6388.4, 4.8]),
                ("port_gellhorn", [-6348.0, 3608.4, 8.1]),
                ("vice_beach", [1711.3, 1502.9, 5.1]),
                ("vice_city", [-701.0, 1130.7, 3.2]),
                ("vice", [-701.0, 1130.7, 3.2]),
            ];
            if let Some((_, to)) = CITIES.iter().find(|(n, _)| *n == name) {
                return Some(*to);
            }
 // Any other name reads CPTNTRAINER_TP_<NAME> (upper-cased,
 // non-letters to _) or vp_<name>.txt in the actions folder,
 // "x y z" metres.
            let text = if name == "vice" {
                std::env::var("CPTNTRAINER_VICE_CITY")
                    .ok()
                    .or_else(|| std::fs::read_to_string(out_dir().join("vice.txt")).ok())
            } else {
                let key = format!(
                    "CPTNTRAINER_TP_{}",
                    name.to_uppercase()
                        .chars()
                        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
                        .collect::<String>()
                );
                std::env::var(key).ok().or_else(|| {
                    std::fs::read_to_string(out_dir().join(format!("vp_{name}.txt"))).ok()
                })
            }?;
            coords3(&text)
        },
    });
}

/// The last three numbers of `text` as a place (x, y, z), when they are
/// finite: "x y z", "name x y z" and {"name":..,"x":..,"y":..,"z":..}
/// all give it (the coordinates are the line's last numbers).
fn coords3(text: &str) -> Option<[f32; 3]> {
    let mut n: Vec<f32> = Vec::new();
    for token in
        text.split(|c: char| !(c.is_ascii_digit() || matches!(c, '.' | '-' | '+' | 'e' | 'E')))
    {
        if let Ok(v) = token.parse::<f32>() {
            n.push(v);
        }
    }
    match n.len() {
        3.. => {
            let [x, y, z, ..] = &n[n.len() - 3..] else {
                return None;
            };
            [x, y, z]
                .iter()
                .all(|v| v.is_finite())
                .then_some([*x, *y, *z])
        }
        _ => None,
    }
}

#[cfg(test)]
mod character_slot_tests {
    use super::{clean_name, renamable, slot_of};

    #[test]
    fn named_character_slots_are_distinct_from_position_slots() {
        assert_eq!(slot_of("teleport.slot1"), Some((true, 0)));
        assert_eq!(slot_of("teleport.slot10"), Some((true, 9)));
        assert_eq!(slot_of("people.slot1"), Some((false, 0)));
        assert_eq!(slot_of("people.slot10"), Some((false, 9)));
 // The save rows name the slot they just wrote: renamable,
 // resolving to the picked index like the rename rows.
        assert_eq!(slot_of("people.slot_save"), Some((false, 0)));
        assert_eq!(slot_of("teleport.slot_save"), Some((true, 0)));
        assert!(renamable("people.slot1"));
        assert!(renamable("people.slot_rename"));
        assert!(renamable("people.slot_save"));
        assert!(renamable("teleport.slot_save"));
        assert!(!renamable("people.guards"));
    }

    #[test]
    fn slot_names_cannot_break_the_settings_file() {
        assert_eq!(clean_name("  Safe\nName=ignored#  "), "SafeNameignored");
        assert_eq!(clean_name("\r\n"), "");
    }
}
