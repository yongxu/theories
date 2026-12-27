#!/bin/sh
# Run a build/test command (Lean, Cargo, a gate) in the appropriate concurrency slot
# on this shared machine, so sessions and worktrees take turns cleanly.
# Usage: in_slot.sh COMMAND [ARG...]
#
# Modes (DAO_SLOT_MODE=auto|light|heavy, default auto):
# - heavy: queues on the machine-wide shared slot (`bonfire-collab test-run`).
#   Used for full `lake build`, barrel/audit/WASM Lean targets, `lake test`,
#   Cargo builds/tests, multi-threaded builds (`LEAN_NUM_THREADS > 1`), or when
#   1-minute load average exceeds DAO_LIGHT_LOAD_MAX (default 20).
# - light: uses a theories-local lightweight concurrency pool (atomic mkdir lockdirs
#   under DAO_LIGHT_SLOT_DIR, default /tmp/theories-light-slot, DAO_LIGHT_SLOTS default 2)
#   with race-safe stale-PID cleanup. Auto-selected for focused `lake build` calls on
#   1..3 explicit non-barrel leaf `Dao.*.*` modules (auto-setting LEAN_NUM_THREADS=1 if unset).
#
# Without `bonfire-collab` (CI, a server) or when already inside the shared slot
# (`BONFIRE_TEST_SLOT_TOKEN`), the command runs at once.
# If the wait runs out, the command has NOT run: exit 2 and "timed out waiting".
set -eu

if [ "$#" -eq 0 ]; then
  echo "in_slot: usage: in_slot.sh COMMAND [ARG...]" >&2
  exit 2
fi

wait_s=${DAO_SLOT_WAIT:-600}
case "$wait_s" in
  ''|*[!0-9]*) wait_s=600 ;;
esac

# Already inside the shared heavy slot, or running in CI/server without bonfire-collab.
if [ -n "${BONFIRE_TEST_SLOT_TOKEN-}" ] || ! command -v bonfire-collab >/dev/null 2>&1; then
  exec "$@"
fi

is_heavy_dao_target() {
  case "$1" in
    # Folder/spine barrels, whole-tree audits, and multi-minute/multi-GB WASM builds
    Dao.Core.Kernel|Dao.Core.Spine|Dao.Alignment.Spine|\
    Dao.Test.Axioms|Dao.Test.Audit|Dao.Test.SpineSharpness|\
    Dao.Alignment.Runtime.DcertWasmParser|\
    Dao.Alignment.Runtime.GovExecWasmModule|\
    Dao.Alignment.Runtime.GovExecWasmCore|\
    Dao.Alignment.Runtime.GovExecRefinement|\
    Dao.Alignment.Runtime.VerdictWasmModule|\
    Dao.Alignment.Runtime.VerdictWasmCuts|\
    Dao.Alignment.Runtime.VerdictWasmScalars|\
    Dao.Alignment.Runtime.XingLevelApiWasm|\
    Dao.Alignment.Runtime.XingLevelDecWasm|\
    Dao.Alignment.Runtime.XingLevelWasm|\
    Dao.Alignment.Runtime.XingTmGateWasm|\
    Dao.Alignment.Runtime.XingTmWasm|\
    Dao.Alignment.Runtime.XingTypeWasm|\
    Dao.Alignment.Runtime.XingWasmCore|\
    Dao.Alignment.Runtime.XingWasmModule)
      return 0 ;;
    *)
      return 1 ;;
  esac
}

is_valid_leaf_dao_module() {
  target="$1"
  # Must start with `Dao.` and have at least 3 dot-separated segments (excludes rank barrels Dao.Core, etc.)
  case "$target" in
    Dao.*.*) ;;
    *) return 1 ;;
  esac
  # Reject non-identifier characters (globs, facets like `:olean`, `+`, `*`, whitespace) and empty segments
  case "$target" in
    *[!A-Za-z0-9_.]*|*..*|*.|.*) return 1 ;;
  esac
  if is_heavy_dao_target "$target"; then
    return 1
  fi
  return 0
}

is_safe_lake_flag() {
  case "$1" in
    -q|--quiet|-v|--verbose|--offline|--no-build|--no-cache|--rehash|-H|--old|\
    --wfail|--iofail|--ansi|--no-ansi)
      return 0 ;;
    *)
      return 1 ;;
  esac
}

is_lake_command() {
  case "${1-}" in
    lake|*/lake) return 0 ;;
    *) return 1 ;;
  esac
}

is_auto_light_command() {
  if ! is_lake_command "${1-}"; then
    return 1
  fi
  # Never let an explicit multi-core Lean build bypass the heavy slot.
  case "${LEAN_NUM_THREADS-}" in
    ''|1) ;;
    *) return 1 ;;
  esac
  shift
  # Skip optional +toolchain and safe leading flags until subcommand.
  seen_build=0
  while [ "$#" -gt 0 ]; do
    arg="$1"
    shift
    case "$arg" in
      +*) continue ;;
      build)
        seen_build=1
        break ;;
      *)
        if is_safe_lake_flag "$arg"; then
          continue
        fi
        return 1 ;;
    esac
  done
  if [ "$seen_build" -ne 1 ]; then
    return 1
  fi
  target_count=0
  while [ "$#" -gt 0 ]; do
    arg="$1"
    shift
    case "$arg" in
      -*)
        if ! is_safe_lake_flag "$arg"; then
          return 1
        fi ;;
      *)
        if ! is_valid_leaf_dao_module "$arg"; then
          return 1
        fi
        target_count=$((target_count + 1)) ;;
    esac
  done
  [ "$target_count" -ge 1 ] && [ "$target_count" -le 3 ]
}

read_load_1m() {
  raw=""
  if command -v sysctl >/dev/null 2>&1; then
    raw=$(sysctl -n vm.loadavg 2>/dev/null || true)
    # macOS: "{ 10.49 11.63 10.24 }"
    raw=$(printf '%s\n' "$raw" | sed -n 's/^[[:space:]]*{*[[:space:]]*\([0-9][0-9]*\.[0-9][0-9]*\).*/\1/p')
  elif [ -x /usr/sbin/sysctl ]; then
    raw=$(/usr/sbin/sysctl -n vm.loadavg 2>/dev/null || true)
    raw=$(printf '%s\n' "$raw" | sed -n 's/^[[:space:]]*{*[[:space:]]*\([0-9][0-9]*\.[0-9][0-9]*\).*/\1/p')
  fi
  if [ -z "$raw" ] && [ -r /proc/loadavg ]; then
    raw=$(awk '{print $1}' /proc/loadavg 2>/dev/null || true)
  fi
  if [ -z "$raw" ] && command -v uptime >/dev/null 2>&1; then
    raw=$(uptime 2>/dev/null | sed -n 's/.*load averages*:[[:space:]]*\([0-9][0-9]*\.[0-9][0-9]*\).*/\1/p')
  fi
  printf '%s' "$raw"
}

load_exceeds_max() {
  load_val="$1"
  max_val="$2"
  # Fail-safe: unparseable load -> fall back to heavy slot.
  case "$load_val" in
    *[!0-9.]*|''|*.*.*) return 0 ;;
  esac
  int_part=${load_val%%.*}
  frac_part=${load_val#*.}
  if [ "$int_part" = "$load_val" ]; then
    frac_part="00"
  fi
  # Pad or truncate fractional part to 2 digits without floating-point tools.
  case "$frac_part" in
    '') frac_part="00" ;;
    ?) frac_part="${frac_part}0" ;;
    ??) ;;
    *) frac_part=$(printf '%.2s' "$frac_part") ;;
  esac
  # Strip leading zeros safely so shell arithmetic never treats as octal.
  int_clean=$(printf '%s' "$int_part" | sed 's/^0*\([0-9]\)/\1/')
  frac_clean=$(printf '%s' "$frac_part" | sed 's/^0*\([0-9]\)/\1/')
  load_hundredths=$((int_clean * 100 + frac_clean))
  max_hundredths=$((max_val * 100))
  [ "$load_hundredths" -gt "$max_hundredths" ]
}

pid_is_alive() {
  p="$1"
  case "$p" in
    ''|0|*[!0-9]*) return 1 ;;
  esac
  kill -0 "$p" 2>/dev/null && return 0
  # `kill -0` fails with EPERM for another user's live process; verify with `ps`.
  ps -p "$p" >/dev/null 2>&1 && return 0
  return 1
}

path_age_seconds() {
  p="$1"
  # Try GNU `stat -c %Y` before BSD `stat -f %m`: on Linux `-f` means `--file-system`,
  # which writes multi-line filesystem info for `$p` to stdout before failing on `%m`.
  mtime=$(stat -c %Y "$p" 2>/dev/null) || mtime=$(stat -f %m "$p" 2>/dev/null) || mtime=""
  case "$mtime" in
    ''|*[!0-9]*) return 1 ;;
  esac
  now=$(date +%s)
  echo $((now - mtime))
}

try_reap_stale_slot() {
  slot_root="$1"
  target_slot="$2"
  grace_s="$3"
  reap_lock="$slot_root/.reap.lock"

  if ! mkdir "$reap_lock" 2>/dev/null; then
    # Recover a crashed reaper lock only if its owner PID is dead or it has no PID past grace.
    reap_pid=$(cat "$reap_lock/pid" 2>/dev/null || true)
    if [ -n "$reap_pid" ]; then
      if ! pid_is_alive "$reap_pid"; then
        rm -rf "$reap_lock" 2>/dev/null || true
      fi
    else
      reap_age=$(path_age_seconds "$reap_lock" || echo 0)
      if [ "$reap_age" -ge 10 ]; then
        rm -rf "$reap_lock" 2>/dev/null || true
      fi
    fi
    return 0
  fi

  held_reap="$reap_lock"
  printf '%s\n' "$$" > "$reap_lock/pid.tmp.$$" 2>/dev/null \
    && mv -f "$reap_lock/pid.tmp.$$" "$reap_lock/pid" 2>/dev/null || true

  if [ -d "$target_slot" ] && [ ! -L "$target_slot" ]; then
    owner_pid=$(cat "$target_slot/pid" 2>/dev/null || true)
    if [ -n "$owner_pid" ]; then
      if ! pid_is_alive "$owner_pid"; then
        rm -rf "$target_slot" 2>/dev/null || true
      fi
    else
      slot_age=$(path_age_seconds "$target_slot" || echo 0)
      if [ "$slot_age" -ge "$grace_s" ]; then
        rm -rf "$target_slot" 2>/dev/null || true
      fi
    fi
  fi

  rm -rf "$reap_lock" 2>/dev/null || true
  held_reap=""
}

run_heavy_slot() {
  echo "in_slot: queued for the shared test slot, up to ${wait_s} s (holder: bonfire-collab status)" >&2
  exec bonfire-collab test-run --wait "$wait_s" -- "$@"
}

# Decide mode: heavy vs light
raw_mode=${DAO_SLOT_MODE:-auto}
case "$raw_mode" in
  heavy) mode=heavy ;;
  light) mode=light ;;
  auto)
    if is_auto_light_command "$@"; then
      mode=light
    else
      mode=heavy
    fi ;;
  *)
    mode=heavy ;;
esac

if [ "$mode" = "light" ]; then
  if is_lake_command "${1-}" && [ -z "${LEAN_NUM_THREADS-}" ]; then
    export LEAN_NUM_THREADS=1
  fi

  # Nested light call inside a light slot runs directly without self-deadlocking.
  if [ -n "${DAO_LIGHT_SLOT_TOKEN-}" ]; then
    exec "$@"
  fi

  load_max=${DAO_LIGHT_LOAD_MAX:-20}
  case "$load_max" in
    ''|*[!0-9]*) load_max=20 ;;
  esac
  load_1m=$(read_load_1m)
  if load_exceeds_max "$load_1m" "$load_max"; then
    echo "in_slot: 1m load ${load_1m:-unknown} > ${load_max}; falling back to shared heavy slot" >&2
    run_heavy_slot "$@"
  fi

  slot_root=${DAO_LIGHT_SLOT_DIR:-/tmp/theories-light-slot}
  if [ -L "$slot_root" ]; then
    echo "in_slot: refusing symlinked light slot dir $slot_root; falling back to shared heavy slot" >&2
    run_heavy_slot "$@"
  fi
  if ! mkdir -p "$slot_root" 2>/dev/null; then
    run_heavy_slot "$@"
  fi

  num_slots=${DAO_LIGHT_SLOTS:-2}
  case "$num_slots" in
    ''|*[!0-9]*) num_slots=2 ;;
  esac
  if [ "$num_slots" -lt 1 ]; then num_slots=1; fi
  if [ "$num_slots" -gt 4 ]; then num_slots=4; fi

  pid_grace_s=${DAO_LIGHT_PID_GRACE_S:-5}
  case "$pid_grace_s" in
    ''|*[!0-9]*) pid_grace_s=5 ;;
  esac

  poll_s=${DAO_LIGHT_POLL_S:-1}
  case "$poll_s" in
    ''|*[!0-9.]*|*.*.*) poll_s=1 ;;
  esac

  held_slot=""
  held_slot_pid_written=0
  held_reap=""
  child_pid=""

  cleanup_slots() {
    if [ -n "${held_reap-}" ] && [ -d "$held_reap" ]; then
      if [ ! -e "$held_reap/pid" ] || [ "$(cat "$held_reap/pid" 2>/dev/null || true)" = "$$" ]; then
        rm -rf "$held_reap" 2>/dev/null || true
      fi
    fi
    held_reap=""
    if [ -n "${held_slot-}" ] && [ -d "$held_slot" ]; then
      if [ "$held_slot_pid_written" -eq 0 ] || [ "$(cat "$held_slot/pid" 2>/dev/null || true)" = "$$" ]; then
        rm -rf "$held_slot" 2>/dev/null || true
      fi
    fi
    held_slot=""
    held_slot_pid_written=0
  }

  trap 'cleanup_slots' EXIT
  trap 'if [ -n "${child_pid-}" ]; then kill -INT "$child_pid" 2>/dev/null || true; fi; cleanup_slots; exit 130' INT
  trap 'if [ -n "${child_pid-}" ]; then kill -TERM "$child_pid" 2>/dev/null || true; fi; cleanup_slots; exit 143' TERM
  trap 'if [ -n "${child_pid-}" ]; then kill -HUP "$child_pid" 2>/dev/null || true; fi; cleanup_slots; exit 129' HUP

  start_s=$(date +%s)
  deadline_s=$((start_s + wait_s))
  waited=0

  while [ -z "$held_slot" ]; do
    i=1
    while [ "$i" -le "$num_slots" ]; do
      cand="$slot_root/slot-$i.lock"
      if mkdir "$cand" 2>/dev/null; then
        held_slot="$cand"
        printf '%s\n' "$$" > "$cand/pid.tmp.$$"
        mv -f "$cand/pid.tmp.$$" "$cand/pid"
        held_slot_pid_written=1
        break
      fi
      try_reap_stale_slot "$slot_root" "$cand" "$pid_grace_s"
      # Re-attempt immediately after reaping so stale lock recovery has zero extra wait.
      if mkdir "$cand" 2>/dev/null; then
        held_slot="$cand"
        printf '%s\n' "$$" > "$cand/pid.tmp.$$"
        mv -f "$cand/pid.tmp.$$" "$cand/pid"
        held_slot_pid_written=1
        break
      fi
      i=$((i + 1))
    done

    if [ -n "$held_slot" ]; then
      break
    fi

    now_s=$(date +%s)
    if [ "$now_s" -ge "$deadline_s" ]; then
      echo "in_slot: timed out waiting for light slot after ${wait_s} s (dir: $slot_root)" >&2
      exit 2
    fi
    if [ "$waited" -eq 0 ]; then
      echo "in_slot: queued for light slot ($num_slots slots, up to ${wait_s} s)" >&2
      waited=1
    fi
    sleep "$poll_s"
  done

  # Preserve caller stdin when launching the child asynchronously for signal handling.
  exec 3<&0
  DAO_LIGHT_SLOT_TOKEN="$held_slot" "$@" <&3 3<&- &
  child_pid=$!
  rc=0
  wait "$child_pid" || rc=$?
  child_pid=""
  exec 3<&-
  cleanup_slots
  exit "$rc"
fi

run_heavy_slot "$@"
