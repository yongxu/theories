#!/bin/sh
# Run one heavy command (Lean, Cargo, a gate) in this machine's shared test slot,
# so that sessions and worktrees take turns. Usage: in_slot.sh COMMAND [ARG...]
#
# Without the slot tool (CI, a server) the command runs at once. So does a command
# started from inside the slot: queueing again would make it wait for itself.
# If the wait runs out, the command has NOT run: exit 2 and "timed out waiting".
set -eu
wait_s=${DAO_SLOT_WAIT:-600}
if [ -n "${BONFIRE_TEST_SLOT_TOKEN-}" ] || ! command -v bonfire-collab >/dev/null 2>&1; then
  exec "$@"
fi
echo "in_slot: queued for the shared test slot, up to ${wait_s} s (holder: bonfire-collab status)" >&2
exec bonfire-collab test-run --wait "$wait_s" -- "$@"
