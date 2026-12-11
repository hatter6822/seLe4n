#!/usr/bin/env bash
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
set -euo pipefail

if [[ "$#" -lt 2 ]]; then
  echo "usage: $0 <lane-name> <command...>" >&2
  exit 2
fi

lane="$1"
shift

artifact_dir="${CI_TELEMETRY_ARTIFACT_DIR:-.ci-artifacts/telemetry}"
mkdir -p "${artifact_dir}"
log_path="${artifact_dir}/timing.jsonl"

start_epoch="$(date -u +%s)"
start_iso="$(date -u +%Y-%m-%dT%H:%M:%SZ)"

set +e
"$@"
exit_code="$?"
set -e

end_epoch="$(date -u +%s)"
end_iso="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
duration_s="$((end_epoch - start_epoch))"

# AA2-F (L-30): JSON-escape both lane and command to prevent invalid JSON
# from quotes or backslashes in either value.
lane_json="$(printf '%s\n' "$lane" | python3 -c 'import json,sys; print(json.dumps(sys.stdin.read().rstrip("\n")))')"
command_json="$(printf '%s\n' "$*" | python3 -c 'import json,sys; print(json.dumps(sys.stdin.read().rstrip("\n")))')"

printf '{"lane":%s,"command":%s,"start":"%s","end":"%s","duration_seconds":%s,"exit_code":%s}\n' \
  "$lane_json" "$command_json" "$start_iso" "$end_iso" "$duration_s" "$exit_code" >> "$log_path"

if [[ "$exit_code" -ne 0 ]]; then
  echo "[CI-TELEMETRY] lane=${lane} command failed with exit=${exit_code}" >&2
  exit "$exit_code"
fi
