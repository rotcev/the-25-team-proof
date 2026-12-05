#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

jobs="${JOBS:-4}"
if [[ ! "$jobs" =~ ^[1-9][0-9]*$ ]]; then
  printf 'JOBS must be a positive integer.\n' >&2
  exit 2
fi

lake build +AuditTasks
batch=()
count=0
while IFS= read -r target || [[ -n "$target" ]]; do
  [[ -n "$target" ]] || continue
  batch+=("+$target")
  count=$((count + 1))
  if (( count == jobs )); then
    # One Lake invocation shares a dependency graph between targets.
    lake build "${batch[@]}"
    batch=()
    count=0
  fi
done < audit-jobs.txt
if (( count > 0 )); then
  lake build "${batch[@]}"
fi
lake build +ExactCovering14 +NearCover
printf '%s\n' 'import ExactCovering14' '#print axioms Covering.covering_number_14_6_3' | lake env lean --stdin
