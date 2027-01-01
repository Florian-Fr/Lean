#!/usr/bin/env bash
# Replay the modules named on standard input (one per line) through Lean's kernel, run inside
# `lake env`. `leanchecker A` replays every loaded module whose name has `A` as a prefix, and it
# crashes when `A` is a module next to a directory `A/` of modules `A.B`. Such modules `A` (only
# in vendored code, whose names follow upstream) are replayed with `--fresh`, which replays
# exactly `A` and its imports into a fresh environment; every other module as usual.
set -euo pipefail
modules=$(sort -u)
prefixes=$(awk '{ m[$0] = 1; p[NR] = $0 }
  END { for (i = 1; i <= NR; i++) { s = p[i]
    while ((j = match(s, /\.[^.]*$/)) > 0) {
      s = substr(s, 1, j - 1); if (s in m) print s } } }' <<<"$modules" | sort -u)
if [[ -n "$prefixes" ]]; then
  echo "Modules replayed with --fresh (a module of the same name prefix exists): $(wc -l <<<"$prefixes")"
  grep -vxF -f <(printf '%s\n' "$prefixes") <<<"$modules" |
    xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v
  xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v --fresh <<<"$prefixes"
else
  xargs -n "${REPLAY_BATCH_SIZE:-1}" -P "${REPLAY_OUTER_JOBS:-${REPLAY_JOBS:-1}}" "${LEANCHECKER:-leanchecker}" -v <<<"$modules"
fi
