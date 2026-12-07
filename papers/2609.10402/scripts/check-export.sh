#!/usr/bin/env bash
# After a build, recheck the listed endpoints and their transitive dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo "Exporting the listed statements, their proofs, and all dependencies."
mapfile -t endpoints < endpoints.txt
lake env leanexport TopologicalFLM -- "${endpoints[@]}" > "$tmp/endpoints.ndjson"
python3 - "$tmp" <<'PY'
import hashlib, json, pathlib, sys
p = pathlib.Path(sys.argv[1]).resolve()
f = p / 'endpoints.ndjson'
digest = hashlib.sha256()
with f.open('rb') as stream:
    for block in iter(lambda: stream.read(1048576), b''):
        digest.update(block)
print('Export bytes', f.stat().st_size)
print('Export SHA-256', digest.hexdigest())
(p / 'config.json').write_text(json.dumps({
    "use_stdin": False, "export_file_path": str(f),
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True, "num_threads": 2,
    "nat_extension": True, "string_extension": True
}))
PY
echo "Checking the export with nanoda."
lake env nanoda_bin "$tmp/config.json"
echo "External verification passed."
