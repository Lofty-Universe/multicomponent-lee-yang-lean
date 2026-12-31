#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -e build ]]; then echo "Move existing build/ to replay from fresh source"; exit 2; fi
[[ "$(lake env lean --githash)" == "8c9756b28d64dab099da31a4c09229a9e6a2ef35" ]] || exit 2
mkdir -p build/oleans build/logs
export LEAN_PATH="$PWD/build/oleans:$(lake env printenv LEAN_PATH)"
while IFS= read -r mod; do
  lean -j1 -M4500 -R "$PWD/src" -o "$PWD/build/oleans/$mod.olean" "$PWD/src/$mod.lean" >"build/logs/$mod.log" 2>&1 || { tail -100 "build/logs/$mod.log"; exit 1; }
  if grep -Eq "sorryAx|declaration uses .sorry.|error:" "build/logs/$mod.log"; then echo "failed audit $mod"; exit 1; fi
done < audit/BUILD_ORDER.txt
python3 - <<'PY2'
import re
from pathlib import Path
t=Path('build/logs/AuditLeeYangSharpCRepaired.log').read_text()
roots=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",t,re.S)
assert len(set(x for x,_ in roots))==44
for n,axs in roots: assert set(x.strip() for x in axs.split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'},(n,axs)
print('All 44 revised audit roots standard axioms only.')
PY2
