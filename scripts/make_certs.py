"""Print the certificate block of Challenge.lean from checks/witnesses/.
With --check, verify that Challenge.lean contains exactly that block."""
import json
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
out = []
for t in (1, 2, 3, 4, 6):
    w = json.loads((ROOT / f"checks/witnesses/F_t{t}.json").read_text())
    edges = ", ".join(f"({a},{b})" for a, b in w["edges"])
    assert all(a < b for a, b in w["edges"])
    mask = sum(1 << (64 * a + b) for a, b in w["edges"])
    out.append(f"def cert{t} : Cert where\n  order := {w['n']}\n  gain := {w['gain']}\n  steps := {t}\n"
               f"  p := {w['p']}\n  q := {w['q']}\n  wB := {w['WB']}\n  wD := {w['WD']}\n"
               f"  edges := [{edges}]\n  mask := 0x{mask:x}\n")
block = "\n".join(out)
if "--check" in sys.argv:
    if block not in (ROOT / "Challenge.lean").read_text():
        raise SystemExit("Challenge.lean differs from the JSON witnesses")
    print("Challenge.lean matches the five JSON witnesses")
else:
    print(block)
