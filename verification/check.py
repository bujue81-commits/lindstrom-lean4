"""Check the complete axiom report produced by Lean."""
import re
import sys
from pathlib import Path

audit = Path("Lindstrom/Audit.lean").read_text(encoding="utf-8-sig")
expected = re.findall(r"^#print axioms\s+(\S+)", audit, re.M)
log = Path(sys.argv[1]).read_text(encoding="utf-8-sig")
reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
if not expected or len(expected) != len(reports):
    sys.exit(f"Expected {len(expected)} reports, found {len(reports)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for decl, (name, raw) in zip(expected, reports):
    if not (name == decl or name.endswith("." + decl)):
        sys.exit(f"Expected {decl}, found {name}")
    extra = {a.strip() for a in raw.split(",") if a.strip()} - allowed
    if extra:
        sys.exit(f"{name} uses {extra}")
print(f"Checked {len(reports)} axiom reports")
