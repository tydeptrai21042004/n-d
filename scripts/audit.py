#!/usr/bin/env python3
"""Generate an audit for every theorem in the proof modules, then validate output.
Open Prop definitions are not counted as proofs."""
import re, pathlib, sys, json
root = pathlib.Path(__file__).resolve().parents[1]
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
names = []
for p in sorted((root/'Hartley').rglob('*.lean')):
    for name in re.findall(r'^\s*(?:theorem|lemma)\s+([\w\'₀-₉]+)', p.read_text(), re.M):
        names.append('Hartley.' + name)
assert len(names)==len(set(names)), 'Duplicate audited name'
if len(sys.argv)==1:
    (root/'Audit/Axioms.lean').write_text('import Hartley\n\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
    print(f'Audit generated for {len(names)} theorem candidates')
else:
    log = pathlib.Path(sys.argv[1]).read_text()
    found = {}
    duplicates = []
    for m in re.finditer(r"'([^\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log):
        if m[1] in found: duplicates.append(m[1])
        found[m[1]] = [a.strip() for a in (m[2] or '').split(',') if a.strip()]
    missing = sorted(set(names)-set(found))
    unexpected = sorted(set(found)-set(names))
    unauthorized = {n:sorted(set(a)-allowed) for n,a in found.items() if set(a)-allowed}
    report = {'audited_theorems':len(found),'expected_theorems':len(names), 'missing':missing,
              'unexpected':unexpected, 'duplicates':sorted(set(duplicates)),
              'unauthorized_dependencies':unauthorized,
              'audit_pass':not (missing or unexpected or duplicates or unauthorized),
              'full_manuscript_verified':False}
    (root/'results/axiom_audit.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
    if missing or unexpected or duplicates or unauthorized: sys.exit(1)
