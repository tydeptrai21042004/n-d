#!/usr/bin/env python3
"""Check source-label coverage and forbid explicit proof placeholders.
This is a static check, not kernel verification."""
import csv, re, pathlib, collections, json
root = pathlib.Path(__file__).resolve().parents[1]
source = (root/'manuscript/source.tex').read_text()
pattern = r'\\begin\{(theorem|proposition|lemma|corollary|definition)\}(?:\[([^\]]+)\])?\s*\\label\{([^}]+)\}'
labels = [m[2] for m in re.findall(pattern,source)]
rows = list(csv.DictReader((root/'coverage.csv').open()))
assert len(rows)==len(labels) and set(labels)=={r['label'] for r in rows}, 'Coverage mismatch'
lean = list((root/'Hartley').glob('*.lean'))+[root/'Hartley.lean']
for p in lean:
    code = re.sub(r'/\-.*?\-/', '', p.read_text(), flags=re.S)
    code = re.sub(r'--[^\n]*', '', code)
    assert not re.search(r'\b(sorry|admit|axiom)\b',code), f'Placeholder: {p}'
report = dict(manuscript_items=len(rows), mathematical_results=sum(r['kind']!='definition' for r in rows),
              statuses=dict(collections.Counter(r['status'] for r in rows)),
              source_lines=sum(len(p.read_text().splitlines()) for p in lean),
              kernel_verified=False, full_formalization=False)
(root/'results').mkdir(exist_ok=True)
(root/'results/static_coverage.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
