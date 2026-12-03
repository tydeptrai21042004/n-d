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
lean = list((root/'Hartley').rglob('*.lean'))+[root/'Hartley.lean']
for p in lean:
    code = re.sub(r'/\-.*?\-/', '', p.read_text(), flags=re.S)
    code = re.sub(r'--[^\n]*', '', code)
    assert not re.search(r'\b(sorry|admit|axiom)\b',code), f'Placeholder: {p}'
files = [p for p in root.rglob('*') if p.is_file() and not any(x in p.relative_to(root).parts for x in ('.lake', '.git', '__pycache__'))]
per_dir = collections.Counter(p.parent for p in files)
assert len(files) <= 300, 'Repository file limit exceeded'
assert max(per_dir.values(), default=0) <= 100, 'Directory file limit exceeded'
report = dict(manuscript_items=len(rows), mathematical_results=sum(r['kind']!='definition' for r in rows),
              statuses=dict(collections.Counter(r['status'] for r in rows)),
              source_lines=sum(len(p.read_text().splitlines()) for p in lean),
              kernel_verified=False, full_formalization=False,
              repository_files=len(files), max_files_per_directory=max(per_dir.values(), default=0))
(root/'results').mkdir(exist_ok=True)
(root/'results/static_coverage.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
