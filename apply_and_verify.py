#!/usr/bin/env python3
"""Guarded source repair and incremental verification. Never removes any module."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile


def apply(repo):
    edits = json.loads(Path(__file__).with_name('edits.json').read_text())
    planned = {}
    for name, pairs in edits.items():
        p = repo / name
        old = p.read_text()
        new = old
        for before, after in pairs:
            if new.count(after) == 1 and before not in new:
                continue
            if new.count(before) != 1 or after in new:
                raise RuntimeError(f'Unexpected source version: {name}; no files changed.')
            new = new.replace(before, after, 1)
        if old != new:
            planned[p] = new
    for p, new in planned.items():
        p.write_text(new)
        print('Patched', p.relative_to(repo), flush=True)
    print(f'{len(planned)} files changed; all guarded edits present.', flush=True)


def graph_for(repo):
    imports = runpy.run_path(str(repo/'scripts/integration.py'))['imports']
    graph = {'.'.join(p.relative_to(repo).with_suffix('').parts): imports(p)
             for p in (repo/'Hartley').rglob('*.lean')}
    if any(d not in graph for ds in graph.values() for d in ds):
        raise RuntimeError('Unresolved local import')
    return graph


def failures(log, graph):
    # Supports normal terminal output as well as the flattened pasted log.
    names = {p.replace('/', '.')[:-5] for p in re.findall(r'error: (Hartley/[^:\n]+\.lean):', log)}
    names.update(re.findall(r'\s*- (Hartley\.[\w.]+)(?=\s|$)', log))
    return names.intersection(graph)


def partition(graph, failed):
    blocked = set(failed)
    while True:
        nxt = blocked | {m for m, ds in graph.items() if blocked.intersection(ds)}
        if nxt == blocked:
            return blocked-failed, set(graph)-blocked
        blocked = nxt


def report(graph, failed, successful, out, verified=False):
    blocked, available = partition(graph, failed)
    passed = set(graph) if verified else (successful & available)
    data = {'modules': len(graph), 'compiled_or_replayed': sorted(passed),
            'failing': sorted(failed), 'blocked': sorted(blocked),
            'not_confirmed': sorted(available-passed),
            'full_manuscript_verified': False}
    out.write_text(json.dumps(data, indent=2)+'\n')
    print(f"Local modules: {len(passed)}/{len(graph)} confirmed; {len(failed)} failed; {len(blocked)} blocked; {len(available-passed)} unconfirmed", flush=True)
    print('Failing:', ', '.join(sorted(failed)) or 'none identified', flush=True)
    return data


def run(cmd, repo, env, log):
    with log.open('w') as f:
        proc = subprocess.Popen(cmd, cwd=repo, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, errors='replace')
        for line in proc.stdout:
            f.write(line)
            f.flush()
            # Show actionable errors and module progress, suppress repeated #check text.
            if re.search(r'error:|warning:|✖|✔|Build completed|BUILD AND AXIOM|Root integration|Audit generated', line):
                print(line.rstrip(), flush=True)
        return proc.wait()


def closure(graph, names):
    seen = set()
    todo = list(names)
    while todo:
        n = todo.pop()
        if n in graph and n not in seen:
            seen.add(n)
            todo.extend(graph[n])
    return seen


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo', type=Path, default=Path('/content/n-d'))
    ap.add_argument('--apply-only', action='store_true')
    ap.add_argument('--diagnose-log', type=Path, help='Inspect an existing log without modifying or building anything')
    ap.add_argument('--full-regression', action='store_true')
    args = ap.parse_args()
    repo = args.repo.resolve()
    graph = graph_for(repo)
    if args.diagnose_log:
        txt = args.diagnose_log.read_text(errors='replace')
        failed = failures(txt, graph)
        # The pasted log includes successful independent sweep targets; only
        # infer their transitive imports if the sweep explicitly succeeded.
        success = closure(graph, set(re.findall(r'(?:Built|Replayed) (Hartley\.[\w.]+)', txt)))
        for match in re.finditer(r'\{\s*"commit"\s*:', txt):
            try:
                summary, _ = json.JSONDecoder().raw_decode(txt[match.start():])
            except ValueError:
                continue
            for round_info in summary.get('independent_sweep', {}).get('rounds', []):
                if round_info.get('exit_code') == 0:
                    success |= closure(graph, round_info.get('targets', []))
        out = Path(tempfile.mkdtemp(prefix='hartley-diagnosis-'))/'status.json'
        report(graph, failed, success, out)
        print('Report:', out)
        return 0
    if not args.apply_only and not (repo/'lake-manifest.json').is_file():
        raise RuntimeError('Use the existing prepared checkout with its dependency manifest.')
    apply(repo)
    if args.apply_only:
        return 0
    env = dict(os.environ, PATH=str(Path.home()/'.elan/bin')+':'+os.environ['PATH'],
               RUN_REGRESSIONS='1' if args.full_regression else '0', FETCH_CACHE='0')
    if not (repo/'lake-manifest.json').exists():
        raise RuntimeError('Use the existing prepared checkout; no dependency installation is attempted.')
    out = Path(tempfile.mkdtemp(prefix='Hartley_finish_', dir='/content' if Path('/content').is_dir() else None))
    print('Logs and diagnostic report:', out, flush=True)
    # Existing verifier remains the sole success criterion. It runs static checks,
    # complete root build and actual axiom audit. No synthetic success values.
    log = out/'verify.log'
    rc = run(['bash','scripts/verify.sh'], repo, env, log)
    status_path = repo/'results/build_status.json'
    status = json.loads(status_path.read_text()) if status_path.exists() else {}
    audit_path = repo/'results/axiom_audit.json'
    audit = json.loads(audit_path.read_text()) if audit_path.exists() else {}
    txt = log.read_text(errors='replace')
    failed = failures(txt, graph)
    success = closure(graph, set(re.findall(r'(?:Built|Replayed) (Hartley\.[\w.]+)', txt)))
    kernel_pass = status.get('kernel_build_pass') is True
    if rc and status.get('phase') == 'kernel_build' and failed:
        # Continue only on independent targets. Dependency failures cannot be
        # bypassed. Each round finds fresh failures or finishes.
        for i in range(len(graph)):
            blocked, available = partition(graph, failed)
            imported = {d for n in available for d in graph[n] if d in available}
            targets = sorted(available-imported)
            if not targets:
                break
            sweep_log = out/f'sweep_{i+1}.log'
            print(f'Independent sweep {i+1}: {len(targets)} leaf targets', flush=True)
            sweep_rc = run(['lake','build',*['+'+n for n in targets]], repo, env, sweep_log)
            stxt = sweep_log.read_text(errors='replace')
            success |= closure(graph, set(re.findall(r'(?:Built|Replayed) (Hartley\.[\w.]+)', stxt)))
            if sweep_rc == 0:
                success |= closure(graph, targets)
                break
            new = failures(stxt, graph)-failed
            if not new:
                break
            failed |= new
    data = report(graph, failed, success, out/'status.json', verified=kernel_pass)
    data.update({'verification_exit_code': rc, 'kernel_build_pass': kernel_pass,
                 'axiom_audit_pass': status.get('axiom_audit_pass') is True and audit.get('audit_pass') is True})
    (out/'status.json').write_text(json.dumps(data, indent=2)+'\n')
    for src in (status_path,audit_path):
        if src.exists():
            (out/src.name).write_bytes(src.read_bytes())
    import shutil
    # Include exact sources, not dependency caches, so future repairs can use the actual checkout.
    snapshot = out/'source_snapshot'
    snapshot.mkdir()
    for folder in ('Hartley', 'scripts', 'Audit', 'manuscript'):
        src = repo/folder
        if src.is_dir():
            shutil.copytree(src, snapshot/folder, ignore=shutil.ignore_patterns('__pycache__', '*.pyc'))
    for name in ('Hartley.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain'):
        src = repo/name
        if src.is_file():
            shutil.copy2(src, snapshot/name)
    archive = shutil.make_archive(str(out), 'zip', root_dir=out)
    print('RESULT ZIP:', archive, flush=True)
    return rc if rc else (0 if data['kernel_build_pass'] and data['axiom_audit_pass'] else 1)


if __name__ == '__main__':
    sys.exit(main())
