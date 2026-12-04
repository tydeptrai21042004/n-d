import os, json, subprocess, shutil, traceback, re
from pathlib import Path
from datetime import datetime

URL = 'https://github.com/tydeptrai21042004/n-d.git'
print('V88 incremental verifier — dependency downloads disabled', flush=True)
STAMP = datetime.now().strftime('%Y%m%d_%H%M%S_%f')
OUT = Path('/content') / f'Hartley_Resume_{STAMP}'
OUT.mkdir(parents=True)
ENV = dict(os.environ, PATH=str(Path.home()/'.elan/bin')+':'+os.environ['PATH'],
           GIT_TERMINAL_PROMPT='0', FETCH_CACHE='0', RUN_REGRESSIONS='1' if os.environ.get('FULL_REGRESSION') == '1' else '0',
           PYTHONUNBUFFERED='1')
repo = None
synced = False
report_names = ['build_status.json', 'integration.json', 'static_coverage.json',
                'axiom_audit.json', 'axioms.log', 'regression.log', 'verification.log']
summary = {'commit': None, 'verification_exit_code': None,
           'kernel_build_pass': False, 'axiom_audit_pass': False,
           'full_manuscript_verified': False}

def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args],
                                   env=ENV).decode().strip()

def sync_source(repo):
    manifest = repo/'lake-manifest.json'
    before = manifest.read_bytes()
    # Fetch only the new project source; do not clone the dependencies again.
    git(repo, 'fetch', '--depth=1', 'origin', 'HEAD')
    for name in ('lean-toolchain', 'lakefile.toml'):
        if git(repo, 'show', f'FETCH_HEAD:{name}').strip() != (repo/name).read_text().strip():
            raise RuntimeError(f'{name} changed; cannot reuse dependencies safely.')
    if git(repo, 'ls-tree', '-r', '--name-only', 'FETCH_HEAD', '--', '.lake'):
        raise RuntimeError('Incoming source tracks .lake; refusing to overwrite cache.')
    if git(repo, 'ls-tree', '--name-only', 'FETCH_HEAD', '--', 'lake-manifest.json'):
        incoming = json.loads(git(repo, 'show', 'FETCH_HEAD:lake-manifest.json'))
        if incoming != json.loads(before):
            raise RuntimeError('Dependency manifest changed; cache reuse stopped.')
    git(repo, 'reset', '--hard', 'FETCH_HEAD')
    if not manifest.exists():
        manifest.write_bytes(before)
    assert json.loads(manifest.read_bytes()) == json.loads(before)
    return git(repo, 'rev-parse', 'HEAD')

try:
    # Locate the previous Colab checkout with its downloaded dependencies.
    candidates = sorted(Path('/content').glob('Hartley_Verification_*/n-d'),
                        key=lambda p: p.stat().st_mtime, reverse=True)
    candidates += [Path('/content/n-d')]
    for p in candidates:
        if not ((p/'.git').is_dir() and (p/'lake-manifest.json').is_file()
                and (p/'.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean').is_file()):
            continue
        if git(p, 'remote', 'get-url', 'origin').removesuffix('.git').rstrip('/') == URL.removesuffix('.git'):
            repo = p
            break
    if repo is None:
        raise RuntimeError('Previous checkout/cache not found. Keep the same Colab runtime; no dependencies will be downloaded.')
    print('Reusing:', repo)
    toolchain = (repo/'lean-toolchain').read_text().strip()
    toolbin = Path.home()/'.elan/toolchains'/toolchain.replace('/', '--').replace(':', '---')/'bin'
    if not ((toolbin/'lean').is_file() and (toolbin/'lake').is_file()):
        raise RuntimeError('Pinned Lean toolchain is missing; stopping without installation.')
    manifest = json.loads((repo/'lake-manifest.json').read_text())
    for package in manifest['packages']:
        p = repo/'.lake/packages'/package['name']
        if not p.is_dir() or git(p, 'rev-parse', 'HEAD') != package['rev']:
            raise RuntimeError(f"Cached dependency missing or changed: {package['name']}")
    summary['commit'] = sync_source(repo)
    summary['toolchain'] = toolchain
    summary['regression_mode'] = ENV['RUN_REGRESSIONS']
    print('Updated Git commit:', summary['commit'])
    # Confirm V88 corrections are present. No proof or linter is bypassed.
    text = (repo/'Hartley/YoungExtension.lean').read_text()
    markers = ('ENNReal.sum_lt_top.2', 'ENNReal.sum_ne_top.2',
               'change seqNorm h p (f : Seq d) < ⊤',
               'simp [fourierCoeff, hartleyPreimage]')
    if not all(marker in text for marker in markers):
        raise RuntimeError('V88 correction missing from GitHub')
    print('V88 source corrections: FOUND')
    print('Historical regressions:', ENV['RUN_REGRESSIONS'])
    # Remove only stale report files, never .lake or the dependency manifest.
    for name in report_names:
        (repo/'results'/name).unlink(missing_ok=True)
    synced = True
    with (OUT/'console.log').open('w', encoding='utf-8') as log:
        proc = subprocess.Popen(['bash', 'scripts/verify.sh'], cwd=repo,
                                env=ENV, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, errors='replace')
        for line in proc.stdout:
            print(line, end='', flush=True)
            log.write(line)
            log.flush()
        summary['verification_exit_code'] = proc.wait()
    # Optional independent-target sweep: collect more actionable errors from
    # modules not transitively blocked by an already failed module.
    # This never replaces the full root build or axiom audit.
    if summary['verification_exit_code'] != 0 and os.environ.get('DIAGNOSTIC_SWEEP', '1') == '1':
        status_path = repo/'results/build_status.json'
        status = json.loads(status_path.read_text()) if status_path.is_file() else {}
        if status.get('phase') == 'kernel_build':
            import runpy
            imports = runpy.run_path(str(repo/'scripts/integration.py'))['imports']
            graph = {'.'.join(p.relative_to(repo).with_suffix('').parts): imports(p)
                     for p in (repo/'Hartley').rglob('*.lean')}
            def failed_modules(text):
                names = {p.replace('/', '.')[:-5] for p in re.findall(
                    r'^error: (Hartley/[^:\n]+\.lean):', text, re.M)}
                names.update(re.findall(r'^\s*- (Hartley\.[\w.]+)\s*$', text, re.M))
                return names.intersection(graph)
            failed = failed_modules((OUT/'console.log').read_text(errors='replace'))
            rounds = []
            blocked = set()
            with (OUT/'diagnostic_sweep.log').open('w', encoding='utf-8') as sweep:
                for step in range(1, len(graph)+1):
                    if not failed:
                        break
                    blocked = set(failed)
                    while True:
                        expanded = blocked | {m for m, deps in graph.items()
                                              if blocked.intersection(deps)}
                        if expanded == blocked:
                            break
                        blocked = expanded
                    available = set(graph)-blocked
                    imported = {dep for m in available for dep in graph[m] if dep in available}
                    targets = sorted(available-imported)
                    if not targets:
                        break
                    msg = f'Independent sweep {step}: {len(failed)} failing, {len(blocked-failed)} blocked; {len(targets)} independent leaf targets'
                    print(msg, flush=True); sweep.write(msg+'\n'); sweep.flush()
                    proc = subprocess.Popen(['lake', 'build', *targets], cwd=repo, env=ENV,
                                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                            text=True, errors='replace')
                    chunk = []
                    for line in proc.stdout:
                        print(line, end='', flush=True); sweep.write(line); sweep.flush(); chunk.append(line)
                    rc = proc.wait()
                    new = failed_modules(''.join(chunk))-failed
                    rounds.append({'round':step, 'exit_code':rc, 'new_failed_modules':sorted(new), 'targets':targets})
                    failed.update(new)
                    if rc == 0 or not new:
                        break
            blocked = set(failed)
            while True:
                expanded = blocked | {m for m, deps in graph.items() if blocked.intersection(deps)}
                if expanded == blocked: break
                blocked = expanded
            summary['independent_sweep'] = {'rounds':rounds, 'failing_modules':sorted(failed),
                'blocked_modules':sorted(blocked-failed), 'note':'Diagnostics only; full root build still failed.'}
    for name in ('build_status.json', 'axiom_audit.json'):
        p = repo/'results'/name
        if p.is_file():
            summary[name] = json.loads(p.read_text())
    status = summary.get('build_status.json', {})
    audit = summary.get('axiom_audit.json', {})
    summary['kernel_build_pass'] = status.get('kernel_build_pass') is True
    summary['axiom_audit_pass'] = (status.get('axiom_audit_pass') is True and audit.get('audit_pass') is True)
    summary['full_manuscript_verified'] = (summary['verification_exit_code'] == 0 and summary['kernel_build_pass'] and summary['axiom_audit_pass'] and status.get('full_manuscript_verified') is True)
except Exception:
    summary['pipeline_error'] = traceback.format_exc()
    print(summary['pipeline_error'])
finally:
    if synced:
        shutil.copytree(repo/'results', OUT/'repository_results', dirs_exist_ok=True)
        for name in report_names:
            p = repo/'results'/name
            if p.is_file():
                shutil.copy2(p, OUT/name)
        for name in ('Hartley', 'Audit', 'scripts'):
            if (repo/name).is_dir():
                shutil.copytree(repo/name, OUT/'source_snapshot'/name,
                                ignore=shutil.ignore_patterns('__pycache__'))
        for name in ('Hartley.lean', 'coverage.csv', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
            p = repo/name
            if p.is_file():
                shutil.copy2(p, OUT/name)
    log = OUT/'console.log'
    if log.exists():
        combined = log.read_text(errors='replace')
        extra = OUT/'diagnostic_sweep.log'
        if extra.is_file():
            combined += '\n'+extra.read_text(errors='replace')
        lines = combined.splitlines()
        (OUT/'errors.txt').write_text('\n'.join(line for line in lines if 'error:' in line.lower() or 'unsolved goals' in line.lower() or 'failed to' in line.lower()))
    warnings = []
    if log.exists():
        warnings = list(dict.fromkeys(line for line in lines if line.lstrip().startswith('warning:')))
    (OUT/'warnings.txt').write_text('\n'.join(warnings), encoding='utf-8')
    summary['warning_messages'] = len(warnings) if log.exists() else None
    summary['error_messages'] = len(set(line for line in lines if line.lstrip().startswith('error:'))) if log.exists() else None
    summary['warning_free_build'] = bool(summary['kernel_build_pass'] and log.exists() and not warnings)
    summary['regressions_requested'] = ENV['RUN_REGRESSIONS'] == '1'
    summary['error_files'] = sorted(set(re.findall(r'^error: (Hartley/[^:\n]+\.lean):', combined, re.M))) if log.exists() else []
    summary['warning_files'] = sorted(set(re.findall(r'^warning: (Hartley/[^:\n]+\.lean):', combined, re.M))) if log.exists() else []
    # Build task indices include Mathlib and are not a manuscript proof percentage.
    if log.exists():
        summary['successful_module_messages'] = sorted(set(re.findall(r'(?:Built|Replayed) (Hartley\.[A-Za-z0-9_.]+)', log.read_text(errors='replace'))))
    if synced:
        source_modules = list((repo/'Hartley').rglob('*.lean'))
        summary['local_module_files'] = len(source_modules)
        summary['local_module_olean_present'] = sum((repo/'.lake/build/lib/lean'/p.relative_to(repo).with_suffix('.olean')).is_file() for p in source_modules)
        summary['olean_count_note'] = 'File presence only; cached objects are not a proof of current-source validity.'
    (OUT/'summary.json').write_text(json.dumps(summary, indent=2))
    archive = shutil.make_archive(str(OUT), 'zip', root_dir=OUT)
    print(json.dumps(summary, indent=2))
    print('RESULT ZIP:', archive)
    from google.colab import files
    files.download(archive)
