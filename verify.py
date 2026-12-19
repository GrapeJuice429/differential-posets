#!/usr/bin/env python3
"""Check the unpacked research archive. Run with Python 3.10 or later."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def ensure(test, message):
    if not test:
        raise RuntimeError(message)


def run(directory, *command, log=None):
    print('Checking', ' '.join(command), 'in', directory.name, flush=True)
    proc = subprocess.run(command, cwd=directory, text=True, check=True,
                          stdout=subprocess.PIPE if log else None,
                          stderr=subprocess.STDOUT if log == 'replay.log' else None)
    if log:
        expected = (directory / log).read_text(encoding='utf-8').strip()
        actual = proc.stdout.strip()
        if log == 'axioms.txt':
            # The pretty printer for #check can wrap lines differently.
            expected = [x.strip() for x in expected.splitlines() if 'depends on axioms' in x]
            actual = [x.strip() for x in actual.splitlines() if 'depends on axioms' in x]
            ensure(len(expected) == 25, 'Incomplete list of audited theorems')
        ensure(actual == expected, 'Unexpected output for ' + log + '\n' + proc.stdout)


def check_integrity():
    entries = (ROOT / 'SHA256SUMS').read_text(encoding='utf-8').splitlines()
    for line in entries:
        digest, filename = line.split('  ', 1)
        require_file = ROOT / filename
        ensure(require_file.is_file(), 'File missing: ' + filename)
        ensure(hashlib.sha256(require_file.read_bytes()).hexdigest() == digest,
               'File changed: ' + filename)
    print('Verified', len(entries), 'checksums.', flush=True)


def checks():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--flint', action='store_true', help='Also run direct integer Smith comparisons with python-flint 0.9.0.')
    parser.add_argument('--minima', action='store_true', help='Also run the finite rank-minimum search.')
    parser.add_argument('--lean', action='store_true', help='Also build with Lake, check the axiom report and replay project proofs.')
    parser.add_argument('--all', action='store_true', help='Run all the checks above.')
    parser.add_argument('--skip-integrity', action='store_true', help='Allow checking a modified source tree.')
    args = parser.parse_args()
    ensure(sys.version_info >= (3,10), 'Use Python 3.10 or later.')
    if not args.skip_integrity:
        check_integrity()
    py = sys.executable
    run(ROOT / 'rank', py, 'verify_splice.py', log='splice.log')
    run(ROOT / 'rank', py, 'verify_third.py', log='third.log')
    run(ROOT / 'critical', py, 'critical.py', '1', '6', 'UUUDDD', '--blocks', '--prime', '2',
        log='example.log')
    run(ROOT / 'critical', py, 'critical.py', '1', '2', 'UDUD', '--prime', '2',
        log='boundary.log')
    run(ROOT / 'critical', py, 'critical.py', '32', '2', 'UDUD', '--colors', '11',
        log='weighted.log')
    for name in ('verify', 'binary'):
        run(ROOT / 'checks', py, name + '.py', log=name + '.log')
    for name in ('ternary', 'twelve_binary'):
        if args.flint or args.all:
            run(ROOT / 'checks', py, name + '.py', '--smith', log=name + '.log')
        else:
            run(ROOT / 'checks', py, name + '.py')
    with tempfile.TemporaryDirectory() as scratch:
        tmp = Path(scratch)
        for name in ('finite_data.py', 'assemble.py'):
            run(tmp, py, str(ROOT / 'lean' / name))
        names = ['MarkedQ', 'MarkedR', 'Block', 'MarkedQ2', 'MarkedR2', 'Block2']
        for name in names:
            actual = (tmp / (name + '.lean')).read_text(encoding='utf-8')
            expected = (ROOT / 'lean' / (name + '.lean')).read_text(encoding='utf-8')
            ensure(actual == expected, 'Mismatch in generated source ' + name)
        print('Verified all six generated Lean modules.', flush=True)
    if args.flint or args.all:
        run(ROOT / 'critical', py, 'crosscheck.py', log='crosscheck.log')
        run(ROOT / 'checks', py, 'threshold.py', log='threshold.log')
    if args.minima or args.all:
        run(ROOT / 'rank', py, 'verify_minima.py', log='minima.log')
    if args.lean or args.all:
        run(ROOT / 'lean', 'lake', 'build')
        run(ROOT / 'lean', 'lake', 'env', 'lean', 'Audit.lean', log='axioms.txt')
        run(ROOT / 'lean', 'lake', 'env', 'lean', '--run', 'ReplayProofs.lean', log='replay.log')
        print((ROOT / 'lean' / 'replay.log').read_text(encoding='utf-8').strip())
    print('All selected checks passed.')


if __name__ == '__main__':
    checks()
