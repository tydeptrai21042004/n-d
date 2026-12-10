#!/usr/bin/env python3
"""Reject a partial or stale upload of the bf92bee repair bundle."""
from pathlib import Path
import hashlib
import sys
ROOT = Path(__file__).resolve().parents[1]
EXPECTED = {'Hartley/Extensions/AllExponentEvolutionV64.lean': '3682d0564aff8e0687aee48fa0a6015b29107a98d8c63d6e5919f17cba04d4a9', 'Hartley/Extensions/LaplacianTaylorV69.lean': '9cc86bd471bb454101d1d466a53bd4f726aa30f6985ba1eac3a3bcdfcda6a9b7', 'Hartley/Extensions/SharpDualityV56.lean': 'c04d886769b996790e74caaee036004597851ae30b930be76a70bf92aa756d6a', 'Hartley/Extensions/EvolutionUniquenessV61.lean': 'dfb5b99066546e48dcf9bc62eadf02202494bf4fa162d21f6ab493936a9b3d2a', 'Hartley/Extensions/KernelEvolutionV62.lean': 'abea79a28ea3ee6a0c9d1668572317eace7e2ec9d37bfbc7b23cd23dbfe4c45f', 'Hartley/Extensions/SpectralConjugacy.lean': 'd3d60fd310ed5b1eed350ec6975c66036e657ffbc5cb67057fae712c72326b05', 'Hartley/Extensions/SharpLocalization.lean': 'df83e993f8aa5b2e04c33da0e5b13b1a0b7161a81666cccc2f57ff9f403dcee2', 'Hartley/Extensions/HeatCompleteV66.lean': '147e9482ef3dfa0d419a15a190c18118f398e61f681797d70080f41d4160707d', 'edits.json': 'c0cda075691776b8eef4a78123fbb7939c7ec9eb3d2837a93e089d1792ab6606', 'Hartley/Extensions/BesselPhysicalV66.lean': '5abbb6216a594dac86e4ce6b37666276c3f96ba09041d5f827e19f8b51d4c7c4', 'Hartley/Extensions/WaveOrbitV65.lean': '8a615e37c6c98c51a3a83c49a1409f7179bcd55e29bfbbdad502decc8055dda2'}
failed = []
for name, expected in EXPECTED.items():
    p = ROOT / name
    actual = hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else 'MISSING'
    if actual != expected:
        failed.append(name)
        print('STALE OR MISSING:', name)
    else:
        print('OK:', name)
if failed:
    print('STOP: upload all files from this exact ZIP, then pull the updated commit.')
    sys.exit(1)
print('REPAIR PREFLIGHT PASS:', len(EXPECTED), 'files match the intended repair.')
