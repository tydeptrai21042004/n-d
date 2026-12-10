#!/usr/bin/env python3
"""Reject a partial or stale upload of the 4f252c6 repair bundle."""
from pathlib import Path
import hashlib
import sys
ROOT = Path(__file__).resolve().parents[1]
EXPECTED = {'Hartley/Extensions/AllExponentEvolutionV64.lean': '3682d0564aff8e0687aee48fa0a6015b29107a98d8c63d6e5919f17cba04d4a9', 'Hartley/Extensions/LaplacianTaylorV69.lean': '9cc86bd471bb454101d1d466a53bd4f726aa30f6985ba1eac3a3bcdfcda6a9b7', 'Hartley/Extensions/SharpDualityV56.lean': 'c04d886769b996790e74caaee036004597851ae30b930be76a70bf92aa756d6a', 'Hartley/Extensions/EvolutionUniquenessV61.lean': 'dfb5b99066546e48dcf9bc62eadf02202494bf4fa162d21f6ab493936a9b3d2a', 'Hartley/Extensions/KernelEvolutionV62.lean': 'abea79a28ea3ee6a0c9d1668572317eace7e2ec9d37bfbc7b23cd23dbfe4c45f', 'Hartley/Extensions/SpectralConjugacy.lean': 'd3d60fd310ed5b1eed350ec6975c66036e657ffbc5cb67057fae712c72326b05', 'Hartley/Extensions/SharpLocalization.lean': 'df83e993f8aa5b2e04c33da0e5b13b1a0b7161a81666cccc2f57ff9f403dcee2', 'Hartley/Extensions/HeatCompleteV66.lean': '0d0bf17710bebc939db448aea773d548b646b2d048404a057c42f873651dffd4', 'edits.json': 'a95f25963223c7791f969330c2d2836563403a368d16ee412f3650cb2858c58f', 'Hartley/Extensions/BesselPhysicalV66.lean': '1531181896df288cd52f2d508c215051fbd640f0f77eb4d49aec2b134900fb90', 'Hartley/Extensions/WaveOrbitV65.lean': '8a615e37c6c98c51a3a83c49a1409f7179bcd55e29bfbbdad502decc8055dda2', 'Hartley/Extensions/NonattainmentV58.lean': 'bc8e2492a1c2ee5bfde2288cd72af72f14487b0e408468d9469318f6b4a73ad1', 'Hartley/Extensions/CollisionV62.lean': '85e652dfded8210d67be7e91ef8853fc51d1cc241e290d8c61fbbd13b81f993a', 'Hartley/Extensions/WaveBesselV67.lean': '110502d83c7d4966ad7604b3c1d724d0936f92ddac86037314b6cf043519fc42'}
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
