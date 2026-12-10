#!/usr/bin/env python3
"""Guarded incremental repair for commit 17a5a8b; no weakened statements."""
import argparse, hashlib, json, re, sys, zipfile
from pathlib import Path

CHANGES = {'Hartley/Extensions/CharacterAtomsV63.lean': [['rw [physicalL1_left_candidate,convF_delta_pair_candidate h hh,add_neg_cancel]', 'rw [convF_delta_pair_candidate h hh,add_neg_cancel]']], 'Hartley/Extensions/StrictMultiplierV73.lean': [['    rw [hL,affineSpan_singleton]\n    simp', '    rw [hL]\n    exact AffineSubspace.mem_affineSpan_singleton ℝ ℝ'], ['    · exact ((phase_continuous h n).isClosed_preimage _ isClosed_singleton).measurableSet', '    · exact (isClosed_singleton.preimage (phase_continuous h n)).measurableSet'], ['dsimp [U]; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; nlinarith [bF y,norm_nonneg (F y)]', 'dsimp [U]; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [bF y,norm_nonneg (F y)]'], ['dsimp [V]; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; nlinarith [bG y,norm_nonneg (G y)]', 'dsimp [V]; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [bG y,norm_nonneg (G y)]'], ['  rw [show D = V-U by rfl,integral_sub iV iU] at hi', '  change 0 < ∫ y, V y - U y ∂freqMeasure d 1 at hi\n  rw [integral_sub iV iU] at hi']], 'Hartley/Extensions/LaplacianEnergyV69.lean': [['\n    left_inv := by intro n; abel\n    right_inv := by intro n; abel }', '\n    left_inv := by\n      intro n\n      change (n+v)-v=n\n      simp\n    right_inv := by\n      intro n\n      change (n-v)+v=n\n      simp }'], ['\n      left_inv := by intro n; abel\n      right_inv := by intro n; abel }', '\n      left_inv := by\n        intro n\n        change (n+v)-v=n\n        simp\n      right_inv := by\n        intro n\n        change (n-v)+v=n\n        simp }'], ['  have hp : Summable (fun n => ‖f (n+v)‖^2) := e.summable_iff.mpr hf\n  have hm : Summable (fun n => ‖f (n-v)‖^2) := e.symm.summable_iff.mpr hf', '  have hp : Summable (fun n => ‖f (n+v)‖^2) := by\n    change Summable ((fun n : Lattice d => ‖f n‖^2) ∘ e)\n    exact e.summable_iff.mpr hf\n  have hm : Summable (fun n => ‖f (n-v)‖^2) := by\n    change Summable ((fun n : Lattice d => ‖f n‖^2) ∘ e.symm)\n    exact e.symm.summable_iff.mpr hf'], ['    have B := squareSummable_pair_v69_candidate (fun n => f (n+v)) f (e.summable_iff.mpr S) S\n    have C := squareSummable_pair_v69_candidate (fun n => f (n-v)) f (e.symm.summable_iff.mpr S) S', '    have hp : Summable (fun n => ‖f (n+v)‖^2) := by\n      change Summable ((fun n : Lattice d => ‖f n‖^2) ∘ e)\n      exact e.summable_iff.mpr S\n    have hm : Summable (fun n => ‖f (n-v)‖^2) := by\n      change Summable ((fun n : Lattice d => ‖f n‖^2) ∘ e.symm)\n      exact e.symm.summable_iff.mpr S\n    have B := squareSummable_pair_v69_candidate (fun n => f (n+v)) f hp S\n    have C := squareSummable_pair_v69_candidate (fun n => f (n-v)) f hm S'], ['rw [show n-v+v=n by abel]', 'rw [show n-v+v=n by simp]'], ['\n/-- A single-edge summation-by-parts identity, on the infinite lattice.', '\nset_option maxHeartbeats 1500000 in\n/-- A single-edge summation-by-parts identity, on the infinite lattice.'], ["\n/-- The exact physical energy, with the manuscript's complex inner-product", "\nset_option maxHeartbeats 1500000 in\n/-- The exact physical energy, with the manuscript's complex inner-product"], ['    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,mul_comm s t]', '    apply ContinuousLinearMap.ext\n    intro x\n    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul,smul_smul]\n    rw [mul_comm s t]']], 'Hartley/Extensions/CollisionCompleteV71.lean': [{'theorem': 'hartley_equal_norm_v71_candidate', 'before': 'intro i j H; fin_cases i <;> fin_cases j <;> simp_all [x]', 'after': 'intro i j H\n    fin_cases i <;> fin_cases j <;> try rfl\n    all_goals\n      exfalso\n      first\n      | exact hp H\n      | exact hp H.symm\n      | exact hn H\n      | exact hn H.symm\n      | exact hd H\n      | exact hd H.symm'}, ['\n/-- Explicit three-atom formula for the equal-point Hartley case. -/', '\nset_option maxHeartbeats 1500000 in\n/-- Explicit three-atom formula for the equal-point Hartley case. -/'], {'theorem': 'generic_collision_norm_v71_candidate', 'before': 'intro i k H; fin_cases i <;> fin_cases k <;> simp_all [x]', 'after': 'intro i k H\n    fin_cases i <;> fin_cases k <;> try rfl\n    all_goals\n      exfalso\n      first\n      | exact h01 H\n      | exact h01 H.symm\n      | exact h02 H\n      | exact h02 H.symm\n      | exact h03 H\n      | exact h03 H.symm\n      | exact h12 H\n      | exact h12 H.symm\n      | exact h13 H\n      | exact h13 H.symm\n      | exact h23 H\n      | exact h23 H.symm'}, ['\n/-- Generic four-distinct-atom case for both products. -/', '\nset_option maxHeartbeats 1500000 in\n/-- Generic four-distinct-atom case for both products. -/'], {'theorem': 'mixed_special_norm_v71_candidate', 'before': 'intro i j H; fin_cases i <;> fin_cases j <;> simp_all [x]', 'after': 'intro i j H\n    fin_cases i <;> fin_cases j <;> try rfl\n    all_goals\n      exfalso\n      first\n      | exact hp H\n      | exact hp H.symm\n      | exact hn H\n      | exact hn H.symm\n      | exact hd H\n      | exact hd H.symm'}, ['\n/-- Both equal and opposite mixed cases, with coincident terms merged before', '\nset_option maxHeartbeats 1500000 in\n/-- Both equal and opposite mixed cases, with coincident terms merged before'], {'theorem': 'mixed_zero_right_norm_v71_candidate', 'before': 'intro i j H; fin_cases i <;> fin_cases j <;> simp_all [x]', 'after': 'intro i j H\n    fin_cases i <;> fin_cases j <;> try rfl\n    all_goals\n      exfalso\n      first\n      | exact hd H\n      | exact hd H.symm'}], 'Hartley/Extensions/CollisionNormV70.lean': [['  · intro H; apply hj; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega\n  · intro H; apply hm; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega\n  · intro H; apply ho; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega\n  · intro H; apply he; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega\n  · intro H; apply hm; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega\n  · intro H; apply hj; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega\n', '  · intro H; apply hj; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at E ⊢; omega\n  · intro H; apply hm; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at E ⊢; omega\n  · intro H; apply ho; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply] at E ⊢; omega\n  · intro H; apply he; funext k; have E := congrFun H k; simp only [Pi.sub_apply] at E ⊢; omega\n  · intro H; apply hm; funext k; have E := congrFun H k; simp only [Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega\n  · intro H; apply hj; funext k; have E := congrFun H k; simp only [Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega\n']], 'Hartley/Extensions/WaveBesselV67.lean': [['    have C : ((2*k.natAbs:ℕ):ℤ)=2*(k.natAbs:ℤ) := by\n      push_cast <;> ring', '    have C : ((2*k.natAbs:ℕ):ℤ)=2*(k.natAbs:ℤ) := by\n      push_cast\n      ring'], ['      rw [show 2*(-x)*Real.sin t = -(2*x*Real.sin t) by ring, H0]\n      push_cast <;> ring', '      rw [show 2*(-x)*Real.sin t = -(2*x*Real.sin t) by ring, H0]\n      push_cast\n      ring']]}

def transform(text, edits, filename):
    for item in edits:
        if isinstance(item, dict):
            match = re.search(r"(?m)^theorem " + re.escape(item['theorem']) + r"\b", text)
            if not match:
                raise ValueError(f"{filename}: theorem {item['theorem']} not found")
            start = match.start()
            next_decl = re.search(r"(?m)^(?:/--|theorem |end Hartley|set_option )", text[match.end():])
            end = match.end() + next_decl.start() if next_decl else len(text)
            part = text[start:end]
            b, a = item['before'], item['after']
            if part.count(a) == 1 and b not in part:
                continue
            if part.count(b) != 1 or a in part:
                raise ValueError(f"{filename}: unexpected proof in {item['theorem']}")
            text = text[:start] + part.replace(b, a, 1) + text[end:]
        else:
            b, a = item
            if a.startswith('\nset_option maxHeartbeats ') and text.count(a) == 1:
                continue
            if text.count(a) == 1 and b not in text:
                continue
            if text.count(b) != 1 or a in text:
                raise ValueError(f"{filename}: missing or ambiguous anchor: {b[:150]!r}")
            text = text.replace(b, a, 1)
    return text

def headers(text):
    return re.findall(r"(?ms)^theorem\s+.*?:= by\s*$", text)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', type=Path, default=Path.cwd())
    p.add_argument('--check-only', action='store_true')
    p.add_argument('--export', type=Path, help='ZIP of the six complete patched Lean files')
    args=p.parse_args()
    planned={}
    for name, edits in CHANGES.items():
        file=args.repo/name
        old=file.read_text(encoding='utf-8')
        new=transform(old, edits, name)
        if headers(old)!=headers(new):
            raise ValueError(f'{name}: theorem headers changed')
        if transform(new, edits, name)!=new:
            raise ValueError(f'{name}: non-idempotent patch')
        planned[name]=(old,new)
    if args.check_only:
        pending=[n for n,(old,new) in planned.items() if old!=new]
        if pending:
            print('REPAIR NOT YET APPLIED:', *pending, sep='\n')
            return 1
    else:
        for name,(old,new) in planned.items():
            if old!=new:
                (args.repo/name).write_text(new,encoding='utf-8')
                print('PATCHED',name)
    if args.export:
        with zipfile.ZipFile(args.export,'w',zipfile.ZIP_DEFLATED) as z:
            for name,(_,new) in planned.items():
                z.writestr(name,new)
    print(f'REPAIR PREFLIGHT PASS: {len(planned)} modules; theorem headers preserved.')
    for name,(_,new) in planned.items():
        print(hashlib.sha256(new.encode()).hexdigest(),name)
    return 0

if __name__=='__main__':
    try:
        sys.exit(main())
    except (ValueError,OSError) as e:
        print('STOP:',e,file=sys.stderr)
        sys.exit(2)
