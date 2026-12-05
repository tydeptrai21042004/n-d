import Hartley.TransportAlgebra
import Hartley.MultiplierBounds
import Hartley.MixedNorm

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-- The normalized point mass has exactly the constant transform 1. -/
theorem joint_delta_zero_transform {d : ℕ} (h : ℝ) (hh : 0 < h) (y : Frequency d) :
    jointHartley h (delta h (0 : Lattice d)) y = 1 := by
  classical
  unfold jointHartley
  rw [tsum_eq_single (0 : Lattice d)]
  · have H : (h : ℂ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
    simp [delta, phase, cas, H]
  · intro n hn
    simp [delta, hn]

/-- The necessary implication of the manuscript's Wiener theorem on the
actual weighted l1 algebra. No spectral characterization is assumed. -/
theorem wiener_necessary_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g)
    (he : convH h f g = delta h 0) :
    ∀ y : Frequency d, jointHartley h f y ≠ 0 := by
  intro y hy
  have H := joint_convolution_factorization h hh f g hf hg y
  rw [he, joint_delta_zero_transform h hh y, hy, zero_mul] at H
  exact one_ne_zero H

/-- Reduction of sufficiency to the actual Fourier convolution algebra,
with the inverse witness carried through Phi^{-1}. This premise remains open. -/
theorem wiener_suffices_fourier_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f)
    (H : ∃ g : Seq d, SeqMem h 1 g ∧ convF h (phi f) g = delta h 0) :
    ∃ g : Seq d, SeqMem h 1 g ∧ convH h f g = delta h 0 ∧ convH h g f = delta h 0 := by
  obtain ⟨g,hg,he⟩ := H
  let u := phiInv g
  have hu : SeqMem h 1 u := phiInv_mem_one h hh g hg
  have E : convH h f u = delta h 0 := by
    apply (phiEquiv d).injective
    change phi (convH h f u) = phi (delta h 0)
    rw [phi_convH_actual h hh f u hf hu, show phi u = g from phi_inverse' g,
      phi_delta_zero, he]
  exact ⟨u,hu,E,(convH_comm_actual h hh u f hu hf).trans E⟩

/-- The exact Laplace symbol range on the physical box. This is a separate
mathematical step from identifying the Hilbert-space operator spectrum. -/
theorem omega_range_candidate (d : ℕ) (h : ℝ) (hd : 0 < d) (hh : 0 < h) :
    omega (d := d) h '' box d h = Set.Icc 0 (4*(d : ℝ)/h^2) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨y, _, rfl⟩
    exact ⟨omega_nonnegative h y, omega_upper h y⟩
  · intro hz
    change 0 ≤ z ∧ z ≤ 4*(d : ℝ)/h^2 at hz
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    have hh2 : 0 < h^2 := by positivity
    let v : ℝ := z*h^2/(4*(d : ℝ))
    have hv0 : 0 ≤ v := div_nonneg (mul_nonneg hz.1 hh2.le) (by positivity)
    have hv1 : v ≤ 1 := by
      dsimp [v]
      apply (div_le_iff₀ (by positivity : 0 < 4*(d : ℝ))).2
      have H := (le_div_iff₀ hh2).1 hz.2
      simpa only [one_mul] using H
    have hs0 : 0 ≤ Real.sqrt v := Real.sqrt_nonneg _
    have hs1 : Real.sqrt v ≤ 1 := by simpa using Real.sqrt_le_sqrt hv1
    let a := Real.arcsin (Real.sqrt v)
    let y : Frequency d := fun _ => 2*a/h
    have ha1 : a ≤ Real.pi/2 := Real.arcsin_le_pi_div_two _
    have ha0 : -(Real.pi/2) ≤ a := Real.neg_pi_div_two_le_arcsin _
    have hy : y ∈ box d h := by
      constructor
      · intro j; change -Real.pi/h ≤ 2*a/h
        exact (div_le_div_iff_of_pos_right hh).2 (by linarith)
      · intro j; change 2*a/h ≤ Real.pi/h
        exact (div_le_div_iff_of_pos_right hh).2 (by linarith)
    refine ⟨y,hy,?_⟩
    have E (j : Fin d) : h*y j/2 = a := by
      dsimp [y]
      field_simp [hh.ne']
      all_goals ring
    have hs : Real.sin a = Real.sqrt v :=
      Real.sin_arcsin (by linarith) hs1
    have hsquare (j : Fin d) : Real.sin (h*y j/2)^2 = v := by
      rw [E j, hs, Real.sq_sqrt hv0]
    unfold omega
    simp_rw [hsquare]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [v]
    field_simp [hh.ne', hdR.ne']
    all_goals ring

/-- A precise transfer of the cited one-dimensional interpolation bound.
The cited estimate is an explicit premise and has not been formalized here. -/
theorem interpolated_young_from_one_dim_candidate
    (H : ∀ (h : ℝ) (p q r : ℝ≥0∞), 0 < h → Targets.YoungAdmissible p q r → p ≤ 2 → q ≤ 2 →
      Targets.K (@convH 1) h p q r ≤ ENNReal.ofReal (if r ≤ 2 then Real.rpow 2 (Targets.reciprocal r) else Real.sqrt 2)) :
    Targets.InterpolatedYoung := by
  intro d h p q r hd hh ha hp hq
  rw [(dimensionFreeYoung_candidate d h p q r hd hh ha).2.2.1]
  exact H h p q r hh ha hp hq

end Hartley
