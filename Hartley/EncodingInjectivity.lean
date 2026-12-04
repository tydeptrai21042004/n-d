import Hartley.FrequencyCompression

open scoped BigOperators
namespace Hartley

/-- Low digit and remaining digits: an exact integer identity. -/
theorem encode_succ {d : ℕ} (N : ℤ) (n : Lattice (d+1)) :
    encode N n = n 0 + N * encode N (fun j : Fin d => n j.succ) := by
  unfold encode
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fin.val_succ, pow_succ]
  ring

/-- A bounded integer digit divisible by the base must vanish. -/
theorem bounded_digit_zero (N x z : ℤ) (hN : 0 < N)
    (hlo : -N < x) (hhi : x < N) (he : x + N*z = 0) : x = 0 ∧ z = 0 := by
  have hz : z = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hz | hz
    · have hz' : z ≤ -1 := by omega
      have H := mul_le_mul_of_nonneg_left hz' hN.le
      linarith
    · have hz' : 1 ≤ z := by omega
      have H := mul_le_mul_of_nonneg_left hz' hN.le
      linarith
  exact ⟨by simpa [hz] using he, hz⟩

/-- No carries are possible when differences between digits lie in (-N,N). -/
theorem encode_zero_of_small_digits (d : ℕ) (N : ℤ) (hN : 0 < N)
    (n : Lattice d) (hb : ∀ j, -N < n j ∧ n j < N)
    (he : encode N n = 0) : n = 0 := by
  induction d with
  | zero =>
    funext j
    exact Fin.elim0 j
  | succ d ih =>
    rw [encode_succ] at he
    obtain ⟨h0, ht⟩ := bounded_digit_zero N (n 0)
      (encode N (fun j : Fin d => n j.succ)) hN (hb 0).1 (hb 0).2 he
    have H := ih (fun j : Fin d => n j.succ) (fun j => hb j.succ) ht
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact h0
    · exact congrFun H k

theorem encode_injective_small {d : ℕ} (N : ℤ) (hN : 0 < N)
    (m n : Lattice d) (hb : ∀ j, -N < m j - n j ∧ m j - n j < N)
    (he : encode N m = encode N n) : m = n := by
  have H : encode N (m + -n) = 0 := by rw [encode_add, encode_neg, he, add_neg_cancel]
  have Z := encode_zero_of_small_digits d N hN (m + -n)
    (fun j => by simpa only [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg] using hb j) H
  funext j
  have hz := congrFun Z j
  change m j + -n j = 0 at hz
  omega

/-- Explicit common coordinate bound on a finite lattice set. -/
def digitBound {d : ℕ} (s : Finset (Lattice d)) : ℕ :=
  ∑ n ∈ s, ∑ j : Fin d, (n j).natAbs

theorem digit_le_bound {d : ℕ} (s : Finset (Lattice d)) (n : Lattice d)
    (hn : n ∈ s) (j : Fin d) : (n j).natAbs ≤ digitBound s := by
  unfold digitBound
  calc
    (n j).natAbs ≤ ∑ k : Fin d, (n k).natAbs :=
      Finset.single_le_sum (fun k _ => Nat.zero_le ((n k).natAbs)) (Finset.mem_univ j)
    (∑ k : Fin d, (n k).natAbs) ≤
        ∑ m ∈ s, ∑ k : Fin d, (m k).natAbs :=
      Finset.single_le_sum
        (fun (m : Lattice d) (_ : m ∈ s) =>
          Nat.zero_le (∑ k : Fin d, (m k).natAbs)) hn

/-- Full finite-set injectivity clause of Lemma `lem:compression`.
The bound is constructive and avoids dependence on polynomial-root APIs. -/
theorem eventual_injection : EventualInjection := by
  intro d s
  refine ⟨2 * digitBound s + 1, ?_⟩
  intro N hN m hm n hn he
  apply encode_injective_small (N : ℤ) (by omega) m n ?_ he
  intro j
  have hmj := digit_le_bound s m hm j
  have hnj := digit_le_bound s n hn j
  constructor <;> omega

end Hartley
