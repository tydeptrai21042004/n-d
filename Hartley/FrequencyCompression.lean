import Hartley.Lattice

open scoped BigOperators
namespace Hartley

def encode {d : ℕ} (N : ℤ) (n : Lattice d) : ℤ := ∑ j, n j * N ^ (j : ℕ)

theorem encode_add {d : ℕ} (N : ℤ) (m n : Lattice d) :
    encode N (m+n) = encode N m + encode N n := by
  simp [encode, add_mul, Finset.sum_add_distrib]

theorem encode_neg {d : ℕ} (N : ℤ) (n : Lattice d) : encode N (-n) = -encode N n := by
  simp [encode, neg_mul, Finset.sum_neg_distrib]

def encodeHom (d : ℕ) (N : ℤ) : Lattice d →+ ℤ where
  toFun := encode N
  map_zero' := by simp [encode]
  map_add' := encode_add N

noncomputable def curve {d : ℕ} (N : ℤ) (t : ℝ) : Frequency d :=
  fun j => t * (N : ℝ) ^ (j : ℕ)

theorem phase_curve {d : ℕ} (N : ℤ) (t : ℝ) (n : Lattice d) :
    phase 1 n (curve N t) = (encode N n : ℝ) * t := by
  simp only [phase, curve, one_mul, encode, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Finite-support compression (all collisions are summed). -/
noncomputable def push {d : ℕ} (N : ℤ) (f : FinSeq d) : ℤ → ℂ :=
  fun k => ∑ n ∈ f.support, if encode N n = k then f n else 0

/-- Open mathematical obligation: eventual injectivity on arbitrary finite sets. -/
def EventualInjection : Prop := ∀ (d : ℕ) (s : Finset (Lattice d)),
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N → Set.InjOn (encode (N : ℤ)) (↑s : Set (Lattice d))

end Hartley
