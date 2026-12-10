import Hartley.Extensions.SharpDualityV56
import Hartley.Extensions.LaplacianShift

open scoped BigOperators ENNReal
namespace Hartley

/-- The four point locations and their coefficients are exact for all h>0.
Coincident points must be added before taking the norm. -/
theorem hartley_delta_formula_v62_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m j : Lattice d) : convH h (delta h m) (delta h j) =
      fun n => (delta h (m+j) n + delta h (m-j) n + delta h (j-m) n - delta h (-m-j) n)/2 := by
  classical
  funext n
  unfold convH
  rw [tsum_eq_single m]
  · have hz : (h:ℂ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
    simp only [delta, eq_self, if_true]
    have h1 : n-m=j ↔ n=m+j := by
      constructor
      · intro H
        funext i
        have J := congrFun H i
        change n i-m i=j i at J
        change n i=m i+j i
        omega
      · intro H
        funext i
        have J := congrFun H i
        change n i=m i+j i at J
        change n i-m i=j i
        omega
    have h2 : m-n=j ↔ n=m-j := by
      constructor
      · intro H
        funext i
        have J := congrFun H i
        change m i-n i=j i at J
        change n i=m i-j i
        omega
      · intro H
        funext i
        have J := congrFun H i
        change n i=m i-j i at J
        change m i-n i=j i
        omega
    have h3 : n+m=j ↔ n=j-m := by
      constructor
      · intro H
        funext i
        have J := congrFun H i
        change n i+m i=j i at J
        change n i=j i-m i
        omega
      · intro H
        funext i
        have J := congrFun H i
        change n i=j i-m i at J
        change n i+m i=j i
        omega
    have h4 : -n-m=j ↔ n= -m-j := by
      constructor
      · intro H
        funext i
        have J := congrFun H i
        change -n i-m i=j i at J
        change n i= -m i-j i
        omega
      · intro H
        funext i
        have J := congrFun H i
        change n i= -m i-j i at J
        change -n i-m i=j i
        omega
    simp only [h1,h2,h3,h4]
    have hs : (h:ℂ)^d / 2 * ((h:ℂ)^d)⁻¹ = (1:ℂ)/2 := by
      field_simp [hz]
    rw [← mul_assoc,hs]
    ring
  · intro k hk
    simp [delta,hk]

theorem mixed_delta_formula_v62_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m j : Lattice d) : convHF h (delta h m) (delta h j) =
      fun n => (delta h (m+j) n + delta h (j-m) n + Complex.I*delta h (-m-j) n - Complex.I*delta h (m-j) n)/2 := by
  classical
  funext n
  unfold convHF
  rw [tsum_eq_single m]
  · have hz : (h:ℂ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
    simp only [delta, eq_self, if_true]
    have h1 : n-m=j ↔ n=m+j := by
      constructor
      · intro H
        funext i
        have J := congrFun H i
        change n i-m i=j i at J
        change n i=m i+j i
        omega
      · intro H
        funext i
        have J := congrFun H i
        change n i=m i+j i at J
        change n i-m i=j i
        omega
    have h2 : m-n=j ↔ n=m-j := by
      constructor
      · intro H
        funext i
        have J := congrFun H i
        change m i-n i=j i at J
        change n i=m i-j i
        omega
      · intro H
        funext i
        have J := congrFun H i
        change n i=m i-j i at J
        change m i-n i=j i
        omega
    have h3 : n+m=j ↔ n=j-m := by
      constructor
      · intro H
        funext i
        have J := congrFun H i
        change n i+m i=j i at J
        change n i=j i-m i
        omega
      · intro H
        funext i
        have J := congrFun H i
        change n i=j i-m i at J
        change n i+m i=j i
        omega
    have h4 : -n-m=j ↔ n= -m-j := by
      constructor
      · intro H
        funext i
        have J := congrFun H i
        change -n i-m i=j i at J
        change n i= -m i-j i
        omega
      · intro H
        funext i
        have J := congrFun H i
        change n i= -m i-j i at J
        change -n i-m i=j i
        omega
    simp only [h1,h2,h3,h4]
    have hs : (h:ℂ)^d / 2 * ((h:ℂ)^d)⁻¹ = (1:ℂ)/2 := by
      field_simp [hz]
    rw [← mul_assoc,hs]
    ring
  · intro k hk
    simp [delta,hk]

/-- Explicit opposite-point collision: the positive and negative origin
terms cancel exactly for the joint Hartley product. -/
theorem hartley_opposite_collision_v62_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m : Lattice d) : convH h (delta h m) (delta h (-m)) =
      fun n => (delta h (m+m) n + delta h (-m-m) n)/2 := by
  rw [hartley_delta_formula_v62_candidate h hh]
  funext n
  simp only [add_neg_cancel,sub_neg_eq_add,sub_self]
  ring

/-- Equal nonzero inputs merge two positive coefficients at the origin. -/
theorem hartley_equal_collision_v62_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m : Lattice d) : convH h (delta h m) (delta h m) =
      fun n => (delta h (m+m) n + 2*delta h 0 n - delta h (-m-m) n)/2 := by
  rw [hartley_delta_formula_v62_candidate h hh]
  funext n
  simp only [sub_self]
  ring

theorem mixed_equal_collision_v62_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m : Lattice d) : convHF h (delta h m) (delta h m) =
      fun n => (delta h (m+m) n + (1-Complex.I)*delta h 0 n + Complex.I*delta h (-m-m) n)/2 := by
  rw [mixed_delta_formula_v62_candidate h hh]
  funext n
  simp only [sub_self]
  ring

theorem mixed_opposite_collision_v62_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m : Lattice d) : convHF h (delta h m) (delta h (-m)) =
      fun n => ((1+Complex.I)*delta h 0 n + delta h (-m-m) n - Complex.I*delta h (m+m) n)/2 := by
  rw [mixed_delta_formula_v62_candidate h hh]
  funext n
  simp only [add_neg_cancel,sub_neg_eq_add,sub_self]
  ring

/-- Equality of a lattice point and its negative forces zero. -/
theorem lattice_eq_neg_v62_candidate {d : ℕ} (m : Lattice d) (H : m = -m) : m = 0 := by
  funext j
  have J := congrFun H j
  change m j = -(m j) at J
  change m j = 0
  omega

end Hartley
