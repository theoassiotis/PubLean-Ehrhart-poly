import Moments.GTVandermonde
import Mathlib.LinearAlgebra.Lagrange

namespace Moments.Splines
open Finset Polynomial MeasureTheory Set
noncomputable section
open scoped Classical

/-- The barycentric denominator; knots are indexed from zero. -/
def denominator {r : ℕ} (y : Fin r → ℝ) (i : Fin r) : ℝ :=
  ∏ j ∈ (univ : Finset (Fin r)).erase i, (y i-y j)

 theorem denominator_ne_zero {r : ℕ} (y : Fin r → ℝ) (hy : Function.Injective y) (i : Fin r) :
    denominator y i≠0 := by
  unfold denominator
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun he => (mem_erase.mp hj).1 (hy he).symm)

/-- The explicit normalized spline formula in §4.2: degree d, d+2 distinct knots. -/
def bSpline {d : ℕ} (y : Fin (d+2) → ℝ) (a : ℝ) : ℝ :=
  (d+1:ℝ)*∑ i, if a<y i then (y i-a)^d/denominator y i else 0

 theorem barycentric_polynomial {r : ℕ} (y : Fin r → ℝ) (hy : Function.Injective y)
    (P : Polynomial ℝ) (hP : P.degree<r) :
    (∑ i, P.eval (y i)/denominator y i)=P.coeff (r-1) := by
  symm
  simpa only [Finset.card_univ,Fintype.card_fin,denominator] using
    Lagrange.coeff_eq_sum (s := univ) (fun i hi j hj he => hy he)
      (by simpa using hP)

 theorem barycentric_sub_pow_zero {d : ℕ} (y : Fin (d+2) → ℝ) (hy : Function.Injective y) (a : ℝ) :
    (∑ i, (y i-a)^d/denominator y i)=0 := by
  have h := barycentric_polynomial y hy ((X-C a)^d) (by
    rw [Polynomial.degree_pow,Polynomial.degree_X_sub_C]
    norm_num
    exact_mod_cast (by omega : d<d+2))
  simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at h
  rw [show d+2-1=d+1 by omega] at h
  exact h.trans (Polynomial.coeff_eq_zero_of_natDegree_lt (by simp))

 theorem barycentric_sub_pow_one {d : ℕ} (y : Fin (d+2) → ℝ) (hy : Function.Injective y) (a : ℝ) :
    (∑ i, (y i-a)^(d+1)/denominator y i)=1 := by
  have h := barycentric_polynomial y hy ((X-C a)^(d+1)) (by
    rw [Polynomial.degree_pow,Polynomial.degree_X_sub_C]
    norm_num
    exact_mod_cast (by omega : d+1<d+2))
  simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at h
  rw [show d+2-1=d+1 by omega] at h
  have hc : ((X-C a)^(d+1) : Polynomial ℝ).coeff (d+1)=1 := by
    simpa using ((Polynomial.monic_X_sub_C a).pow (d+1)).coeff_natDegree
  exact h.trans hc

 theorem bSpline_zero_left {d : ℕ} (y : Fin (d+2) → ℝ) (hy : StrictMono y) (a : ℝ)
    (ha : a<y 0) : bSpline y a=0 := by
  have h (i : Fin (d+2)) : a<y i := ha.trans_le (hy.monotone (Fin.zero_le i))
  simp only [bSpline,if_pos (h _),barycentric_sub_pow_zero y hy.injective a,mul_zero]

 theorem bSpline_zero_right {d : ℕ} (y : Fin (d+2) → ℝ) (hy : Monotone y) (a : ℝ)
    (ha : y (Fin.last (d+1))≤a) : bSpline y a=0 := by
  have h (i : Fin (d+2)) : ¬a<y i := not_lt.mpr ((hy (Fin.le_last i)).trans ha)
  simp only [bSpline,if_neg (h _),sum_const_zero,mul_zero]

 theorem bSpline_measurable {d : ℕ} (y : Fin (d+2) → ℝ) : Measurable (bSpline y) := by
  unfold bSpline
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i hi
  apply Measurable.ite
  · exact measurableSet_Iio
  · fun_prop
  · exact measurable_const

end
end Moments.Splines
