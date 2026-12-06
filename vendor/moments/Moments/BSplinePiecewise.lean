import Moments.BSplineNormalization

namespace Moments.Splines
open Finset Polynomial Set
noncomputable section

/-- The polynomial on one open knot interval, with the exact normalization. -/
def gapPolynomial {d : ℕ} (y : Fin (d+2) → ℝ) (j : Fin (d+1)) : Polynomial ℝ :=
  Polynomial.C (d+1:ℝ)*∑ i∈(Finset.univ.filter (fun i : Fin (d+2) => j.val< i.val)),
    Polynomial.C ((denominator y i)⁻¹)*(Polynomial.C (y i)-Polynomial.X)^d

 theorem bSpline_eq_gapPolynomial {d : ℕ} (y : Fin (d+2) → ℝ) (hy : StrictMono y)
    (j : Fin (d+1)) {a : ℝ} (ha : a∈Set.Ioo (y j.castSucc) (y j.succ)) :
    bSpline y a=(gapPolynomial y j).eval a := by
  classical
  have hcut (i : Fin (d+2)) : a<y i ↔ j.val< i.val := by
    constructor
    · intro hi
      by_contra h
      have hm := hy.monotone (show i≤j.castSucc by exact le_of_not_gt h)
      linarith [ha.1]
    · intro hi
      exact ha.2.trans_le (hy.monotone (show j.succ≤ i by exact hi))
  simp only [gapPolynomial,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_finsetSum,
    Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Finset.sum_filter,bSpline,hcut]
  congr 1
  apply sum_congr rfl
  intro i hi
  split_ifs <;> simp_all [div_eq_mul_inv,mul_comm]

 theorem gapPolynomial_natDegree_le {d : ℕ} (y : Fin (d+2) → ℝ) (j : Fin (d+1)) :
    (gapPolynomial y j).natDegree≤d := by
  unfold gapPolynomial
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [show Polynomial.C (y i)-Polynomial.X= -(Polynomial.X-Polynomial.C (y i)) by ring]
  simp only [Polynomial.natDegree_pow,Polynomial.natDegree_neg,Polynomial.natDegree_X_sub_C,mul_one]
  exact le_refl _

end
end Moments.Splines
