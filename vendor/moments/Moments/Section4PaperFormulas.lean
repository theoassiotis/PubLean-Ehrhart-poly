import Moments.TrapezoidBSpline

namespace Moments.Splines
open Finset ContinuousGT
noncomputable section

/-- The exact factorial constant displayed after equation (9). -/
theorem paper_trapezoid_constant (m gap : ℕ) :
    1/trapezoidNormalizer m gap =
      (1/(gap.factorial:ℝ)^m)*∏ j : Fin gap, (1/(j.val.factorial:ℝ)) := by
  simp only [trapezoidNormalizer,gtNormalizer,one_div,mul_inv,prod_inv_distrib]

/-- Replacing each knot window by the paper's explicit consecutive tuple.
Lean index i corresponds to paper row i+1; the knots run from i to i+d+1. -/
theorem expression_eq_tuple {q m d : ℕ} (z : Row q) (hz : StrictMono z)
    (h : m+d+1≤q) (a : Row m) :
    trapezoidSplineExpression m d z a =
      spanProduct z (d+1)/trapezoidNormalizer m (d+1)*
        Matrix.det (fun i j : Fin m => bSpline
          (fun k : Fin (d+2) => z ⟨i.val+k.val,by have := i.isLt; have := k.isLt; omega⟩) (a j)) := by
  unfold trapezoidSplineExpression
  congr 1
  congr 1
  funext i j
  rw [knotWindow_eq_image z i.val (d+2) (by have := i.isLt; omega)]
  apply congrFun (splineOn_image _ ?_)
  intro b c he
  have hidx := hz.injective he
  apply Fin.ext
  have hv := congrArg Fin.val hidx
  change i.val+b.val=i.val+c.val at hv
  omega

/-- Equation (9) with its B-spline entries and normalization fully exposed. -/
theorem equation_9 {m d : ℕ} (hm : 0<m) (z : Row (m+(d+1)+1)) (hz : StrictMono z)
    (a : Row m) (ha : Chamber a) :
    trapezoidVolume (m := m) (d := d+1) z a =
      spanProduct z (d+2)/trapezoidNormalizer m (d+2)*
        Matrix.det (fun i j : Fin m => bSpline
          (fun k : Fin (d+3) => z ⟨i.val+k.val,by have := i.isLt; have := k.isLt; omega⟩) (a j)) := by
  rw [trapezoidVolume_bSpline hm z hz a ha,expression_eq_tuple z hz (by omega)]

end
end Moments.Splines
