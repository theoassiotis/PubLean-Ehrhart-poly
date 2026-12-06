import Moments.TrapezoidSplineExpression
import Moments.SplineDeterminantConvolution

namespace Moments.Splines
open Finset MeasureTheory ContinuousGT
noncomputable section

/-- The complete right-hand side of (9) satisfies the same bottom-row
recursion as the genuine trapezoidal volume. -/
theorem trapezoidSplineExpression_convolution {n d : ℕ}
    (z : Row ((n+1)+(d+1)+1)) (hz : StrictMono z) (a : Row (n+1)) (ha : Monotone a) :
    (∫ y : Row (n+2) in {y | Interlaces a y},trapezoidSplineExpression (n+2) d z y) =
      trapezoidSplineExpression (n+1) (d+1) z a := by
  unfold trapezoidSplineExpression
  rw [integral_const_mul,splineDeterminant_convolution z hz (by omega) a ha]
  rw [prod_div_distrib,prod_const,Finset.card_univ,Fintype.card_fin]
  rw [spanProduct_step (m := n+1) (gap := d+1),trapezoidNormalizer_step (n+1) (d+1)]
  have hn : trapezoidNormalizer (n+2) (d+1)≠0 := (trapezoidNormalizer_pos _ _).ne'
  have hd : (d+2:ℝ)≠0 := by positivity
  push_cast
  field_simp
  <;> ring

theorem trapezoidSplineExpression_castRow {q r : ℕ} (h : q=r) (m d : ℕ)
    (z : Row q) (a : Row m) :
    trapezoidSplineExpression m d (castRow h z) a=trapezoidSplineExpression m d z a := by
  subst r
  rfl

end
end Moments.Splines
