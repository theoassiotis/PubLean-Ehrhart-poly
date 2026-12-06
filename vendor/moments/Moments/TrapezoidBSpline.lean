import Moments.TrapezoidSplineBase
import Moments.TrapezoidSplineConvolution
import Moments.FirstInterior

namespace Moments.ContinuousGT
open Set MeasureTheory
noncomputable section

 theorem interlaces_top_chamber {m : ℕ} {a : Row m} {z : Row (m+1)} (h : Interlaces a z) :
    Chamber z := by
  exact Fin.monotone_iff_le_succ.mpr (fun i => (h i).1.trans (h i).2)

 theorem above_measurable {m : ℕ} (a : Row m) : MeasurableSet {z : Row (m+1) | Interlaces a z} :=
  ((isClosed_interlaces m).preimage (f := fun z : Row (m+1) => (a,z))
    (continuous_const.prodMk continuous_id)).measurableSet

 theorem castRow_strictMono {q r : ℕ} (h : q=r) (z : Row q) (hz : StrictMono z) :
    StrictMono (castRow h z) := by
  subst r
  exact hz

end
end Moments.ContinuousGT

namespace Moments.Splines
open Set MeasureTheory ContinuousGT
noncomputable section
open scoped Classical

/-- One step of the volume/spline induction; the previous identity is needed
only almost everywhere because it is integrated over the first internal row. -/
theorem trapezoidVolume_spline_step {n d : ℕ} (z : Row ((n+1)+(d+1)+1)) (hz : StrictMono z)
    (hprev : ∀ᵐ y : Row (n+2), Chamber y →
      trapezoidVolume (m := n+2) (d := d) (shiftedTop z) y=
        trapezoidSplineExpression (n+2) d (shiftedTop z) y)
    (a : Row (n+1)) (ha : Chamber a) :
    trapezoidVolume (m := n+1) (d := d+1) z a=trapezoidSplineExpression (n+1) (d+1) z a := by
  rw [trapezoidVolume_first_recursion]
  calc
    _ = ∫ y : Row (n+2), if Interlaces a y then
        trapezoidSplineExpression (n+2) d (shiftedTop z) y else 0 := by
      apply integral_congr_ae
      filter_upwards [hprev] with y hy
      by_cases hh : Interlaces a y
      · rw [if_pos hh,if_pos hh,hy (interlaces_top_chamber hh)]
      · rw [if_neg hh,if_neg hh]
    _ = ∫ y : Row (n+2), if Interlaces a y then
        trapezoidSplineExpression (n+2) d z y else 0 := by
      simp_rw [shiftedTop,trapezoidSplineExpression_castRow]
    _ = ∫ y : Row (n+2) in {y | Interlaces a y},trapezoidSplineExpression (n+2) d z y := by
      rw [← integral_indicator (above_measurable a)]
      rfl
    _ = _ := trapezoidSplineExpression_convolution z hz a ha

/-- The determinant identity holds almost everywhere even in the one-step
case; for any positive number of internal rows the following theorem is pointwise. -/
theorem trapezoidVolume_spline_ae (m d : ℕ) (hm : 0<m) (z : Row (m+d+1)) (hz : StrictMono z) :
    ∀ᵐ a : Row m, Chamber a →
      trapezoidVolume (m := m) (d := d) z a=trapezoidSplineExpression m d z a := by
  induction d generalizing m with
  | zero => exact trapezoidVolume_zero_eq_spline_ae z hz
  | succ d ih =>
    cases m with
    | zero => omega
    | succ n =>
      have hZ : StrictMono (shiftedTop z) := castRow_strictMono _ z hz
      have hp := ih (n+2) (by omega) (shiftedTop z) hZ
      exact Filter.Eventually.of_forall (fun a ha => trapezoidVolume_spline_step z hz hp a ha)

/-- Equation (9) of arXiv:1905.06072v2. Here the bottom row has m entries and
the top row m+d+2 entries, so its gap is d+2≥2. The right side is the separately
defined B-spline determinant with exactly the paper's span and factorial factors. -/
theorem trapezoidVolume_bSpline {m d : ℕ} (hm : 0<m) (z : Row (m+(d+1)+1))
    (hz : StrictMono z) (a : Row m) (ha : Chamber a) :
    trapezoidVolume (m := m) (d := d+1) z a=trapezoidSplineExpression m (d+1) z a := by
  cases m with
  | zero => omega
  | succ n =>
    have hZ : StrictMono (shiftedTop z) := castRow_strictMono _ z hz
    have hp := trapezoidVolume_spline_ae (n+2) d (by omega) (shiftedTop z) hZ
    exact trapezoidVolume_spline_step z hz hp a ha

end
end Moments.Splines
