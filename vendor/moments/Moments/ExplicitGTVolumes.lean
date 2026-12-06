import Moments.BlockSplineFormulas
import Moments.SliceBoundary

namespace Moments.Splines
open Set Finset MeasureTheory ContinuousGT
open scoped Classical
noncomputable section

/-- A separate explicit formula: Vandermonde for an empty bottom row, the
interlacing indicator for a gap of one, and the paper's normalized B-spline
determinant for all remaining trapezoids. -/
def explicitGTVolume {m d : ℕ} (z : Row (m+d+1)) (a : Row m) : ℝ :=
  if hm : m=0 then
    Matrix.det (Matrix.vandermonde (castRow (by omega : m+d+1=d+1) z))/gtNormalizer (d+1)
  else if hd : d=0 then
    (if Interlaces a (castRow (by omega : m+d+1=m+1) z) then 1 else 0)
  else trapezoidSplineExpression m d z a

/-- Equations (8) and (9), with both degenerate endpoint cases included. -/
theorem trapezoidVolume_eq_explicit {m d : ℕ} (z : Row (m+d+1)) (hz : StrictMono z)
    (a : Row m) (ha : Chamber a) : trapezoidVolume z a=explicitGTVolume z a := by
  unfold explicitGTVolume
  by_cases hm : m=0
  · rw [dif_pos hm,trapezoidVolume_empty_bottom hm]
    exact gtVolume_vandermonde _ (castRow_chamber _ _ hz.monotone)
  · rw [dif_neg hm]
    by_cases hd : d=0
    · rw [dif_pos hd]
      subst d
      have he : castRow (by omega : m+0+1=m+1) z=z := by funext i; rfl
      rw [he]
      exact trapezoidVolume_zero z a
    · rw [dif_neg hd]
      exact trapezoidVolume_bSpline_pos (by omega) (by omega) z hz a ha

/-- Ambient top-row ties are also null, separately from the previously proved
slice-null boundary lemma needed for the constrained cut rows. -/
theorem volume_tie_null {n : ℕ} (i j : Fin n) (hij : i≠j) :
    volume {x : Row n | x i=x j}=0 := by
  let L : Row n →ₗ[ℝ] ℝ :=
    (LinearMap.proj i : Row n →ₗ[ℝ] ℝ)-(LinearMap.proj j : Row n →ₗ[ℝ] ℝ)
  have hL : L≠0 := by
    intro h
    have he := congrArg (fun F : Row n →ₗ[ℝ] ℝ => F (Pi.single i 1)) h
    norm_num [L,Pi.single_apply,hij,hij.symm] at he
  have hs : {x : Row n | x i=x j}={x | L x=0} := by
    ext x
    simp [L,sub_eq_zero]
  rw [hs]
  exact Moments.Slices.linear_fiber_null L hL 0

 theorem volume_ae_chamber_strict (n : ℕ) :
    ∀ᵐ z : Row n,Chamber z → StrictMono z := by
  have hav : ∀ᵐ z : Row n,∀ i j,i≠j → z i≠z j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall (fun x h => (h hij).elim)
    · have ht := measure_eq_zero_iff_ae_notMem.mp (volume_tie_null i j hij)
      filter_upwards [ht] with x hx hne
      exact hx
  filter_upwards [hav] with z hz hch i j hij
  exact lt_of_le_of_ne (hch hij.le) (hz i j (ne_of_lt hij))

/-- The corrected central kernel expressed entirely through the proved
Vandermonde, indicator and B-spline formulas. -/
def explicitCentralKernel {m d : ℕ} (a b : Row m) : ℝ :=
  ∫ z : Row (m+d+1) in {z | UnitChamber z},explicitGTVolume z a*explicitGTVolume z b

 theorem centralKernel_eq_explicit {m d : ℕ} (a b : Row m) (ha : Chamber a) (hb : Chamber b) :
    centralKernel (d := d) a b=explicitCentralKernel (d := d) a b := by
  unfold centralKernel explicitCentralKernel
  rw [← integral_indicator (unitChamber_closed _).measurableSet,
    ← integral_indicator (unitChamber_closed _).measurableSet]
  apply integral_congr_ae
  filter_upwards [volume_ae_chamber_strict (m+d+1)] with z hz
  by_cases hu : UnitChamber z
  · have hmem : z∈{z : Row (m+d+1) | UnitChamber z} := hu
    rw [Set.indicator_of_mem hmem,Set.indicator_of_mem hmem]
    rw [trapezoidVolume_eq_explicit z (hz hu.1) a ha,
      trapezoidVolume_eq_explicit z (hz hu.1) b hb]
  · have hmem : z∉{z : Row (m+d+1) | UnitChamber z} := hu
    rw [Set.indicator_of_notMem hmem,Set.indicator_of_notMem hmem]

end
end Moments.Splines
