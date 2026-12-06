import EhrhartPoly.SpPolynomialPort.SourceInteriorPoint
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Positive Euclidean volume of the paper's symplectic region (Lemma 4.3) -/

noncomputable section
namespace BaileyKeating
open MeasureTheory
variable {k β : ℕ}

/-- Lebesgue volume in exactly the free coordinates of the paper, with the
ordinary product normalization. -/
theorem volume_sourceRealRegion_pos (hk : 0<k) (hβ : 0<β) :
    0 < volume (sourceRealRegion hk hβ 1) :=
  MeasureTheory.Measure.measure_pos_of_nonempty_interior volume
    (sourceRealRegion_interior_nonempty hk hβ)

theorem volume_sourceRealRegion_lt_top (hk : 0<k) (hβ : 0<β) :
    volume (sourceRealRegion hk hβ 1) < ⊤ :=
  (isCompact_sourceRealRegion hk hβ 1).measure_lt_top

theorem measurableSet_sourceRealRegion (hk : 0<k) (hβ : 0<β) (L : ℝ) :
    MeasurableSet (sourceRealRegion hk hβ L) :=
  (isCompact_sourceRealRegion hk hβ L).isClosed.measurableSet

/-- The real volume appearing in the source's proposed leading coefficient.
The asymptotic identification is a separate theorem. -/
def sourceRegionVolume (hk : 0<k) (hβ : 0<β) : ℝ :=
  (volume (sourceRealRegion hk hβ 1)).toReal

/-- The positive-volume assertion in Lemma 4.3, for every positive `k,beta`. -/
theorem sourceRegionVolume_pos (hk : 0<k) (hβ : 0<β) :
    0 < sourceRegionVolume hk hβ :=
  ENNReal.toReal_pos (ne_of_gt (volume_sourceRealRegion_pos hk hβ))
    (ne_of_lt (volume_sourceRealRegion_lt_top hk hβ))

end BaileyKeating
