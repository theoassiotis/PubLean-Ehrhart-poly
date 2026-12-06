import EhrhartPoly.SpPolynomialPort.SourcePositiveVolume
import Mathlib.Analysis.Convex.Measure

/-! # Exact volume scaling in the paper's free coordinates -/

noncomputable section
namespace BaileyKeating
open MeasureTheory Set
open scoped Pointwise
variable {k β : ℕ}

theorem volume_sourceRealRegion_dilate (hk : 0<k) (hβ : 0<β) (a : ℝ) (ha : 0≤a) :
    volume (sourceRealRegion hk hβ a) =
      ENNReal.ofReal (a^((k*β)*(2*(k*β)+1)-k)) * volume (sourceRealRegion hk hβ 1) := by
  letI : Finite (SourceFreeCell k β) := inferInstance
  letI : FiniteDimensional ℝ (SourceFreeCell k β → ℝ) := Module.Finite.pi
  rw [sourceRealRegion_dilate hk hβ a ha]
  change volume (a • sourceRealRegion hk hβ 1) = _
  rw [MeasureTheory.Measure.addHaar_smul_of_nonneg volume ha,
    finrank_sourceFreeVector hk hβ]

theorem realVolume_sourceRealRegion_dilate (hk : 0<k) (hβ : 0<β) (a : ℝ) (ha : 0≤a) :
    (volume (sourceRealRegion hk hβ a)).toReal =
      a^((k*β)*(2*(k*β)+1)-k) * sourceRegionVolume hk hβ := by
  rw [volume_sourceRealRegion_dilate hk hβ a ha, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ha _)]
  rfl

theorem volume_frontier_sourceRealRegion (hk : 0<k) (hβ : 0<β) (L : ℝ) :
    volume (frontier (sourceRealRegion hk hβ L)) = 0 :=
  by
    letI : Finite (SourceFreeCell k β) := inferInstance
    letI : FiniteDimensional ℝ (SourceFreeCell k β → ℝ) := Module.Finite.pi
    exact (convex_sourceRealRegion hk hβ L).addHaar_frontier volume

end BaileyKeating
