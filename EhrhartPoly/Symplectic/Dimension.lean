import EhrhartPoly.Symplectic.RealStrict
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
namespace EhrhartPoly.Symplectic.Polytope
open MeasureTheory

/-- The proved ordinary interior witness gives full affine dimension of the actual source chart. -/
theorem region_affineSpan_eq_top (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    affineSpan ℝ (region k q hk hq) = ⊤ :=
  (region_convex k q hk hq).interior_nonempty_iff_affineSpan_eq_top.mp
    (sourceRealRegion_interior_nonempty k q hk hq)

theorem region_volume_pos (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    0 < volume (region k q hk hq) :=
  Measure.measure_pos_of_nonempty_interior volume (sourceRealRegion_interior_nonempty k q hk hq)

theorem region_volume_lt_top (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    volume (region k q hk hq) < ⊤ := (region_compact k q hk hq).measure_lt_top

theorem region_volume_toReal_pos (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    0 < (volume (region k q hk hq)).toReal :=
  ENNReal.toReal_pos (region_volume_pos k q hk hq).ne' (region_volume_lt_top k q hk hq).ne

end EhrhartPoly.Symplectic.Polytope
