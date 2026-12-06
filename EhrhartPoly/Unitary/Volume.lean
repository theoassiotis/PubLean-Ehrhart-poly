import EhrhartPoly.Unitary.Interior
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false

/-! The source region has positive finite Euclidean coordinate volume.
This is a geometric prerequisite for an Ehrhart leading-coefficient argument;
no Ehrhart asymptotic or degree theorem is asserted here. -/
namespace EhrhartPoly.Unitary.Polytope
open MeasureTheory

/-- Full-dimensional strict feasibility gives positive ambient coordinate volume. -/
theorem region_volume_pos (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    0 < volume (region k q hq) := by
  exact Measure.measure_pos_of_nonempty_interior volume (region_interior_nonempty k q hk hq)

/-- Compactness gives finite ambient coordinate volume. -/
theorem region_volume_lt_top (k q : ℕ) (hq : 0 < q) :
    volume (region k q hq) < ⊤ :=
  (region_compact k q hq).measure_lt_top

/-- The real-valued coordinate volume is positive, so it can be a nonzero leading term. -/
theorem region_volume_toReal_pos (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    0 < (volume (region k q hq)).toReal :=
  ENNReal.toReal_pos (region_volume_pos k q hk hq).ne' (region_volume_lt_top k q hq).ne

end EhrhartPoly.Unitary.Polytope
