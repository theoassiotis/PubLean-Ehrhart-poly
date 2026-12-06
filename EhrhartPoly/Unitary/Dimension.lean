import EhrhartPoly.Unitary.Interior
import EhrhartPoly.Draft.Statements
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Full-dimensionality of the actual reduced region and its exact ambient rank.
The degree of the moment polynomial is not inferred without Ehrhart/polynomiality. -/
namespace EhrhartPoly.Unitary.Polytope
open Elimination

theorem region_affineSpan_eq_top (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    affineSpan ℝ (region k q hq) = ⊤ :=
  (region_convex k q hq).interior_nonempty_iff_affineSpan_eq_top.mp
    (region_interior_nonempty k q hk hq)

theorem source_ambient_finrank (k q : ℕ) (hq : 0 < q) :
    Module.finrank ℝ (FreeIndex k q hq → ℝ) = degreeU k q := by
  rw [Module.finrank_pi, card_freeIndex]
  simp only [degreeU, mul_pow]

end EhrhartPoly.Unitary.Polytope
