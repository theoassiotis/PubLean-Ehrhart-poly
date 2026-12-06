import EhrhartPoly.EhrhartPort.IntegralHalfspaceEhrhart

set_option autoImplicit false
namespace EhrhartPoly.Reuse
open BaileyKeating.Ehrhart

/-- Generic positive-height quasipolynomiality for an actual integral halfspace cone. -/
theorem integral_halfspaces_positive_quasipolynomial {κ J : Type} [Fintype κ]
    (s : Finset J) (row : J → κ → ℤ) (height : κ)
    (hnonneg : ∀ x ∈ s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))), 0 ≤ x height)
    (hzero : ∀ x ∈ s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))), x height = 0 → x = 0) :
    BaileyKeating.Polynomiality.PositiveQuasipolynomial (fun N =>
      (Nat.card {z : κ → ℤ // z height = (N : ℤ) ∧
        castLatticeVector z ∈ s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r)))} : ℚ)) :=
  integral_halfspaces_quasipolynomial_pos s row height hnonneg hzero

/-- The same geometric hypotheses imply finiteness of every natural slice. -/
theorem integral_halfspaces_natural_slice_finite {κ J : Type} [Fintype κ]
    (s : Finset J) (row : J → κ → ℤ) (height : κ)
    (hnonneg : ∀ x ∈ s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))), 0 ≤ x height)
    (hzero : ∀ x ∈ s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))), x height = 0 → x = 0)
    (N : ℕ) : Finite {z : κ → ℤ // z height = (N : ℤ) ∧
      castLatticeVector z ∈ s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r)))} :=
  integral_halfspaces_slice_finite s row height hnonneg hzero N

end EhrhartPoly.Reuse
