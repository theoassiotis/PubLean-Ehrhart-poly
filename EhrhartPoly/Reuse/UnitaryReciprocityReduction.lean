import EhrhartPoly.Reuse.UnitaryPositiveEhrhart
import EhrhartPoly.Unitary.PositiveContinuation

set_option autoImplicit false

namespace EhrhartPoly

/-- CONDITIONAL on positive-rank Ehrhart–Macdonald reciprocity for the actual
source lattice counts. The closed-count quasipolynomial existence is discharged. -/
theorem theorem12_of_source_reciprocity
    (positiveSourceReciprocity : ∀ k q : ℕ, 0 < k → ∀ hq : 0 < q,
      ∀ Q : Quasipolynomial,
        (∀ N : ℕ, 0 < N → Q.eval (N : ℤ) =
          (Nat.card (Unitary.Polytope.LatticePoints N k q hq) : ℂ)) →
        ∀ N : ℕ, 0 < N → Q.eval (-(N : ℤ)) = (-1 : ℂ)^degreeU k q *
          (Nat.card (Unitary.Polytope.InteriorLatticePoints N k q hq) : ℂ)) :
    Draft.Theorem12 := by
  apply theorem12_of_positive_source_quasipolynomial_reciprocity
  intro k q hk hq
  obtain ⟨Q,hQ⟩ := Unitary.Polytope.source_closed_count_integer_quasipolynomial_pos k q hq
  exact ⟨Q,hQ,positiveSourceReciprocity k q hk hq Q hQ⟩

end EhrhartPoly
