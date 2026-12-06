import EhrhartPoly.Unitary.PolynomialTail
import EhrhartPoly.Reuse.UnitaryPositiveEhrhart
import EhrhartPoly.Main

set_option autoImplicit false
noncomputable section

/-! Routine conditional bridges from an actual unitary polynomial tail.
The positive source-count quasipolynomial is proved independently. Agreement
with a rational polynomial on a tail therefore identifies all positive ranks.
No unitary polynomial tail or general unitary polynomial existence is asserted
by this module. -/

namespace EhrhartPoly.Unitary
open Polynomial BaileyKeating.Polynomiality

/-- A rational polynomial tail of actual Haar moments fixes every positive rank. -/
theorem unitaryMoMPolynomial_exists_of_eventual (k q : ℕ) (hq : 0<q)
    (p : Polynomial ℚ) (B : ℕ)
    (htail : ∀ N : ℕ, B≤N → momU N k q = ((p.eval (N:ℚ):ℚ):ℝ)) :
    ∃ P : Polynomial ℂ, IsUnitaryMoMPolynomial k q P := by
  have htailCount : ∀ N : ℕ, B≤N →
      (Nat.card (Polytope.LatticePoints N k q hq):ℚ)=p.eval (N:ℚ) := by
    intro N hN
    have he := htail N hN
    rw [Reuse.momU_eq_source_lattice_count N k q hq] at he
    exact_mod_cast he
  have hpositive := positive_quasipolynomial_eq_of_eventual
    (Polytope.source_closed_count_positive_quasipolynomial k q hq) p B htailCount
  refine ⟨p.map (algebraMap ℚ ℂ),?_⟩
  intro N hN
  have he := Polynomial.eval_map_apply (p := p) (algebraMap ℚ ℂ) (N:ℚ)
  simp only [map_natCast] at he
  rw [he,← hpositive N hN,map_natCast]
  exact_mod_cast (Reuse.momU_eq_source_lattice_count N k q hq).symm

/-- The exact formal unitary constant-term tail suffices; its existence is
retained explicitly as an assumption. -/
theorem unitaryMoMPolynomial_exists_of_constantTerm_tail (k q : ℕ) (hq : 0<q)
    (p : Polynomial ℚ) (B : ℕ)
    (htail : ∀ N : ℕ, B≤N →
      orderedConstantTerm k (orderedPhaseEmbedding k (PolynomialTail.formalUnitaryQuotient N k q hq)) =
        p.eval (N:ℚ)) :
    ∃ P : Polynomial ℂ, IsUnitaryMoMPolynomial k q P := by
  apply unitaryMoMPolynomial_exists_of_eventual k q hq p B
  intro N hN
  rw [PolynomialTail.momU_eq_formalUnitaryQuotient_constantTerm N k q hq,htail N hN]

end EhrhartPoly.Unitary
namespace EhrhartPoly
open BaileyKeating.Polynomiality

theorem mainResults_of_unitary_constantTerm_polynomial_tail
    (unitaryConstantTermTail : ∀ k q : ℕ, 0<k → ∀ hq : 0<q,
      ∃ p : Polynomial ℚ, ∃ B : ℕ, ∀ N : ℕ, B≤N →
        orderedConstantTerm k
          (orderedPhaseEmbedding k (Unitary.PolynomialTail.formalUnitaryQuotient N k q hq)) =
            p.eval (N:ℚ)) : Draft.MainResults := by
  apply mainResults_of_unitary_polynomial_existence
  intro k q hk hq
  obtain ⟨p,B,htail⟩ := unitaryConstantTermTail k q hk hq
  exact Unitary.unitaryMoMPolynomial_exists_of_constantTerm_tail k q hq p B htail

end EhrhartPoly
