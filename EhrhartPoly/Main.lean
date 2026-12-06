import EhrhartPoly.Unitary.Reciprocity
import EhrhartPoly.Unitary.PolynomialDegree
import EhrhartPoly.Symplectic.PolynomialIdentification

set_option autoImplicit false
namespace EhrhartPoly

theorem polynomialIdentification_of_unitary_existence
    (unitaryExists : ∀ k q : ℕ, 0 < k → 0 < q →
      ∃ P : Polynomial ℂ, IsUnitaryMoMPolynomial k q P) : Draft.PolynomialIdentification := by
  intro k q hk hq
  obtain ⟨P,hP⟩ := unitaryExists k q hk hq
  refine ⟨?_,symplecticMoMPolynomial_existsUnique k q hk hq⟩
  exact ⟨P,⟨hP,unitaryMoMPolynomial_natDegree k q hk hq P hP⟩,
    fun Q hQ => unitaryMoMPolynomial_unique hQ.1 hP⟩

/-- CONDITIONAL complete target: the two structural main theorems and the full
symplectic polynomial branch are proved; only general unitary existence remains. -/
theorem mainResults_of_unitary_polynomial_existence
    (unitaryExists : ∀ k q : ℕ, 0 < k → 0 < q →
      ∃ P : Polynomial ℂ, IsUnitaryMoMPolynomial k q P) : Draft.MainResults :=
  ⟨polynomialIdentification_of_unitary_existence unitaryExists,unitary_theorem12,symplectic_theorem13⟩

end EhrhartPoly
