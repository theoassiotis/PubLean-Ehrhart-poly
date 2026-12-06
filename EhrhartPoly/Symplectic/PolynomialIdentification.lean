import EhrhartPoly.Reuse.SymplecticPolynomial
import EhrhartPoly.Reuse.SymplecticMomentDefinition
import EhrhartPoly.Symplectic.Reciprocity
import EhrhartPoly.PolynomialIdentification

set_option autoImplicit false
noncomputable section
namespace EhrhartPoly

theorem symplecticMoMPolynomial_exists_degree (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    ∃ P : Polynomial ℂ, IsSymplecticMoMPolynomial k q P ∧ P.natDegree = degreeSp k q := by
  obtain ⟨p,hp,hd,_hc⟩ := Reuse.SymplecticPolynomial.actual_haar_moment_polynomial_degree_leadingCoeff hk hq
  let P := p.map (algebraMap ℝ ℂ)
  refine ⟨P,?_,?_⟩
  · intro N _hN
    rw [Reuse.momSp_eq_ported_moment]
    have he := Polynomial.eval_map_apply (p := p) (algebraMap ℝ ℂ) (N : ℝ)
    simp only [map_natCast] at he
    exact he.trans (congrArg (fun x : ℝ => (x : ℂ)) (hp N))
  · have hi : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
    change (p.map (algebraMap ℝ ℂ)).natDegree = degreeSp k q
    rw [Polynomial.natDegree_map_eq_of_injective hi]
    simpa only [degreeSp,Nat.mul_assoc] using hd

/-- The exact uniquely specified symplectic polynomial required by Theorem1.1. -/
theorem symplecticMoMPolynomial_existsUnique (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    ∃! P : Polynomial ℂ, IsSymplecticMoMPolynomial k q P ∧ P.natDegree = degreeSp k q := by
  obtain ⟨P,hP,hd⟩ := symplecticMoMPolynomial_exists_degree k q hk hq
  exact ⟨P,⟨hP,hd⟩,fun Q hQ => symplecticMoMPolynomial_unique hQ.1 hP⟩

theorem symplecticMoMPolynomial_natDegree (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (P : Polynomial ℂ) (hP : IsSymplecticMoMPolynomial k q P) : P.natDegree = degreeSp k q := by
  obtain ⟨Q,hQ,hd⟩ := symplecticMoMPolynomial_exists_degree k q hk hq
  rw [symplecticMoMPolynomial_unique hP hQ]
  exact hd

/-- The symplectic branch has an actual unique polynomial, exact degree,
full integer-root classification and complex reflection symmetry. -/
theorem symplectic_polynomial_results (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    ∃! P : Polynomial ℂ, IsSymplecticMoMPolynomial k q P ∧ P.natDegree = degreeSp k q ∧
      SymplecticIntegerRoots k q P ∧ SymplecticReflection k q P := by
  obtain ⟨P,hP,hd⟩ := symplecticMoMPolynomial_exists_degree k q hk hq
  obtain ⟨hroot,hreflect⟩ := symplectic_theorem13 k q hk hq P hP
  exact ⟨P,⟨hP,hd,hroot,hreflect⟩,fun Q hQ => symplecticMoMPolynomial_unique hQ.1 hP⟩

end EhrhartPoly
