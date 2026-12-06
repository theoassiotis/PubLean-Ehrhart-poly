import EhrhartPoly.Unitary.Collision.MomentTail
import EhrhartPoly.Unitary.Collision.FieldLift
import EhrhartPoly.Unitary.Schur.WeylGT
import EhrhartPoly.Unitary.Schur.Denominator
import EhrhartPoly.Unitary.EventualPolynomialBridge

set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Unitary
open Polynomial Collision BaileyKeating.Collision

/-- The actual tableau-defined rectangular Schur sum satisfies the ordinary
cleared identity, with the collision argument's exact orientation. -/
theorem cleared_rectangular_schur {K : Type*} [Field K] (m N : ℕ)
    (x : Fin (2*m) → Kˣ) :
    vandermondeProduct (fun i=>(x i:K)) *
      PolynomialTail.formalRectSchur m N (fun i=>(x i:K)) =
        rectangularAlternant m N (fun i=>(x i:K)) := by
  have he := Schur.tableau_sum_bialternant m N x
  rw [Schur.descending_vandermonde_det] at he
  exact he

/-- Actual unitary Haar moments have a rational polynomial tail. No
quasipolynomial, character identity or tail conclusion is assumed. -/
theorem moment_eventually_polynomial (k q : ℕ) (hq : 0<q) :
    ∃ p : Polynomial ℚ, ∃ B : ℕ, ∀ N : ℕ, B≤N →
      momU N k q=((p.eval (N:ℚ):ℚ):ℝ) := by
  apply moment_polynomial_tail_of_cleared_identity k q hq
  intro N
  apply path_identity_of_field_identity
  exact cleared_rectangular_schur (k*q) N

end EhrhartPoly.Unitary
namespace EhrhartPoly

theorem unitaryMoMPolynomial_exists (k q : ℕ) (hq : 0<q) :
    ∃ P : Polynomial ℂ, IsUnitaryMoMPolynomial k q P := by
  obtain ⟨p,B,hp⟩ := Unitary.moment_eventually_polynomial k q hq
  exact Unitary.unitaryMoMPolynomial_exists_of_eventual k q hq p B hp

theorem unitaryMoMPolynomial_existsUnique (k q : ℕ) (hk : 0<k) (hq : 0<q) :
    ∃! P : Polynomial ℂ, IsUnitaryMoMPolynomial k q P ∧ P.natDegree=degreeU k q := by
  obtain ⟨P,hP⟩ := unitaryMoMPolynomial_exists k q hq
  exact ⟨P,⟨hP,unitaryMoMPolynomial_natDegree k q hk hq P hP⟩,
    fun Q hQ=>unitaryMoMPolynomial_unique hQ.1 hP⟩

/-- The complete unitary polynomial, degree, integer-root and reflection results. -/
theorem unitary_polynomial_results (k q : ℕ) (hk : 0<k) (hq : 0<q) :
    ∃! P : Polynomial ℂ, IsUnitaryMoMPolynomial k q P ∧ P.natDegree=degreeU k q ∧
      UnitaryIntegerRoots k q P ∧ UnitaryReflection k q P := by
  obtain ⟨P,hP,hd⟩ := unitaryMoMPolynomial_existsUnique k q hk hq
  obtain ⟨hr,hf⟩ := unitary_theorem12 k q hk hq P hP.1
  exact ⟨P,⟨hP.1,hP.2,hr,hf⟩,fun Q hQ=>unitaryMoMPolynomial_unique hQ.1 hP.1⟩

theorem polynomialIdentification : Draft.PolynomialIdentification :=
  polynomialIdentification_of_unitary_existence (fun k q _hk hq=>unitaryMoMPolynomial_exists k q hq)

theorem mainResults : Draft.MainResults :=
  mainResults_of_unitary_polynomial_existence (fun k q _hk hq=>unitaryMoMPolynomial_exists k q hq)

end EhrhartPoly
