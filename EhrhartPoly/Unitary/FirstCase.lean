import Moments.NormalizedFirstMoment
import EhrhartPoly.PolynomialIdentification

set_option autoImplicit false
namespace EhrhartPoly.Unitary

/-- The first unitary moment polynomial, as in source equation (1). -/
noncomputable def firstPolynomial : Polynomial ℂ := Polynomial.X + 1

/-- The actual unitary Haar moment when k=q=1. -/
theorem momU_first (N : ℕ) : momU N 1 1 = (N+1 : ℕ) :=
  Moments.Analytic.moment_first N

theorem firstPolynomial_identifies : IsUnitaryMoMPolynomial 1 1 firstPolynomial := by
  intro N _hN
  rw [momU_first]
  simp [firstPolynomial]

theorem firstPolynomial_natDegree : firstPolynomial.natDegree = degreeU 1 1 := by
  simp [firstPolynomial, degreeU]

/-- Polynomial existence and uniqueness, including the exact degree, in this case. -/
theorem firstPolynomial_existsUnique :
    ∃! P : Polynomial ℂ, IsUnitaryMoMPolynomial 1 1 P ∧ P.natDegree = degreeU 1 1 := by
  refine ⟨firstPolynomial, ⟨firstPolynomial_identifies, firstPolynomial_natDegree⟩, ?_⟩
  intro P hP
  exact unitaryMoMPolynomial_unique hP.1 firstPolynomial_identifies

/-- The complete integer-root classification for the explicit first polynomial. -/
theorem firstPolynomial_integerRoots : UnitaryIntegerRoots 1 1 firstPolynomial := by
  intro z
  simp only [firstPolynomial, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  norm_num
  constructor
  · intro hz
    have hz' : z+1 = (0 : ℤ) := by exact_mod_cast hz
    omega
  · intro hz
    have hz' : z = -1 := by omega
    subst z
    norm_num

/-- The first polynomial has the source reflection about -1. -/
theorem firstPolynomial_reflection : UnitaryReflection 1 1 firstPolynomial := by
  intro s
  simp [firstPolynomial, degreeU]

/-- Theorem 1.2, unconditionally proved for every identifying polynomial at k=q=1. -/
theorem theorem12_one_one : ∀ P : Polynomial ℂ, IsUnitaryMoMPolynomial 1 1 P →
    UnitaryIntegerRoots 1 1 P ∧ UnitaryReflection 1 1 P := by
  intro P hP
  have h : P = firstPolynomial := unitaryMoMPolynomial_unique hP firstPolynomial_identifies
  rw [h]
  exact ⟨firstPolynomial_integerRoots, firstPolynomial_reflection⟩

/-- Evaluation at zero is one for this proved explicit case. -/
theorem first_case_eval_zero (P : Polynomial ℂ) (hP : IsUnitaryMoMPolynomial 1 1 P) :
    P.eval 0 = 1 := by
  have h : P = firstPolynomial := unitaryMoMPolynomial_unique hP firstPolynomial_identifies
  simp [h, firstPolynomial]

end EhrhartPoly.Unitary
