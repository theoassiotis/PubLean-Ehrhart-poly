import EhrhartPoly.Analytic.Moments
import Mathlib.Algebra.Polynomial.Roots

namespace EhrhartPoly

/-- Degree appearing in Theorems 1.1 and 1.2; subtraction is in ℕ. -/
def degreeU (k q : ℕ) : ℕ := k ^ 2 * q ^ 2 - (k - 1)

/-- Degree appearing in Theorems 1.1 and 1.3; subtraction is in ℕ. -/
def degreeSp (k q : ℕ) : ℕ := k * q * (2 * k * q + 1) - k

/-- Identifies the complex polynomial by its actual U(N) Haar moments at all
positive matrix ranks. Existence is a separate proof obligation (Theorem 1.1).
The values of `momU` are real and cast to ℂ explicitly. -/
def IsUnitaryMoMPolynomial (k q : ℕ) (P : Polynomial ℂ) : Prop :=
  ∀ N : ℕ, 0 < N → P.eval (N : ℂ) = (momU N k q : ℂ)

/-- Identifies the complex polynomial for SP(2N), where N is half the matrix size. -/
def IsSymplecticMoMPolynomial (k q : ℕ) (P : Polynomial ℂ) : Prop :=
  ∀ N : ℕ, 0 < N → P.eval (N : ℂ) = (momSp N k q : ℂ)

/-- Full root classification, including exclusion of every other integer. -/
def UnitaryIntegerRoots (k q : ℕ) (P : Polynomial ℂ) : Prop :=
  ∀ z : ℤ, P.eval (z : ℂ) = 0 ↔ -(2 * (k : ℤ) * (q : ℤ) - 1) ≤ z ∧ z ≤ -1

/-- Reflection in the centre -kq, for every complex displacement. -/
def UnitaryReflection (k q : ℕ) (P : Polynomial ℂ) : Prop :=
  ∀ s : ℂ,
    P.eval (-(k : ℂ) * (q : ℂ) + s) =
      (-1 : ℂ) ^ degreeU k q * P.eval (-(k : ℂ) * (q : ℂ) - s)

/-- Full integer-root classification for SP(2N). It asserts no multiplicities
and does not exclude noninteger rational or complex roots. -/
def SymplecticIntegerRoots (k q : ℕ) (P : Polynomial ℂ) : Prop :=
  ∀ z : ℤ, P.eval (z : ℂ) = 0 ↔ -(2 * (k : ℤ) * (q : ℤ)) ≤ z ∧ z ≤ -1

/-- Reflection in the centre -kq-1/2; the half and sign live in ℂ. -/
def SymplecticReflection (k q : ℕ) (P : Polynomial ℂ) : Prop :=
  ∀ s : ℂ,
    P.eval (-(k : ℂ) * (q : ℂ) - (1 / 2 : ℂ) + s) =
      (-1 : ℂ) ^ degreeSp k q *
        P.eval (-(k : ℂ) * (q : ℂ) - (1 / 2 : ℂ) - s)

namespace Draft

/-- Existence part of Theorem 1.1, strengthened by the uniquely determined witness.
The exact degrees are retained so the intended polynomials and parity are reviewable. -/
def PolynomialIdentification : Prop :=
  ∀ k q : ℕ, 0 < k → 0 < q →
    (∃! P : Polynomial ℂ, IsUnitaryMoMPolynomial k q P ∧ P.natDegree = degreeU k q) ∧
    (∃! P : Polynomial ℂ, IsSymplecticMoMPolynomial k q P ∧ P.natDegree = degreeSp k q)

/-- Theorem 1.2 for any polynomial with the source defining property.
This universal formulation does not assume a distinguished polynomial exists. -/
def Theorem12 : Prop :=
  ∀ k q : ℕ, 0 < k → 0 < q → ∀ P : Polynomial ℂ,
    IsUnitaryMoMPolynomial k q P →
      UnitaryIntegerRoots k q P ∧ UnitaryReflection k q P

/-- Theorem 1.3 for any polynomial with the source defining property. -/
def Theorem13 : Prop :=
  ∀ k q : ℕ, 0 < k → 0 < q → ∀ P : Polynomial ℂ,
    IsSymplecticMoMPolynomial k q P →
      SymplecticIntegerRoots k q P ∧ SymplecticReflection k q P

def MainResults : Prop := PolynomialIdentification ∧ Theorem12 ∧ Theorem13

end Draft
end EhrhartPoly
