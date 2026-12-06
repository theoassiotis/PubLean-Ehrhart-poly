import EhrhartPoly.Unitary.PolynomialExistence

set_option autoImplicit false

namespace EhrhartPoly.Comparator

/-- Theorem 1.1, with uniqueness of each interpolating polynomial. -/
theorem theorem1_1 (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    (∃! P : Polynomial ℂ,
      (∀ N : ℕ, 0 < N → P.eval (N : ℂ) = (momU N k q : ℂ)) ∧
        P.natDegree = k ^ 2 * q ^ 2 - (k - 1)) ∧
    (∃! P : Polynomial ℂ,
      (∀ N : ℕ, 0 < N → P.eval (N : ℂ) = (momSp N k q : ℂ)) ∧
        P.natDegree = k * q * (2 * k * q + 1) - k) := by
  exact mainResults.1 k q hk hq

/-- Theorem 1.2 for the unitary polynomial identified in Theorem 1.1. -/
theorem theorem1_2 (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (P : Polynomial ℂ)
    (hP : ∀ N : ℕ, 0 < N → P.eval (N : ℂ) = (momU N k q : ℂ)) :
    (∀ z : ℤ, P.eval (z : ℂ) = 0 ↔ -(2 * (k : ℤ) * (q : ℤ) - 1) ≤ z ∧ z ≤ -1) ∧
    (∀ s : ℂ,
      P.eval (-(k : ℂ) * (q : ℂ) + s) =
        (-1 : ℂ) ^ (k ^ 2 * q ^ 2 - (k - 1)) * P.eval (-(k : ℂ) * (q : ℂ) - s)) := by
  exact mainResults.2.1 k q hk hq P hP

/-- Theorem 1.3 for the symplectic polynomial identified in Theorem 1.1. -/
theorem theorem1_3 (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (P : Polynomial ℂ)
    (hP : ∀ N : ℕ, 0 < N → P.eval (N : ℂ) = (momSp N k q : ℂ)) :
    (∀ z : ℤ, P.eval (z : ℂ) = 0 ↔ -(2 * (k : ℤ) * (q : ℤ)) ≤ z ∧ z ≤ -1) ∧
    (∀ s : ℂ,
      P.eval (-(k : ℂ) * (q : ℂ) - (1 / 2 : ℂ) + s) =
        (-1 : ℂ) ^ (k * q * (2 * k * q + 1) - k) *
          P.eval (-(k : ℂ) * (q : ℂ) - (1 / 2 : ℂ) - s)) := by
  exact mainResults.2.2 k q hk hq P hP

end EhrhartPoly.Comparator
