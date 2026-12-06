import Solution
import EhrhartPoly.Unitary.PolynomialExistence

set_option autoImplicit false

namespace EhrhartPoly.ReleaseChecks

example (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    (∃! P : Polynomial ℂ,
      (∀ N : ℕ, 0 < N → P.eval (N : ℂ) = (momU N k q : ℂ)) ∧
        P.natDegree = k ^ 2 * q ^ 2 - (k - 1)) ∧
    (∃! P : Polynomial ℂ,
      (∀ N : ℕ, 0 < N → P.eval (N : ℂ) = (momSp N k q : ℂ)) ∧
        P.natDegree = k * q * (2 * k * q + 1) - k) :=
  EhrhartPoly.Comparator.theorem1_1 k q hk hq

example (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (P : Polynomial ℂ)
    (hP : ∀ N : ℕ, 0 < N → P.eval (N : ℂ) = (momU N k q : ℂ)) :
    (∀ z : ℤ, P.eval (z : ℂ) = 0 ↔ -(2 * (k : ℤ) * (q : ℤ) - 1) ≤ z ∧ z ≤ -1) ∧
    (∀ s : ℂ,
      P.eval (-(k : ℂ) * (q : ℂ) + s) =
        (-1 : ℂ) ^ (k ^ 2 * q ^ 2 - (k - 1)) * P.eval (-(k : ℂ) * (q : ℂ) - s)) :=
  EhrhartPoly.Comparator.theorem1_2 k q hk hq P hP

example (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (P : Polynomial ℂ)
    (hP : ∀ N : ℕ, 0 < N → P.eval (N : ℂ) = (momSp N k q : ℂ)) :
    (∀ z : ℤ, P.eval (z : ℂ) = 0 ↔ -(2 * (k : ℤ) * (q : ℤ)) ≤ z ∧ z ≤ -1) ∧
    (∀ s : ℂ,
      P.eval (-(k : ℂ) * (q : ℂ) - (1 / 2 : ℂ) + s) =
        (-1 : ℂ) ^ (k * q * (2 * k * q + 1) - k) *
          P.eval (-(k : ℂ) * (q : ℂ) - (1 / 2 : ℂ) - s)) :=
  EhrhartPoly.Comparator.theorem1_3 k q hk hq P hP

example : EhrhartPoly.Draft.MainResults := EhrhartPoly.mainResults

end EhrhartPoly.ReleaseChecks

#print axioms EhrhartPoly.Comparator.theorem1_1
#print axioms EhrhartPoly.Comparator.theorem1_2
#print axioms EhrhartPoly.Comparator.theorem1_3
#print axioms EhrhartPoly.mainResults
