import Moments.BumpGamburd
import EhrhartPoly.Analytic.Moments
import EhrhartPoly.Unitary.Nonempty
import EhrhartPoly.Draft.Statements

set_option autoImplicit false

namespace EhrhartPoly.Reuse

/-- The proved upstream Proposition 2.12 identifies actual Haar moments and arrays. -/
theorem momU_eq_array_count (N k q : ℕ) (hq : 0 < q) :
    momU N k q = (Nat.card (Moments.Arrays N k q) : ℝ) := by
  simpa only [Nat.card_eq_fintype_card] using Moments.Analytic.proposition_2_12 hq N

/-- The actual Haar moment is positive at every natural matrix rank. -/
theorem momU_pos (N k q : ℕ) (hq : 0 < q) : 0 < momU N k q := by
  rw [momU_eq_array_count N k q hq]
  exact_mod_cast EhrhartPoly.Unitary.arrays_card_pos N k q

/-- At matrix rank zero the actual analytic moment is one. -/
theorem momU_zero_rank (k q : ℕ) (hq : 0 < q) : momU 0 k q = 1 := by
  rw [momU_eq_array_count 0 k q hq, EhrhartPoly.Unitary.arrays_card_zero k q]
  norm_num

/-- Polynomial identification excludes roots at positive natural matrix ranks. -/
theorem unitaryMoMPolynomial_eval_nat_ne_zero (k q : ℕ) (P : Polynomial ℂ)
    (hP : IsUnitaryMoMPolynomial k q P) (hq : 0 < q) (N : ℕ) (hN : 0 < N) :
    P.eval (N : ℂ) ≠ 0 := by
  rw [hP N hN]
  exact_mod_cast ne_of_gt (momU_pos N k q hq)

end EhrhartPoly.Reuse
