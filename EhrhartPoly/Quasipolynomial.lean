import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.Init

set_option autoImplicit false

/-! Integer-domain quasipolynomials and uniqueness of their continuation.
Source: arXiv:2111.07879v2 Definition 2.7 and Lemma 2.8, printed p.7.
Constituent polynomials are selected using the Euclidean residue of an integer.
No counting function, Ehrhart existence, or value of an interior count at zero
is asserted by this module. -/

namespace EhrhartPoly

/-- A genuine quasipolynomial on all integers, with a positive natural period.
The residue-zero constituent is the source's constituent indexed by the period. -/
structure Quasipolynomial where
  period : ℕ
  period_pos : 0 < period
  constituent : Fin period → Polynomial ℂ

namespace Quasipolynomial

/-- Euclidean residues lie in `0, ..., period-1`, including for negative inputs. -/
def residue (Q : Quasipolynomial) (z : ℤ) : Fin Q.period :=
  ⟨z.natMod Q.period, Int.natMod_lt (Nat.ne_of_gt Q.period_pos)⟩

def eval (Q : Quasipolynomial) (z : ℤ) : ℂ :=
  (Q.constituent (Q.residue z)).eval (z : ℂ)

theorem residue_val_cast (Q : Quasipolynomial) (z : ℤ) :
    ((Q.residue z).val : ℤ) = z % (Q.period : ℤ) := by
  change ((z % (Q.period : ℤ)).toNat : ℤ) = z % (Q.period : ℤ)
  exact Int.toNat_of_nonneg (Int.emod_nonneg z (by
    exact_mod_cast Nat.ne_of_gt Q.period_pos))

theorem residue_nat_val (Q : Quasipolynomial) (n : ℕ) :
    (Q.residue (n : ℤ)).val = n % Q.period := by
  simp only [residue, Int.natMod, ← Int.natCast_mod, Int.toNat_natCast]

theorem residue_positive_progression (Q : Quasipolynomial) (r : Fin Q.period) (n : ℕ) :
    Q.residue ((r.val + Q.period * (n + 1) : ℕ) : ℤ) = r := by
  apply Fin.ext
  rw [residue_nat_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]

/-- Every constituent is fixed by its values on the positive integers in its residue class. -/
theorem constituent_eq_zero_of_positive_nat_eval_eq_zero (Q : Quasipolynomial)
    (hzero : ∀ n : ℕ, 0 < n → Q.eval (n : ℤ) = 0) :
    ∀ r : Fin Q.period, Q.constituent r = 0 := by
  intro r
  apply Polynomial.eq_zero_of_infinite_isRoot
  let f : ℕ → ℂ := fun n => ((r.val + Q.period * (n + 1) : ℕ) : ℂ)
  have hinj : Function.Injective f := by
    intro n n' h
    have hnat : r.val + Q.period * (n + 1) = r.val + Q.period * (n' + 1) :=
      Nat.cast_injective h
    have hsucc := Nat.mul_left_cancel Q.period_pos (Nat.add_left_cancel hnat)
    exact Nat.add_right_cancel hsucc
  apply (Set.infinite_range_of_injective hinj).mono
  rintro z ⟨n, rfl⟩
  change (Q.constituent r).eval (f n) = 0
  have hpositive : 0 < r.val + Q.period * (n + 1) :=
    Nat.lt_of_lt_of_le (Nat.mul_pos Q.period_pos (Nat.succ_pos n)) (Nat.le_add_left _ _)
  have h := hzero (r.val + Q.period * (n + 1)) hpositive
  simpa only [eval, residue_positive_progression, Int.cast_natCast, f] using h

/-- Lemma 2.8: vanishing at positive natural arguments forces vanishing on all integers. -/
theorem eval_eq_zero_of_positive_nat_eval_eq_zero (Q : Quasipolynomial)
    (hzero : ∀ n : ℕ, 0 < n → Q.eval (n : ℤ) = 0) :
    ∀ z : ℤ, Q.eval z = 0 := by
  have hconst := Q.constituent_eq_zero_of_positive_nat_eval_eq_zero hzero
  intro z
  simp only [eval, hconst, Polynomial.eval_zero]

/-- Subtract a polynomial without changing the period or the residue convention. -/
noncomputable def subPolynomial (Q : Quasipolynomial) (P : Polynomial ℂ) : Quasipolynomial where
  period := Q.period
  period_pos := Q.period_pos
  constituent r := Q.constituent r - P

theorem eval_subPolynomial (Q : Quasipolynomial) (P : Polynomial ℂ) (z : ℤ) :
    (Q.subPolynomial P).eval z = Q.eval z - P.eval (z : ℂ) := by
  change (Q.constituent (Q.residue z) - P).eval (z : ℂ) = _
  exact Polynomial.eval_sub _ _ _

/-- A polynomial identity established at positive ranks determines every integer value. -/
theorem eval_eq_polynomial_of_positive_nat_eval_eq (Q : Quasipolynomial) (P : Polynomial ℂ)
    (heq : ∀ n : ℕ, 0 < n → Q.eval (n : ℤ) = P.eval (n : ℂ)) :
    ∀ z : ℤ, Q.eval z = P.eval (z : ℂ) := by
  have hzero : ∀ n : ℕ, 0 < n → (Q.subPolynomial P).eval (n : ℤ) = 0 := by
    intro n hn
    rw [eval_subPolynomial, heq n hn, Int.cast_natCast, sub_self]
  intro z
  exact sub_eq_zero.mp (by
    simpa only [eval_subPolynomial] using
      (Q.subPolynomial P).eval_eq_zero_of_positive_nat_eval_eq_zero hzero z)

end Quasipolynomial
end EhrhartPoly
