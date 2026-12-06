import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

/-! # Quasipolynomial uniqueness and removal of finite rank exceptions

These results apply to any quasipolynomial given by a positive period and
its constituent polynomials. No lattice-count or eventual-polynomiality
assertion about the moment is assumed or introduced here.
-/

noncomputable section
namespace BaileyKeating.Polynomiality
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- Agreement on the tail of one arithmetic progression determines a polynomial. -/
theorem eq_of_eval_eq_progression_tail (p q : K[X]) (h a B : ℕ) (hh : 0 < h)
    (heq : ∀ n : ℕ, B ≤ n → p.eval ((a + h * n : ℕ) : K) =
      q.eval ((a + h * n : ℕ) : K)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Function.Injective (fun n : ℕ => ((a + h * n : ℕ) : K)) := by
    intro n m hnm
    have : a + h * n = a + h * m := Nat.cast_injective hnm
    exact Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel this)
  apply ((Set.Ici_infinite B).image hinj.injOn).mono
  rintro _ ⟨n, hn, rfl⟩
  exact heq n hn

/-- Every constituent of a quasipolynomial with an eventual polynomial
value is that polynomial, including at all small ranks. -/
theorem constituents_eq_of_eventual (h : ℕ) (hh : 0 < h)
    (E : Fin h → K[X]) (f : ℕ → K) (p : K[X]) (B : ℕ)
    (hE : ∀ n : ℕ, f n = (E ⟨n % h, Nat.mod_lt n hh⟩).eval (n : K))
    (hp : ∀ n : ℕ, B ≤ n → f n = p.eval (n : K)) : ∀ a, E a = p := by
  intro a
  apply eq_of_eval_eq_progression_tail (E a) p h a.val B hh
  intro n hn
  have hmod : (a.val + h * n) % h = a.val := by
    simp only [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_eq_of_lt a.isLt]
  have hfin : (⟨(a.val + h*n) % h, Nat.mod_lt _ hh⟩ : Fin h) = a :=
    Fin.ext hmod
  have hbound : B ≤ a.val + h*n := by
    have : n ≤ h*n := Nat.le_mul_of_pos_left n hh
    omega
  have he := hp (a.val + h*n) hbound
  rw [hE, hfin] at he
  exact he

/-- Global quasipolynomiality and eventual polynomiality imply all-rank
polynomiality. This is a generic algebraic fact, independent of Ehrhart theory. -/
theorem quasipolynomial_eq_of_eventual (h : ℕ) (hh : 0 < h)
    (E : Fin h → K[X]) (f : ℕ → K) (p : K[X]) (B : ℕ)
    (hE : ∀ n : ℕ, f n = (E ⟨n % h, Nat.mod_lt n hh⟩).eval (n : K))
    (hp : ∀ n : ℕ, B ≤ n → f n = p.eval (n : K)) :
    ∀ n : ℕ, f n = p.eval (n : K) := by
  intro n
  rw [hE, constituents_eq_of_eventual h hh E f p B hE hp]

end BaileyKeating.Polynomiality
