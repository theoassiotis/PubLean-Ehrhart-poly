import EhrhartPoly.PolynomialIdentification
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! Conditional polynomial consequences of reciprocity and integer evaluations.
The inputs here do not assert a moment/count identity or polynomial existence. -/

namespace EhrhartPoly

/-- A reflection identity on a negative integer tail extends to every complex input. -/
theorem reflection_of_negative_tail (a d : ℕ) (P : Polynomial ℂ)
    (htail : ∀ n : ℕ, a < n →
      P.eval (-(n : ℂ)) = (-1 : ℂ) ^ d * P.eval ((n : ℂ) - (a : ℂ))) :
    ∀ x : ℂ, P.eval (-(a : ℂ) - x) = (-1 : ℂ) ^ d * P.eval x := by
  have hpoly : P.comp (-Polynomial.X - Polynomial.C (a : ℂ)) =
      Polynomial.C ((-1 : ℂ) ^ d) * P := by
    apply polynomial_eq_of_positive_nat_eval_eq
    intro N hN
    simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_neg,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
    have h := htail (a + N) (by omega)
    simp only [Nat.cast_add] at h
    have hcancel : (a : ℂ) + (N : ℂ) - (a : ℂ) = (N : ℂ) := by ring
    rw [hcancel] at h
    convert h using 1
    congr 1
    ring
  intro x
  have h := congrArg (fun Q : Polynomial ℂ => Q.eval x) hpoly
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_neg,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul] at h
  convert h using 1
  congr 1
  ring

/-- The affine reflection is equivalently reflection about the centre `-a / 2`. -/
theorem centred_reflection_of_reflection (a d : ℕ) (P : Polynomial ℂ)
    (hreflection : ∀ x : ℂ,
      P.eval (-(a : ℂ) - x) = (-1 : ℂ) ^ d * P.eval x) :
    ∀ s : ℂ, P.eval (-(a : ℂ) / 2 + s) =
      (-1 : ℂ) ^ d * P.eval (-(a : ℂ) / 2 - s) := by
  intro s
  convert hreflection (-(a : ℂ) / 2 - s) using 1
  congr 1
  ring

/-- Reflection transfers nonvanishing at nonnegative integers to the opposite tail;
the prescribed intervening negative integers are therefore exactly the integer roots. -/
theorem integer_roots_iff (a d : ℕ) (P : Polynomial ℂ)
    (hnonvanishing : ∀ N : ℕ, P.eval (N : ℂ) ≠ 0)
    (hroots : ∀ n : ℕ, 0 < n → n < a → P.eval (-(n : ℂ)) = 0)
    (hreflection : ∀ x : ℂ,
      P.eval (-(a : ℂ) - x) = (-1 : ℂ) ^ d * P.eval x) :
    ∀ z : ℤ, P.eval (z : ℂ) = 0 ↔ -(a : ℤ) < z ∧ z < 0 := by
  have hnonneg : ∀ z : ℤ, 0 ≤ z → P.eval (z : ℂ) ≠ 0 := by
    intro z hz
    have heq : ((z.toNat : ℕ) : ℂ) = (z : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
    rw [← heq]
    exact hnonvanishing z.toNat
  intro z
  constructor
  · intro hz
    have hzneg : z < 0 := by
      by_contra h
      exact hnonneg z (by omega) hz
    refine ⟨?_, hzneg⟩
    by_contra h
    have ht : 0 ≤ -(a : ℤ) - z := by omega
    apply hnonneg (-(a : ℤ) - z) ht
    simpa only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, hz, mul_zero] using
      hreflection (z : ℂ)
  · rintro ⟨hza, hzneg⟩
    have hnnonneg : 0 ≤ -z := by omega
    have hnpos : 0 < (-z).toNat := by omega
    have hna : (-z).toNat < a := by omega
    have heq : -(((-z).toNat : ℕ) : ℂ) = (z : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnnonneg, Int.cast_neg, neg_neg]
    rw [← heq]
    exact hroots (-z).toNat hnpos hna

/-- Conditional assembly of the exact unitary integer-root specification. -/
theorem unitaryIntegerRoots_of_reflection (k q : ℕ) (P : Polynomial ℂ)
    (hnonvanishing : ∀ N : ℕ, P.eval (N : ℂ) ≠ 0)
    (hroots : ∀ n : ℕ, 0 < n → n < 2 * k * q → P.eval (-(n : ℂ)) = 0)
    (hreflection : ∀ x : ℂ, P.eval (-((2 * k * q : ℕ) : ℂ) - x) =
      (-1 : ℂ) ^ degreeU k q * P.eval x) :
    UnitaryIntegerRoots k q P := by
  have h := integer_roots_iff (2 * k * q) (degreeU k q) P
    hnonvanishing hroots hreflection
  intro z
  rw [h z]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  omega

/-- Conditional assembly of the exact symplectic integer-root specification. -/
theorem symplecticIntegerRoots_of_reflection (k q : ℕ) (P : Polynomial ℂ)
    (hnonvanishing : ∀ N : ℕ, P.eval (N : ℂ) ≠ 0)
    (hroots : ∀ n : ℕ, 0 < n → n < 2 * k * q + 1 → P.eval (-(n : ℂ)) = 0)
    (hreflection : ∀ x : ℂ, P.eval (-((2 * k * q + 1 : ℕ) : ℂ) - x) =
      (-1 : ℂ) ^ degreeSp k q * P.eval x) :
    SymplecticIntegerRoots k q P := by
  have h := integer_roots_iff (2 * k * q + 1) (degreeSp k q) P
    hnonvanishing hroots hreflection
  intro z
  rw [h z]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  omega

/-- Conditional assembly of the exact unitary centred reflection. -/
theorem unitaryReflection_of_negative_tail (k q : ℕ) (P : Polynomial ℂ)
    (htail : ∀ n : ℕ, 2 * k * q < n → P.eval (-(n : ℂ)) =
      (-1 : ℂ) ^ degreeU k q * P.eval ((n : ℂ) - ((2 * k * q : ℕ) : ℂ))) :
    UnitaryReflection k q P := by
  have h := centred_reflection_of_reflection (2 * k * q) (degreeU k q) P
    (reflection_of_negative_tail (2 * k * q) (degreeU k q) P htail)
  have hcentre : -((2 * k * q : ℕ) : ℂ) / 2 = -(k : ℂ) * (q : ℂ) := by
    push_cast
    ring
  simpa only [UnitaryReflection, hcentre] using h

/-- Conditional assembly of the exact symplectic centred reflection. -/
theorem symplecticReflection_of_negative_tail (k q : ℕ) (P : Polynomial ℂ)
    (htail : ∀ n : ℕ, 2 * k * q + 1 < n → P.eval (-(n : ℂ)) =
      (-1 : ℂ) ^ degreeSp k q *
        P.eval ((n : ℂ) - ((2 * k * q + 1 : ℕ) : ℂ))) :
    SymplecticReflection k q P := by
  have h := centred_reflection_of_reflection (2 * k * q + 1) (degreeSp k q) P
    (reflection_of_negative_tail (2 * k * q + 1) (degreeSp k q) P htail)
  have hcentre : -((2 * k * q + 1 : ℕ) : ℂ) / 2 =
      -(k : ℂ) * (q : ℂ) - (1 / 2 : ℂ) := by
    push_cast
    ring
  simpa only [SymplecticReflection, hcentre] using h

end EhrhartPoly
