import EhrhartPoly.Unitary.Envelope
import Mathlib.Data.Rat.Cast.Order

namespace EhrhartPoly.Unitary

/-- Every stored strict or weak interlacing inequality implies its weak version. -/
theorem rel_le {strict : Bool} {a b : ℤ} (h : Rel strict a b) : a ≤ b := by
  cases strict with
  | false => exact h
  | true => exact le_of_lt h

theorem Pattern.interlaces_le {strict : Bool} {m N : ℤ} (p : Pattern strict m N) :
    Interlaces m p.val (fun a b => a ≤ b) := by
  constructor
  · intro t i ht htm hi hit
    have h := p.interlaces.1 t i ht htm hi hit
    exact ⟨rel_le h.1, rel_le h.2⟩
  · intro t i ht htm hi hit
    have h := p.interlaces.2 t i ht htm hi hit
    exact ⟨rel_le h.1, rel_le h.2⟩

/-- The source's row-signature condition is derived from the two interlacing halves. -/
theorem Pattern.row_decreasing {strict : Bool} {m N j i : ℤ}
    (p : Pattern strict m N) (hc : Cell m j i) (hi : i < width m j) :
    p.val j (i+1) ≤ p.val j i :=
  EhrhartPoly.Unitary.row_decreasing p.interlaces_le hc hi

/-- Each constrained row has even width, with the exact source half-width. -/
theorem constraint_width {k q l : ℕ} (hlk : l ≤ k) :
    width ((k:ℤ)*q) (2*(l:ℤ)*q) = 2*(q:ℤ)*(min l (k-l) : ℕ) := by
  by_cases h : 2*l ≤ k
  · have hj : 2*(l:ℤ)*q ≤ (k:ℤ)*q :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
    rw [width_left hj, Nat.min_eq_left (by omega)]
    ring
  · have hj : (k:ℤ)*q ≤ 2*(l:ℤ)*q :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ 2*l by omega)) (by positivity)
    rw [width_right hj, Nat.min_eq_right (by omega), Nat.cast_sub hlk]
    ring

/-- Doubled integer balance is exactly the rational half-width equation. -/
theorem balance_equation_iff (N m j : ℤ) (p : Data) :
    2 * rowSum m p j = N * width m j ↔
      (rowSum m p j : ℚ) = (N:ℚ) * (width m j:ℚ) / 2 := by
  constructor
  · intro h
    have h' : (2:ℚ) * (rowSum m p j:ℚ) = (N:ℚ)*(width m j:ℚ) := by exact_mod_cast h
    linarith
  · intro h
    have h' : (2:ℚ) * (rowSum m p j:ℚ) = (N:ℚ)*(width m j:ℚ) := by linarith
    exact_mod_cast h'

theorem balanced_iff_source (N k q : ℕ) (p : Data) :
    Balanced N k q p ↔ ∀ l : ℕ, 1 ≤ l → l < k →
      (rowSum (k*q) p (2*l*q):ℚ) = (N:ℚ) * (width (k*q) (2*l*q):ℚ) / 2 := by
  unfold Balanced
  simp_rw [balance_equation_iff]
  simp only [Int.cast_natCast]

end EhrhartPoly.Unitary
