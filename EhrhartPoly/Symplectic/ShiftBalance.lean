import Moments.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Int

set_option autoImplicit false
namespace EhrhartPoly.Symplectic
open Finset

/-- Number of coordinates in row j of the symplectic diamond, with integer division. -/
def rowWidth (m : ℕ) (j : ℤ) : ℤ := (m : ℤ) - |2*(m : ℤ)-j|/2

/-- Corrected shift: the absolute value is centered at row 2m. -/
def delta (m : ℕ) (j i : ℤ) : ℤ := 2*(m : ℤ)+2-2*i-|2*(m : ℤ)-j|

/-- Row sums use exactly the symplectic row width. -/
def rowSum (m : ℕ) (p : ℤ → ℤ → ℤ) (j : ℤ) : ℤ :=
  ∑ i ∈ Icc 1 (rowWidth m j), p j i

/-- The two halves of the diamond have the same row width. -/
theorem rowWidth_mirror (m : ℕ) (j : ℤ) : rowWidth m (4*m-j) = rowWidth m j := by
  unfold rowWidth
  rw [show 2*(m : ℤ)-(4*m-j) = -(2*m-j) by ring, abs_neg]

/-- The corrected shift agrees on mirror rows. -/
theorem delta_mirror (m : ℕ) (j i : ℤ) : delta m (4*m-j) i = delta m j i := by
  unfold delta
  rw [show 2*(m : ℤ)-(4*m-j) = -(2*m-j) by ring, abs_neg]

/-- On every valid coordinate the shift lies in the claimed range. -/
theorem delta_bounds (m : ℕ) (j i : ℤ) (_hj : 1 ≤ j) (_hjt : j ≤ 4*m-1)
    (hi : 1 ≤ i) (hiw : i ≤ rowWidth m j) : 1 ≤ delta m j i ∧ delta m j i ≤ 2*m := by
  have hd := abs_nonneg (2*(m : ℤ)-j)
  unfold delta rowWidth at *
  omega

theorem rowWidth_even (m t : ℕ) (ht : t ≤ m) : rowWidth m (2*t) = t := by
  unfold rowWidth
  rw [abs_of_nonneg (by omega)]
  omega

theorem rowWidth_odd (m t : ℕ) (ht : t ≤ m) : rowWidth m (2*t-1) = t := by
  unfold rowWidth
  rw [abs_of_nonneg (by omega)]
  omega

private theorem doubled_sum (t : ℕ) :
    (∑ i ∈ Icc (1 : ℤ) (t : ℤ), 2*i) = (t : ℤ)*(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ, ← insert_Icc_right_eq_Icc_add_one (by omega : (1 : ℤ) ≤ (t : ℤ)+1)]
    rw [sum_insert (by simp)]
    rw [ih]
    ring

private theorem affine_sum (t : ℕ) (a : ℤ) :
    (∑ i ∈ Icc (1 : ℤ) (t : ℤ), (a-2*i)) = (t : ℤ)*a-(t : ℤ)*(t+1) := by
  rw [sum_sub_distrib, doubled_sum]
  simp [Int.card_Icc]

/-- The even-row increment is t(t+1), including the empty boundary row. -/
theorem delta_rowSum_even (m t : ℕ) (ht : t ≤ m) :
    rowSum m (delta m) (2*t) = (t : ℤ)*(t+1) := by
  unfold rowSum
  rw [rowWidth_even m t ht]
  have h : ∀ i : ℤ, delta m (2*t) i = (2*(t : ℤ)+2)-2*i := by
    intro i
    unfold delta
    rw [abs_of_nonneg (by omega)]
    ring
  simp_rw [h]
  rw [affine_sum]
  ring

/-- The odd-row increment is t squared. -/
theorem delta_rowSum_odd (m t : ℕ) (ht : t ≤ m) :
    rowSum m (delta m) (2*t-1) = (t : ℤ)^2 := by
  unfold rowSum
  rw [rowWidth_odd m t ht]
  have h : ∀ i : ℤ, delta m (2*t-1) i = (2*(t : ℤ)+1)-2*i := by
    intro i
    unfold delta
    rw [abs_of_nonneg (by omega)]
    ring
  simp_rw [h]
  rw [affine_sum]
  ring

/-- Mirror-row increments agree, including both empty boundary rows. -/
theorem delta_rowSum_mirror (m : ℕ) (j : ℤ) :
    rowSum m (delta m) (4*m-j) = rowSum m (delta m) j := by
  unfold rowSum
  rw [rowWidth_mirror]
  simp_rw [delta_mirror]

/-- The first boundary row is empty. -/
@[simp] theorem delta_rowSum_zero (m : ℕ) : rowSum m (delta m) 0 = 0 := by
  simpa using delta_rowSum_even m 0 (Nat.zero_le m)

/-- The reflected boundary row is empty as well. -/
@[simp] theorem delta_rowSum_terminal (m : ℕ) : rowSum m (delta m) (4*m) = 0 := by
  simpa using delta_rowSum_mirror m 0

/-- The source square-bracket weight in the first half of the diamond. -/
def forwardBracket (m : ℕ) (p : ℤ → ℤ → ℤ) (t : ℕ) : ℤ :=
  rowSum m p (2*t) - 2*rowSum m p (2*t-1) + rowSum m p (2*t-2)

/-- The source square-bracket weight read in the reversed half. -/
def reverseBracket (m : ℕ) (p : ℤ → ℤ → ℤ) (t : ℕ) : ℤ :=
  rowSum m p (4*m-2*t) - 2*rowSum m p (4*m-2*t+1) + rowSum m p (4*m-2*t+2)

/-- The increment of each forward square bracket is zero. -/
theorem forwardBracket_delta (m t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    forwardBracket m (delta m) t = 0 := by
  have hprev : t-1 ≤ m := by omega
  have hrow : (2 : ℤ)*t-2 = 2*((t-1 : ℕ) : ℤ) := by omega
  have hcast : ((t-1 : ℕ) : ℤ) = (t : ℤ)-1 := by omega
  unfold forwardBracket
  rw [hrow, delta_rowSum_even m t htm, delta_rowSum_odd m t htm,
    delta_rowSum_even m (t-1) hprev, hcast]
  ring

/-- The increment of each reversed square bracket is zero. -/
theorem reverseBracket_delta (m t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    reverseBracket m (delta m) t = 0 := by
  have h₁ := delta_rowSum_mirror m (2*t)
  have h₂ := delta_rowSum_mirror m (2*t-1)
  have h₃ := delta_rowSum_mirror m (2*t-2)
  have hrow₂ : (4 : ℤ)*m-(2*t-1) = 4*m-2*t+1 := by ring
  have hrow₃ : (4 : ℤ)*m-(2*t-2) = 4*m-2*t+2 := by ring
  rw [hrow₂] at h₂
  rw [hrow₃] at h₃
  unfold reverseBracket
  rw [h₁, h₂, h₃]
  exact forwardBracket_delta m t ht htm

/-- Add the corrected shift to arbitrary integer data. -/
def addDelta (m : ℕ) (p : ℤ → ℤ → ℤ) : ℤ → ℤ → ℤ :=
  fun j i => p j i + delta m j i

theorem rowSum_addDelta (m : ℕ) (p : ℤ → ℤ → ℤ) (j : ℤ) :
    rowSum m (addDelta m p) j = rowSum m p j + rowSum m (delta m) j := by
  unfold rowSum addDelta
  exact sum_add_distrib

/-- Adding the shift preserves every forward source square bracket. -/
theorem forwardBracket_addDelta (m t : ℕ) (p : ℤ → ℤ → ℤ)
    (ht : 1 ≤ t) (htm : t ≤ m) :
    forwardBracket m (addDelta m p) t = forwardBracket m p t := by
  have hd := forwardBracket_delta m t ht htm
  unfold forwardBracket at *
  rw [rowSum_addDelta, rowSum_addDelta, rowSum_addDelta]
  omega

/-- Adding the shift preserves every reversed source square bracket. -/
theorem reverseBracket_addDelta (m t : ℕ) (p : ℤ → ℤ → ℤ)
    (ht : 1 ≤ t) (htm : t ≤ m) :
    reverseBracket m (addDelta m p) t = reverseBracket m p t := by
  have hd := reverseBracket_delta m t ht htm
  unfold reverseBracket at *
  rw [rowSum_addDelta, rowSum_addDelta, rowSum_addDelta]
  omega

end EhrhartPoly.Symplectic
