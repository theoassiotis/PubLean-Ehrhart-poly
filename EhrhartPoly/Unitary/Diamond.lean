import Moments.Basic

/-! Direct unitary diamond arrays, arXiv:2111.07879v2 Definition2.13.
Rows and columns are one-based integers; zero outside the finite diamond is a
storage convention. Source signatures' weak row decrease follows from the two
interlacing halves (proved separately), so is not stored redundantly.
The doubled row-sum equation is the source half-width equation without division.
At constrained rows the width is even. No polynomial or Ehrhart input is used. -/
namespace EhrhartPoly.Unitary
open Finset

abbrev Data := ℤ → ℤ → ℤ

def width (m j : ℤ) : ℤ := m - |m-j|

def Cell (m j i : ℤ) : Prop :=
  1 ≤ j ∧ j ≤ 2*m-1 ∧ 1 ≤ i ∧ i ≤ width m j

instance (m j i : ℤ) : Decidable (Cell m j i) := by unfold Cell; infer_instance

/-- The two GT halves share row m; the second half is read in reverse. -/
def Interlaces (m : ℤ) (p : Data) (R : ℤ → ℤ → Prop) : Prop :=
  (∀ t i : ℤ, 1 ≤ t → t < m → 1 ≤ i → i ≤ t →
    R (p (t+1) (i+1)) (p t i) ∧ R (p t i) (p (t+1) i)) ∧
  (∀ t i : ℤ, 1 ≤ t → t < m → 1 ≤ i → i ≤ t →
    R (p (2*m-t-1) (i+1)) (p (2*m-t) i) ∧
      R (p (2*m-t) i) (p (2*m-t-1) i))

def Rel (strict : Bool) (a b : ℤ) : Prop := if strict then a < b else a ≤ b

structure Pattern (strict : Bool) (m N : ℤ) where
  val : Data
  outside : ∀ j i, ¬Cell m j i → val j i = 0
  bounds : ∀ j i, Cell m j i → Rel strict 0 (val j i) ∧ Rel strict (val j i) N
  interlaces : Interlaces m val (Rel strict)

@[ext] theorem Pattern.ext {strict m N} {p r : Pattern strict m N}
    (h : p.val = r.val) : p = r := by cases p; cases r; cases h; rfl

def rowSum (m : ℤ) (p : Data) (j : ℤ) : ℤ := ∑ i ∈ Icc 1 (width m j), p j i

def Balanced (N k q : ℕ) (p : Data) : Prop :=
  ∀ l : ℕ, 1 ≤ l → l < k →
    2 * rowSum (k*q) p (2*l*q) = (N : ℤ) * width (k*q) (2*l*q)

/-- Definition2.13, including all k−1 row-sum constraints. -/
def UP (N k q : ℕ) := {p : Pattern false (k*q) N // Balanced N k q p.val}

/-- Strict interlacing and strictly positive entries below N, same row sums. -/
def StrictUP (N k q : ℕ) := {p : Pattern true (k*q) N // Balanced N k q p.val}

/-- Proposition3.2 equation(15), with ordinary integer subtraction. -/
def offset (m j i : ℤ) : ℤ := 2*m+1-|m-j|-2*i

def shiftData (m : ℤ) (p : Data) : Data := fun j i =>
  if Cell m j i then p j i + offset m j i else 0

def unshiftData (m : ℤ) (p : Data) : Data := fun j i =>
  if Cell m j i then p j i - offset m j i else 0

theorem width_left {m j : ℤ} (h : j ≤ m) : width m j = j := by
  simp only [width, abs_of_nonneg (by omega : 0 ≤ m-j)]; omega

theorem width_right {m j : ℤ} (h : m ≤ j) : width m j = 2*m-j := by
  simp only [width, abs_of_nonpos (by omega : m-j ≤ 0)]; omega

theorem offset_eq_width (m j i : ℤ) : offset m j i = m + width m j + 1 - 2*i := by
  unfold offset width; omega

theorem offset_bounds {m j i : ℤ} (h : Cell m j i) :
    1 ≤ offset m j i ∧ offset m j i ≤ 2*m-1 := by
  rcases h with ⟨hj,hjm,hi,hir⟩
  have hw : width m j ≤ m := by unfold width; exact sub_le_self _ (abs_nonneg _)
  rw [offset_eq_width]; omega

end EhrhartPoly.Unitary
