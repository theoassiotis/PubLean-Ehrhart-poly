import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Convert

/-!
Direct conditions of Assiotis–Keating, arXiv:1905.06072v2 (2020-02-15).
Indices remain ONE-BASED. Total functions are zero outside their finite domains;
this is only a storage convention. Integers are used for indices so that all
coordinate changes use ordinary subtraction, never truncated subtraction.
-/
namespace Moments
open Finset

abbrev Data := ℤ → ℤ → ℤ

def Triangle (m r c : ℤ) : Prop := 1 ≤ c ∧ c ≤ r ∧ r ≤ 2*m

def Square (m i j : ℤ) : Prop := 1 ≤ i ∧ i ≤ m ∧ 1 ≤ j ∧ j ≤ m

instance (m r c : ℤ) : Decidable (Triangle m r c) := by unfold Triangle; infer_instance
instance (m i j : ℤ) : Decidable (Square m i j) := by unfold Square; infer_instance

structure Pattern (m N : ℤ) where
  val : Data
  outside : ∀ r c, ¬Triangle m r c → val r c = 0
  nonneg : ∀ r c, Triangle m r c → 0 ≤ val r c
  decreasing : ∀ r c, 1 ≤ c → c < r → r ≤ 2*m → val r (c+1) ≤ val r c
  interlace : ∀ r c, 1 ≤ c → c ≤ r → r < 2*m →
    val (r+1) (c+1) ≤ val r c ∧ val r c ≤ val (r+1) c
  top : ∀ c, 1 ≤ c → c ≤ 2*m → val (2*m) c = if c ≤ m then N else 0

structure Box (m N : ℤ) where
  val : Data
  outside : ∀ i j, ¬Square m i j → val i j = 0
  bounds : ∀ i j, Square m i j → 0 ≤ val i j ∧ val i j ≤ N
  rows : ∀ i j, 1 ≤ i → i < m → 1 ≤ j → j ≤ m → val i j ≤ val (i+1) j
  cols : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j < m → val i (j+1) ≤ val i j

def rowSum (p : Data) (r : ℤ) : ℤ := ∑ c ∈ Icc 1 r, p r c

def northwest (x : Data) (t : ℤ) : ℤ := ∑ i ∈ Icc 1 t, x i (t-i+1)

def southeast (m : ℤ) (x : Data) (t : ℤ) : ℤ :=
  ∑ i ∈ Icc 1 t, x (m-t+i) (m-i+1)

/-- Equation (4), including its redundant j=k constraint. -/
def GT (N k β : ℕ) := {p : Pattern (k*β) N //
  ∀ j : ℕ, 1 ≤ j → j ≤ k → rowSum p.val (2*j*β) = (N*j*β : ℕ)}

/-- Definition 2.11, with both diagonal families retained even when they coincide. -/
def Arrays (N k β : ℕ) := {x : Box (k*β) N //
  ∀ l : ℕ, 1 ≤ l → l ≤ k/2 →
    northwest x.val (2*l*β) = (l*β*N : ℕ) ∧
    southeast (k*β) x.val (2*l*β) = (l*β*N : ℕ)}

@[ext] theorem Pattern.ext {m N} {p q : Pattern m N} (h : p.val = q.val) : p = q := by
  cases p; cases q; cases h; rfl

@[ext] theorem Box.ext {m N} {x y : Box m N} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Uniform form of the two displayed formulas in §2.3. -/
def extract (m : ℤ) (p : Data) : Data := fun i j =>
  if Square m i j then p (2*m-i-j+1) (m-i+1) else 0

/-- Restores the two forced triangles and the fixed top row. -/
def restore (m N : ℤ) (x : Data) : Data := fun r c =>
  if Triangle m r c then
    if c ≤ r-m then N else if m < c then 0 else x (m-c+1) (m-r+c)
  else 0

theorem free_triangle {m i j : ℤ} (h : Square m i j) :
    Triangle m (2*m-i-j+1) (m-i+1) := by
  rcases h with ⟨_, _, _, _⟩; unfold Triangle; omega

theorem free_square {m r c : ℤ} (h : Triangle m r c)
    (hn : ¬ c ≤ r-m) (hz : ¬m < c) : Square m (m-c+1) (m-r+c) := by
  rcases h with ⟨_, _, _⟩; unfold Square; omega

theorem restore_free {m N i j : ℤ} (x : Data) (h : Square m i j) :
    restore m N x (2*m-i-j+1) (m-i+1) = x i j := by
  have ht := free_triangle h
  rcases h with ⟨_, _, _, _⟩
  simp only [restore, if_pos ht]
  rw [if_neg (by omega), if_neg (by omega)]
  congr 1 <;> omega

theorem extract_restore {m N : ℤ} (x : Box m N) : extract m (restore m N x.val) = x.val := by
  funext i j
  by_cases h : Square m i j
  · simp only [extract, if_pos h, restore_free x.val h]
  · simp only [extract, if_neg h, x.outside i j h]

/-- Both paper formulas are instances of the uniform coordinates. -/
theorem paper_upper_coordinates (m i j : ℤ) :
    2*m-i-(j-i+1)+1 = 2*m-j ∧ m-i+1 = m-i+1 := by omega

theorem paper_lower_coordinates (m i j : ℤ) :
    2*m-(i+j-1)-(m-i+1)+1 = m+1-j ∧
    m-(i+j-1)+1 = m+2-j-i := by omega

theorem paper_upper_map (m : ℤ) (p : Data) {i j : ℤ}
    (_hj : 1 ≤ j) (hjm : j ≤ m-1) (hi : 1 ≤ i) (hij : i ≤ j) :
    extract m p i (j-i+1) = p (2*m-j) (m-i+1) := by
  have hs : Square m i (j-i+1) := by unfold Square; omega
  rw [extract, if_pos hs]
  congr 1; omega

theorem paper_lower_map (m : ℤ) (p : Data) {i j : ℤ}
    (hj : 1 ≤ j) (_hjm : j ≤ m) (hi : 1 ≤ i) (hij : i ≤ m+1-j) :
    extract m p (i+j-1) (m-i+1) = p (m+1-j) (m+2-j-i) := by
  have hs : Square m (i+j-1) (m-i+1) := by unfold Square; omega
  rw [extract, if_pos hs]
  congr 1 <;> omega
/-- The stated domains of the two paper formulas cover the whole square. -/
theorem paper_regions_cover {m i j : ℤ} (hs : Square m i j) :
    (∃ a b : ℤ, 1 ≤ b ∧ b ≤ m-1 ∧ 1 ≤ a ∧ a ≤ b ∧
      i = a ∧ j = b-a+1) ∨
    (∃ a b : ℤ, 1 ≤ b ∧ b ≤ m ∧ 1 ≤ a ∧ a ≤ m+1-b ∧
      i = a+b-1 ∧ j = m-a+1) := by
  rcases hs with ⟨hi, him, hj, hjm⟩
  by_cases h : i+j ≤ m
  · left
    exact ⟨i, i+j-1, by omega, by omega, hi, by omega, rfl, by omega⟩
  · right
    exact ⟨m-j+1, i+j-m, by omega, by omega, by omega, by omega, by omega, by omega⟩

end Moments
