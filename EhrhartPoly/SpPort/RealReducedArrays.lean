import EhrhartPoly.SpPort.ReducedCellCoordinates
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact

/-! # The literal real reduced arrays and their weight-balance equations -/

noncomputable section
namespace BaileyKeating
open Finset

abbrev RealGrid := ℕ → ℕ → ℝ

def realRowSum (x : RealGrid) (t : ℕ) : ℝ := ∑ j ∈ range ((t+1)/2), x (t-1) j

def realWeight (x : RealGrid) (j : ℕ) : ℝ :=
  realRowSum x (2*j) - 2*realRowSum x (2*j-1) + realRowSum x (2*j-2)

def realBlock (x : RealGrid) (a β : ℕ) : ℝ := ∑ t ∈ range β, realWeight x (a+t+1)

def RealBalanced (k β : ℕ) (x : RealGrid) : Prop :=
  ∀ i, i < k → realBlock x (2*i*β) β = realBlock x ((2*i+1)*β) β

/-- The continuous version of Definition 4.1(1–3), with padding off the finite diamond. -/
structure RealReducedPattern (m : ℕ) (L : ℝ) (x : RealGrid) : Prop where
  padding : ∀ r j, ¬ FreeCell m r j → x r j = 0
  nonneg : ∀ r j, 0 ≤ x r j
  bound : ∀ r j, x r j ≤ L
  lower_up : ∀ r j, r+1 < m → 2*j ≤ r → x r j ≤ x (r+1) j
  lower_down : ∀ r j, r+1 < m → 2*(j+1) ≤ r+1 → x (r+1) (j+1) ≤ x r j
  upper_up : ∀ r j, r+1 < m → 2*j ≤ r → x (mirror m r) j ≤ x (mirror m (r+1)) j
  upper_down : ∀ r j, r+1 < m → 2*(j+1) ≤ r+1 →
    x (mirror m (r+1)) (j+1) ≤ x (mirror m r) j

def realCastGrid (x : Grid) : RealGrid := fun r j => (x r j : ℝ)

@[simp] theorem realRowSum_cast (x : Grid) (t : ℕ) :
    realRowSum (realCastGrid x) t = (rowSum x t : ℝ) := by
  simp only [realRowSum, realCastGrid, rowSum, Int.cast_sum, Int.cast_natCast]

@[simp] theorem realWeight_cast (x : Grid) (j : ℕ) :
    realWeight (realCastGrid x) j = (weight x j : ℝ) := by
  simp only [realWeight, weight, realRowSum_cast, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat]

@[simp] theorem realBlock_cast (x : Grid) (a β : ℕ) :
    realBlock (realCastGrid x) a β = (block x a β : ℝ) := by
  simp only [realBlock, block, realWeight_cast, Int.cast_sum]

theorem realBalanced_cast_iff (k β : ℕ) (x : Grid) :
    RealBalanced k β (realCastGrid x) ↔ Balanced k β x := by
  simp only [RealBalanced, Balanced, realBlock_cast, Int.cast_inj]

theorem realReducedPattern_cast_iff (m N : ℕ) (x : Grid) :
    RealReducedPattern m (N : ℝ) (realCastGrid x) ↔ ReducedPattern m N x := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r j hc
      have he := h.padding r j hc
      dsimp only [realCastGrid] at he
      exact_mod_cast he
    · intro r j
      have he := h.bound r j
      dsimp only [realCastGrid] at he
      exact_mod_cast he
    · intro r j hr hj
      have he := h.lower_up r j hr hj
      dsimp only [realCastGrid] at he
      exact_mod_cast he
    · intro r j hr hj
      have he := h.lower_down r j hr hj
      dsimp only [realCastGrid] at he
      exact_mod_cast he
    · intro r j hr hj
      have he := h.upper_up r j hr hj
      dsimp only [realCastGrid] at he
      exact_mod_cast he
    · intro r j hr hj
      have he := h.upper_down r j hr hj
      dsimp only [realCastGrid] at he
      exact_mod_cast he
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r j hc
      simp only [realCastGrid, h.padding r j hc, Nat.cast_zero]
    · intro r j
      exact Nat.cast_nonneg _
    · intro r j
      dsimp only [realCastGrid]
      exact_mod_cast h.bound r j
    · intro r j hr hj
      dsimp only [realCastGrid]
      exact_mod_cast h.lower_up r j hr hj
    · intro r j hr hj
      dsimp only [realCastGrid]
      exact_mod_cast h.lower_down r j hr hj
    · intro r j hr hj
      dsimp only [realCastGrid]
      exact_mod_cast h.upper_up r j hr hj
    · intro r j hr hj
      dsimp only [realCastGrid]
      exact_mod_cast h.upper_down r j hr hj

theorem RealReducedPattern.lower_row_decreasing {m : ℕ} {L : ℝ} {x : RealGrid}
    (h : RealReducedPattern m L x) {r j : ℕ} (hr : r < m) (hj : 2*(j+1) ≤ r) :
    x r (j+1) ≤ x r j := by
  by_cases hn : r+1 < m
  · exact (h.lower_up r (j+1) hn hj).trans (h.lower_down r j hn (by omega))
  · have he : r-1+1 = r := by omega
    have h1 := h.lower_down (r-1) j (by omega) (by omega)
    have h2 := h.lower_up (r-1) j (by omega) (by omega)
    rw [he] at h1 h2
    exact h1.trans h2

theorem RealReducedPattern.upper_row_decreasing {m : ℕ} {L : ℝ} {x : RealGrid}
    (h : RealReducedPattern m L x) {r j : ℕ} (hr : r < m) (hj : 2*(j+1) ≤ r) :
    x (mirror m r) (j+1) ≤ x (mirror m r) j := by
  by_cases hn : r+1 < m
  · exact (h.upper_up r (j+1) hn hj).trans (h.upper_down r j hn (by omega))
  · have he : r-1+1 = r := by omega
    have h1 := h.upper_down (r-1) j (by omega) (by omega)
    have h2 := h.upper_up (r-1) j (by omega) (by omega)
    rw [he] at h1 h2
    exact h1.trans h2

theorem RealReducedPattern.row_decreasing {m : ℕ} {L : ℝ} {x : RealGrid}
    (h : RealReducedPattern m L x) {r j : ℕ} (hc : FreeCell m r (j+1)) :
    x r (j+1) ≤ x r j := by
  by_cases hr : r < m
  · exact h.lower_row_decreasing hr hc.1
  · have hm : mirror m (mirror m r) = r := by unfold mirror FreeCell at *; omega
    have hu := h.upper_row_decreasing (r := mirror m r) (j := j)
      (by unfold mirror FreeCell at *; omega) (by unfold mirror FreeCell at *; omega)
    simpa only [hm] using hu

end BaileyKeating
