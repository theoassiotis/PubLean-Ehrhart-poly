import EhrhartPoly.SpPort.RealReducedArrays

/-! # Homogeneity and convex combinations of the source's continuous array constraints -/

noncomputable section
namespace BaileyKeating
open Finset

theorem realRowSum_linear (a b : ℝ) (x y : RealGrid) (t : ℕ) :
    realRowSum (a • x + b • y) t = a*realRowSum x t + b*realRowSum y t := by
  simp only [realRowSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem realWeight_linear (a b : ℝ) (x y : RealGrid) (j : ℕ) :
    realWeight (a • x + b • y) j = a*realWeight x j + b*realWeight y j := by
  simp only [realWeight, realRowSum_linear]
  ring

theorem realBlock_linear (a b : ℝ) (x y : RealGrid) (s β : ℕ) :
    realBlock (a • x + b • y) s β = a*realBlock x s β + b*realBlock y s β := by
  simp only [realBlock, realWeight_linear, Finset.sum_add_distrib, Finset.mul_sum]

theorem realBlock_smul (a : ℝ) (x : RealGrid) (s β : ℕ) :
    realBlock (a • x) s β = a*realBlock x s β := by
  simpa only [zero_smul, add_zero, zero_mul] using realBlock_linear a 0 x 0 s β

theorem RealBalanced.linear {k β : ℕ} {x y : RealGrid}
    (hx : RealBalanced k β x) (hy : RealBalanced k β y) (a b : ℝ) :
    RealBalanced k β (a • x + b • y) := by
  intro i hi
  rw [realBlock_linear, realBlock_linear, hx i hi, hy i hi]

theorem RealBalanced.smul {k β : ℕ} {x : RealGrid}
    (hx : RealBalanced k β x) (a : ℝ) : RealBalanced k β (a • x) := by
  intro i hi
  rw [realBlock_smul, realBlock_smul, hx i hi]

theorem RealReducedPattern.smul {m : ℕ} {L : ℝ} {x : RealGrid}
    (h : RealReducedPattern m L x) (a : ℝ) (ha : 0 ≤ a) :
    RealReducedPattern m (a*L) (a • x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r j hc
    change a*x r j = 0
    rw [h.padding r j hc, mul_zero]
  · intro r j
    exact mul_nonneg ha (h.nonneg r j)
  · intro r j
    exact mul_le_mul_of_nonneg_left (h.bound r j) ha
  · intro r j hr hj
    exact mul_le_mul_of_nonneg_left (h.lower_up r j hr hj) ha
  · intro r j hr hj
    exact mul_le_mul_of_nonneg_left (h.lower_down r j hr hj) ha
  · intro r j hr hj
    exact mul_le_mul_of_nonneg_left (h.upper_up r j hr hj) ha
  · intro r j hr hj
    exact mul_le_mul_of_nonneg_left (h.upper_down r j hr hj) ha

theorem RealReducedPattern.convex_combination {m : ℕ} {L : ℝ} {x y : RealGrid}
    (hx : RealReducedPattern m L x) (hy : RealReducedPattern m L y)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    RealReducedPattern m L (a • x + b • y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r j hc
    change a*x r j+b*y r j = 0
    rw [hx.padding r j hc, hy.padding r j hc]
    ring
  · intro r j
    exact add_nonneg (mul_nonneg ha (hx.nonneg r j)) (mul_nonneg hb (hy.nonneg r j))
  · intro r j
    change a*x r j+b*y r j ≤ L
    calc
      _ ≤ a*L+b*L := add_le_add (mul_le_mul_of_nonneg_left (hx.bound r j) ha)
        (mul_le_mul_of_nonneg_left (hy.bound r j) hb)
      _ = L := by rw [← add_mul, hab, one_mul]
  · intro r j hr hj
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.lower_up r j hr hj) ha)
      (mul_le_mul_of_nonneg_left (hy.lower_up r j hr hj) hb)
  · intro r j hr hj
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.lower_down r j hr hj) ha)
      (mul_le_mul_of_nonneg_left (hy.lower_down r j hr hj) hb)
  · intro r j hr hj
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.upper_up r j hr hj) ha)
      (mul_le_mul_of_nonneg_left (hy.upper_up r j hr hj) hb)
  · intro r j hr hj
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.upper_down r j hr hj) ha)
      (mul_le_mul_of_nonneg_left (hy.upper_down r j hr hj) hb)

theorem extendCellVector_linear {m : ℕ} (a b : ℝ) (v w : CellVector m ℝ) :
    extendCellVector (a • v+b • w) = a • extendCellVector v+b • extendCellVector w := by
  funext r j
  by_cases hc : FreeCell m r j
  · simp only [extendCellVector, dif_pos hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [extendCellVector, dif_neg hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_zero, add_zero]

theorem extendCellVector_smul {m : ℕ} (a : ℝ) (v : CellVector m ℝ) :
    extendCellVector (a • v) = a • extendCellVector v := by
  simpa only [zero_smul, add_zero] using extendCellVector_linear a 0 v 0

end BaileyKeating
