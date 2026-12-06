import EhrhartPoly.SpPort.RealReducedRegion

/-! # Exact dilation of the constrained real reduced-array region -/

noncomputable section
namespace BaileyKeating
open Set

theorem mem_realReducedRegion_zero_iff (k β : ℕ) (v : CellVector (2*(k*β)) ℝ) :
    v ∈ realReducedRegion k β 0 ↔ v = 0 := by
  constructor
  · intro h
    funext c
    have hn := h.1.nonneg c.val.1.val c.val.2.val
    have hb := h.1.bound c.val.1.val c.val.2.val
    simp only [extendCellVector_cell] at hn hb
    exact le_antisymm hb hn
  · intro h
    subst v
    exact zero_mem_realReducedRegion k β 0 le_rfl

theorem realReducedRegion_dilate_pos (k β : ℕ) (a : ℝ) (ha : 0 < a) :
    realReducedRegion k β a = (fun v => a • v) '' realReducedRegion k β 1 := by
  ext v
  constructor
  · intro hv
    refine ⟨a⁻¹ • v, ?_, ?_⟩
    · constructor
      · rw [extendCellVector_smul]
        simpa only [inv_mul_cancel₀ (ne_of_gt ha)] using hv.1.smul a⁻¹ (le_of_lt (inv_pos.mpr ha))
      · rw [extendCellVector_smul]
        exact hv.2.smul a⁻¹
    · change a • (a⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ha), one_smul]
  · rintro ⟨w, hw, rfl⟩
    constructor
    · rw [extendCellVector_smul]
      simpa only [mul_one] using hw.1.smul a (le_of_lt ha)
    · rw [extendCellVector_smul]
      exact hw.2.smul a

theorem realReducedRegion_dilate (k β : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    realReducedRegion k β a = (fun v => a • v) '' realReducedRegion k β 1 := by
  by_cases hz : a = 0
  · subst a
    ext v
    rw [mem_realReducedRegion_zero_iff]
    constructor
    · intro hv
      subst v
      exact ⟨0, zero_mem_realReducedRegion k β 1 zero_le_one, zero_smul ℝ 0⟩
    · rintro ⟨w, _, hw⟩
      simpa only [zero_smul] using hw.symm
  · exact realReducedRegion_dilate_pos k β a (lt_of_le_of_ne ha (Ne.symm hz))

theorem realReducedRegion_nat_dilate (N k β : ℕ) :
    realReducedRegion k β (N : ℝ) = (fun v => (N : ℝ) • v) '' realReducedRegion k β 1 :=
  realReducedRegion_dilate k β N (Nat.cast_nonneg N)

end BaileyKeating
