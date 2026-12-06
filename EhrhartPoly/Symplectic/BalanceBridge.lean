import EhrhartPoly.Symplectic.ReducedBridge
import EhrhartPoly.SpPort.PrintedConstraints

set_option autoImplicit false

namespace EhrhartPoly.Symplectic
open Finset

theorem rowSum_decodeReduced (m : ℕ) (y : BaileyKeating.Grid)
    (hp : ∀ r c, ¬BaileyKeating.FreeCell (2 * m) r c → y r c = 0) (t : ℕ) :
    rowSum m (decodeReduced m y) (t : ℤ) = BaileyKeating.rowSum y t := by
  by_cases ht : t = 0
  · subst t
    have hw : rowWidth m 0 = 0 := by
      unfold rowWidth
      rw [abs_of_nonneg (by omega : 0 ≤ 2 * (m : ℤ) - 0)]
      omega
    simp only [rowSum, Nat.cast_zero, hw, Icc_eq_empty_of_lt (by omega : (0 : ℤ) < 1),
      sum_empty, BaileyKeating.rowSum_zero]
  · have hwidth : rowWidth m (t : ℤ) ≤ (((t + 1) / 2 : ℕ) : ℤ) := by
      have ha := le_abs_self (2 * (m : ℤ) - (t : ℤ))
      have hb := neg_le_abs (2 * (m : ℤ) - (t : ℤ))
      unfold rowWidth
      omega
    unfold rowSum BaileyKeating.rowSum
    have hsum : (∑ i ∈ Icc 1 (rowWidth m (t : ℤ)), decodeReduced m y (t : ℤ) i) =
        ∑ i ∈ Icc 1 (((t + 1) / 2 : ℕ) : ℤ), decodeReduced m y (t : ℤ) i := by
      apply sum_subset
      · intro i hi
        simp only [mem_Icc] at hi ⊢
        omega
      · intro i hi hnot
        have hi' := mem_Icc.mp hi
        have hcell : ¬PatternCell m (t : ℤ) i := by
          intro hc
          exact hnot (mem_Icc.mpr ⟨hc.2.2.1, hc.2.2.2⟩)
        exact decodeReduced_outside m y (t : ℤ) i hcell
    rw [hsum]
    apply sum_bij (fun i _ => (i - 1).toNat)
    · intro i hi
      simp only [mem_Icc, mem_range] at hi ⊢
      omega
    · intro i hi i' hi' heq
      simp only [mem_Icc] at hi hi'
      omega
    · intro c hc
      refine ⟨(c : ℤ) + 1, ?_, by simp⟩
      simp only [mem_Icc, mem_range] at hc ⊢
      omega
    · intro i hi
      have hi' := mem_Icc.mp hi
      have hj : (((t - 1 : ℕ) : ℤ) + 1) = (t : ℤ) := by omega
      have hc : (((i - 1).toNat : ℕ) : ℤ) + 1 = i := by omega
      simpa only [hj, hc] using decodeReduced_nat m y hp (t - 1) (i - 1).toNat

theorem forwardBracket_decodeReduced (m : ℕ) (y : BaileyKeating.Grid)
    (hp : ∀ r c, ¬BaileyKeating.FreeCell (2 * m) r c → y r c = 0)
    (t : ℕ) (ht : 1 ≤ t) :
    forwardBracket m (decodeReduced m y) t = BaileyKeating.weight y t := by
  have h₁ := rowSum_decodeReduced m y hp (2 * t)
  have h₂ := rowSum_decodeReduced m y hp (2 * t - 1)
  have h₃ := rowSum_decodeReduced m y hp (2 * t - 2)
  have he₁ : ((2 * t : ℕ) : ℤ) = 2 * (t : ℤ) := by omega
  have he₂ : ((2 * t - 1 : ℕ) : ℤ) = 2 * (t : ℤ) - 1 := by omega
  have he₃ : ((2 * t - 2 : ℕ) : ℤ) = 2 * (t : ℤ) - 2 := by omega
  rw [he₁] at h₁
  rw [he₂] at h₂
  rw [he₃] at h₃
  unfold forwardBracket BaileyKeating.weight
  rw [h₁, h₂, h₃]

theorem reverse_rowSum_decodeReduced {m N : ℕ} {y : BaileyKeating.Grid}
    (h : BaileyKeating.ReducedPattern (2 * m) N y) (t : ℕ) (ht : t ≤ 2 * m) :
    rowSum m (decodeReduced m y) (4 * (m : ℤ) - (t : ℤ)) =
      BaileyKeating.rowSum (BaileyKeating.upperHalf (2 * m) y) t := by
  have hn := rowSum_decodeReduced m y h.padding (4 * m - t)
  have he : ((4 * m - t : ℕ) : ℤ) = 4 * (m : ℤ) - (t : ℤ) := by omega
  rw [he] at hn
  rw [hn, BaileyKeating.rowSum_upper h ht]
  congr 1
  omega

theorem reverseBracket_decodeReduced {m N : ℕ} {y : BaileyKeating.Grid}
    (h : BaileyKeating.ReducedPattern (2 * m) N y) (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    reverseBracket m (decodeReduced m y) t =
      BaileyKeating.weight (BaileyKeating.upperHalf (2 * m) y) t := by
  have h₁ := reverse_rowSum_decodeReduced h (2 * t) (by omega)
  have h₂ := reverse_rowSum_decodeReduced h (2 * t - 1) (by omega)
  have h₃ := reverse_rowSum_decodeReduced h (2 * t - 2) (by omega)
  have he₁ : 4 * (m : ℤ) - ((2 * t : ℕ) : ℤ) = 4 * m - 2 * t := by omega
  have he₂ : 4 * (m : ℤ) - ((2 * t - 1 : ℕ) : ℤ) = 4 * m - 2 * t + 1 := by omega
  have he₃ : 4 * (m : ℤ) - ((2 * t - 2 : ℕ) : ℤ) = 4 * m - 2 * t + 2 := by omega
  rw [he₁] at h₁
  rw [he₂] at h₂
  rw [he₃] at h₃
  unfold reverseBracket BaileyKeating.weight
  rw [h₁, h₂, h₃]

theorem sum_Icc_eq_sum_range (f : ℕ → ℤ) (a q : ℕ) :
    (∑ j ∈ Icc (a + 1) (a + q), f j) = ∑ t ∈ range q, f (a + t + 1) := by
  apply sum_bij (fun j _ => j - a - 1)
  · intro j hj
    simp only [mem_Icc, mem_range] at hj ⊢
    omega
  · intro j hj j' hj' heq
    simp only [mem_Icc] at hj hj'
    omega
  · intro t ht
    refine ⟨a + t + 1, ?_, by omega⟩
    simp only [mem_Icc, mem_range] at ht ⊢
    omega
  · intro j hj
    simp only [mem_Icc] at hj
    congr 1
    omega

theorem forwardBlock_decodeReduced (m : ℕ) (y : BaileyKeating.Grid)
    (hp : ∀ r c, ¬BaileyKeating.FreeCell (2 * m) r c → y r c = 0) (a q : ℕ) :
    (∑ j ∈ Icc (a + 1) (a + q), forwardBracket m (decodeReduced m y) j) =
      BaileyKeating.block y a q := by
  rw [sum_Icc_eq_sum_range]
  unfold BaileyKeating.block
  apply sum_congr rfl
  intro t ht
  exact forwardBracket_decodeReduced m y hp (a + t + 1) (by omega)

theorem reverseBlock_decodeReduced {m N : ℕ} {y : BaileyKeating.Grid}
    (h : BaileyKeating.ReducedPattern (2 * m) N y) (a q : ℕ) (ha : a + q ≤ m) :
    (∑ j ∈ Icc (a + 1) (a + q), reverseBracket m (decodeReduced m y) j) =
      BaileyKeating.block (BaileyKeating.upperHalf (2 * m) y) a q := by
  rw [sum_Icc_eq_sum_range]
  unfold BaileyKeating.block
  apply sum_congr rfl
  intro t ht
  exact reverseBracket_decodeReduced h (a + t + 1) (by omega) (by have := mem_range.mp ht; omega)

private theorem block_indices (i q : ℕ) (hi : 1 ≤ i) :
    (2 * i - 1) * q = (2 * i - 2) * q + q ∧
      2 * i * q = (2 * i - 1) * q + q := by
  have h₁ : 2 * i - 1 = (2 * i - 2) + 1 := by omega
  have h₂ : 2 * i = (2 * i - 1) + 1 := by omega
  constructor
  · calc
      _ = ((2 * i - 2) + 1) * q := congrArg (fun n => n * q) h₁
      _ = _ := by ring
  · calc
      _ = ((2 * i - 1) + 1) * q := congrArg (fun n => n * q) h₂
      _ = _ := by ring

theorem forwardEquation_decodeReduced (m : ℕ) (y : BaileyKeating.Grid)
    (hp : ∀ r c, ¬BaileyKeating.FreeCell (2 * m) r c → y r c = 0)
    (i q : ℕ) (hi : 1 ≤ i) :
    ((∑ j ∈ Icc ((2*i-2)*q+1) ((2*i-1)*q), forwardBracket m (decodeReduced m y) j) =
      ∑ j ∈ Icc ((2*i-1)*q+1) (2*i*q), forwardBracket m (decodeReduced m y) j) ↔
      BaileyKeating.Equation y q (i - 1) := by
  have hs := block_indices i q hi
  have hL : (∑ j ∈ Icc ((2*i-2)*q+1) ((2*i-1)*q), forwardBracket m (decodeReduced m y) j) =
      BaileyKeating.block y ((2*i-2)*q) q := by
    rw [hs.1]
    exact forwardBlock_decodeReduced m y hp _ _
  have hR : (∑ j ∈ Icc ((2*i-1)*q+1) (2*i*q), forwardBracket m (decodeReduced m y) j) =
      BaileyKeating.block y ((2*i-1)*q) q := by
    rw [hs.2]
    exact forwardBlock_decodeReduced m y hp _ _
  have ha : (2*i-2)*q = 2*(i-1)*q := by congr 1; omega
  have hb : (2*i-1)*q = (2*(i-1)+1)*q := by congr 1; omega
  unfold BaileyKeating.Equation
  rw [hL, hR, ha, hb]

theorem reverseEquation_decodeReduced {m N : ℕ} {y : BaileyKeating.Grid}
    (h : BaileyKeating.ReducedPattern (2 * m) N y) (i q : ℕ) (hi : 1 ≤ i)
    (hmax : 2*i*q ≤ m) :
    ((∑ j ∈ Icc ((2*i-2)*q+1) ((2*i-1)*q), reverseBracket m (decodeReduced m y) j) =
      ∑ j ∈ Icc ((2*i-1)*q+1) (2*i*q), reverseBracket m (decodeReduced m y) j) ↔
      BaileyKeating.Equation (BaileyKeating.upperHalf (2*m) y) q (i - 1) := by
  have hs := block_indices i q hi
  have hL : (∑ j ∈ Icc ((2*i-2)*q+1) ((2*i-1)*q), reverseBracket m (decodeReduced m y) j) =
      BaileyKeating.block (BaileyKeating.upperHalf (2*m) y) ((2*i-2)*q) q := by
    rw [hs.1]
    exact reverseBlock_decodeReduced h _ _ (by omega)
  have hR : (∑ j ∈ Icc ((2*i-1)*q+1) (2*i*q), reverseBracket m (decodeReduced m y) j) =
      BaileyKeating.block (BaileyKeating.upperHalf (2*m) y) ((2*i-1)*q) q := by
    rw [hs.2]
    exact reverseBlock_decodeReduced h _ _ (by omega)
  have ha : (2*i-2)*q = 2*(i-1)*q := by congr 1; omega
  have hb : (2*i-1)*q = (2*(i-1)+1)*q := by congr 1; omega
  unfold BaileyKeating.Equation
  rw [hL, hR, ha, hb]

theorem centralEquation_decodeReduced {k q N : ℕ} {y : BaileyKeating.Grid}
    (hk : 0 < k) (h : BaileyKeating.ReducedPattern (2 * (k*q)) N y) :
    ((∑ j ∈ Icc ((k-1)*q+1) (k*q), forwardBracket (k*q) (decodeReduced (k*q) y) j) =
      ∑ j ∈ Icc ((k-1)*q+1) (k*q), reverseBracket (k*q) (decodeReduced (k*q) y) j) ↔
      BaileyKeating.block y ((k-1)*q) q =
        BaileyKeating.block (BaileyKeating.upperHalf (2*(k*q)) y) ((k-1)*q) q := by
  have he : k*q = (k-1)*q+q := by
    calc
      _ = ((k-1)+1)*q := by rw [Nat.sub_add_cancel hk]
      _ = _ := by ring
  have hL : (∑ j ∈ Icc ((k-1)*q+1) (k*q), forwardBracket (k*q) (decodeReduced (k*q) y) j) =
      BaileyKeating.block y ((k-1)*q) q := by
    simpa only [← he] using forwardBlock_decodeReduced (k*q) y h.padding ((k-1)*q) q
  have hR : (∑ j ∈ Icc ((k-1)*q+1) (k*q), reverseBracket (k*q) (decodeReduced (k*q) y) j) =
      BaileyKeating.block (BaileyKeating.upperHalf (2*(k*q)) y) ((k-1)*q) q := by
    have hbound : (k-1)*q+q ≤ k*q := by rw [← he]
    simpa only [← he] using reverseBlock_decodeReduced h ((k-1)*q) q hbound
  rw [hL, hR]

theorem balanced_decodeReduced_iff_split {k q N : ℕ} {y : BaileyKeating.Grid}
    (hk : 0 < k) (h : BaileyKeating.ReducedPattern (2 * (k*q)) N y) :
    Balanced k q (decodeReduced (k*q) y) ↔
      BaileyKeating.Balanced (k/2) q y ∧
        BaileyKeating.Balanced (k/2) q (BaileyKeating.upperHalf (2*(k*q)) y) ∧
          (Odd k → BaileyKeating.block y ((k-1)*q) q =
            BaileyKeating.block (BaileyKeating.upperHalf (2*(k*q)) y) ((k-1)*q) q) := by
  constructor
  · rintro ⟨hf, hr, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hh := hf (i+1) (by omega) (by omega)
      simpa only [Nat.add_sub_cancel, BaileyKeating.Equation] using
        (forwardEquation_decodeReduced (k*q) y h.padding (i+1) q (by omega)).1 hh
    · intro i hi
      have hh := hr (i+1) (by omega) (by omega)
      have hmax : 2*(i+1)*q ≤ k*q := Nat.mul_le_mul_right q (by omega)
      simpa only [Nat.add_sub_cancel, BaileyKeating.Equation] using
        (reverseEquation_decodeReduced h (i+1) q (by omega) hmax).1 hh
    · intro hodd
      exact (centralEquation_decodeReduced hk h).1 (hc hodd)
  · rintro ⟨hf, hr, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi hik
      exact (forwardEquation_decodeReduced (k*q) y h.padding i q hi).2 (hf (i-1) (by omega))
    · intro i hi hik
      have hmax : 2*i*q ≤ k*q := Nat.mul_le_mul_right q (by omega)
      exact (reverseEquation_decodeReduced h i q hi hmax).2 (hr (i-1) (by omega))
    · intro hodd
      exact (centralEquation_decodeReduced hk h).2 (hc hodd)

/-- The complete native constraints are exactly the port's proved printed even/odd constraints. -/
theorem balanced_decodeReduced_iff {k q N : ℕ} {y : BaileyKeating.Grid}
    (hk : 0 < k) (h : BaileyKeating.ReducedPattern (2 * (k*q)) N y) :
    Balanced k q (decodeReduced (k*q) y) ↔ BaileyKeating.Balanced k q y := by
  rw [balanced_decodeReduced_iff_split hk h, BaileyKeating.balanced_printed_iff h]
  by_cases heven : k % 2 = 0
  · rw [ite_eq_left heven]
    have heq : k = 2*(k/2) := by omega
    have hnotodd : ¬Odd k := by rintro ⟨n, hn⟩; omega
    simp only [hnotodd, false_implies, and_true]
    unfold BaileyKeating.PrintedEven
    rw [← heq]
  · rw [ite_eq_right heven]
    have heq : k = 2*(k/2)+1 := by omega
    have hodd : Odd k := ⟨k/2, by omega⟩
    simp only [hodd, true_implies]
    unfold BaileyKeating.PrintedOdd
    have hcentral : (k-1)*q = 2*(k/2)*q := by congr 1; omega
    rw [← heq, hcentral]

def weakPatternBalancedReducedEquiv (N k q : ℕ) (hk : 0 < k) :
    WeakPattern N k q ≃ {y : BaileyKeating.Grid //
      BaileyKeating.ReducedPattern (2*(k*q)) N y ∧ BaileyKeating.Balanced k q y} :=
  (weakPatternReducedEquiv N k q).trans
    (Equiv.subtypeEquivRight (fun y => by
      constructor
      · rintro ⟨hy, hb⟩
        exact ⟨hy, (balanced_decodeReduced_iff hk hy).1 hb⟩
      · rintro ⟨hy, hb⟩
        exact ⟨hy, (balanced_decodeReduced_iff hk hy).2 hb⟩))

theorem weakPattern_balancedReduced_count (N k q : ℕ) (hk : 0 < k) :
    Nat.card (WeakPattern N k q) = Nat.card {y : BaileyKeating.Grid //
      BaileyKeating.ReducedPattern (2*(k*q)) N y ∧ BaileyKeating.Balanced k q y} :=
  Nat.card_congr (weakPatternBalancedReducedEquiv N k q hk)

end EhrhartPoly.Symplectic
