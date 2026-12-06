import EhrhartPoly.SpPort.RealReducedRegion

/-!
# Continuous correspondence with Definition 4.1(4)

The paper presents constraints in lower/reflected-upper pairs and a middle
equation for odd `k`. Here we justify the uniform encoding in `RealBalanced`.
-/

namespace BaileyKeating

open Finset

@[simp] theorem realRowSum_zero (x : RealGrid) : realRowSum x 0 = 0 := by
  simp only [realRowSum, Nat.zero_sub, Nat.reduceAdd, Nat.reduceDiv, Finset.range_zero,
    Finset.sum_empty]

/-- The upper half of the reduced diamond, in the paper's reflected order. -/
def realUpperHalf (m : ℕ) (y : RealGrid) : RealGrid := fun r j =>
  if r < m then y (mirror m r) j else 0

theorem realRowSum_upper {m : ℕ} {L : ℝ} {y : RealGrid} (h : RealReducedPattern m L y)
    {t : ℕ} (ht : t ≤ m) :
    realRowSum (realUpperHalf m y) t = realRowSum y (2 * m - t) := by
  by_cases hz : t = 0
  · subst t
    rw [realRowSum_zero]
    symm
    apply sum_eq_zero
    intro j _
    have hc : ¬ FreeCell m (2 * m - 0 - 1) j := by unfold FreeCell; omega
    simp only [h.padding _ _ hc]
  · have hr : t - 1 < m := by omega
    have hm : mirror m (t - 1) = 2 * m - t - 1 := by unfold mirror; omega
    unfold realRowSum
    simp only [realUpperHalf, if_pos hr, hm]
    apply sum_subset (range_mono (by omega))
    intro j hj hjn
    have hj' := mem_range.mp hj
    have hjn' : (t + 1) / 2 ≤ j := by simpa only [mem_range, not_lt] using hjn
    have hc : ¬ FreeCell m (2 * m - t - 1) j := by unfold FreeCell; omega
    simp only [h.padding _ _ hc]

theorem realWeight_upper {m : ℕ} {L : ℝ} {y : RealGrid} (h : RealReducedPattern m L y)
    {j : ℕ} (hj : 1 ≤ j) (hb : 2 * j ≤ m) :
    realWeight (realUpperHalf m y) j = realWeight y (m + 1 - j) := by
  unfold realWeight
  rw [realRowSum_upper h hb, realRowSum_upper h (by omega), realRowSum_upper h (by omega)]
  have e₁ : 2 * m - 2 * j = 2 * (m + 1 - j) - 2 := by omega
  have e₂ : 2 * m - (2 * j - 1) = 2 * (m + 1 - j) - 1 := by omega
  have e₃ : 2 * m - (2 * j - 2) = 2 * (m + 1 - j) := by omega
  rw [e₁, e₂, e₃]
  ring

theorem realBlock_upper {m : ℕ} {L : ℝ} {y : RealGrid} (h : RealReducedPattern m L y)
    {a β : ℕ} (hb : 2 * (a + β) ≤ m) :
    realBlock (realUpperHalf m y) a β = realBlock y (m - (a + β)) β := by
  unfold realBlock
  rw [← sum_range_reflect (fun t => realWeight y (m - (a + β) + t + 1)) β]
  apply sum_congr rfl
  intro t ht
  have ht' := mem_range.mp ht
  rw [realWeight_upper h (by omega) (by omega)]
  congr 1
  omega

def RealEquation (x : RealGrid) (β i : ℕ) : Prop :=
  realBlock x (2 * i * β) β = realBlock x ((2 * i + 1) * β) β

/-- Reflection reverses a pair of adjacent realWeight blocks and swaps its sides. -/
theorem realEquation_upper {k β i e : ℕ} {L : ℝ} {y : RealGrid}
    (h : RealReducedPattern (2 * (k * β)) L y)
    (he : i + e + 1 = k) (hi : 2 * i + 2 ≤ k) :
    RealEquation (realUpperHalf (2 * (k * β)) y) β i ↔ RealEquation y β e := by
  have hb : 2 * (((2 * i + 1) * β) + β) ≤ 2 * (k * β) := by
    have hh := Nat.mul_le_mul_right β hi
    simp only [Nat.add_mul, Nat.mul_assoc] at *
    omega
  have ha : 2 * (2 * i * β + β) ≤ 2 * (k * β) := by
    simp only [Nat.add_mul] at hb
    omega
  have he' := congrArg (fun n : ℕ => n * β) he
  simp only [Nat.add_mul] at he'
  have e₁ : 2 * (k * β) - (2 * i * β + β) = (2 * e + 1) * β := by
    simp only [Nat.add_mul, Nat.mul_assoc] at *
    omega
  have e₂ : 2 * (k * β) - ((2 * i + 1) * β + β) = 2 * e * β := by
    simp only [Nat.add_mul, Nat.mul_assoc] at *
    omega
  unfold RealEquation
  rw [realBlock_upper h ha, realBlock_upper h hb, e₁, e₂]
  exact eq_comm

/-- The paired constraints (16), (17) when `k = 2n`. -/
def RealPrintedEven (n β : ℕ) (y : RealGrid) : Prop :=
  RealBalanced n β y ∧ RealBalanced n β (realUpperHalf (2 * ((2 * n) * β)) y)

/-- The paired constraints and central equation (18) when `k = 2n+1`. -/
def RealPrintedOdd (n β : ℕ) (y : RealGrid) : Prop :=
  RealBalanced n β y ∧ RealBalanced n β (realUpperHalf (2 * ((2 * n + 1) * β)) y) ∧
    realBlock y (2 * n * β) β = realBlock (realUpperHalf (2 * ((2 * n + 1) * β)) y) (2 * n * β) β

theorem realBalanced_even_iff {n β : ℕ} {L : ℝ} {y : RealGrid}
    (h : RealReducedPattern (2 * ((2 * n) * β)) L y) :
    RealBalanced (2 * n) β y ↔ RealPrintedEven n β y := by
  constructor
  · intro hy
    constructor
    · intro i hi
      exact hy i (by omega)
    · intro i hi
      exact (realEquation_upper h (e := 2 * n - 1 - i) (by omega) (by omega)).mpr
        (hy _ (by omega))
  · rintro ⟨hl, hu⟩ i hi
    by_cases hil : i < n
    · exact hl i hil
    · exact (realEquation_upper h (i := 2 * n - 1 - i) (e := i) (by omega) (by omega)).mp
        (hu _ (by omega))

theorem realBalanced_odd_iff {n β : ℕ} {L : ℝ} {y : RealGrid}
    (h : RealReducedPattern (2 * ((2 * n + 1) * β)) L y) :
    RealBalanced (2 * n + 1) β y ↔ RealPrintedOdd n β y := by
  have hm : 2 * (2 * n * β + β) ≤ 2 * ((2 * n + 1) * β) := by
    simp only [Nat.add_mul]
    omega
  have he : 2 * ((2 * n + 1) * β) - (2 * n * β + β) = (2 * n + 1) * β := by
    simp only [Nat.add_mul]
    omega
  have hc : realBlock (realUpperHalf (2 * ((2 * n + 1) * β)) y) (2 * n * β) β =
      realBlock y ((2 * n + 1) * β) β := by rw [realBlock_upper h hm, he]
  constructor
  · intro hy
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      exact hy i (by omega)
    · intro i hi
      exact (realEquation_upper h (e := 2 * n - i) (by omega) (by omega)).mpr
        (hy _ (by omega))
    · rw [hc]
      exact hy n (by omega)
  · rintro ⟨hl, hu, hc'⟩ i hi
    by_cases hil : i < n
    · exact hl i hil
    · by_cases hie : i = n
      · subst i
        rw [hc] at hc'
        exact hc'
      · exact (realEquation_upper h (i := 2 * n - i) (e := i) (by omega) (by omega)).mp
          (hu _ (by omega))

/-- Definition 4.1(4) in its printed parity-dependent presentation. -/
theorem realBalanced_printed_iff {k β : ℕ} {L : ℝ} {y : RealGrid}
    (h : RealReducedPattern (2 * (k * β)) L y) :
    RealBalanced k β y ↔
      if k % 2 = 0 then RealPrintedEven (k / 2) β y else RealPrintedOdd (k / 2) β y := by
  by_cases hk : k % 2 = 0
  · rw [if_pos hk]
    have he : k = 2 * (k / 2) := by omega
    have h' : RealReducedPattern (2 * ((2 * (k / 2)) * β)) L y := by rw [← he]; exact h
    conv_lhs => rw [he]
    exact realBalanced_even_iff h'
  · rw [if_neg hk]
    have he : k = 2 * (k / 2) + 1 := by omega
    have h' : RealReducedPattern (2 * ((2 * (k / 2) + 1) * β)) L y := by rw [← he]; exact h
    conv_lhs => rw [he]
    exact realBalanced_odd_iff h'

/-- Agreement of the continuous region with the printed parity-dependent constraints. -/
theorem realReducedRegion_printed_iff (k β : ℕ) (L : ℝ) (v : CellVector (2*(k*β)) ℝ) :
    v ∈ realReducedRegion k β L ↔ RealReducedPattern (2*(k*β)) L (extendCellVector v) ∧
      if k % 2 = 0 then RealPrintedEven (k/2) β (extendCellVector v)
        else RealPrintedOdd (k/2) β (extendCellVector v) := by
  exact and_congr_right (fun h => realBalanced_printed_iff h)

end BaileyKeating
