import EhrhartPoly.SpPort.RealReducedArrays

/-! # Integral-coefficient balance forms and their normalized total -/

noncomputable section
namespace BaileyKeating
open Finset

abbrev RingGrid (R : Type*) := ℕ → ℕ → R

variable {R : Type*} [CommRing R]

def arrayRow (x : RingGrid R) (t : ℕ) : R := ∑ j ∈ range ((t+1)/2), x (t-1) j

def arrayEven (x : RingGrid R) (j : ℕ) : R := arrayRow x (2*j)

def arrayOdd (x : RingGrid R) (j : ℕ) : R := arrayRow x (2*j-1)

def arrayWeight (x : RingGrid R) (j : ℕ) : R :=
  arrayRow x (2*j)-2*arrayRow x (2*j-1)+arrayRow x (2*j-2)

def arrayBlock (x : RingGrid R) (a β : ℕ) : R := ∑ t ∈ range β, arrayWeight x (a+t+1)

def arrayBalance (x : RingGrid R) (β i : ℕ) : R :=
  arrayBlock x (2*i*β) β-arrayBlock x ((2*i+1)*β) β

/-- The interior even-row terms and signed odd-row terms, with integral coefficients. -/
def arrayHalfBalance (x : RingGrid R) (β i : ℕ) : R :=
  (∑ t ∈ range (β-1), arrayEven x (2*i*β+t+1)) -
  (∑ t ∈ range (β-1), arrayEven x ((2*i+1)*β+t+1)) -
  (∑ t ∈ range β, arrayOdd x (2*i*β+t+1)) +
  (∑ t ∈ range β, arrayOdd x ((2*i+1)*β+t+1))

def arrayTotalBalance (x : RingGrid R) (k β : ℕ) : R :=
  ∑ i ∈ range k, arrayHalfBalance x β i

def ArrayBalanced (k β : ℕ) (x : RingGrid R) : Prop := ∀ i, i < k → arrayBalance x β i = 0

@[simp] theorem arrayRow_zero (x : RingGrid R) : arrayRow x 0 = 0 := by
  simp only [arrayRow, Nat.reduceAdd, Nat.reduceDiv, range_zero, sum_empty]

theorem arrayWeight_step (x : RingGrid R) (a t : ℕ) :
    arrayWeight x (a+t+1) = arrayEven x (a+t+1)-2*arrayOdd x (a+t+1)+arrayEven x (a+t) := by
  unfold arrayWeight arrayEven arrayOdd
  rw [show 2*(a+t+1)-2 = 2*(a+t) by omega]

theorem arrayBlock_endpoints (x : RingGrid R) (a β : ℕ) (hβ : 0 < β) :
    arrayBlock x a β = arrayEven x a + arrayEven x (a+β) +
      2 * ((∑ t ∈ range (β-1), arrayEven x (a+t+1)) -
        (∑ t ∈ range β, arrayOdd x (a+t+1))) := by
  cases β with
  | zero => omega
  | succ b =>
    simp only [arrayBlock, arrayWeight_step, Nat.succ_sub_one,
      sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_range_succ (fun t => arrayEven x (a+t+1)),
      sum_range_succ' (fun t => arrayEven x (a+t))]
    simp only [Nat.add_zero, Nat.add_assoc]
    ring

theorem arrayBalance_endpoints (x : RingGrid R) (β i : ℕ) (hβ : 0 < β) :
    arrayBalance x β i = arrayEven x (2*i*β) - arrayEven x (2*(i+1)*β) +
      2*arrayHalfBalance x β i := by
  rw [arrayBalance, arrayBlock_endpoints x _ β hβ, arrayBlock_endpoints x _ β hβ]
  rw [show 2*i*β+β = (2*i+1)*β by ring,
    show (2*i+1)*β+β = 2*(i+1)*β by ring]
  unfold arrayHalfBalance
  ring

theorem sum_arrayBalance (x : RingGrid R) (k β : ℕ) (hβ : 0 < β) :
    (∑ i ∈ range k, arrayBalance x β i) =
      -arrayEven x (2*k*β)+2*arrayTotalBalance x k β := by
  simp_rw [arrayBalance_endpoints x β _ hβ]
  rw [sum_add_distrib, ← Finset.mul_sum]
  have ht := Finset.sum_range_sub (fun i => arrayEven x (2*i*β)) k
  have he : (∑ i ∈ range k, (arrayEven x (2*i*β)-arrayEven x (2*(i+1)*β))) =
      arrayEven x 0-arrayEven x (2*k*β) := by
    simp only [Finset.sum_sub_distrib, Nat.mul_zero, Nat.zero_mul] at ht ⊢
    linear_combination -ht
  rw [he]
  simp only [arrayEven, Nat.mul_zero, arrayRow_zero, zero_sub, arrayTotalBalance]

theorem arrayEven_top_zero {m : ℕ} (x : RingGrid R)
    (hp : ∀ r j, ¬ FreeCell m r j → x r j = 0) : arrayEven x m = 0 := by
  unfold arrayEven arrayRow
  apply Finset.sum_eq_zero
  intro j _
  exact hp _ _ (by unfold FreeCell; omega)

theorem sum_arrayBalance_padded {k β : ℕ} (x : RingGrid R) (hβ : 0 < β)
    (hp : ∀ r j, ¬ FreeCell (2*(k*β)) r j → x r j = 0) :
    (∑ i ∈ range k, arrayBalance x β i) = 2*arrayTotalBalance x k β := by
  rw [sum_arrayBalance x k β hβ]
  have ht : arrayEven x (2*k*β) = 0 := by
    rw [show 2*k*β = 2*(k*β) by ring]
    exact arrayEven_top_zero x hp
  rw [ht, neg_zero, zero_add]

theorem arrayBalanced_real_iff (k β : ℕ) (x : RealGrid) :
    ArrayBalanced k β x ↔ RealBalanced k β x := by
  change (∀ i, i < k → realBlock x (2*i*β) β-realBlock x ((2*i+1)*β) β = 0) ↔ _
  simp only [RealBalanced, sub_eq_zero]

theorem arrayBalanced_normalized_iff [IsDomain R] [CharZero R] {k β : ℕ}
    (hk : 0 < k) (hβ : 0 < β) (x : RingGrid R)
    (hp : ∀ r j, ¬ FreeCell (2*(k*β)) r j → x r j = 0) :
    ArrayBalanced k β x ↔
      (∀ i, i+1 < k → arrayBalance x β i = 0) ∧ arrayTotalBalance x k β = 0 := by
  have hs := sum_arrayBalance_padded x hβ hp
  constructor
  · intro h
    refine ⟨fun i hi => h i (by omega), ?_⟩
    have hz : (∑ i ∈ range k, arrayBalance x β i) = 0 :=
      Finset.sum_eq_zero (fun i hi => h i (Finset.mem_range.mp hi))
    rw [hs] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  · rintro ⟨h, ht⟩
    have hz : (∑ i ∈ range k, arrayBalance x β i) = 0 := by rw [hs, ht, mul_zero]
    have hpz : (∑ i ∈ range (k-1), arrayBalance x β i) = 0 :=
      Finset.sum_eq_zero (fun i hi => h i (by have := Finset.mem_range.mp hi; omega))
    have hl := Finset.sum_range_succ (fun i => arrayBalance x β i) (k-1)
    rw [show k-1+1=k by omega, hz, hpz, zero_add] at hl
    intro i hi
    by_cases hh : i+1 < k
    · exact h i hh
    · have he : i=k-1 := by omega
      rw [he]
      exact hl.symm

end BaileyKeating
