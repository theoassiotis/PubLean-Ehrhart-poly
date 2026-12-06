import EhrhartPoly.SpPort.ArraySingleRows

/-! # Integral triangular coefficients of the paper's determined coordinates -/

noncomputable section
namespace BaileyKeating
open Finset
variable {R : Type*} [CommRing R]

theorem arrayHalfBalance_boundary_single (β n c i : ℕ) (hβ : 0 < β) (hn : 0 < n)
    (hc : c < 2*(n*β)) (z : R) :
    arrayHalfBalance (arraySingle (4*(n*β)-1) c z) β i = 0 := by
  have hp := Nat.mul_pos hn hβ
  have he (a : ℕ) : (∑ t ∈ range (β-1),
      arrayEven (arraySingle (4*(n*β)-1) c z) (a*β+t+1)) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [arrayEven_single_boundary _ _ _ hp hc, if_neg]
    rw [show 2*(n*β) = (2*n)*β by ring]
    exact interior_ne_multiple β a (2*n) t hβ (Finset.mem_range.mp ht)
  simp only [arrayHalfBalance, he, arrayOdd_single_boundary _ _ _ hp, sum_const_zero,
    sub_self, add_zero]

theorem arrayBalance_boundary_single (β n c i : ℕ) (hβ : 0 < β) (hn : 0 < n)
    (hc : c < 2*(n*β)) (z : R) :
    arrayBalance (arraySingle (4*(n*β)-1) c z) β i =
      (if i=n then z else 0)-(if i+1=n then z else 0) := by
  have hp := Nat.mul_pos hn hβ
  have he (a : ℕ) : 2*a*β = 2*(n*β) ↔ a=n := by
    constructor
    · intro h
      have hm : a*β=n*β := by nlinarith
      exact Nat.eq_of_mul_eq_mul_right hβ hm
    · intro h; subst a; ring
  rw [arrayBalance_endpoints _ β i hβ, arrayHalfBalance_boundary_single _ _ _ _ hβ hn hc,
    mul_zero, add_zero, arrayEven_single_boundary _ _ _ hp hc,
    arrayEven_single_boundary _ _ _ hp hc]
  simp only [he]

theorem arrayTotalBalance_boundary_single (k β n c : ℕ) (hβ : 0 < β) (hn : 0 < n)
    (hc : c < 2*(n*β)) (z : R) :
    arrayTotalBalance (arraySingle (4*(n*β)-1) c z) k β = 0 := by
  simp only [arrayTotalBalance, arrayHalfBalance_boundary_single _ _ _ _ hβ hn hc,
    Finset.sum_const_zero]

theorem left_block_ne_final (k β i t : ℕ) (_hβ : 0 < β) (hi : i<k) (ht : t<β) :
    2*i*β+t+1 ≠ 2*(k*β) := by
  have h := Nat.mul_le_mul_right β (show 2*i+2 ≤ 2*k by omega)
  simp only [Nat.add_mul, Nat.mul_assoc] at h ⊢
  omega

theorem right_block_hits_final (k β i t : ℕ) (hβ : 0 < β) (hi : i<k) (ht : t<β) :
    (2*i+1)*β+t+1 = 2*(k*β) ↔ i+1=k ∧ t+1=β := by
  constructor
  · intro he
    have hik : i+1=k := by
      by_contra hh
      have h := Nat.mul_le_mul_right β (show 2*i+4 ≤ 2*k by omega)
      simp only [Nat.add_mul, Nat.mul_assoc] at h he
      omega
    refine ⟨hik, ?_⟩
    rw [← hik] at he
    simp only [Nat.add_mul, Nat.mul_assoc] at he
    omega
  · rintro ⟨hik, htβ⟩
    rw [← hik]
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega

theorem arrayHalfBalance_final_single (k β i : ℕ) (hk : 0 < k) (hβ : 0 < β)
    (hi : i<k) (z : R) :
    arrayHalfBalance (arraySingle (4*(k*β)-2) 0 z) β i = if i+1=k then z else 0 := by
  have hp := Nat.mul_pos hk hβ
  have hl : (∑ t ∈ range β,
      arrayOdd (arraySingle (4*(k*β)-2) 0 z) (2*i*β+t+1)) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [arrayOdd_single_final _ _ hp, if_neg (left_block_ne_final k β i t hβ hi (Finset.mem_range.mp ht))]
  have hr : (∑ t ∈ range β,
      arrayOdd (arraySingle (4*(k*β)-2) 0 z) ((2*i+1)*β+t+1)) = if i+1=k then z else 0 := by
    by_cases hik : i+1=k
    · rw [if_pos hik]
      trans arrayOdd (arraySingle (4*(k*β)-2) 0 z) ((2*i+1)*β+(β-1)+1)
      · apply Finset.sum_eq_single (β-1)
        · intro t ht hne
          rw [arrayOdd_single_final _ _ hp, if_neg]
          intro he
          have h := ((right_block_hits_final k β i t hβ hi (Finset.mem_range.mp ht)).mp he).2
          omega
        · intro h
          exact False.elim (h (Finset.mem_range.mpr (by omega)))
      · rw [arrayOdd_single_final _ _ hp, if_pos]
        exact (right_block_hits_final k β i (β-1) hβ hi (by omega)).mpr ⟨hik, by omega⟩

    · rw [if_neg hik]
      apply Finset.sum_eq_zero
      intro t ht
      rw [arrayOdd_single_final _ _ hp, if_neg]
      intro he
      exact hik (((right_block_hits_final k β i t hβ hi (Finset.mem_range.mp ht)).mp he).1)
  simp only [arrayHalfBalance, arrayEven_single_final _ _ hp, sum_const_zero,
    hl, hr, sub_self, zero_add]

theorem arrayBalance_final_single (k β i : ℕ) (hk : 0 < k) (hβ : 0 < β)
    (hi : i<k) (z : R) :
    arrayBalance (arraySingle (4*(k*β)-2) 0 z) β i = 2*(if i+1=k then z else 0) := by
  rw [arrayBalance_endpoints _ β i hβ, arrayHalfBalance_final_single _ _ _ hk hβ hi]
  simp only [arrayEven_single_final _ _ (Nat.mul_pos hk hβ), sub_self, zero_add]

theorem arrayTotalBalance_final_single (k β : ℕ) (hk : 0 < k) (hβ : 0 < β) (z : R) :
    arrayTotalBalance (arraySingle (4*(k*β)-2) 0 z) k β = z := by
  unfold arrayTotalBalance
  calc
    _ = ∑ i ∈ range k, if i+1=k then z else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      exact arrayHalfBalance_final_single k β i hk hβ (Finset.mem_range.mp hi) z
    _ = z := by
      trans (if k-1+1=k then z else 0)
      · apply Finset.sum_eq_single (k-1)
        · intro i hi hne
          rw [if_neg (by omega)]
        · intro h
          exact False.elim (h (Finset.mem_range.mpr (by omega)))
      · rw [if_pos (by omega)]

end BaileyKeating
