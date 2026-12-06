import EhrhartPoly.SpPort.ArrayBalanceLinear

/-! # Exact row effects of a single source coordinate -/

noncomputable section
namespace BaileyKeating
open Finset
variable {R : Type*} [CommRing R]

def arraySingle (r j : ℕ) (z : R) : RingGrid R :=
  fun a b => if a=r ∧ b=j then z else 0

theorem arrayRow_single (r j t : ℕ) (z : R) :
    arrayRow (arraySingle r j z) t = if t=r+1 ∧ j<(t+1)/2 then z else 0 := by
  by_cases ht : t=0
  · subst t
    simp [arrayRow_zero]
  · by_cases he : t=r+1
    · subst t
      simp [arrayRow, arraySingle]
    · have hr : t-1 ≠ r := by omega
      simp [arrayRow, arraySingle, hr, he]

theorem arrayEven_single_boundary (p c j : ℕ) (hp : 0 < p) (hc : c < 2*p) (z : R) :
    arrayEven (arraySingle (4*p-1) c z) j = if j=2*p then z else 0 := by
  rw [arrayEven, arrayRow_single]
  by_cases hj : j=2*p
  · subst j
    have he : 2*(2*p)=4*p-1+1 := by omega
    have hw : c < (2*(2*p)+1)/2 := by omega
    rw [if_pos ⟨he, hw⟩, if_pos rfl]
  · rw [if_neg hj, if_neg (by intro h; omega)]

theorem arrayOdd_single_boundary (p c j : ℕ) (hp : 0 < p) (z : R) :
    arrayOdd (arraySingle (4*p-1) c z) j = 0 := by
  rw [arrayOdd, arrayRow_single, if_neg]
  intro h
  omega

theorem arrayEven_single_final (p j : ℕ) (hp : 0 < p) (z : R) :
    arrayEven (arraySingle (4*p-2) 0 z) j = 0 := by
  rw [arrayEven, arrayRow_single, if_neg]
  intro h
  omega

theorem arrayOdd_single_final (p j : ℕ) (hp : 0 < p) (z : R) :
    arrayOdd (arraySingle (4*p-2) 0 z) j = if j=2*p then z else 0 := by
  rw [arrayOdd, arrayRow_single]
  by_cases hj : j=2*p
  · subst j
    have he : 2*(2*p)-1=4*p-2+1 := by omega
    have hw : 0 < (2*(2*p)-1+1)/2 := by omega
    rw [if_pos ⟨he, hw⟩, if_pos rfl]
  · rw [if_neg hj, if_neg (by intro h; omega)]

theorem interior_ne_multiple (β a n t : ℕ) (hβ : 0 < β) (ht : t < β-1) :
    a*β+t+1 ≠ n*β := by
  by_cases hn : n ≤ a
  · have h := Nat.mul_le_mul_right β hn
    omega
  · have h := Nat.mul_le_mul_right β (show a+1 ≤ n by omega)
    rw [Nat.add_mul] at h
    omega

end BaileyKeating
