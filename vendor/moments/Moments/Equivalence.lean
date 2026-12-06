import Mathlib.Tactic.LinearCombination
import Moments.Sums
namespace Moments

theorem constraints_forward (N k β : ℕ) (p : GT N k β) :
    ∀ l : ℕ, 1 ≤ l → l ≤ k/2 →
      northwest (extract (k*β) p.val.val) (2*l*β) = (l*β*N : ℕ) ∧
      southeast (k*β) (extract (k*β) p.val.val) (2*l*β) = (l*β*N : ℕ) := by
  intro l hl hlk
  have hl2 : 2*l ≤ k := by omega
  have hlk' : l ≤ k := by omega
  have hkl : 1 ≤ k-l := by omega
  have hklk : k-l ≤ k := by omega
  have hz : (0:ℤ) ≤ N := by positivity
  have ht : (0:ℤ) ≤ 2*(l:ℤ)*β := by positivity
  have htm : 2*(l:ℤ)*β ≤ (k:ℤ)*β := by
    have : 2*(l:ℤ) ≤ k := by exact_mod_cast hl2
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hlo := p.val.lower_sum hz ht htm
  have hup := p.val.upper_sum hz ht htm
  have h1 := p.property l hl hlk'
  have h2 := p.property (k-l) hkl hklk
  push_cast at h1 h2 ⊢
  rw [Nat.cast_sub hlk'] at h2
  have he : 2*((k:ℤ)-l)*β = 2*((k:ℤ)*β)-2*l*β := by ring
  rw [he] at h2
  constructor
  · linear_combination h2-hup
  · linear_combination h1-hlo

theorem constraints_backward (N k β : ℕ) (x : Arrays N k β) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k →
      rowSum (restore (k*β) N x.val.val) (2*j*β) = (N*j*β : ℕ) := by
  intro j hj hjk
  have hN : (0:ℤ) ≤ N := by positivity
  have hb : (0:ℤ) ≤ β := by positivity
  by_cases hj2 : 2*j ≤ k
  · have hjhalf : j ≤ k/2 := by omega
    have ht : (0:ℤ) ≤ 2*(j:ℤ)*β := by positivity
    have htm : 2*(j:ℤ)*β ≤ (k:ℤ)*β := by
      have : 2*(j:ℤ) ≤ k := by exact_mod_cast hj2
      exact mul_le_mul_of_nonneg_right this hb
    have he := restore_lower_sum x.val ht htm
    have hs := (x.property j hj hjhalf).2
    push_cast at hs ⊢
    linear_combination he+hs
  · by_cases he : j = k
    · subst j
      have hm : (0:ℤ) ≤ (k:ℤ)*β := by positivity
      have h := restore_upper_sum (t := 0) x.val (by omega) hm
      simp only [sub_zero, northwest, Finset.Icc_eq_empty_of_lt (by omega : (0:ℤ) < 1),
        Finset.sum_empty, add_zero] at h
      push_cast
      have hr : 2*(k:ℤ)*β = 2*((k:ℤ)*β) := by ring
      rw [hr, h]
      ring
    · have hl : 1 ≤ k-j := by omega
      have hlh : k-j ≤ k/2 := by omega
      have hlj : k-j ≤ k := by omega
      have ht : (0:ℤ) ≤ 2*((k-j:ℕ):ℤ)*β := by positivity
      have htm : 2*((k-j:ℕ):ℤ)*β ≤ (k:ℤ)*β := by
        have : 2*((k-j:ℕ):ℤ) ≤ k := by exact_mod_cast (show 2*(k-j) ≤ k by omega)
        exact mul_le_mul_of_nonneg_right this hb
      have h := restore_upper_sum x.val ht htm
      have hs := (x.property (k-j) hl hlh).1
      push_cast at hs ⊢
      rw [Nat.cast_sub hjk] at h
      rw [Nat.cast_sub hjk] at hs
      have hr : 2*((k:ℤ)*β)-2*((k:ℤ)-j)*β = 2*j*β := by ring
      rw [hr] at h
      linear_combination h+hs

/-- The §2.3 bijection, for arbitrary k, β and N (hence in particular positive k, β). -/
def gtArrayEquiv (N k β : ℕ) : GT N k β ≃ Arrays N k β where
  toFun p := ⟨p.val.toBox (by positivity), constraints_forward N k β p⟩
  invFun x := ⟨x.val.toPattern (by positivity), constraints_backward N k β x⟩
  left_inv p := by
    apply Subtype.ext
    exact Pattern.ext (restore_extract p.val (by positivity))
  right_inv x := by
    apply Subtype.ext
    exact Box.ext (extract_restore x.val)

end Moments
