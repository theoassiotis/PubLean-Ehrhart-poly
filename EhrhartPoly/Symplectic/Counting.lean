import EhrhartPoly.Symplectic.PatternsAndShift

/-! Finite counts of the complete symplectic source-pattern model. These results
use its defining inequalities and constraints, and assert no analytic moment identity. -/
set_option autoImplicit false
namespace EhrhartPoly.Symplectic

/-- The all-zero array satisfies every weak source condition. -/
def zeroPattern (N k q : ℕ) : WeakPattern N k q where
  val := fun _ _ => 0
  outside _ _ _ := rfl
  bounds _ _ _ := by simp [patternLE]
  forward := by simp [HalfInterlaces, patternLE]
  reverse := by simp [HalfInterlaces, patternLE, mirrorData]
  balance := by simp [Balanced, forwardBracket, reverseBracket, rowSum]

/-- Every natural height has a nonempty weak source-pattern set. -/
theorem weak_card_pos (N k q : ℕ) : 0 < Nat.card (WeakPattern N k q) := by
  let : Nonempty (WeakPattern N k q) := ⟨zeroPattern N k q⟩
  exact Nat.card_pos

/-- Zero weak height forces every coordinate to vanish. -/
theorem weak_zero_val (k q : ℕ) (p : WeakPattern 0 k q) (j i : ℤ) : p.val j i = 0 := by
  by_cases hc : PatternCell (k*q) j i
  · have hb := p.bounds j i hc
    simp only [patternLE, Bool.false_eq_true, ite_false, Nat.cast_zero] at hb
    omega
  · exact p.outside j i hc

/-- There is exactly one complete weak source pattern at height zero. -/
theorem weak_card_zero (k q : ℕ) : Nat.card (WeakPattern 0 k q) = 1 := by
  let : Nonempty (WeakPattern 0 k q) := ⟨zeroPattern 0 k q⟩
  let : Subsingleton (WeakPattern 0 k q) := ⟨by
    intro p r
    apply SourcePattern.ext
    funext j i
    rw [weak_zero_val k q p, weak_zero_val k q r]⟩
  exact Nat.card_unique

/-- Strict source patterns exist exactly at and above the corrected shift threshold. -/
theorem strict_card_pos_iff (N k q : ℕ) (hm : 0 < k*q) :
    0 < Nat.card (StrictPattern N k q) ↔ 2*(k*q)+1 ≤ N := by
  constructor
  · intro hp
    by_contra hN
    have hzero := strictPattern_card_zero N k q hm (by omega)
    omega
  · intro hN
    let M := N-(2*(k*q)+1)
    have he : M+2*(k*q)+1 = N := by dsimp [M]; omega
    have hp := weak_card_pos M k q
    rw [pattern_shift_card M k q, he] at hp
    exact hp

/-- The corrected shift height contains exactly the shifted zero pattern. -/
theorem strict_card_threshold (k q : ℕ) :
    Nat.card (StrictPattern (2*(k*q)+1) k q) = 1 := by
  have h := pattern_shift_card 0 k q
  simpa only [zero_add, weak_card_zero] using h.symm

end EhrhartPoly.Symplectic
