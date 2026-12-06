import EhrhartPoly.Unitary.Diamond
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Int

set_option autoImplicit false

/-! Bounds and row monotonicity forced by weak interlacing in a finite diamond.
No outside-storage convention is needed. -/

namespace EhrhartPoly.Unitary

private theorem half_row_decreasing {m : ℤ} {p : Data}
    (hI : ∀ t i : ℤ, 1 ≤ t → t < m → 1 ≤ i → i ≤ t →
      p (t + 1) (i + 1) ≤ p t i ∧ p t i ≤ p (t + 1) i)
    {j i : ℤ} (hj : 1 ≤ j) (hjm : j ≤ m) (hi : 1 ≤ i) (hij : i < j) :
    p j (i + 1) ≤ p j i := by
  have h := hI (j - 1) i (by omega) (by omega) hi (by omega)
  have heq : j - 1 + 1 = j := by omega
  rw [heq] at h
  exact h.1.trans h.2

/-- Adjacent entries weakly decrease in every row of a weakly interlacing diamond. -/
theorem row_decreasing {m : ℤ} {p : Data}
    (hI : Interlaces m p (fun a b => a ≤ b)) {j i : ℤ}
    (hcell : Cell m j i) (hi : i < width m j) :
    p j (i + 1) ≤ p j i := by
  rcases hcell with ⟨hj, hjm, hi₀, hiw⟩
  by_cases hjleft : j ≤ m
  · rw [width_left hjleft] at hi
    exact half_row_decreasing hI.1 hj hjleft hi₀ hi
  · have hjright : m ≤ j := by omega
    rw [width_right hjright] at hi
    have h := hI.2 (2 * m - j - 1) i (by omega) (by omega) hi₀ (by omega)
    have heq : 2 * m - (2 * m - j - 1) - 1 = j := by omega
    rw [heq] at h
    exact h.1.trans h.2

private theorem half_envelope {m N : ℤ} {p : Data} (hm : 0 < m)
    (hI : ∀ t i : ℤ, 1 ≤ t → t < m → 1 ≤ i → i ≤ t →
      p (t + 1) (i + 1) ≤ p t i ∧ p t i ≤ p (t + 1) i)
    (hlower : 0 ≤ p m m) (hupper : p m 1 ≤ N) :
    ∀ j : ℤ, 1 ≤ j → j ≤ m → ∀ i : ℤ, 1 ≤ i → i ≤ j →
      0 ≤ p j i ∧ p j i ≤ N := by
  have hapex : AntitoneOn (p m) (Set.Icc 1 m) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro i _ hi hisucc
    rw [Order.succ_eq_add_one] at hisucc ⊢
    have hi₁ : 1 ≤ i := hi.1
    have hisucc₂ : i + 1 ≤ m := hisucc.2
    exact half_row_decreasing hI (by omega) le_rfl hi₁ (by omega)
  intro j
  refine Int.inductionOn' j m ?_ ?_ ?_
  · intro _ _ i hi him
    exact ⟨hlower.trans (hapex ⟨hi, him⟩ ⟨by omega, le_rfl⟩ him),
      (hapex ⟨le_rfl, by omega⟩ ⟨hi, him⟩ hi).trans hupper⟩
  · intro t hmt ih ht htm
    omega
  · intro t htm ih ht htm' i hi hit
    have h := hI (t - 1) i ht (by omega) hi hit
    have heq : t - 1 + 1 = t := by omega
    rw [heq] at h
    have hnext := ih (by omega) htm (i + 1) (by omega) (by omega)
    have hprev := ih (by omega) htm i hi (by omega)
    exact ⟨hnext.1.trans h.1, h.2.trans hprev.2⟩

/-- The two corners of the middle row bound every entry of a weakly interlacing diamond. -/
theorem interlacing_envelope {m N : ℤ} {p : Data} (hm : 0 < m)
    (hI : Interlaces m p (fun a b => a ≤ b))
    (hlower : 0 ≤ p m m) (hupper : p m 1 ≤ N) :
    ∀ j i : ℤ, Cell m j i → 0 ≤ p j i ∧ p j i ≤ N := by
  intro j i hcell
  rcases hcell with ⟨hj, hjm, hi, hiw⟩
  by_cases hjleft : j ≤ m
  · rw [width_left hjleft] at hiw
    exact half_envelope hm hI.1 hlower hupper j hj hjleft i hi hiw
  · have hjright : m ≤ j := by omega
    rw [width_right hjright] at hiw
    have hrev : ∀ t i : ℤ, 1 ≤ t → t < m → 1 ≤ i → i ≤ t →
        p (2 * m - (t + 1)) (i + 1) ≤ p (2 * m - t) i ∧
        p (2 * m - t) i ≤ p (2 * m - (t + 1)) i := by
      intro t i ht htm hi hit
      have h := hI.2 t i ht htm hi hit
      have heq : 2 * m - (t + 1) = 2 * m - t - 1 := by omega
      simpa only [heq] using h
    have heqmid : 2 * m - m = m := by omega
    have h := half_envelope (p := fun t i => p (2 * m - t) i) hm hrev
      (by simpa only [heqmid] using hlower)
      (by simpa only [heqmid] using hupper)
      (2 * m - j) (by omega) (by omega) i hi hiw
    have heq : 2 * m - (2 * m - j) = j := by omega
    simpa only [heq] using h

end EhrhartPoly.Unitary
