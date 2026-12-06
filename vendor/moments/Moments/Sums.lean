import Moments.Geometry
namespace Moments
open Finset

/-- Splitting an integer interval, allowing an empty left or right piece. -/
theorem sum_split (f : ℤ → ℤ) {a b c : ℤ} (ha : a ≤ b+1) (hb : b ≤ c) :
    ∑ i ∈ Icc a c, f i = (∑ i ∈ Icc a b, f i) + ∑ i ∈ Icc (b+1) c, f i := by
  have hu : Icc a c = Icc a b ∪ Icc (b+1) c := by
    ext i; simp only [mem_Icc, mem_union]; omega
  have hd : Disjoint (Icc a b) (Icc (b+1) c) := by
    apply disjoint_left.mpr
    intro i hi hj
    simp only [mem_Icc] at hi hj
    omega
  rw [hu, sum_union hd]

/-- A lower row has no forced entries; its reversal is the southeast diagonal. -/
theorem restore_lower_sum {m N t : ℤ} (x : Box m N) (_ht : 0 ≤ t) (htm : t ≤ m) :
    rowSum (restore m N x.val) t = southeast m x.val t := by
  unfold rowSum southeast
  apply sum_bij (fun c _ => t-c+1)
  · intro c hc
    simp only [mem_Icc] at hc ⊢; omega
  · intro c hc d hd he; omega
  · intro i hi
    refine ⟨t-i+1, ?_, by omega⟩
    simp only [mem_Icc] at hi ⊢; omega
  · intro c hc
    have hc' := mem_Icc.mp hc
    have htri : Triangle m t c := ⟨hc'.1, hc'.2, by omega⟩
    simp only [restore, if_pos htri, if_neg (show ¬c ≤ t-m by omega),
      if_neg (show ¬m < c by omega)]
    congr 1 <;> omega

/-- An upper row contributes m-t fixed N's, then the northwest diagonal. -/
theorem restore_upper_sum {m N t : ℤ} (x : Box m N) (ht : 0 ≤ t) (htm : t ≤ m) :
    rowSum (restore m N x.val) (2*m-t) = (m-t)*N + northwest x.val t := by
  unfold rowSum
  rw [sum_split _ (show (1:ℤ) ≤ m+1 by omega) (show m ≤ 2*m-t by omega)]
  have hz : (∑ c ∈ Icc (m+1) (2*m-t), restore m N x.val (2*m-t) c) = 0 := by
    apply sum_eq_zero
    intro c hc
    have hc' := mem_Icc.mp hc
    have htri : Triangle m (2*m-t) c := ⟨by omega, hc'.2, by omega⟩
    simp only [restore, if_pos htri, if_neg (show ¬c ≤ 2*m-t-m by omega),
      if_pos (show m < c by omega)]
  rw [hz, add_zero]
  rw [sum_split _ (show (1:ℤ) ≤ m-t+1 by omega) (show m-t ≤ m by omega)]
  have hn : (∑ c ∈ Icc 1 (m-t), restore m N x.val (2*m-t) c) = (m-t)*N := by
    have he : (∑ c ∈ Icc 1 (m-t), restore m N x.val (2*m-t) c) =
        ∑ _c ∈ Icc 1 (m-t), N := by
      apply sum_congr rfl
      intro c hc
      have hc' := mem_Icc.mp hc
      have htri : Triangle m (2*m-t) c := ⟨hc'.1, by omega, by omega⟩
      simp only [restore, if_pos htri, if_pos (show c ≤ 2*m-t-m by omega)]
    rw [he]
    simp [Int.card_Icc, max_eq_left (show 0 ≤ m-t by omega)]
  rw [hn]
  congr 1
  unfold northwest
  apply sum_bij (fun c _ => m-c+1)
  · intro c hc
    simp only [mem_Icc] at hc ⊢; omega
  · intro c hc d hd he; omega
  · intro i hi
    refine ⟨m-i+1, ?_, by omega⟩
    simp only [mem_Icc] at hi ⊢; omega
  · intro c hc
    have hc' := mem_Icc.mp hc
    have htri : Triangle m (2*m-t) c := ⟨by omega, by omega, by omega⟩
    simp only [restore, if_pos htri, if_neg (show ¬c ≤ 2*m-t-m by omega),
      if_neg (show ¬m < c by omega)]
    congr 1; omega

theorem Pattern.lower_sum {m N t : ℤ} (p : Pattern m N) (hN : 0 ≤ N)
    (ht : 0 ≤ t) (htm : t ≤ m) :
    rowSum p.val t = southeast m (extract m p.val) t := by
  conv_lhs => rw [← restore_extract p hN]
  exact restore_lower_sum (p.toBox hN) ht htm

theorem Pattern.upper_sum {m N t : ℤ} (p : Pattern m N) (hN : 0 ≤ N)
    (ht : 0 ≤ t) (htm : t ≤ m) :
    rowSum p.val (2*m-t) = (m-t)*N + northwest (extract m p.val) t := by
  conv_lhs => rw [← restore_extract p hN]
  exact restore_upper_sum (p.toBox hN) ht htm

theorem middle_diagonals (m : ℤ) (x : Data) : northwest x m = southeast m x m := by
  unfold northwest southeast
  apply sum_congr rfl
  intro i hi
  congr 1; omega

/-- At even k the two last constraints are literally the same sum. -/
theorem even_middle (k β : ℕ) (hk : Even k) (x : Data) :
    northwest x (2*((k/2:ℕ):ℤ)*β) = southeast (k*β) x (2*((k/2:ℕ):ℤ)*β) := by
  have he : 2*(k/2) = k := by obtain ⟨a, ha⟩ := hk; omega
  have hez : 2*((k/2:ℕ):ℤ) = (k:ℤ) := by exact_mod_cast he
  rw [hez]
  exact middle_diagonals _ _

/-- Definition 2.11(2) imposes no constraints at k=1. -/
theorem one_constraints_vacuous (N β : ℕ) (x : Data) :
    ∀ l : ℕ, 1 ≤ l → l ≤ 1/2 →
      northwest x (2*l*β) = (l*β*N : ℕ) ∧
      southeast (1*β) x (2*l*β) = (l*β*N : ℕ) := by
  intro l hl hh; omega

end Moments
