import Moments.PatternProjection

/-!
Rectangular semistandard tableaux, with entries numbered 0,...,2m-1 internally.
Paper tableau labels are `entry.val+1`; row/column positions are `a.val+1,b.val+1`.
The GT coordinates remain one-based. This file starts the weighted tableau/GT bridge.
-/
namespace Moments
namespace Tableaux
open Finset

structure Rect (m N : ℕ) where
  entry : Fin m → Fin N → Fin (2*m)
  rowWeak : ∀ a b d, b ≤ d → entry a b ≤ entry a d
  colStrict : ∀ a c, a.val+1=c.val → ∀ b, entry a b < entry c b

namespace Rect
variable {m N : ℕ} (T : Rect m N)

 theorem row_lower (a : Fin m) (b : Fin N) : a.val ≤ (T.entry a b).val := by
  have H : ∀ r : ℕ, ∀ hr : r<m, r ≤ (T.entry ⟨r,hr⟩ b).val := by
    intro r
    induction r with
    | zero => intro hr; omega
    | succ r ih =>
      intro hr
      have hp : r<m := by omega
      have hc := T.colStrict ⟨r,hp⟩ ⟨r+1,hr⟩ rfl b
      have hi := ih hp
      change (T.entry ⟨r,hp⟩ b).val < (T.entry ⟨r+1,hr⟩ b).val at hc
      omega
  exact H a.val a.isLt

/-- Cumulative row length formed by keeping tableau labels < r (zero-based). -/
def cut (r : ℕ) (a : Fin m) : ℕ := (univ.filter (fun b : Fin N => (T.entry a b).val<r)).card

 theorem cut_top (a : Fin m) : T.cut (2*m) a = N := by
  have h : ∀ b : Fin N, (T.entry a b).val < 2*m := fun b => (T.entry a b).isLt
  simp [cut,h]

 theorem cut_mono {r s : ℕ} (h : r ≤ s) (a : Fin m) : T.cut r a ≤ T.cut s a := by
  apply card_le_card
  intro b hb
  simp only [mem_filter, mem_univ, true_and] at hb ⊢
  omega

 theorem cut_zero_of_le_row {r : ℕ} (a : Fin m) (h : r ≤ a.val) : T.cut r a = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  have hl := T.row_lower a b
  simp only [mem_filter, mem_univ, true_and] at hb
  omega

 theorem cut_col_mono {a c : Fin m} (ha : a.val+1=c.val) (r : ℕ) :
    T.cut r c ≤ T.cut r a := by
  apply card_le_card
  intro b hb
  have hc := T.colStrict a c ha b
  simp only [mem_filter, mem_univ, true_and] at hb ⊢
  change (T.entry a b).val < (T.entry c b).val at hc
  omega

 theorem cut_interlace {a c : Fin m} (ha : a.val+1=c.val) (r : ℕ) :
    T.cut (r+1) c ≤ T.cut r a := by
  apply card_le_card
  intro b hb
  have hc := T.colStrict a c ha b
  simp only [mem_filter, mem_univ, true_and] at hb ⊢
  change (T.entry a b).val < (T.entry c b).val at hc
  omega

/-- For a weakly increasing row, counting entries below r gives an initial segment. -/
theorem lt_cut_iff (r : ℕ) (a : Fin m) (b : Fin N) :
    b.val < T.cut r a ↔ (T.entry a b).val < r := by
  have hinit : (univ.filter (fun d : Fin N => (T.entry a d).val<r)) =
      univ.filter (fun d : Fin N => d.val<T.cut r a) := by
    apply Finset.ext
    intro d
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hd
      have hsub : (univ.filter (fun e : Fin N => e.val ≤ d.val)) ⊆
          univ.filter (fun e : Fin N => (T.entry a e).val<r) := by
        intro e he
        simp only [mem_filter, mem_univ, true_and] at he ⊢
        have hrow := T.rowWeak a e d he
        change (T.entry a e).val ≤ (T.entry a d).val at hrow
        omega
      have hc := card_le_card hsub
      have hcount : (univ.filter (fun e : Fin N => e.val ≤ d.val)).card = d.val+1 := by
        have he : (univ.filter (fun e : Fin N => e.val ≤ d.val)) = Iic d := by ext e; simp
        rw [he, Fin.card_Iic]
      unfold cut
      rw [hcount] at hc
      omega
    · intro hd
      by_contra hn
      have hsub : (univ.filter (fun e : Fin N => (T.entry a e).val<r)) ⊆
          univ.filter (fun e : Fin N => e.val<d.val) := by
        intro e he
        simp only [mem_filter, mem_univ, true_and] at he ⊢
        by_contra he'
        have hrow := T.rowWeak a d e (by omega)
        change (T.entry a d).val ≤ (T.entry a e).val at hrow
        omega
      have hc := card_le_card hsub
      have hcount : (univ.filter (fun e : Fin N => e.val<d.val)).card = d.val := by
        have he : (univ.filter (fun e : Fin N => e.val < d.val)) = Iio d := by ext e; simp
        rw [he, Fin.card_Iio]
      rw [hcount] at hc
      change T.cut r a ≤ d.val at hc
      omega
  have hmem := Finset.ext_iff.mp hinit b
  simpa only [mem_filter, mem_univ, true_and] using hmem.symm

end Rect
end Tableaux
end Moments
