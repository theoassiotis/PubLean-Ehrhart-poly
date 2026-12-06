import Moments.RectTableau

namespace Moments.Tableaux
open Finset
noncomputable section

/-- The zero-based tableau row corresponding to the one-based GT coordinate c. -/
def col (m : ℕ) (c : ℤ) (hc : 1 ≤ c) (hcm : c ≤ m) : Fin m :=
  ⟨(c-1).toNat, by omega⟩

 theorem col_val (m : ℕ) (c : ℤ) (hc : 1 ≤ c) (hcm : c ≤ m) :
    ((col m c hc hcm).val:ℤ)+1 = c := by unfold col; dsimp; omega

namespace Rect
variable {m N : ℕ} (T : Rect m N)

/-- Cumulative row lengths, with canonical zeroes outside the pattern. -/
def value (r c : ℤ) : ℤ :=
  if _hr : 0 ≤ r ∧ r ≤ 2*m then
    if hc : 1 ≤ c ∧ c ≤ m then (T.cut r.toNat (col m c hc.1 hc.2):ℤ) else 0
  else 0

 theorem value_nonneg (r c : ℤ) : 0 ≤ T.value r c := by
  unfold value
  split_ifs <;> positivity

 theorem value_eq_cut {r c : ℤ} (hr : 0 ≤ r ∧ r ≤ 2*m) (hc : 1 ≤ c ∧ c ≤ m) :
    T.value r c = (T.cut r.toNat (col m c hc.1 hc.2):ℤ) := by
  simp only [value, dif_pos hr, dif_pos hc]

 theorem value_above {r c : ℤ} (hc : m < c) : T.value r c = 0 := by
  unfold value
  split_ifs <;> first | rfl | omega

 theorem value_outside {r c : ℤ} (ht : ¬Triangle m r c) : T.value r c = 0 := by
  unfold value
  split_ifs with hr hc
  · have hcr : r < c := by unfold Triangle at ht; omega
    have hv := col_val m c hc.1 hc.2
    have hz := T.cut_zero_of_le_row (col m c hc.1 hc.2) (r := r.toNat) (by omega)
    rw [hz]
    rfl
  · rfl
  · rfl

 theorem col_adj {c : ℤ} (hc : 1 ≤ c) (hcm : c+1 ≤ m) :
    (col m c hc (by omega)).val+1 = (col m (c+1) (by omega) hcm).val := by
  have h1 := col_val m c hc (show c ≤ m by omega)
  have h2 := col_val m (c+1) (show 1 ≤ c+1 by omega) hcm
  omega

/-- Semistandard tableaux produce the pattern of cumulative shapes. -/
def toPattern : Pattern m N where
  val := T.value
  outside := by intro r c ht; exact T.value_outside ht
  nonneg := by intro r c ht; exact T.value_nonneg r c
  decreasing := by
    intro r c hc hcr hr
    by_cases hcm : c+1 ≤ (m:ℤ)
    · rw [T.value_eq_cut ⟨by omega,hr⟩ ⟨by omega,hcm⟩,
        T.value_eq_cut ⟨by omega,hr⟩ ⟨hc,by omega⟩]
      exact_mod_cast T.cut_col_mono (col_adj hc hcm) r.toNat
    · rw [T.value_above (by omega : (m:ℤ)<c+1)]
      exact T.value_nonneg r c
  interlace := by
    intro r c hc hcr hr
    constructor
    · by_cases hcm : c+1 ≤ (m:ℤ)
      · rw [T.value_eq_cut ⟨by omega,by omega⟩ ⟨by omega,hcm⟩,
          T.value_eq_cut ⟨by omega,by omega⟩ ⟨hc,by omega⟩]
        rw [show (r+1).toNat=r.toNat+1 by omega]
        exact_mod_cast T.cut_interlace (col_adj hc hcm) r.toNat
      · rw [T.value_above (by omega : (m:ℤ)<c+1)]
        exact T.value_nonneg r c
    · by_cases hcm : c ≤ (m:ℤ)
      · rw [T.value_eq_cut ⟨by omega,by omega⟩ ⟨hc,hcm⟩,
          T.value_eq_cut ⟨by omega,by omega⟩ ⟨hc,hcm⟩]
        exact_mod_cast T.cut_mono (by omega : r.toNat ≤ (r+1).toNat) (col m c hc hcm)
      · rw [T.value_above (by omega : (m:ℤ)<c),T.value_above (by omega : (m:ℤ)<c)]
  top := by
    intro c hc hcm
    by_cases hm : c ≤ (m:ℤ)
    · rw [if_pos hm,T.value_eq_cut ⟨by omega,by omega⟩ ⟨hc,hm⟩]
      rw [show (2*(m:ℤ)).toNat=2*m by omega, T.cut_top]
    · rw [if_neg hm,T.value_above (by omega : (m:ℤ)<c)]

/-- Evaluating the pattern at a tableau row recovers its cumulative count. -/
theorem toPattern_row (r : ℕ) (hr : r ≤ 2*m) (a : Fin m) :
    T.toPattern.val r (a.val+1) = (T.cut r a:ℤ) := by
  change T.value r (a.val+1) = _
  have ha := a.isLt
  rw [T.value_eq_cut ⟨by omega,by omega⟩ ⟨by omega,by omega⟩]
  have he : col m ((a.val:ℤ)+1) (by omega) (by omega) = a := by
    apply Fin.ext
    have h := col_val m ((a.val:ℤ)+1) (by omega) (by omega)
    omega
  simp only [Int.toNat_natCast,he]

end Rect
end
end Moments.Tableaux
