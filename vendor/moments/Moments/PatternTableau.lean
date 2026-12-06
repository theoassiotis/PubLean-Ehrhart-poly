import Moments.TableauPattern

namespace Moments
open Finset
noncomputable section

namespace Pattern
variable {m N : ℕ} (p : Pattern m N)

 theorem nonneg_total (r c : ℤ) : 0 ≤ p.val r c := by
  by_cases h : Triangle m r c
  · exact p.nonneg r c h
  · rw [p.outside r c h]

 theorem vertical_mono {r s c : ℤ} (hc : 1 ≤ c) (hrs : r ≤ s) (hs : s ≤ 2*m) :
    p.val r c ≤ p.val s c := by
  by_cases hcr : c ≤ r
  · have H : ∀ t, r ≤ t → t ≤ 2*m → p.val r c ≤ p.val t c := by
      apply Int.leInduction
      · intro ht; exact le_rfl
      · intro t hrt ih ht
        have hprev := ih (by omega)
        have hi := (p.interlace t c hc (by omega) (by omega)).2
        exact hprev.trans hi
    exact H s hrs hs
  · rw [p.outside r c (by unfold Triangle; omega)]
    exact p.nonneg_total s c

 theorem birth_exists (a : Fin m) (b : Fin N) :
    ∃ r : ℕ, b.val < (p.val r (a.val+1)).toNat ∧ r ≤ 2*m := by
  have ha := a.isLt
  have ht := p.top ((a.val:ℤ)+1) (by omega) (by omega)
  rw [if_pos (by omega)] at ht
  refine ⟨2*m,?_,le_rfl⟩
  have he : ((2*m:ℕ):ℤ) = 2*(m:ℤ) := by push_cast; rfl
  rw [he,ht]
  simpa only [Int.toNat_natCast] using b.isLt

/-- The first GT row in which the cell (a,b) appears, numbered one-based. -/
def birth (a : Fin m) (b : Fin N) : ℕ := Nat.find (p.birth_exists a b)

 theorem birth_spec (a : Fin m) (b : Fin N) :
    b.val < (p.val (p.birth a b) (a.val+1)).toNat ∧ p.birth a b ≤ 2*m :=
  Nat.find_spec (p.birth_exists a b)

 theorem birth_position (a : Fin m) (b : Fin N) : a.val+1 ≤ p.birth a b := by
  have hs := (p.birth_spec a b).1
  by_contra h
  have hz := p.outside (p.birth a b) (a.val+1) (by unfold Triangle; omega)
  rw [hz] at hs
  simp at hs

 theorem birth_le_iff (a : Fin m) (b : Fin N) {r : ℕ} (hr : r ≤ 2*m) :
    p.birth a b ≤ r ↔ b.val < (p.val r (a.val+1)).toNat := by
  constructor
  · intro hb
    have hm := p.vertical_mono (c := a.val+1) (by omega)
      (by exact_mod_cast hb : (p.birth a b:ℤ) ≤ r) (by exact_mod_cast hr)
    exact lt_of_lt_of_le (p.birth_spec a b).1 (Int.toNat_le_toNat hm)
  · intro hb
    exact Nat.find_min' (p.birth_exists a b) ⟨hb,hr⟩

/-- Label a cell by its birth row, minus one for the internal zero-based alphabet. -/
def toTableau : Tableaux.Rect m N where
  entry a b := ⟨p.birth a b-1, by
    have h1 := p.birth_position a b
    have h2 := (p.birth_spec a b).2
    omega⟩
  rowWeak := by
    intro a b d hbd
    have hd := p.birth_spec a d
    have hb : p.birth a b ≤ p.birth a d :=
      Nat.find_min' (p.birth_exists a b) ⟨by omega,hd.2⟩
    change p.birth a b-1 ≤ p.birth a d-1
    omega
  colStrict := by
    intro a c hac b
    let s := p.birth c b
    have hs := p.birth_position c b
    have hd := (p.birth_spec c b).2
    have hv := (p.birth_spec c b).1
    have hi := (p.interlace ((s:ℤ)-1) ((a.val:ℤ)+1)
      (by omega) (by dsimp [s]; omega) (by dsimp [s]; omega)).1
    have he1 : (s:ℤ)-1+1 = (s:ℤ) := by omega
    have he2 : (a.val:ℤ)+1+1 = (c.val:ℤ)+1 := by omega
    rw [he1,he2] at hi
    have hn : ((s-1:ℕ):ℤ) = (s:ℤ)-1 := by dsimp [s]; omega
    have ht : b.val < (p.val (s-1:ℕ) (a.val+1)).toNat := by
      rw [hn]
      exact lt_of_lt_of_le hv (Int.toNat_le_toNat hi)
    have hb := (p.birth_le_iff a b (r := s-1) (by dsimp [s]; omega)).mpr ht
    change p.birth a b-1 < p.birth c b-1
    have hp := p.birth_position a b
    dsimp [s] at hb
    omega

/-- Exact correspondence between paper labels ≤ r and the rth GT row. -/
theorem toTableau_entry_lt (a : Fin m) (b : Fin N) {r : ℕ} (hr : r ≤ 2*m) :
    (p.toTableau.entry a b).val < r ↔ b.val < (p.val r (a.val+1)).toNat := by
  change p.birth a b-1 < r ↔ _
  have hp := p.birth_position a b
  rw [show p.birth a b-1 < r ↔ p.birth a b ≤ r by omega]
  exact p.birth_le_iff a b hr

end Pattern

namespace Tableaux

@[ext] theorem Rect.ext {m N : ℕ} {S T : Rect m N} (h : S.entry=T.entry) : S=T := by
  cases S; cases T; cases h; rfl

 theorem card_fin_lt (N t : ℕ) (ht : t ≤ N) :
    (univ.filter (fun b : Fin N => b.val<t)).card = t := by
  by_cases he : t=N
  · subst t
    simp
  · let q : Fin N := ⟨t,by omega⟩
    have hf : univ.filter (fun b : Fin N => b.val<t) = Iio q := by ext b; simp [q,Fin.lt_def]
    rw [hf,Fin.card_Iio]

/-- Starting from a pattern, cumulative tableau shapes recover every GT entry. -/
theorem pattern_roundtrip {m N : ℕ} (p : Pattern m N) : p.toTableau.toPattern=p := by
  apply Pattern.ext
  funext r c
  by_cases ht : Triangle m r c
  · have htri := ht
    rcases htri with ⟨hc1,hcr,hrm⟩
    have hr := p.rigidity (by positivity) ht
    by_cases hc : c ≤ (m:ℤ)
    · let a := col m c ht.1 hc
      have ha := col_val m c ht.1 hc
      have hrn : (r.toNat:ℤ)=r := by omega
      have hrr : r.toNat ≤ 2*m := by rcases ht with ⟨_,_,_⟩; omega
      have he := p.toTableau.toPattern_row r.toNat hrr a
      rw [hrn,show (a.val:ℤ)+1=c from ha] at he
      rw [he]
      have hfilter : univ.filter (fun b : Fin N => (p.toTableau.entry a b).val<r.toNat) =
          univ.filter (fun b : Fin N => b.val<(p.val r c).toNat) := by
        ext b
        simp only [mem_filter,mem_univ,true_and]
        rw [p.toTableau_entry_lt a b hrr,hrn,show (a.val:ℤ)+1=c from ha]
      change ((p.toTableau.cut r.toNat a):ℤ) = _
      unfold Rect.cut
      rw [hfilter,card_fin_lt N (p.val r c).toNat (by omega)]
      exact Int.toNat_of_nonneg hr.1.1
    · change p.toTableau.value r c=p.val r c
      rw [p.toTableau.value_above (by omega)]
      exact (hr.2.2 (by omega)).symm
  · rw [p.toTableau.toPattern.outside r c ht,p.outside r c ht]

/-- Starting from a tableau, the first-birth rule recovers every original label. -/
theorem tableau_roundtrip {m N : ℕ} (T : Rect m N) : T.toPattern.toTableau=T := by
  apply Rect.ext
  funext a b
  apply Fin.ext
  have he : ∀ r : ℕ, r ≤ 2*m → ((T.toPattern.toTableau.entry a b).val<r ↔ (T.entry a b).val<r) := by
    intro r hr
    rw [T.toPattern.toTableau_entry_lt a b hr,T.toPattern_row r hr]
    simp only [Int.toNat_natCast]
    exact T.lt_cut_iff r a b
  have h1 := (he ((T.entry a b).val+1) (by have := (T.entry a b).isLt; omega)).mpr (by omega)
  have h2 := (he ((T.toPattern.toTableau.entry a b).val+1)
    (by have := (T.toPattern.toTableau.entry a b).isLt; omega)).mp (by omega)
  omega

/-- The full rectangular tableau/GT bijection, before imposing content constraints. -/
def rectPatternEquiv (m N : ℕ) : Rect m N ≃ Pattern m N where
  toFun T := T.toPattern
  invFun p := p.toTableau
  left_inv T := tableau_roundtrip T
  right_inv p := pattern_roundtrip p

end Tableaux
end
end Moments
