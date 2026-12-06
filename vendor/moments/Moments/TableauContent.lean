import Moments.PatternTableau

namespace Moments.Tableaux
open Finset
noncomputable section
namespace Rect
variable {m N : ℕ} (T : Rect m N)

/-- Number of cells with internal zero-based label below r. -/
def countBefore (r : ℕ) : ℕ :=
  (univ.filter (fun q : Fin m × Fin N => (T.entry q.1 q.2).val<r)).card

 theorem countBefore_eq_sum (r : ℕ) : T.countBefore r = ∑ a : Fin m, T.cut r a := by
  classical
  simp only [countBefore,cut,card_eq_sum_ones,sum_filter]
  rw [← univ_product_univ,sum_product]

 theorem rowSum_eq_sum_cut (r : ℕ) (hr : r ≤ 2*m) :
    rowSum T.toPattern.val r = ∑ a : Fin m, (T.cut r a:ℤ) := by
  have hs : rowSum T.toPattern.val r =
      ∑ c ∈ Finset.Icc (1:ℤ) m, T.value r c := by
    change (∑ c ∈ Finset.Icc (1:ℤ) r, T.value r c) = _
    by_cases h : r ≤ m
    · rw [sum_split _ (a := 1) (b := r) (c := m) (by omega) (by exact_mod_cast h)]
      have hz : (∑ c ∈ Finset.Icc ((r:ℤ)+1) m, T.value r c) = 0 := by
        apply sum_eq_zero
        intro c hc
        have hc' := mem_Icc.mp hc
        exact T.value_outside (by unfold Triangle; omega)
      rw [hz,add_zero]
    · rw [sum_split _ (a := 1) (b := m) (c := r) (by omega) (by omega)]
      have hz : (∑ c ∈ Finset.Icc ((m:ℤ)+1) r, T.value r c) = 0 := by
        apply sum_eq_zero
        intro c hc
        have hc' := mem_Icc.mp hc
        exact T.value_above (by omega)
      rw [hz,add_zero]
  rw [hs]
  apply sum_bij (fun c hc => col m c (mem_Icc.mp hc).1 (mem_Icc.mp hc).2)
  · intro c hc; exact mem_univ _
  · intro c hc d hd he
    have h1 := col_val m c (mem_Icc.mp hc).1 (mem_Icc.mp hc).2
    have h2 := col_val m d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
    have := congrArg Fin.val he
    omega
  · intro a ha
    have hab := a.isLt
    refine ⟨(a.val:ℤ)+1,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    apply Fin.ext
    have h := col_val m ((a.val:ℤ)+1) (by omega) (by omega)
    omega
  · intro c hc
    have hc' := mem_Icc.mp hc
    rw [T.value_eq_cut ⟨by omega,by omega⟩ hc']
    simp only [Int.toNat_natCast]

/-- Tableau content below a label equals the corresponding GT-row sum. -/
theorem rowSum_eq_countBefore (r : ℕ) (hr : r ≤ 2*m) :
    rowSum T.toPattern.val r = (T.countBefore r:ℤ) := by
  rw [T.rowSum_eq_sum_cut r hr,T.countBefore_eq_sum]
  push_cast
  rfl

/-- Number of cells with labels in a half-open block. Paper labels are one larger. -/
def blockContent (lo hi : ℕ) : ℕ :=
  (univ.filter (fun q : Fin m × Fin N => lo ≤ (T.entry q.1 q.2).val ∧ (T.entry q.1 q.2).val<hi)).card

 theorem countBefore_add_block {lo hi : ℕ} (h : lo ≤ hi) :
    T.countBefore hi = T.countBefore lo + T.blockContent lo hi := by
  classical
  have he : univ.filter (fun q : Fin m × Fin N => (T.entry q.1 q.2).val<hi) =
      univ.filter (fun q => (T.entry q.1 q.2).val<lo) ∪
        univ.filter (fun q => lo ≤ (T.entry q.1 q.2).val ∧ (T.entry q.1 q.2).val<hi) := by
    ext q
    simp only [mem_filter,mem_univ,true_and,mem_union]
    omega
  have hd : Disjoint (univ.filter (fun q : Fin m × Fin N => (T.entry q.1 q.2).val<lo))
      (univ.filter (fun q => lo ≤ (T.entry q.1 q.2).val ∧ (T.entry q.1 q.2).val<hi)) := by
    apply disjoint_left.mpr
    intro q hq hq'
    simp only [mem_filter,mem_univ,true_and] at hq hq'
    omega
  unfold countBefore blockContent
  rw [he,card_union_of_disjoint hd]

end Rect

/-- Correspondence of internal half-open blocks with the inclusive paper labels. -/
theorem paper_block_labels (β j t : ℕ) :
    (2*j*β ≤ t ∧ t<2*(j+1)*β) ↔
      (2*β*j+1 ≤ t+1 ∧ t+1 ≤ 2*(j+1)*β) := by
  have he : 2*j*β=2*β*j := by ring
  omega

/-- The tableau Fourier exponent, using the paper's block-content condition. -/
def contentFrequency {N k β : ℕ} (T : Rect (k*β) N) (j : Fin k) : ℤ :=
  (T.blockContent (2*j.val*β) (2*(j.val+1)*β):ℤ)-(N:ℤ)*β

 theorem content_frequency {N k β : ℕ} (T : Rect (k*β) N) (j : Fin k) :
    Projection.blockFrequency (N := N) (k := k) (β := β) T.toPattern j = contentFrequency T j := by
  have hj := j.isLt
  have hhigh : 2*(j.val+1)*β ≤ 2*(k*β) := by nlinarith
  have hlow : 2*j.val*β ≤ 2*(k*β) := by nlinarith
  have horder : 2*j.val*β ≤ 2*(j.val+1)*β := by nlinarith
  have hh := T.rowSum_eq_countBefore (2*(j.val+1)*β) hhigh
  have hl := T.rowSum_eq_countBefore (2*j.val*β) hlow
  have hc : (T.countBefore (2*(j.val+1)*β):ℤ) =
      (T.countBefore (2*j.val*β):ℤ)+(T.blockContent (2*j.val*β) (2*(j.val+1)*β):ℤ) := by
    exact_mod_cast T.countBefore_add_block horder
  push_cast at hh hl
  unfold Projection.blockFrequency contentFrequency
  linarith

/-- Rectangular semistandard tableaux with exactly Nβ entries in every paper block. -/
def ContentRect (N k β : ℕ) := {T : Rect (k*β) N //
  ∀ j : Fin k, T.blockContent (2*j.val*β) (2*(j.val+1)*β) = N*β}

/-- The content-constrained version of the tableau/GT correspondence. -/
def contentGTEquiv (N k β : ℕ) : ContentRect N k β ≃ GT N k β where
  toFun T := ⟨T.val.toPattern, by
    apply (Projection.frequency_zero_iff T.val.toPattern).mp
    funext j
    rw [content_frequency]
    simp only [contentFrequency,T.property j,Nat.cast_mul,sub_self,Pi.zero_apply]⟩
  invFun p := ⟨p.val.toTableau, by
    intro j
    have hf := congrFun ((Projection.frequency_zero_iff p.val).mpr p.property) j
    have he := content_frequency p.val.toTableau j
    rw [pattern_roundtrip] at he
    rw [hf] at he
    unfold contentFrequency at he
    simp only [Pi.zero_apply] at he
    have he' : (p.val.toTableau.blockContent (2*j.val*β) (2*(j.val+1)*β):ℤ) = (N:ℤ)*β := by linarith
    exact_mod_cast he'⟩
  left_inv T := by apply Subtype.ext; exact tableau_roundtrip T.val
  right_inv p := by apply Subtype.ext; exact pattern_roundtrip p.val

noncomputable instance (m N : ℕ) : Fintype (Rect m N) := by
  letI : Fintype (Box m N) := Fintype.ofFinite _
  exact Fintype.ofEquiv (Box m N)
    ((rectPatternEquiv m N).trans (baseEquiv m N (by positivity))).symm

/-- Tableau form of the finite character sum. This is defined combinatorially. -/
def generatingFunction (N k β : ℕ) (θ : UnitAddTorus (Fin k)) : ℂ :=
  ∑ T : Rect (k*β) N, UnitAddTorus.mFourier (contentFrequency T) θ

/-- Weighted equality, not just equality of the two finite counts. -/
theorem generatingFunction_eq (N k β : ℕ) (θ : UnitAddTorus (Fin k)) :
    generatingFunction N k β θ = Projection.generatingFunction N k β θ := by
  classical
  let e : Rect (k*β) N ≃ Projection.TopPatterns N k β := rectPatternEquiv (k*β) N
  unfold generatingFunction Projection.generatingFunction
  rw [← e.sum_comp]
  apply sum_congr rfl
  intro T hT
  have he : contentFrequency T = Projection.blockFrequency (e T) := by
    funext j
    exact (content_frequency T j).symm
  rw [he]

end
end Moments.Tableaux
