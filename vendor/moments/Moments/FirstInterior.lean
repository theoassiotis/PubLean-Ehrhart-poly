import Moments.TrapezoidBase

namespace Moments.ContinuousGT
open MeasureTheory
noncomputable section

/-- Changing the finite row index by an equality preserves Lebesgue measure. -/
def rowCastEquiv {n p : ℕ} (h : n=p) : Row n ≃ᵐ Row p :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin p => ℝ) (finCongr h)

 theorem rowCastEquiv_preserving {n p : ℕ} (h : n=p) :
    MeasurePreserving (rowCastEquiv h) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin p => ℝ) (finCongr h)

@[simp] theorem rowCastEquiv_apply {n p : ℕ} (h : n=p) (x : Row n) (i : Fin p) :
    rowCastEquiv h x i=x (Fin.cast h.symm i) := rfl

abbrev FirstTail (m d : ℕ) :=
  (j : Fin d) → Row (m+((0 : Fin (d+1)).succAbove j).val+1)

/-- Align the absolute row lengths after removing the lowest internal row. -/
def firstTailEquiv (m d : ℕ) : FirstTail m d ≃ᵐ Interior (m+1) d :=
  MeasurableEquiv.piCongrRight (fun j => rowCastEquiv (by
    simp only [Fin.zero_succAbove,Fin.val_succ]
    omega))

 theorem firstTailEquiv_preserving (m d : ℕ) :
    MeasurePreserving (firstTailEquiv m d) volume volume := by
  exact volume_preserving_pi (fun j => rowCastEquiv_preserving _)

/-- Product decomposition into the first internal row and the remaining rows. -/
def splitFirstInterior (m d : ℕ) : Interior m (d+1) ≃ᵐ Row (m+1) × Interior (m+1) d :=
  (MeasurableEquiv.piFinSuccAbove (fun j : Fin (d+1) => Row (m+j.val+1)) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (firstTailEquiv m d))

 theorem splitFirstInterior_preserving (m d : ℕ) :
    MeasurePreserving (splitFirstInterior m d) volume volume := by
  have h0 := volume_preserving_piFinSuccAbove (fun j : Fin (d+1) => Row (m+j.val+1)) 0
  have ht := (MeasurePreserving.id (volume : Measure (Row (m+1)))).prod
    (firstTailEquiv_preserving m d)
  exact ht.comp h0

@[simp] theorem splitFirstInterior_fst {m d : ℕ} (v : Interior m (d+1)) :
    (splitFirstInterior m d v).1=v 0 := rfl

 theorem splitFirstInterior_snd {m d : ℕ} (v : Interior m (d+1)) (j : Fin d)
    (i : Fin ((m+1)+j.val+1)) :
    (splitFirstInterior m d v).2 j i=v j.succ ⟨i.val,by have := i.isLt; have hs : j.succ.val=j.val+1 := rfl; omega⟩ := by
  change v ((0 : Fin (d+1)).succAbove j) (Fin.cast (by simp only [Fin.zero_succAbove,Fin.val_succ]; omega) i)=_
  have hj : (0 : Fin (d+1)).succAbove j=j.succ := Fin.zero_succAbove j
  have hf : HEq (v ((0 : Fin (d+1)).succAbove j)) (v j.succ) := by
    generalize (0 : Fin (d+1)).succAbove j=k at hj ⊢
    cases hj
    rfl
  exact congr_heq hf ((Fin.heq_ext_iff (by simp [Fin.zero_succAbove])).mpr rfl)

/-- Inverse of the lowest-row product decomposition. -/
def joinFirstInterior {m d : ℕ} (y : Row (m+1)) (v : Interior (m+1) d) : Interior m (d+1) :=
  (splitFirstInterior m d).symm (y,v)

@[simp] theorem joinFirstInterior_zero {m d : ℕ} (y : Row (m+1)) (v : Interior (m+1) d) :
    joinFirstInterior y v 0=y := by
  have h := congrArg Prod.fst ((splitFirstInterior m d).apply_symm_apply (y,v))
  exact h

 theorem joinFirstInterior_succ {m d : ℕ} (y : Row (m+1)) (v : Interior (m+1) d) (j : Fin d)
    (i : Fin (m+j.succ.val+1)) :
    joinFirstInterior y v j.succ i=v j ⟨i.val,by have := i.isLt; have hs : j.succ.val=j.val+1 := rfl; omega⟩ := by
  have h := congrArg (fun p : Row (m+1) × Interior (m+1) d => p.2 j
    ⟨i.val,by have := i.isLt; have hs : j.succ.val=j.val+1 := rfl; omega⟩) ((splitFirstInterior m d).apply_symm_apply (y,v))
  rw [splitFirstInterior_snd] at h
  exact h

private theorem dependentRow_eval_eq {ι : Type*} {w : ι → ℕ} (v : ∀ j, Row (w j))
    {j k : ι} (hjk : j=k) (i : Fin (w j)) (l : Fin (w k)) (hil : i.val=l.val) :
    v j i=v k l := by
  subst k
  have hi : i=l := Fin.ext hil
  rw [hi]

def shiftedTop {m d : ℕ} (z : Row (m+(d+1)+1)) : Row ((m+1)+d+1) :=
  castRow (by omega) z

 theorem rowAt_joinFirst_upper {m d r : ℕ} (a : Row m) (z : Row (m+(d+1)+1))
    (y : Row (m+1)) (v : Interior (m+1) d) (hm : m+1≤r) (hr : r≤m+(d+1)+1) :
    rowAt a z (joinFirstInterior y v) r=rowAt y (shiftedTop z) v r := by
  by_cases hb : r=m+1
  · subst r
    rw [rowAt_bottom]
    simpa using rowAt_interior a z (joinFirstInterior y v) (0 : Fin (d+1))
  by_cases ht : r=m+(d+1)+1
  · subst r
    funext i
    have h0 : m+(d+1)+1≠m := by omega
    have h1 : m+(d+1)+1≠m+1 := by omega
    have h2 : m+(d+1)+1=(m+1)+d+1 := by omega
    simp only [rowAt,dif_neg h0,dif_pos rfl,dif_neg h1,dif_pos h2,shiftedTop,castRow]
    apply congrArg z
    apply Fin.ext
    rfl
  · have h0 : r≠m := by omega
    have h1 : r≠(m+1)+d+1 := by omega
    have h2 : m<r ∧ r<m+(d+1)+1 := by omega
    have h3 : m+1<r ∧ r<(m+1)+d+1 := by omega
    simp only [rowAt,dif_neg h0,dif_neg hb,dif_neg ht,dif_neg h1,dif_pos h2,dif_pos h3]
    funext i
    let j : Fin d := ⟨r-(m+1)-1,by omega⟩
    trans joinFirstInterior y v j.succ ⟨i.val,by
      have := i.isLt; have hj : j.val=r-(m+1)-1 := rfl
      have hs : j.succ.val=j.val+1 := rfl; omega⟩
    · have hj : (⟨r-m-1,by omega⟩ : Fin (d+1))=j.succ := by
        apply Fin.ext
        change r-m-1=j.val+1
        dsimp [j]
        omega
      exact dependentRow_eval_eq (joinFirstInterior y v) hj _ _ rfl
    · rw [joinFirstInterior_succ]

 theorem mem_trapezoid_joinFirst {m d : ℕ} (z : Row (m+(d+1)+1)) (a : Row m)
    (y : Row (m+1)) (v : Interior (m+1) d) :
    joinFirstInterior y v∈Trapezoid z a ↔
      Interlaces a y ∧ v∈Trapezoid (shiftedTop z) y := by
  constructor
  · intro h
    constructor
    · have hh := h m (le_refl m) (by omega)
      rw [rowAt_bottom,rowAt_joinFirst_upper a z y v (le_refl _) (by omega),rowAt_bottom] at hh
      exact hh
    · intro r hr ht
      have hh := h r (by omega) (by omega)
      rw [rowAt_joinFirst_upper a z y v hr (by omega),
        rowAt_joinFirst_upper a z y v (by omega) (by omega)] at hh
      exact hh
  · rintro ⟨hy,hv⟩ r hr ht
    by_cases he : r=m
    · subst r
      rw [rowAt_bottom,rowAt_joinFirst_upper a z y v (le_refl _) (by omega),rowAt_bottom]
      exact hy
    · rw [rowAt_joinFirst_upper a z y v (by omega) (by omega),
        rowAt_joinFirst_upper a z y v (by omega) (by omega)]
      exact hv r (by omega) (by omega)

open scoped Classical in
/-- The second exact recursion: integrate the first internal row. This is
suited to the induction in the trapezoidal B-spline determinant formula. -/
theorem trapezoidVolume_first_recursion {m d : ℕ} (z : Row (m+(d+1)+1)) (a : Row m) :
    trapezoidVolume (m := m) (d := d+1) z a =
      ∫ y : Row (m+1), if Interlaces a y then
        trapezoidVolume (m := m+1) (d := d) (shiftedTop z) y else 0 := by
  let e := splitFirstInterior m d
  have he := (splitFirstInterior_preserving m d).symm e
  have hi : Integrable (fun p : Row (m+1) × Interior (m+1) d =>
      (Trapezoid z a).indicator (fun _ => (1:ℝ)) (joinFirstInterior p.1 p.2)) volume := by
    simpa only [Function.comp_def,e,joinFirstInterior] using
      (he.integrable_comp_emb e.symm.measurableEmbedding).mpr (trapezoid_indicator_integrable z a)
  calc
    _ = ∫ p : Row (m+1) × Interior (m+1) d,
        (Trapezoid z a).indicator (fun _ => (1:ℝ)) (joinFirstInterior p.1 p.2) := by
      rw [trapezoidVolume_eq_integral]
      exact (he.integral_comp' _).symm
    _ = ∫ y : Row (m+1), ∫ v : Interior (m+1) d,
        (Trapezoid z a).indicator (fun _ => (1:ℝ)) (joinFirstInterior y v) := integral_prod _ hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : Interlaces a y
      · simp only [if_pos hy]
        rw [trapezoidVolume_eq_integral]
        apply integral_congr_ae
        filter_upwards [] with v
        simp only [Set.indicator,mem_trapezoid_joinFirst,hy,true_and]
      · simp only [if_neg hy]
        have hz : ∀ v : Interior (m+1) d, joinFirstInterior y v∉Trapezoid z a := by
          intro v hv
          exact hy ((mem_trapezoid_joinFirst z a y v).mp hv).1
        simp only [Set.indicator_of_notMem (hz _),integral_zero]

/-- Reversing the coordinate order changes the signature convention but not
the Lebesgue measure, so §4 introduces no orientation normalization. -/
theorem reverseRow_preserving (n : ℕ) : MeasurePreserving (@reverseRow n) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm : Row n → Row n)=reverseRow := by
    funext x i
    have hi := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) Fin.revPerm x i.rev
    simpa [reverseRow,Fin.revPerm] using hi
  rw [he] at h
  exact h

end
end Moments.ContinuousGT
