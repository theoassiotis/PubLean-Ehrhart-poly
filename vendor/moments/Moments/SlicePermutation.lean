import Moments.SliceMeasurePivot
import Mathlib.GroupTheory.Perm.Fin

namespace Moments.Slices
open Finset MeasureTheory
noncomputable section

/-- Pull coordinates back by a finite permutation. -/
def rowPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm

 theorem rowPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → ℝ) (i : Fin n) :
    rowPerm σ u i=u (σ i) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin n => ℝ) σ.symm u (σ i)
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm) u i=u (σ i)
  simpa only [Equiv.symm_apply_apply] using h

 theorem rowPerm_preserving {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (rowPerm σ) volume volume := volume_measurePreserving_piCongrLeft _ _

 theorem rowPerm_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → ℝ) :
    ∑ i,rowPerm σ u i=∑ i,u i := by
  simp_rw [rowPerm_apply]
  exact Equiv.sum_comp σ u

 theorem reflectFirst_apply (n : ℕ) (c : ℝ) (u : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    reflectFirst n c u i=if i=0 then c-∑ j,u j else u i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [reflectFirst_zero,if_pos rfl]
  · rw [reflectFirst_succ,if_neg j.succ_ne_zero]

/-- Reflection of any free coordinate, obtained from the proved first-coordinate
reflection by measure-preserving coordinate permutations. -/
def reflectAt (n : ℕ) (c : ℝ) (i : Fin (n+1)) : (Fin (n+1) → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
  (rowPerm (Equiv.swap 0 i)).trans ((reflectFirst n c).trans (rowPerm (Equiv.swap 0 i)))

 theorem reflectAt_preserving (n : ℕ) (c : ℝ) (i : Fin (n+1)) :
    MeasurePreserving (reflectAt n c i) volume volume :=
  (rowPerm_preserving (Equiv.swap 0 i)).comp
    ((reflectFirst_preserving n c).comp (rowPerm_preserving (Equiv.swap 0 i)))

 theorem reflectAt_apply (n : ℕ) (c : ℝ) (i : Fin (n+1)) (u : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    reflectAt n c i u j=if j=i then c-∑ k,u k else u j := by
  change rowPerm (Equiv.swap 0 i) (reflectFirst n c (rowPerm (Equiv.swap 0 i) u)) j=_
  rw [rowPerm_apply,reflectFirst_apply,rowPerm_sum]
  by_cases hj : j=i
  · subst j
    rw [Equiv.swap_apply_right,if_pos rfl,if_pos rfl]
  · have hne : Equiv.swap 0 i j≠0 := by
      intro he
      apply hj
      exact (Equiv.swap 0 i).injective (he.trans (Equiv.swap_apply_right 0 i).symm)
    rw [if_neg hne,rowPerm_apply,Equiv.swap_apply_self,if_neg hj]

 theorem reflectAt_sum (n : ℕ) (c : ℝ) (i : Fin (n+1)) (u : Fin (n+1) → ℝ) :
    ∑ j,reflectAt n c i u j=c-u i := by
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun j => reflectAt n c i u j) i,
    reflectAt_apply,if_pos rfl]
  have hs : (∑ j : {j : Fin (n+1) // j≠i},reflectAt n c i u j)=
      ∑ j : {j : Fin (n+1) // j≠i},u j := by
    apply sum_congr rfl
    intro j hj
    rw [reflectAt_apply,if_neg j.property]
  rw [hs]
  have hsum := Fintype.sum_eq_add_sum_subtype_ne u i
  linarith

/-- Swapping the constrained first entry with a surviving entry is exactly a
unit-determinant free-coordinate reflection. -/
theorem embedFirst_reflectAt (n : ℕ) (c : ℝ) (i : Fin (n+1)) (u : Fin (n+1) → ℝ) :
    embedFirst (n+1) c (reflectAt n c i u)=
      rowPerm (Equiv.swap 0 i.succ) (embedFirst (n+1) c u) := by
  funext j
  rw [rowPerm_apply]
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Equiv.swap_apply_left]
    simp only [embedFirst,Fin.cons_zero,Fin.cons_succ,reflectAt_sum]
    ring
  · by_cases hk : k=i
    · subst k
      rw [Equiv.swap_apply_right]
      simp only [embedFirst,Fin.cons_succ,Fin.cons_zero,reflectAt_apply,ite_true]
    · have hs : k.succ≠i.succ := fun h => hk ((Fin.succ_injective _) h)
      rw [Equiv.swap_apply_of_ne_of_ne k.succ_ne_zero hs]
      simp only [embedFirst,Fin.cons_succ,reflectAt_apply,if_neg hk]

/-- Every transposition with the first entry preserves the normalized sum slice. -/
theorem sumMeasure_swap_preserving (r : ℕ) (c : ℝ) (p : Fin (r+1)) :
    MeasurePreserving (rowPerm (Equiv.swap 0 p)) (sumMeasure r c) (sumMeasure r c) := by
  refine ⟨(rowPerm _).measurable,?_⟩
  rw [← map_embedFirst r c,Measure.map_map (rowPerm _).measurable (embedFirst_continuous r c).measurable]
  refine Fin.cases ?_ (fun i => ?_) p
  · have he : rowPerm (Equiv.swap 0 (0 : Fin (r+1))) ∘ embedFirst r c=embedFirst r c := by
      funext u j
      rw [Function.comp_apply,rowPerm_apply]
      simp
    rw [he]
  · cases r with
    | zero => exact Fin.elim0 i
    | succ n =>
      have he : rowPerm (Equiv.swap 0 i.succ) ∘ embedFirst (n+1) c=
          embedFirst (n+1) c ∘ reflectAt n c i := by
        funext u
        exact (embedFirst_reflectAt n c i u).symm
      rw [he,← Measure.map_map (embedFirst_continuous _ _).measurable (reflectAt n c i).measurable,
        (reflectAt_preserving n c i).map_eq]

/-- Extend a permutation of the free entries while fixing the first entry. -/
def liftPerm {r : ℕ} (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r+1)) :=
  Equiv.Perm.decomposeFin.symm (0,σ)

 theorem embedFirst_liftPerm {r : ℕ} (c : ℝ) (σ : Equiv.Perm (Fin r)) (u : Fin r → ℝ) :
    rowPerm (liftPerm σ) (embedFirst r c u)=embedFirst r c (rowPerm σ u) := by
  funext i
  rw [rowPerm_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [liftPerm,Equiv.Perm.decomposeFin_symm_apply_zero,embedFirst,Fin.cons_zero,rowPerm_sum]
  · simp only [liftPerm,Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.swap_self,
      Equiv.refl_apply,embedFirst,Fin.cons_succ,rowPerm_apply]

 theorem sumMeasure_lift_preserving {r : ℕ} (c : ℝ) (σ : Equiv.Perm (Fin r)) :
    MeasurePreserving (rowPerm (liftPerm σ)) (sumMeasure r c) (sumMeasure r c) := by
  refine ⟨(rowPerm _).measurable,?_⟩
  rw [← map_embedFirst r c,Measure.map_map (rowPerm _).measurable (embedFirst_continuous r c).measurable]
  have he : rowPerm (liftPerm σ) ∘ embedFirst r c=embedFirst r c ∘ rowPerm σ :=
    funext (embedFirst_liftPerm c σ)
  rw [he,← Measure.map_map (embedFirst_continuous _ _).measurable (rowPerm σ).measurable,
    (rowPerm_preserving σ).map_eq]

/-- The normalized sum-slice measure is invariant under every coordinate
permutation, supplying the exact factorial in the Weyl-chamber symmetrization. -/
theorem sumMeasure_perm_preserving (r : ℕ) (c : ℝ) (σ : Equiv.Perm (Fin (r+1))) :
    MeasurePreserving (rowPerm σ) (sumMeasure r c) (sumMeasure r c) := by
  obtain ⟨p,θ,hσ⟩ : ∃ p θ,σ=Equiv.Perm.decomposeFin.symm (p,θ) := by
    obtain ⟨⟨p,θ⟩,h⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
    exact ⟨p,θ,h.symm⟩
  have he : (rowPerm σ : (Fin (r+1) → ℝ) → (Fin (r+1) → ℝ))=
      rowPerm (liftPerm θ) ∘ rowPerm (Equiv.swap 0 p) := by
    funext x i
    rw [rowPerm_apply,Function.comp_apply,rowPerm_apply,rowPerm_apply,hσ]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Equiv.Perm.decomposeFin_symm_apply_zero,liftPerm,Equiv.swap_apply_left]
    · simp only [Equiv.Perm.decomposeFin_symm_apply_succ,liftPerm,
        Equiv.swap_self,Equiv.refl_apply]
  rw [he]
  exact (sumMeasure_lift_preserving c θ).comp (sumMeasure_swap_preserving r c p)

end
end Moments.Slices
