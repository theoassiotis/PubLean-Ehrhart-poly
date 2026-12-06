import Moments.PyramidRows
import Moments.SlicePivot

namespace Moments.Pyramid
open Finset MeasureTheory
open scoped Classical
noncomputable section

 theorem selectedLevel_injective (k β : ℕ) (hβ : 0<β) :
    Function.Injective (selectedLevel k β hβ) := by
  intro s t h
  apply Lattice.level_injective hβ
  have he := congrArg (fun r : Level (k*β) => (r.val.val:ℤ)) h
  simpa [Lattice.level] using he

/-- The unique selected mass of this row, or zero for an unselected row. -/
def rowMass (k β : ℕ) (hβ : 0<β) (r : Level (k*β)) : ℝ :=
  ∑ s : Lattice.Diagonal k,
    if selectedLevel k β hβ s=r then (Lattice.weight k β s:ℝ) else 0

 theorem rowMass_selected (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k) :
    rowMass k β hβ (selectedLevel k β hβ s)=(Lattice.weight k β s:ℝ) := by
  simp [rowMass,(selectedLevel_injective k β hβ).eq_iff]

/-- A row's free coordinates, extended by zero at its possible first pivot. -/
def rowExtend (k β : ℕ) (hβ : 0<β) (r : Level (k*β))
    (u : FreePosition k β hβ r → ℝ) (i : Fin (rowLength (k*β) r.val.val)) : ℝ :=
  if h : ∀ s : Lattice.Diagonal k, (coefficientSystem k β hβ).pivot s≠⟨r,i⟩
    then u ⟨i,h⟩ else 0

/-- Restore the first pivot using only coordinates belonging to this row. -/
def rowFill (k β : ℕ) (hβ : 0<β) (r : Level (k*β))
    (u : FreePosition k β hβ r → ℝ) (i : Fin (rowLength (k*β) r.val.val)) : ℝ :=
  if h : ∀ s : Lattice.Diagonal k, (coefficientSystem k β hβ).pivot s≠⟨r,i⟩
    then u ⟨i,h⟩ else rowMass k β hβ r-∑ j,rowExtend k β hβ r u j

@[simp] theorem rowFill_free (k β : ℕ) (hβ : 0<β) (r : Level (k*β))
    (u : FreePosition k β hβ r → ℝ) (i : FreePosition k β hβ r) :
    rowFill k β hβ r u i.val=u i := by
  simp only [rowFill,dif_pos i.property]

 theorem extend_splitFreeRows (k β : ℕ) (hβ : 0<β)
    (v : (r : Level (k*β)) → FreePosition k β hβ r → ℝ)
    (r : Level (k*β)) (i : Fin (rowLength (k*β) r.val.val)) :
    (coefficientSystem k β hβ).extend ((splitFreeRows k β hβ).symm v) ⟨r,i⟩=
      rowExtend k β hβ r (v r) i := by
  unfold Elimination.System.extend rowExtend
  split_ifs <;> rfl

/-- The simultaneous reconstruction factors independently over rows. -/
theorem fill_splitFreeRows (k β : ℕ) (hβ : 0<β)
    (v : (r : Level (k*β)) → FreePosition k β hβ r → ℝ)
    (r : Level (k*β)) (i : Fin (rowLength (k*β) r.val.val)) :
    (coefficientSystem k β hβ).fill (fun s => (Lattice.weight k β s:ℝ))
      ((splitFreeRows k β hβ).symm v) ⟨r,i⟩=rowFill k β hβ r (v r) i := by
  by_cases hi : ∀ s : Lattice.Diagonal k, (coefficientSystem k β hβ).pivot s≠⟨r,i⟩
  · rw [(coefficientSystem k β hβ).fill_free _ _ ⟨⟨r,i⟩,hi⟩]
    simp only [rowFill,dif_pos hi,splitFreeRows_symm_apply]
  · rw [rowFill,dif_neg hi]
    obtain ⟨s,hs⟩ := not_forall.mp hi
    have he : (coefficientSystem k β hβ).pivot s=⟨r,i⟩ := Classical.not_not.mp hs
    have hr := congrArg Sigma.fst he
    rw [coefficientSystem_pivot_level] at hr
    change selectedLevel k β hβ s=r at hr
    rw [← he,(coefficientSystem k β hβ).fill_pivot,coefficientSystem_rowSum]
    have hb : (Lattice.weight k β s:ℝ)=rowMass k β hβ r := by
      rw [← hr,rowMass_selected]
    rw [hb]
    congr 1
    subst r
    apply sum_congr rfl
    intro j hj
    exact extend_splitFreeRows k β hβ v _ j

 theorem rowExtend_continuous (k β : ℕ) (hβ : 0<β) (r : Level (k*β)) :
    Continuous (rowExtend k β hβ r) := by
  apply continuous_pi
  intro i
  unfold rowExtend
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

 theorem rowFill_continuous (k β : ℕ) (hβ : 0<β) (r : Level (k*β)) :
    Continuous (rowFill k β hβ r) := by
  apply continuous_pi
  intro i
  unfold rowFill
  split_ifs
  · exact continuous_apply _
  · exact continuous_const.sub (continuous_finsetSum _ (fun j hj =>
      (continuous_apply j).comp (rowExtend_continuous k β hβ r)))

 theorem rowFill_injective (k β : ℕ) (hβ : 0<β) (r : Level (k*β)) :
    Function.Injective (rowFill k β hβ r) := by
  intro u v h
  funext i
  simpa only [rowFill_free] using congrFun h i.val

/-- Ordinary Lebesgue measure on unselected rows; a unit-coefficient sum slice
on selected rows. The next results identify these measures explicitly. -/
def rowSliceMeasure (k β : ℕ) (hβ : 0<β) (r : Level (k*β)) :
    Measure (Fin (rowLength (k*β) r.val.val) → ℝ) :=
  Measure.map (rowFill k β hβ r) volume

instance rowSliceMeasure_sigmaFinite (k β : ℕ) (hβ : 0<β) (r : Level (k*β)) :
    SigmaFinite (rowSliceMeasure k β hβ r) :=
  ((rowFill_continuous k β hβ r).measurableEmbedding (rowFill_injective k β hβ r)).sigmaFinite_map

 theorem rowSliceMeasure_product (k β : ℕ) (hβ : 0<β) :
    Measure.map (fun v : (r : Level (k*β)) → FreePosition k β hβ r → ℝ =>
      fun r => rowFill k β hβ r (v r)) volume =
        Measure.pi (rowSliceMeasure k β hβ) := by
  letI (r : Level (k*β)) : SigmaFinite (Measure.map (rowFill k β hβ r) volume) :=
    rowSliceMeasure_sigmaFinite k β hβ r
  exact Measure.pi_map_pi (fun r => (rowFill_continuous k β hβ r).measurable.aemeasurable)

 theorem integral_rowSliceProduct (k β : ℕ) (hβ : 0<β)
    (f : ((r : Level (k*β)) → Fin (rowLength (k*β) r.val.val) → ℝ) → ℝ) :
    (∫ x,f x ∂Measure.pi (rowSliceMeasure k β hβ))=
      ∫ v : (r : Level (k*β)) → FreePosition k β hβ r → ℝ,
        f (fun r => rowFill k β hβ r (v r)) := by
  rw [← rowSliceMeasure_product]
  have hc : Continuous (fun v : (r : Level (k*β)) → FreePosition k β hβ r → ℝ =>
      fun r => rowFill k β hβ r (v r)) :=
    continuous_pi (fun r => (rowFill_continuous k β hβ r).comp (continuous_apply r))
  have hi : Function.Injective (fun v : (r : Level (k*β)) → FreePosition k β hβ r → ℝ =>
      fun r => rowFill k β hβ r (v r)) := by
    intro u v h
    funext r
    exact rowFill_injective k β hβ r (congrFun h r)
  exact (hc.measurableEmbedding hi).integral_map f

/-- Rigorous full-row product-slice form of the original coefficient volume. -/
theorem leadingCoefficient_eq_productSlice (k β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient k β hβ =
      ∫ x, if Shape (fun p : Cell (k*β) => x p.1 p.2) then (1:ℝ) else 0
        ∂Measure.pi (rowSliceMeasure k β hβ) := by
  rw [integral_rowSliceProduct,leadingCoefficient_eq_rowIntegral]
  apply integral_congr_ae
  filter_upwards [] with v
  have he : (coefficientSystem k β hβ).fill (fun s => (Lattice.weight k β s:ℝ))
      ((splitFreeRows k β hβ).symm v)=fun p : Cell (k*β) => rowFill k β hβ p.1 (v p.1) p.2 := by
    funext p
    exact fill_splitFreeRows k β hβ v p.1 p.2
  rw [he]

end
end Moments.Pyramid
