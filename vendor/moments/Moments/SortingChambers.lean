import Moments.SlicePermutation
import Moments.ExplicitGTVolumes
import Mathlib.Data.Finset.Sort

namespace Moments.Slices
open Set Finset MeasureTheory
open scoped Classical
noncomputable section

 theorem rowPerm_range {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    Set.range (rowPerm σ x)=Set.range x := by
  have he : rowPerm σ x=x ∘ σ := funext (rowPerm_apply σ x)
  rw [he,Set.range_comp,σ.surjective.range_eq,Set.image_univ]

/-- Distinct real coordinates have a unique increasing permutation. -/
theorem exists_unique_sorting {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    ∃! σ : Equiv.Perm (Fin n),StrictMono (rowPerm σ x) := by
  let S : Finset ℝ := Finset.univ.image x
  have hcard : S.card=n := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hx,Finset.card_univ,Fintype.card_fin]
  let E : Fin n ≃ ↥S := Equiv.ofBijective
    (fun i => (⟨x i,mem_image.mpr ⟨i,mem_univ i,rfl⟩⟩ : ↥S)) (by
      constructor
      · intro i j he
        exact hx (congrArg Subtype.val he)
      · intro y
        obtain ⟨i,hi,he⟩ := mem_image.mp y.property
        exact ⟨i,Subtype.ext he⟩)
  let σ : Equiv.Perm (Fin n) := (S.orderIsoOfFin hcard).toEquiv.trans E.symm
  have hval (i : Fin n) : x (σ i)=S.orderEmbOfFin hcard i :=
    congrArg Subtype.val (E.apply_symm_apply (S.orderIsoOfFin hcard i))
  have hσ : StrictMono (rowPerm σ x) := by
    intro i j hij
    rw [rowPerm_apply,rowPerm_apply,hval,hval]
    exact (S.orderEmbOfFin hcard).strictMono hij
  refine ⟨σ,hσ,?_⟩
  intro τ hτ
  have hr : Set.range (rowPerm τ x)=Set.range (rowPerm σ x) := by
    rw [rowPerm_range,rowPerm_range]
  have he := (hτ.range_inj_of_wellFoundedLT hσ).mp hr
  apply Equiv.ext
  intro i
  apply hx
  simpa only [rowPerm_apply] using congrFun he i

 theorem strictChamber_measurable (n : ℕ) : MeasurableSet {x : Fin n → ℝ | StrictMono x} := by
  simp only [StrictMono,setOf_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
    MeasurableSet.iInter (fun hij => (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet)))

 theorem chamber_measurable (n : ℕ) : MeasurableSet {x : Fin n → ℝ | Monotone x} := by
  simp only [Monotone,setOf_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
    MeasurableSet.iInter (fun hij => (isClosed_le (continuous_apply i) (continuous_apply j)).measurableSet)))

/-- Ties are null under the normalized sum slice itself. -/
theorem sumMeasure_ae_injective (r : ℕ) (c : ℝ) :
    ∀ᵐ x ∂sumMeasure r c,Function.Injective x := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i=j
  · exact Filter.Eventually.of_forall (fun x h => hij)
  · have h := measure_eq_zero_iff_ae_notMem.mp (sumMeasure_tie_null c i j hij)
    filter_upwards [h] with x hx he
    exact (hx he).elim

/-- The strict Weyl chambers indexed by permutations form a partition outside
the slice-null collision locus. -/
theorem sum_sorting_indicators (r : ℕ) (c : ℝ) (F : (Fin (r+1) → ℝ) → ℝ) :
    ∀ᵐ x ∂sumMeasure r c,
      (∑ σ : Equiv.Perm (Fin (r+1)),if StrictMono (rowPerm σ x) then F x else 0)=F x := by
  filter_upwards [sumMeasure_ae_injective r c] with x hx
  obtain ⟨σ,hσ,hunique⟩ := exists_unique_sorting x hx
  rw [sum_eq_single σ]
  · exact if_pos hσ
  · intro τ hτ hne
    exact if_neg (fun h => hne (hunique τ h))
  · intro h
    exact (h (mem_univ σ)).elim

end
end Moments.Slices
