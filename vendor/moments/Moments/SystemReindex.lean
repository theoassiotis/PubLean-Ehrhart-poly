import Moments.SliceMeasure

namespace Moments.Elimination.System
open Finset MeasureTheory
noncomputable section
variable {I I' J : Type*} [Fintype I] [Fintype I'] [Fintype J]

/-- Transport coordinates without changing the constraint labels or masses. -/
def reindex (S : Moments.Elimination.System I J) (e : I' ≃ I) : Moments.Elimination.System I' J where
  label i := S.label (e i)
  pivot j := e.symm (S.pivot j)
  label_pivot j := by simpa using S.label_pivot j

variable (S : Moments.Elimination.System I J) (e : I' ≃ I)

def freeReindexEquiv : (S.reindex e).Free ≃ S.Free where
  toFun i := ⟨e i.val,fun j h => i.property j (e.injective (by simpa [reindex] using h))⟩
  invFun i := ⟨e.symm i.val,fun j h => i.property j (by simpa [reindex] using congrArg e h)⟩
  left_inv i := Subtype.ext (e.symm_apply_apply _)
  right_inv i := Subtype.ext (e.apply_symm_apply _)

 theorem fibreSum_reindex (u : I → ℝ) (j : J) :
    (S.reindex e).fibreSum (fun i => u (e i)) j=S.fibreSum u j := by
  classical
  unfold fibreSum
  apply sum_bij (fun i hi => e i)
  · intro i hi
    simpa only [mem_fibre,reindex] using hi
  · intro i hi k hk he
    exact e.injective he
  · intro i hi
    refine ⟨e.symm i,?_,e.apply_symm_apply i⟩
    simpa only [mem_fibre,reindex,e.apply_symm_apply] using hi
  · intro i hi
    rfl

/-- Unit-coefficient pivot reconstruction commutes with the coordinate bijection. -/
theorem fill_reindex (b : J → ℝ) (v : S.Free → ℝ) :
    (S.reindex e).fill b (fun i => v (S.freeReindexEquiv e i)) =
      fun i => S.fill b v (e i) := by
  apply (S.reindex e).determined b
  · exact (S.reindex e).fibreSum_fill b _
  · intro j
    rw [S.fibreSum_reindex e,S.fibreSum_fill]
  · intro i
    rw [(S.reindex e).fill_free]
    exact (S.fill_free b v (S.freeReindexEquiv e i)).symm

/-- Reindexing the free coordinates preserves their Lebesgue measure. -/
theorem freeReindex_preserving :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : S.Free => ℝ)
      (S.freeReindexEquiv e)) volume volume :=
  volume_measurePreserving_piCongrLeft _ _

/-- Every integrand on the reconstructed constraint space transforms by the
literal coordinate permutation; no factor is introduced in the free measure. -/
theorem integral_fill_reindex (b : J → ℝ) (f : (I' → ℝ) → ℝ) :
    (∫ v : (S.reindex e).Free → ℝ, f ((S.reindex e).fill b v)) =
      ∫ v : S.Free → ℝ, f (fun i => S.fill b v (e i)) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : S.Free => ℝ) (S.freeReindexEquiv e)
  have hE : MeasurePreserving E.symm volume volume := (S.freeReindex_preserving e).symm E
  calc
    _ = ∫ v : S.Free → ℝ, f ((S.reindex e).fill b (E.symm v)) :=
      (hE.integral_comp' (fun v => f ((S.reindex e).fill b v))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with v
      change f ((S.reindex e).fill b (fun i => v (S.freeReindexEquiv e i)))=_
      rw [S.fill_reindex e]

end
end Moments.Elimination.System
