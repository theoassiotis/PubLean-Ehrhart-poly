import Moments.PyramidIntegrable
import Moments.PyramidConstraintRows
import Moments.ChainRowIntegration

namespace Moments.Pyramid
open MeasureTheory ContinuousGT
open scoped Classical
noncomputable section

/-- Absolute row levels are unchanged when the total length is factored as
k blocks of width 2β. -/
def chainLevelEquiv (k β : ℕ) : Chain.Level k (2*β) ≃ Level (k*β) where
  toFun r := ⟨⟨r.val.val,by have := r.val.isLt; nlinarith⟩,r.property⟩
  invFun r := ⟨⟨r.val.val,by have := r.val.isLt; nlinarith⟩,r.property⟩
  left_inv r := rfl
  right_inv r := rfl

 theorem chainLevel_cut (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k) :
    chainLevelEquiv k β (Chain.cutLevel k (2*β) (by omega) s)=selectedLevel k β hβ s := by
  apply Subtype.ext
  apply Fin.ext
  change (s.val+1)*(2*β)=2*(s.val+1)*β
  ring

 theorem chainLevel_internal_unselected (k β : ℕ) (hβ : 0<β)
    (b : Fin k) (t : Fin (2*β-1)) (s : Lattice.Diagonal k) :
    selectedLevel k β hβ s≠chainLevelEquiv k β (Chain.internalLevel k (2*β) (by omega) b t) := by
  intro he
  rw [← chainLevel_cut k β hβ s] at he
  have h := (chainLevelEquiv k β).injective he
  have h' : Chain.rowEquiv k (2*β) (by omega) (.inl s)=
      Chain.rowEquiv k (2*β) (by omega) (.inr (b,t)) := h
  have hbad := (Chain.rowEquiv k (2*β) (by omega)).injective h'
  cases hbad

abbrev ChainRow (k β : ℕ) (r : Chain.Level k (2*β)) :=
  Row (rowLength (k*β) (chainLevelEquiv k β r).val.val)

abbrev CutRows (k β : ℕ) (hβ : 0<β) :=
  (s : Lattice.Diagonal k) → ChainRow k β (Chain.cutLevel k (2*β) (by omega) s)

abbrev BlockRows (k β : ℕ) (hβ : 0<β) (b : Fin k) :=
  (t : Fin (2*β-1)) → ChainRow k β (Chain.internalLevel k (2*β) (by omega) b t)

/-- The selected rows carry their actual coordinate-slice measures. -/
def chainRowMeasure (k β : ℕ) (hβ : 0<β) (r : Chain.Level k (2*β)) :
    Measure (ChainRow k β r) := rowSliceMeasure k β hβ (chainLevelEquiv k β r)

instance chainRowMeasure_sigmaFinite (k β : ℕ) (hβ : 0<β) (r : Chain.Level k (2*β)) :
    SigmaFinite (chainRowMeasure k β hβ r) := rowSliceMeasure_sigmaFinite k β hβ _

 theorem chainRowMeasure_internal (k β : ℕ) (hβ : 0<β)
    (b : Fin k) (t : Fin (2*β-1)) :
    chainRowMeasure k β hβ (Chain.internalLevel k (2*β) (by omega) b t)=volume :=
  rowSliceMeasure_unselected k β hβ _ (chainLevel_internal_unselected k β hβ b t)

/-- Reassemble the complete pyramid from its distinct cut rows and interiors. -/
def joinCutRows (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (v : (b : Fin k) → BlockRows k β hβ b) : Cell (k*β) → ℝ :=
  fun p => (MeasurableEquiv.piCongrLeft
    (fun r : Level (k*β) => Row (rowLength (k*β) r.val.val)) (chainLevelEquiv k β))
      ((Chain.groupRows k (2*β) (by omega) (ChainRow k β)).symm (a,v)) p.1 p.2

/-- Fubini at precisely the k-1 selected rows: all k intervening blocks now
carry independent Lebesgue coordinates. This includes k=1 without a special
case and includes the even middle cut exactly once. -/
theorem leadingCoefficient_eq_cutIntegral (k β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient k β hβ =
      ∫ a : CutRows k β hβ,
        ∫ v : (b : Fin k) → BlockRows k β hβ b,
          if Shape (joinCutRows k β hβ a v) then (1:ℝ) else 0
          ∂volume
        ∂Measure.pi (fun s => chainRowMeasure k β hβ (Chain.cutLevel k (2*β) (by omega) s)) := by
  let E := MeasurableEquiv.piCongrLeft
    (fun r : Level (k*β) => Row (rowLength (k*β) r.val.val)) (chainLevelEquiv k β)
  have hE := measurePreserving_piCongrLeft (rowSliceMeasure k β hβ) (chainLevelEquiv k β)
  let f : ((r : Chain.Level k (2*β)) → ChainRow k β r) → ℝ :=
    fun x => if Shape (fun p : Cell (k*β) => E x p.1 p.2) then (1:ℝ) else 0
  have hi : Integrable f (Measure.pi (chainRowMeasure k β hβ)) :=
    hE.integrable_comp_of_integrable (productSlice_indicator_integrable k β hβ)
  rw [leadingCoefficient_eq_productSlice]
  calc
    _ = ∫ x,f x ∂Measure.pi (chainRowMeasure k β hβ) :=
      (hE.integral_comp' (fun x => if Shape (fun p : Cell (k*β) => x p.1 p.2) then (1:ℝ) else 0)).symm
    _ = ∫ a,∫ v,f ((Chain.groupRows k (2*β) (by omega) (ChainRow k β)).symm (a,v))
        ∂Measure.pi (fun b => Measure.pi (fun t => chainRowMeasure k β hβ
          (Chain.internalLevel k (2*β) (by omega) b t)))
        ∂Measure.pi (fun s => chainRowMeasure k β hβ (Chain.cutLevel k (2*β) (by omega) s)) :=
      Chain.integral_groupRows k (2*β) (by omega) (ChainRow k β) (chainRowMeasure k β hβ) f hi
    _ = _ := by
      simp_rw [chainRowMeasure_internal]
      rfl

end
end Moments.Pyramid
