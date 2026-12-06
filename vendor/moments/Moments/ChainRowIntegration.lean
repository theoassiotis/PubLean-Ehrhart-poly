import Moments.ChainCoordinates

namespace Moments.Chain
open MeasureTheory
noncomputable section

/-- Separate product-indexed coordinates into a family of independent blocks. -/
def groupBlocks {B T : Type*} (X : B → T → Type*) [∀ b t,MeasurableSpace (X b t)] :
    ((p : B × T) → X p.1 p.2) ≃ᵐ ((b : B) → (t : T) → X b t) :=
  (MeasurableEquiv.piCongrLeft (fun p : B × T => X p.1 p.2)
    (Equiv.sigmaEquivProd B T)).symm.trans (MeasurableEquiv.piCurry X)

 theorem groupBlocks_preserving {B T : Type*} [Fintype B] [Fintype T]
    (X : B → T → Type*) [∀ b t,MeasurableSpace (X b t)]
    (μ : (b : B) → (t : T) → Measure (X b t)) [∀ b t,SigmaFinite (μ b t)] :
    MeasurePreserving (groupBlocks X) (Measure.pi (fun p : B × T => μ p.1 p.2))
      (Measure.pi (fun b => Measure.pi (μ b))) := by
  have h := measurePreserving_piCongrLeft (fun p : B × T => μ p.1 p.2)
    (Equiv.sigmaEquivProd B T)
  exact (Coordinates.piCurry_measurePreserving X μ).comp (h.symm _)

/-- Divide the row variables into the selected cuts and k independent interiors. -/
def groupRows (k h : ℕ) (hh : 0<h) (X : Level k h → Type*)
    [∀ r,MeasurableSpace (X r)] :
    ((r : Level k h) → X r) ≃ᵐ
      (((s : Fin (k-1)) → X (cutLevel k h hh s)) ×
        ((b : Fin k) → (t : Fin (h-1)) → X (internalLevel k h hh b t))) :=
  (MeasurableEquiv.piCongrLeft X (rowEquiv k h hh)).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun p => X (rowEquiv k h hh p))).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
        (groupBlocks (fun b t => X (internalLevel k h hh b t)))))

 theorem groupRows_preserving (k h : ℕ) (hh : 0<h) (X : Level k h → Type*)
    [∀ r,MeasurableSpace (X r)] (μ : (r : Level k h) → Measure (X r))
    [∀ r,SigmaFinite (μ r)] :
    MeasurePreserving (groupRows k h hh X) (Measure.pi μ)
      ((Measure.pi (fun s => μ (cutLevel k h hh s))).prod
        (Measure.pi (fun b => Measure.pi (fun t => μ (internalLevel k h hh b t))))) := by
  have h1 := measurePreserving_piCongrLeft μ (rowEquiv k h hh)
  have h2 := measurePreserving_sumPiEquivProdPi (fun p => μ (rowEquiv k h hh p))
  have h3 := (MeasurePreserving.id (Measure.pi (fun s => μ (cutLevel k h hh s)))).prod
    (groupBlocks_preserving (fun b t => X (internalLevel k h hh b t))
      (fun b t => μ (internalLevel k h hh b t)))
  exact h3.comp (h2.comp (h1.symm _))

@[simp] theorem groupRows_cut (k h : ℕ) (hh : 0<h) (X : Level k h → Type*)
    [∀ r,MeasurableSpace (X r)] (v : (r : Level k h) → X r) (s : Fin (k-1)) :
    (groupRows k h hh X v).1 s=v (cutLevel k h hh s) := rfl

@[simp] theorem groupRows_internal (k h : ℕ) (hh : 0<h) (X : Level k h → Type*)
    [∀ r,MeasurableSpace (X r)] (v : (r : Level k h) → X r) (b : Fin k) (t : Fin (h-1)) :
    (groupRows k h hh X v).2 b t=v (internalLevel k h hh b t) := rfl

/-- Exact Fubini disintegration at all selected rows simultaneously. -/
theorem integral_groupRows (k h : ℕ) (hh : 0<h) (X : Level k h → Type*)
    [∀ r,MeasurableSpace (X r)] (μ : (r : Level k h) → Measure (X r))
    [∀ r,SigmaFinite (μ r)] (f : ((r : Level k h) → X r) → ℝ)
    (hf : Integrable f (Measure.pi μ)) :
    (∫ x,f x ∂Measure.pi μ)=
      ∫ a,∫ v,f ((groupRows k h hh X).symm (a,v))
        ∂Measure.pi (fun b => Measure.pi (fun t => μ (internalLevel k h hh b t)))
        ∂Measure.pi (fun s => μ (cutLevel k h hh s)) := by
  have hg := (groupRows_preserving k h hh X μ).symm (groupRows k h hh X)
  calc
    _ = ∫ p,f ((groupRows k h hh X).symm p)
        ∂(Measure.pi (fun s => μ (cutLevel k h hh s))).prod
          (Measure.pi (fun b => Measure.pi (fun t => μ (internalLevel k h hh b t)))) :=
      (hg.integral_comp' f).symm
    _ = _ := integral_prod _ (hg.integrable_comp_of_integrable hf)

end
end Moments.Chain
