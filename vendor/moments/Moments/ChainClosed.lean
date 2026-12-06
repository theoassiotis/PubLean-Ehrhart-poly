import Moments.ChainLocality
import Mathlib.Topology.Constructions

namespace Moments.Chain
open Set
noncomputable section
variable (k h : ℕ) (hh : 0<h) (X : Level k h → Type*)
variable [∀ r,MeasurableSpace (X r)] [∀ r,TopologicalSpace (X r)]

/-- Reassembly of the cut and block rows is continuous coordinate by coordinate. -/
theorem joinRows_continuous :
    Continuous (fun p : Cuts k h hh X × ((b : Fin k) → InteriorBlock k h hh X b) =>
      joinRows k h hh X p.1 p.2) := by
  apply continuous_pi
  intro r
  obtain ⟨p,hp⟩ := (rowEquiv k h hh).surjective r
  cases p with
  | inl s =>
    have he : cutLevel k h hh s=r := hp
    clear hp
    subst r
    simpa only [joinRows_cut,Function.comp_def] using
      ((continuous_apply s).comp continuous_fst : Continuous
        (fun p : Cuts k h hh X × ((b : Fin k) → InteriorBlock k h hh X b) => p.1 s))
  | inr p =>
    rcases p with ⟨b,t⟩
    have he : internalLevel k h hh b t=r := hp
    clear hp
    subst r
    simpa only [joinRows_internal,Function.comp_def] using
      ((continuous_apply t).comp ((continuous_apply b).comp continuous_snd) : Continuous
        (fun p : Cuts k h hh X × ((b : Fin k) → InteriorBlock k h hh X b) => p.2 b t))

variable [∀ r,Zero (X r)]
variable (B : (r : Level k h) → X r → Prop)
variable (E : (r : EdgeIndex k h) → X r.val → X (nextLevel k h r) → Prop)

/-- Closed coordinate bounds and interlacing conditions yield closed blocks. -/
theorem blockShape_closed
    (hB : ∀ r,IsClosed {x | B r x})
    (hE : ∀ r,IsClosed {p : X r.val × X (nextLevel k h r) | E r p.1 p.2})
    (a : Cuts k h hh X) (b : Fin k) :
    IsClosed {v | BlockShape k h hh X B E a b v} := by
  classical
  have hc : Continuous (fun v : InteriorBlock k h hh X b =>
      joinRows k h hh X a (Pi.single b v)) :=
    (joinRows_continuous k h hh X).comp (continuous_const.prodMk (continuous_single b))
  simp only [BlockShape,setOf_and,setOf_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro t
    change IsClosed ((fun v : InteriorBlock k h hh X b => v t) ⁻¹'
      {x : X (internalLevel k h hh b t) | B (internalLevel k h hh b t) x})
    exact IsClosed.preimage (continuous_apply t) (hB (internalLevel k h hh b t))
  · apply isClosed_iInter
    intro r
    apply isClosed_iInter
    intro hr
    exact IsClosed.preimage (((continuous_apply r.val).comp hc).prodMk
      ((continuous_apply (nextLevel k h r)).comp hc)) (hE r)

end
end Moments.Chain
