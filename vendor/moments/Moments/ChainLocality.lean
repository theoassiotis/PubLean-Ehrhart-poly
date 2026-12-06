import Moments.ChainRowIntegration

namespace Moments.Chain
open Finset MeasureTheory
noncomputable section
variable (k h : ℕ) (hh : 0<h) (X : Level k h → Type*) [∀ r,MeasurableSpace (X r)]

abbrev Cuts := (s : Fin (k-1)) → X (cutLevel k h hh s)
abbrev InteriorBlock (b : Fin k) := (t : Fin (h-1)) → X (internalLevel k h hh b t)

def joinRows (a : Cuts k h hh X) (v : (b : Fin k) → InteriorBlock k h hh X b) :
    (r : Level k h) → X r := (groupRows k h hh X).symm (a,v)

@[simp] theorem joinRows_cut (a : Cuts k h hh X) (v : (b : Fin k) → InteriorBlock k h hh X b)
    (s : Fin (k-1)) : joinRows k h hh X a v (cutLevel k h hh s)=a s := by
  have h := congrArg (fun p : Cuts k h hh X × ((b : Fin k) → InteriorBlock k h hh X b) => p.1 s)
    ((groupRows k h hh X).apply_symm_apply (a,v))
  exact h

@[simp] theorem joinRows_internal (a : Cuts k h hh X) (v : (b : Fin k) → InteriorBlock k h hh X b)
    (b : Fin k) (t : Fin (h-1)) : joinRows k h hh X a v (internalLevel k h hh b t)=v b t := by
  have h := congrArg (fun p : Cuts k h hh X × ((b : Fin k) → InteriorBlock k h hh X b) => p.2 b t)
    ((groupRows k h hh X).apply_symm_apply (a,v))
  exact h

/-- Consecutive-row edges, with both endpoints internal to the complete chain. -/
abbrev EdgeIndex := {r : Level k h // r.val.val+1<k*h}

def nextLevel (r : EdgeIndex k h) : Level k h :=
  ⟨⟨r.val.val.val+1,r.property⟩,by change 0<r.val.val.val+1; omega⟩

def edgeBlock (r : EdgeIndex k h) : Fin k :=
  ⟨r.val.val.val/h,(Nat.div_lt_iff_lt_mul hh).mpr r.val.val.isLt⟩

 theorem internalLevel_div (b : Fin k) (t : Fin (h-1)) :
    (internalLevel k h hh b t).val.val/h=b.val := by
  change (b.val*h+(t.val+1))/h=b.val
  rw [Nat.mul_comm b.val h,Nat.mul_add_div hh,Nat.div_eq_of_lt (by have := t.isLt; omega),Nat.add_zero]

 theorem internalLevel_pred_div (b : Fin k) (t : Fin (h-1)) :
    ((internalLevel k h hh b t).val.val-1)/h=b.val := by
  change (b.val*h+t.val+1-1)/h=b.val
  rw [Nat.add_sub_cancel,Nat.mul_comm b.val h,Nat.mul_add_div hh,
    Nat.div_eq_of_lt (by have := t.isLt; omega),Nat.add_zero]

/-- Any internal left endpoint of an edge belongs to that edge's block. -/
theorem edge_left_block (r : EdgeIndex k h) (b : Fin k) (t : Fin (h-1))
    (he : internalLevel k h hh b t=r.val) : b=edgeBlock k h hh r := by
  apply Fin.ext
  rw [← internalLevel_div k h hh b t,he]
  rfl

/-- A right endpoint in the next block would be a cut, so an internal right
endpoint still belongs to the current edge's block. -/
theorem edge_right_block (r : EdgeIndex k h) (b : Fin k) (t : Fin (h-1))
    (he : internalLevel k h hh b t=nextLevel k h r) : b=edgeBlock k h hh r := by
  apply Fin.ext
  rw [← internalLevel_pred_div k h hh b t,he]
  change (r.val.val.val+1-1)/h=r.val.val.val/h
  rw [Nat.add_sub_cancel]

/-- Agreement on cuts and one block determines both endpoints of every edge
assigned to that block. -/
theorem edge_values_local (a : Cuts k h hh X)
    (u v : (b : Fin k) → InteriorBlock k h hh X b) (r : EdgeIndex k h)
    (hv : u (edgeBlock k h hh r)=v (edgeBlock k h hh r)) :
    joinRows k h hh X a u r.val=joinRows k h hh X a v r.val ∧
      joinRows k h hh X a u (nextLevel k h r)=joinRows k h hh X a v (nextLevel k h r) := by
  constructor
  · obtain ⟨p,hp⟩ := (rowEquiv k h hh).surjective r.val
    cases p with
    | inl s =>
      have he : cutLevel k h hh s=r.val := hp
      rw [← he,joinRows_cut,joinRows_cut]
    | inr p =>
      rcases p with ⟨b,t⟩
      have he : internalLevel k h hh b t=r.val := hp
      have hb := edge_left_block k h hh r b t he
      subst b
      rw [← he,joinRows_internal,joinRows_internal,hv]
  · obtain ⟨p,hp⟩ := (rowEquiv k h hh).surjective (nextLevel k h r)
    cases p with
    | inl s =>
      have he : cutLevel k h hh s=nextLevel k h r := hp
      rw [← he,joinRows_cut,joinRows_cut]
    | inr p =>
      rcases p with ⟨b,t⟩
      have he : internalLevel k h hh b t=nextLevel k h r := hp
      have hb := edge_right_block k h hh r b t he
      subst b
      rw [← he,joinRows_internal,joinRows_internal,hv]

variable [∀ r,Zero (X r)]
variable (B : (r : Level k h) → X r → Prop)
variable (E : (r : EdgeIndex k h) → X r.val → X (nextLevel k h r) → Prop)

/-- Direct conditions on all rows and all adjacent pairs. -/
def Shape (x : (r : Level k h) → X r) : Prop :=
  (∀ r,B r (x r)) ∧ ∀ r,E r (x r.val) (x (nextLevel k h r))

/-- Conditions involving this block, with all other blocks set to zero.
Locality proves those zero values are never read by a condition in this block. -/
def BlockShape (a : Cuts k h hh X) (b : Fin k) (v : InteriorBlock k h hh X b) : Prop :=
  (∀ t,B (internalLevel k h hh b t) (v t)) ∧
  ∀ r : EdgeIndex k h,edgeBlock k h hh r=b →
    E r (joinRows k h hh X a (Pi.single b v) r.val)
      (joinRows k h hh X a (Pi.single b v) (nextLevel k h r))

/-- The complete chain conditions factor over independent block interiors,
conditional on the distinct selected rows. -/
theorem shape_iff_blocks (a : Cuts k h hh X) (v : (b : Fin k) → InteriorBlock k h hh X b) :
    Shape k h X B E (joinRows k h hh X a v) ↔
      (∀ s,B (cutLevel k h hh s) (a s)) ∧
        ∀ b,BlockShape k h hh X B E a b (v b) := by
  classical
  have hlocal (b : Fin k) (r : EdgeIndex k h) (hr : edgeBlock k h hh r=b) :=
    edge_values_local k h hh X a v (Pi.single b (v b)) r (by rw [hr,Pi.single_eq_same])
  constructor
  · rintro ⟨hb,he⟩
    refine ⟨?_,?_⟩
    · intro s
      simpa only [joinRows_cut] using hb (cutLevel k h hh s)
    · intro b
      refine ⟨?_,?_⟩
      · intro t
        simpa only [joinRows_internal] using hb (internalLevel k h hh b t)
      · intro r hr
        have hl := hlocal b r hr
        rw [← hl.1,← hl.2]
        exact he r
  · rintro ⟨ha,hv⟩
    refine ⟨?_,?_⟩
    · intro r
      obtain ⟨p,hp⟩ := (rowEquiv k h hh).surjective r
      cases p with
      | inl s =>
        have he : cutLevel k h hh s=r := hp
        subst r
        simpa only [rowEquiv_cut,joinRows_cut] using ha s
      | inr p =>
        rcases p with ⟨b,t⟩
        have he : internalLevel k h hh b t=r := hp
        subst r
        simpa only [rowEquiv_internal,joinRows_internal] using (hv b).1 t
    · intro r
      have he := (hv (edgeBlock k h hh r)).2 r rfl
      have hl := hlocal (edgeBlock k h hh r) r rfl
      rw [← hl.1,← hl.2] at he
      exact he

end
end Moments.Chain
