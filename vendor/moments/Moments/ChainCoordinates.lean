import Moments.ProductCoordinates
import Mathlib.Data.Nat.ModEq

namespace Moments.Chain
open Finset MeasureTheory
noncomputable section

/-- Internal absolute row levels between the two empty endpoints. -/
abbrev Level (k h : ℕ) := {r : Fin (k*h) // 0<r.val}

/-- The k-1 selected cut rows. -/
def cutLevel (k h : ℕ) (hh : 0<h) (s : Fin (k-1)) : Level k h := by
  have hs := s.isLt
  refine ⟨⟨(s.val+1)*h,?_⟩,?_⟩
  · exact Nat.mul_lt_mul_of_pos_right (by omega) hh
  · positivity

/-- A row strictly between two successive cuts. -/
def internalLevel (k h : ℕ) (hh : 0<h) (b : Fin k) (t : Fin (h-1)) : Level k h := by
  have hb := b.isLt
  have ht := t.isLt
  refine ⟨⟨b.val*h+t.val+1,?_⟩,?_⟩
  · have hbh : (b.val+1)*h≤k*h := Nat.mul_le_mul_right h (by omega)
    have he : (b.val+1)*h=b.val*h+h := by ring
    have ht' : t.val+1<h := by omega
    omega
  · change 0<b.val*h+t.val+1
    omega

/-- Selected rows and block interiors partition all row coordinates. -/
def rowFromParts (k h : ℕ) (hh : 0<h) :
    Fin (k-1) ⊕ (Fin k × Fin (h-1)) → Level k h :=
  Sum.elim (cutLevel k h hh) (fun p => internalLevel k h hh p.1 p.2)

 theorem rowFromParts_bijective (k h : ℕ) (hh : 0<h) :
    Function.Bijective (rowFromParts k h hh) := by
  have hcut (s : Fin (k-1)) :
      (rowFromParts k h hh (.inl s)).val.val=(s.val+1)*h := rfl
  have hint (b : Fin k) (t : Fin (h-1)) :
      (rowFromParts k h hh (.inr (b,t))).val.val=b.val*h+(t.val+1) := by rfl
  constructor
  · intro a b he
    have he' := congrArg (fun r : Level k h => r.val.val) he
    cases a with
    | inl s =>
      cases b with
      | inl t =>
        simp only [hcut] at he'
        have hi : s.val=t.val := by nlinarith
        exact congrArg Sum.inl (Fin.ext hi)
      | inr p =>
        rcases p with ⟨b,t⟩
        simp only [hcut,hint] at he'
        have ht := t.isLt
        have hm := congrArg (fun n => n%h) he'
        simp only [Nat.mul_mod_left,Nat.mul_add_mod_self_right] at hm
        have ht' : t.val+1<h := by omega
        rw [Nat.mod_eq_of_lt ht'] at hm
        omega
    | inr p =>
      rcases p with ⟨a,s⟩
      cases b with
      | inl t =>
        simp only [hcut,hint] at he'
        have hs := s.isLt
        have hm := congrArg (fun n => n%h) he'
        simp only [Nat.mul_mod_left,Nat.mul_add_mod_self_right] at hm
        have hs' : s.val+1<h := by omega
        rw [Nat.mod_eq_of_lt hs'] at hm
        omega
      | inr q =>
        rcases q with ⟨b,t⟩
        simp only [hint] at he'
        have hs : s.val+1<h := by have := s.isLt; omega
        have ht : t.val+1<h := by have := t.isLt; omega
        have hq := congrArg (fun n => n/h) he'
        have hm := congrArg (fun n => n%h) he'
        rw [Nat.mul_comm a.val h,Nat.mul_comm b.val h,
          Nat.mul_add_div hh,Nat.mul_add_div hh,
          Nat.div_eq_of_lt hs,Nat.div_eq_of_lt ht] at hq
        rw [Nat.mul_add_mod_of_lt hs,Nat.mul_add_mod_of_lt ht] at hm
        have hab : a=b := Fin.ext (by omega)
        have hst : s=t := Fin.ext (by omega)
        subst b; subst t; rfl
  · intro r
    have hr0 := r.property
    have hr := r.val.isLt
    have hmod := Nat.mod_lt r.val.val hh
    have hdiv := Nat.mod_add_div r.val.val h
    by_cases hm : r.val.val%h=0
    · have hq0 : 0<r.val.val/h := by nlinarith
      have hq : r.val.val/h<k := Nat.div_lt_iff_lt_mul hh |>.mpr hr
      let s : Fin (k-1) := ⟨r.val.val/h-1,by omega⟩
      refine ⟨.inl s,?_⟩
      apply Subtype.ext
      apply Fin.ext
      change (s.val+1)*h=r.val.val
      dsimp [s]
      have hsub := Nat.sub_add_cancel hq0
      rw [hsub]
      nlinarith
    · let b : Fin k := ⟨r.val.val/h,Nat.div_lt_iff_lt_mul hh |>.mpr hr⟩
      let t : Fin (h-1) := ⟨r.val.val%h-1,by omega⟩
      refine ⟨.inr (b,t),?_⟩
      apply Subtype.ext
      apply Fin.ext
      change b.val*h+t.val+1=r.val.val
      dsimp [b,t]
      have hsub := Nat.sub_add_cancel (show 1≤r.val.val%h by omega)
      nlinarith

/-- The exact cut/interior coordinate reindexing, independent of row lengths. -/
def rowEquiv (k h : ℕ) (hh : 0<h) :
    Fin (k-1) ⊕ (Fin k × Fin (h-1)) ≃ Level k h :=
  Equiv.ofBijective (rowFromParts k h hh) (rowFromParts_bijective k h hh)

@[simp] theorem rowEquiv_cut (k h : ℕ) (hh : 0<h) (s : Fin (k-1)) :
    rowEquiv k h hh (.inl s)=cutLevel k h hh s := rfl

@[simp] theorem rowEquiv_internal (k h : ℕ) (hh : 0<h) (b : Fin k) (t : Fin (h-1)) :
    rowEquiv k h hh (.inr (b,t))=internalLevel k h hh b t := rfl

end
end Moments.Chain
