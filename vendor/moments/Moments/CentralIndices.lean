import Moments.PyramidBlockVolumes

namespace Moments.Pyramid
noncomputable section

abbrev CentralIndex (β : ℕ) := Unit ⊕ (Fin (β-1) ⊕ Fin (β-1))

def centralMiddle (β : ℕ) (hβ : 0<β) : Fin (2*β-1) := ⟨β-1,by omega⟩
def centralLeft (β : ℕ) (j : Fin (β-1)) : Fin (2*β-1) := ⟨j.val,by have := j.isLt; omega⟩
def centralRight (β : ℕ) (j : Fin (β-1)) : Fin (2*β-1) := ⟨2*β-2-j.val,by have := j.isLt; omega⟩

/-- Split the odd central block into its middle row and two increasing
interior chains, reversing row levels on the right chain. -/
def centralIndexEquiv (β : ℕ) (hβ : 0<β) : CentralIndex β ≃ Fin (2*β-1) where
  toFun p := p.elim (fun _ => centralMiddle β hβ)
    (Sum.elim (centralLeft β) (centralRight β))
  invFun t := if hl : t.val<β-1 then .inr (.inl ⟨t.val,hl⟩)
    else if hm : t.val=β-1 then .inl () else .inr (.inr ⟨2*β-2-t.val,by have := t.isLt; omega⟩)
  left_inv p := by
    cases p with
    | inl u =>
      cases u
      simp [centralMiddle]
    | inr p =>
      cases p with
      | inl j =>
        have hj := j.isLt
        simp [centralLeft,hj]
      | inr j =>
        have hj := j.isLt
        have hl : ¬2*β-2-j.val<β-1 := by omega
        have hm : ¬2*β-2-j.val=β-1 := by omega
        simp only [Sum.elim_inr,centralRight,hl,hm,dite_false]
        congr 2
        apply Fin.ext
        dsimp only
        omega
  right_inv t := by
    dsimp only
    split_ifs with hl hm
    · apply Fin.ext
      rfl
    · apply Fin.ext
      exact hm.symm
    · apply Fin.ext
      have ht := t.isLt
      dsimp [centralRight]
      omega

@[simp] theorem centralIndexEquiv_middle (β : ℕ) (hβ : 0<β) :
    centralIndexEquiv β hβ (.inl ())=centralMiddle β hβ := rfl
@[simp] theorem centralIndexEquiv_left (β : ℕ) (hβ : 0<β) (j : Fin (β-1)) :
    centralIndexEquiv β hβ (.inr (.inl j))=centralLeft β j := rfl
@[simp] theorem centralIndexEquiv_right (β : ℕ) (hβ : 0<β) (j : Fin (β-1)) :
    centralIndexEquiv β hβ (.inr (.inr j))=centralRight β j := rfl

end
end Moments.Pyramid
