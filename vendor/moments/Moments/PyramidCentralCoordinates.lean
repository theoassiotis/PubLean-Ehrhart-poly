import Moments.CentralIndices
import Moments.PyramidRightRows

namespace Moments.Pyramid
open MeasureTheory ContinuousGT
noncomputable section

abbrev CentralRow (k β : ℕ) (hβ : 0<β) (b : Fin k) (t : Fin (2*β-1)) :=
  ChainRow k β (Chain.internalLevel k (2*β) (by omega) b t)

 theorem central_middle_rowLength (k β : ℕ) (hβ : 0<β) (b : Fin k) (hc : k=2*b.val+1) :
    rowLength (k*β) (chainLevelEquiv k β
      (Chain.internalLevel k (2*β) (by omega) b (centralMiddle β hβ))).val.val=
        b.val*(2*β)+(β-1)+1 := by
  change rowLength (k*β) (b.val*(2*β)+(β-1)+1)=_
  have hm : k*β=b.val*(2*β)+β := by
    calc
      k*β=(2*b.val+1)*β := congrArg (fun n => n*β) hc
      _=b.val*(2*β)+β := by ring
  have hh := Nat.sub_add_cancel hβ
  have he : b.val*(2*β)+(β-1)+1=k*β := by omega
  rw [he]
  exact if_pos (le_refl _)

 theorem central_left_rowLength (k β : ℕ) (hβ : 0<β) (b : Fin k) (hc : k=2*b.val+1)
    (j : Fin (β-1)) :
    rowLength (k*β) (chainLevelEquiv k β
      (Chain.internalLevel k (2*β) (by omega) b (centralLeft β j))).val.val=
        b.val*(2*β)+j.val+1 := by
  change rowLength (k*β) (b.val*(2*β)+j.val+1)=_
  have hm : k*β=b.val*(2*β)+β := by
    calc
      k*β=(2*b.val+1)*β := congrArg (fun n => n*β) hc
      _=b.val*(2*β)+β := by ring
  have hj := j.isLt
  exact if_pos (by omega)

 theorem central_right_rowLength (k β : ℕ) (hβ : 0<β) (b : Fin k) (hc : k=2*b.val+1)
    (j : Fin (β-1)) :
    rowLength (k*β) (chainLevelEquiv k β
      (Chain.internalLevel k (2*β) (by omega) b (centralRight β j))).val.val=
        b.val*(2*β)+j.val+1 := by
  change rowLength (k*β) (b.val*(2*β)+(2*β-2-j.val)+1)=_
  have hm : k*β=b.val*(2*β)+β := by
    calc
      k*β=(2*b.val+1)*β := congrArg (fun n => n*β) hc
      _=b.val*(2*β)+β := by ring
  have hj := j.isLt
  unfold rowLength
  rw [if_neg (by omega)]
  omega

/-- First partition the central block's row indices, without casting widths. -/
def centralRawEquiv (k β : ℕ) (hβ : 0<β) (b : Fin k) :
    BlockRows k β hβ b ≃ᵐ
      ((Unit → CentralRow k β hβ b (centralMiddle β hβ)) ×
        (((j : Fin (β-1)) → CentralRow k β hβ b (centralLeft β j)) ×
          ((j : Fin (β-1)) → CentralRow k β hβ b (centralRight β j)))) :=
  (MeasurableEquiv.piCongrLeft (CentralRow k β hβ b) (centralIndexEquiv β hβ)).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi
      (fun p => CentralRow k β hβ b (centralIndexEquiv β hβ p))).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
          (MeasurableEquiv.sumPiEquivProdPi
            (fun p => CentralRow k β hβ b ((centralIndexEquiv β hβ) (.inr p))))))

 theorem centralRawEquiv_preserving (k β : ℕ) (hβ : 0<β) (b : Fin k) :
    MeasurePreserving (centralRawEquiv k β hβ b) volume volume := by
  have h1 := volume_measurePreserving_piCongrLeft (CentralRow k β hβ b) (centralIndexEquiv β hβ)
  have h2 := volume_measurePreserving_sumPiEquivProdPi
    (fun p => CentralRow k β hβ b (centralIndexEquiv β hβ p))
  have h3 := (MeasurePreserving.id (volume : Measure (Unit → CentralRow k β hβ b (centralMiddle β hβ)))).prod
    (volume_measurePreserving_sumPiEquivProdPi
      (fun p => CentralRow k β hβ b (centralIndexEquiv β hβ (.inr p))))
  exact h3.comp (h2.comp (h1.symm _))

/-- The actual central block is parametrized by its common top row and the
two independent GT interiors. This includes β=1, where both interiors are empty. -/
def centralBlockEquiv (k β : ℕ) (hβ : 0<β) (b : Fin k) (hc : k=2*b.val+1) :
    BlockRows k β hβ b ≃ᵐ
      (Row (b.val*(2*β)+(β-1)+1) ×
        (Interior (b.val*(2*β)) (β-1) × Interior (b.val*(2*β)) (β-1))) :=
  (centralRawEquiv k β hβ b).trans (MeasurableEquiv.prodCongr
    ((MeasurableEquiv.piUnique (fun _ : Unit => CentralRow k β hβ b (centralMiddle β hβ))).trans
      (rowCastEquiv (central_middle_rowLength k β hβ b hc)))
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrRight (fun j => rowCastEquiv (central_left_rowLength k β hβ b hc j)))
      (MeasurableEquiv.piCongrRight (fun j => rowCastEquiv (central_right_rowLength k β hβ b hc j)))))

 theorem centralBlockEquiv_preserving (k β : ℕ) (hβ : 0<β) (b : Fin k) (hc : k=2*b.val+1) :
    MeasurePreserving (centralBlockEquiv k β hβ b hc) volume volume := by
  have htop := (rowCastEquiv_preserving (central_middle_rowLength k β hβ b hc)).comp
    (volume_preserving_piUnique (fun _ : Unit => CentralRow k β hβ b (centralMiddle β hβ)))
  have hleft := volume_preserving_pi (fun j => rowCastEquiv_preserving (central_left_rowLength k β hβ b hc j))
  have hright := volume_preserving_pi (fun j => rowCastEquiv_preserving (central_right_rowLength k β hβ b hc j))
  exact (htop.prod (hleft.prod hright)).comp (centralRawEquiv_preserving k β hβ b)

 theorem centralBlockEquiv_top (k β : ℕ) (hβ : 0<β) (b : Fin k) (hc : k=2*b.val+1)
    (v : BlockRows k β hβ b) :
    (centralBlockEquiv k β hβ b hc v).1=
      castRow (central_middle_rowLength k β hβ b hc) (v (centralMiddle β hβ)) := rfl

 theorem centralBlockEquiv_left (k β : ℕ) (hβ : 0<β) (b : Fin k) (hc : k=2*b.val+1)
    (v : BlockRows k β hβ b) (j : Fin (β-1)) :
    (centralBlockEquiv k β hβ b hc v).2.1 j=
      castRow (central_left_rowLength k β hβ b hc j) (v (centralLeft β j)) := rfl

 theorem centralBlockEquiv_right (k β : ℕ) (hβ : 0<β) (b : Fin k) (hc : k=2*b.val+1)
    (v : BlockRows k β hβ b) (j : Fin (β-1)) :
    (centralBlockEquiv k β hβ b hc v).2.2 j=
      castRow (central_right_rowLength k β hβ b hc j) (v (centralRight β j)) := rfl

end
end Moments.Pyramid
