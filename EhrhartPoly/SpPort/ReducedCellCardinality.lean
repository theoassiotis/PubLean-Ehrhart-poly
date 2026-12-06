import EhrhartPoly.SpPort.ReducedCellCoordinates
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The exact number of reduced symplectic coordinates before balance elimination -/

noncomputable section
namespace BaileyKeating
open Finset

/-- For fixed column `j`, the permitted row interval has length `4*(q-j)-1`. -/
def reducedCellColumnEquiv (q : ℕ) :
    ReducedCell (2*q) ≃ Σ j : Fin q, Fin (4*(q-j.val)-1) where
  toFun c := ⟨⟨c.val.2.val, by have h := c.property; unfold FreeCell at h; omega⟩,
    ⟨c.val.1.val-2*c.val.2.val, by
      change c.val.1.val-2*c.val.2.val < 4*(q-c.val.2.val)-1
      have h := c.property
      unfold FreeCell at h
      omega⟩⟩
  invFun p := reducedCellOfFree (m := 2*q) (r := p.2.val+2*p.1.val) (j := p.1.val)
    (by have hj := p.1.isLt; have hr := p.2.isLt; unfold FreeCell; omega)
  left_inv c := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      have h := c.property
      unfold FreeCell at h
      change c.val.1.val-2*c.val.2.val+2*c.val.2.val = c.val.1.val
      omega
    · rfl
  right_inv p := by
    rcases p with ⟨j, r⟩
    apply Sigma.ext
    · apply Fin.ext
      rfl
    · apply heq_of_eq
      apply Fin.ext
      change r.val+2*j.val-2*j.val = r.val
      omega

theorem sum_reducedColumnLengths (q : ℕ) :
    (∑ j : Fin q, (4*(q-j.val)-1)) = q*(2*q+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ih, show 4*(q+1)-1 = 4*q+3 by omega]
    ring

/-- The ambient reduced diamond has the source's `k*beta*(2*k*beta+1)` entries. -/
theorem card_reducedCell_even (q : ℕ) : Fintype.card (ReducedCell (2*q)) = q*(2*q+1) := by
  rw [Fintype.card_congr (reducedCellColumnEquiv q), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_reducedColumnLengths q

theorem finrank_reducedCellVector_even (q : ℕ) :
    Module.finrank ℝ (CellVector (2*q) ℝ) = q*(2*q+1) := by
  rw [Module.finrank_pi, card_reducedCell_even]

end BaileyKeating
