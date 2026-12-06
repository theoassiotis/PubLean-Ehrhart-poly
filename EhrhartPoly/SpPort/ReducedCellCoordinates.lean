import EhrhartPoly.SpPort.Counting
import Mathlib.Data.Real.Basic

/-! # Finite coordinates for all entries of the reduced symplectic diamond -/

noncomputable section
namespace BaileyKeating

/-- All reduced cells, before the paper eliminates the weight-balance pivots. -/
def ReducedCell (m : ℕ) := {p : Fin (2*m) × Fin m // FreeCell m p.1.val p.2.val}

deriving instance Fintype, DecidableEq for ReducedCell

abbrev CellVector (m : ℕ) (R : Type*) := ReducedCell m → R

def reducedCellOfFree {m r j : ℕ} (h : FreeCell m r j) : ReducedCell m :=
  ⟨(⟨r, by unfold FreeCell at h; omega⟩, ⟨j, by unfold FreeCell at h; omega⟩), h⟩

def extendCellVector {R : Type*} [Zero R] {m : ℕ} (v : CellVector m R) : ℕ → ℕ → R :=
  fun r j => if h : FreeCell m r j then v (reducedCellOfFree h) else 0

def cellCoordinates {R : Type*} {m : ℕ} (x : ℕ → ℕ → R) : CellVector m R :=
  fun c => x c.val.1.val c.val.2.val

@[simp] theorem extendCellVector_cell {R : Type*} [Zero R] {m : ℕ}
    (v : CellVector m R) (c : ReducedCell m) :
    extendCellVector v c.val.1.val c.val.2.val = v c := by
  rw [extendCellVector, dif_pos c.property]
  rfl

theorem extendCellVector_padding {R : Type*} [Zero R] {m : ℕ}
    (v : CellVector m R) (r j : ℕ) (h : ¬ FreeCell m r j) :
    extendCellVector v r j = 0 := dif_neg h

@[simp] theorem cellCoordinates_extend {R : Type*} [Zero R] {m : ℕ}
    (v : CellVector m R) : cellCoordinates (extendCellVector v) = v := by
  funext c
  exact extendCellVector_cell v c

theorem extend_cellCoordinates {R : Type*} [Zero R] {m : ℕ} (x : ℕ → ℕ → R)
    (h : ∀ r j, ¬ FreeCell m r j → x r j = 0) :
    extendCellVector (cellCoordinates (m := m) x) = x := by
  funext r j
  by_cases hc : FreeCell m r j
  · rw [extendCellVector, dif_pos hc]
    rfl
  · rw [extendCellVector_padding _ _ _ hc, h r j hc]

theorem extendCellVector_map {R S : Type*} [Zero R] [Zero S] {m : ℕ}
    (f : R → S) (hf : f 0 = 0) (v : CellVector m R) :
    extendCellVector (fun c => f (v c)) = fun r j => f (extendCellVector v r j) := by
  funext r j
  by_cases hc : FreeCell m r j
  · simp only [extendCellVector, dif_pos hc]
  · simp only [extendCellVector, dif_neg hc, hf]

@[simp] theorem extendCellVector_zero {R : Type*} [Zero R] {m : ℕ} :
    extendCellVector (0 : CellVector m R) = 0 := by
  funext r j
  by_cases hc : FreeCell m r j <;> simp [extendCellVector, hc]

end BaileyKeating
