import Moments.SystemReindex
import Moments.BoundedCentral

namespace Moments.Pyramid
open Finset
noncomputable section

abbrev SquareCell (m : ℕ) := Fin m × Fin m
abbrev Level (m : ℕ) := {r : Fin (2*m) // 0<r.val}

def rowLength (m r : ℕ) : ℕ := if r≤m then r else 2*m-r
abbrev Cell (m : ℕ) := (r : Level m) × Fin (rowLength m r.val.val)

/-- Read a diagonal northeast, with increasing coordinate values. -/
def toSquare {m : ℕ} (p : Cell m) : SquareCell m := by
  let r := p.1.val.val
  let c := p.2.val
  have hr0 : 0<r := p.1.property
  have hr : r<2*m := p.1.val.isLt
  have hc : c<rowLength m r := p.2.isLt
  by_cases h : r≤m
  · have hc' : c<r := by simpa only [rowLength,if_pos h] using hc
    exact (⟨c,by omega⟩,⟨r-1-c,by omega⟩)
  · have hc' : c<2*m-r := by simpa only [rowLength,if_neg h] using hc
    exact (⟨r-m+c,by omega⟩,⟨m-1-c,by omega⟩)

/-- Every square cell belongs to exactly one diagonal. -/
def ofSquare {m : ℕ} (p : SquareCell m) : Cell m := by
  let r := p.1.val+p.2.val+1
  have hi := p.1.isLt
  have hj := p.2.isLt
  have hr0 : 0<r := by dsimp [r]; omega
  have hr : r<2*m := by dsimp [r]; omega
  refine ⟨⟨⟨r,hr⟩,hr0⟩,?_⟩
  by_cases h : r≤m
  · refine ⟨p.1.val,?_⟩
    simp only [rowLength,if_pos h]
    dsimp [r]
    omega
  · refine ⟨m-1-p.2.val,?_⟩
    simp only [rowLength,if_neg h]
    dsimp [r]
    omega

 theorem toSquare_ofSquare {m : ℕ} (p : SquareCell m) : toSquare (ofSquare p)=p := by
  have hi := p.1.isLt
  have hj := p.2.isLt
  by_cases h : p.1.val+p.2.val+1≤m
  · apply Prod.ext <;> apply Fin.ext <;> simp [toSquare,ofSquare,h] <;> omega
  · apply Prod.ext <;> apply Fin.ext <;> simp [toSquare,ofSquare,h] <;> omega

 theorem level_toSquare {m : ℕ} (p : Cell m) :
    (toSquare p).1.val+(toSquare p).2.val+1=p.1.val.val := by
  have hr0 := p.1.property
  have hr := p.1.val.isLt
  have hc := p.2.isLt
  by_cases h : p.1.val.val≤m
  · simp only [rowLength,if_pos h] at hc
    simp only [toSquare,if_pos h,dif_pos h]
    omega
  · simp only [rowLength,if_neg h] at hc
    simp only [toSquare,if_neg h,dif_neg h]
    omega

 theorem position_toSquare {m : ℕ} (p : Cell m) :
    p.2.val=if p.1.val.val≤m then (toSquare p).1.val else m-1-(toSquare p).2.val := by
  have hr0 := p.1.property
  have hr := p.1.val.isLt
  have hc := p.2.isLt
  by_cases h : p.1.val.val≤m
  · simp only [rowLength,if_pos h] at hc
    simp only [toSquare,if_pos h,dif_pos h]
  · simp only [rowLength,if_neg h] at hc
    simp only [toSquare,if_neg h,dif_neg h]
    omega

 theorem toSquare_injective (m : ℕ) : Function.Injective (@toSquare m) := by
  intro p q hpq
  have hl : p.1=q.1 := by
    apply Subtype.ext
    apply Fin.ext
    rw [← level_toSquare p,← level_toSquare q,hpq]
  have hc : p.2.val=q.2.val := by
    rw [position_toSquare p,position_toSquare q,hpq]
    rw [hl]
  apply Sigma.ext hl
  exact (Fin.heq_ext_iff (congrArg (fun r : Level m => rowLength m r.val.val) hl)).mpr hc

/-- A literal coordinate permutation between the two triangular halves and
an m-by-m square; it introduces no Jacobian factor. -/
def squareEquiv (m : ℕ) : Cell m ≃ SquareCell m where
  toFun := toSquare
  invFun := ofSquare
  left_inv p := toSquare_injective m (toSquare_ofSquare (toSquare p))
  right_inv := toSquare_ofSquare

 theorem squareEquiv_preserving (m : ℕ) :
    MeasureTheory.MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : SquareCell m => ℝ) (squareEquiv m))
      MeasureTheory.volume MeasureTheory.volume :=
  MeasureTheory.volume_measurePreserving_piCongrLeft _ _

end
end Moments.Pyramid
