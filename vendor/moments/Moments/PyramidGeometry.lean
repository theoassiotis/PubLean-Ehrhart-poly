import Moments.PyramidCoordinates

namespace Moments.Pyramid
open ContinuousGT
noncomputable section

/-- Zero-based square lookup; outside entries do not carry coordinates. -/
def grid {m : ℕ} (x : SquareCell m → ℝ) (i j : ℕ) : ℝ :=
  if h : i<m ∧ j<m then x (⟨i,h.1⟩,⟨j,h.2⟩) else 0

def value {m : ℕ} (v : Cell m → ℝ) (r c : ℕ) : ℝ :=
  if h : 0<r ∧ r<2*m ∧ c<rowLength m r then
    v ⟨⟨⟨r,h.2.1⟩,h.1⟩,⟨c,h.2.2⟩⟩ else 0

@[simp] theorem grid_cell {m : ℕ} (x : SquareCell m → ℝ) (i j : Fin m) :
    grid x i.val j.val=x (i,j) := by simp [grid,i.isLt,j.isLt]

 theorem value_upper {m : ℕ} (x : SquareCell m → ℝ) {r c : ℕ}
    (hr : 0<r) (hrm : r≤m) (hc : c<r) :
    value (fun p => x (toSquare p)) r c=grid x c (r-1-c) := by
  have hn : r<2*m := by omega
  have hpos : 0<r ∧ r<2*m ∧ c<rowLength m r := by
    simp only [rowLength,if_pos hrm]
    exact ⟨hr,hn,hc⟩
  have hs : c<m ∧ r-1-c<m := by omega
  simp only [value,dif_pos hpos,toSquare,dif_pos hrm,grid,dif_pos hs]

 theorem value_lower {m : ℕ} (x : SquareCell m → ℝ) {r c : ℕ}
    (hmr : m≤r) (hr : r<2*m) (hc : c<2*m-r) :
    value (fun p => x (toSquare p)) r c=grid x (r-m+c) (m-1-c) := by
  by_cases he : r=m
  · subst r
    rw [value_upper x (by omega) (le_refl _) (by omega)]
    simp
  · have hlt : ¬r≤m := by omega
    have hpos : 0<r ∧ r<2*m ∧ c<rowLength m r := by
      simp only [rowLength,if_neg hlt]
      exact ⟨by omega,hr,hc⟩
    have hs : r-m+c<m ∧ m-1-c<m := by omega
    simp only [value,dif_pos hpos,toSquare,dif_neg hlt,grid,dif_pos hs]

/-- The direct square inequalities in Definition 2.10, with zero-based positions. -/
def SquareShape {m : ℕ} (x : SquareCell m → ℝ) : Prop :=
  (∀ p,0≤x p ∧ x p≤1) ∧
  (∀ i i' j : Fin m, i.val+1=i'.val → x (i,j)≤x (i',j)) ∧
  (∀ i j j' : Fin m, j.val+1=j'.val → x (i,j')≤x (i,j))

/-- Direct bounded two-chain conditions on consecutive diagonals. -/
def Shape {m : ℕ} (v : Cell m → ℝ) : Prop :=
  (∀ p,0≤v p ∧ v p≤1) ∧
  (∀ r,0<r → r<m → ∀ c,c<r →
    value v (r+1) c≤value v r c ∧ value v r c≤value v (r+1) (c+1)) ∧
  (∀ r,m≤r → r<2*m-1 → ∀ c,c<2*m-r-1 →
    value v r c≤value v (r+1) c ∧ value v (r+1) c≤value v r (c+1))

 theorem squareShape_grid_rows {m : ℕ} {x : SquareCell m → ℝ} (hx : SquareShape x)
    {i j : ℕ} (hi : i+1<m) (hj : j<m) : grid x i j≤grid x (i+1) j := by
  simpa only [grid,dif_pos (show i<m ∧ j<m by omega),dif_pos (show i+1<m ∧ j<m from ⟨hi,hj⟩)] using
    hx.2.1 ⟨i,by omega⟩ ⟨i+1,hi⟩ ⟨j,hj⟩ rfl

 theorem squareShape_grid_cols {m : ℕ} {x : SquareCell m → ℝ} (hx : SquareShape x)
    {i j : ℕ} (hi : i<m) (hj : j+1<m) : grid x i (j+1)≤grid x i j := by
  simpa only [grid,dif_pos (show i<m ∧ j<m by omega),dif_pos (show i<m ∧ j+1<m from ⟨hi,hj⟩)] using
    hx.2.2 ⟨i,hi⟩ ⟨j,by omega⟩ ⟨j+1,hj⟩ rfl

 theorem shape_of_squareShape {m : ℕ} {x : SquareCell m → ℝ} (hx : SquareShape x) :
    Shape (fun p => x (toSquare p)) := by
  refine ⟨fun p => hx.1 _,?_,?_⟩
  · intro r hr hrm c hc
    rw [value_upper x (by omega) (by omega) (by omega),value_upper x hr (by omega) hc,
      value_upper x (by omega) (by omega) (by omega)]
    have h0 : r+1-1-c=(r-1-c)+1 := by omega
    have h1 : r+1-1-(c+1)=r-1-c := by omega
    rw [h0,h1]
    exact ⟨squareShape_grid_cols hx (by omega) (by omega),
      squareShape_grid_rows hx (by omega) (by omega)⟩
  · intro r hmr hr c hc
    rw [value_lower x hmr (by omega) (by omega),value_lower x (by omega) (by omega) (by omega),
      value_lower x hmr (by omega) (by omega)]
    have h0 : r+1-m+c=(r-m+c)+1 := by omega
    have h1 : r-m+(c+1)=(r-m+c)+1 := by omega
    have h2 : m-1-c=(m-1-(c+1))+1 := by omega
    rw [h0,h1,h2]
    exact ⟨squareShape_grid_rows hx (by omega) (by omega),
      squareShape_grid_cols hx (by omega) (by omega)⟩

 theorem squareShape_of_shape {m : ℕ} (x : SquareCell m → ℝ)
    (hv : Shape (fun p => x (toSquare p))) : SquareShape x := by
  refine ⟨?_,?_,?_⟩
  · intro p
    simpa only [toSquare_ofSquare] using hv.1 (ofSquare p)
  · intro i i' j hii
    have hi := i.isLt
    have hi' := i'.isLt
    have hj := j.isLt
    let r := i.val+j.val+1
    have hr : 0<r := by dsimp [r]; omega
    have hrtop : r<2*m-1 := by dsimp [r]; omega
    by_cases h : r<m
    · have H := (hv.2.1 r hr h i.val (by dsimp [r]; omega)).2
      rw [value_upper x hr (by omega) (by dsimp [r]; omega),
        value_upper x (by omega) (by omega) (by dsimp [r]; omega)] at H
      have h0 : r-1-i.val=j.val := by dsimp [r]; omega
      have h1 : r+1-1-(i.val+1)=j.val := by dsimp [r]; omega
      rw [h0,h1,hii] at H
      simpa only [grid_cell] using H
    · let c := m-1-j.val
      have H := (hv.2.2 r (by omega) hrtop c (by dsimp [r,c]; omega)).1
      rw [value_lower x (by omega) (by omega) (by dsimp [r,c]; omega),
        value_lower x (by omega) (by omega) (by dsimp [r,c]; omega)] at H
      have h0 : r-m+c=i.val := by dsimp [r,c] at *; omega
      have h1 : r+1-m+c=i'.val := by dsimp [r,c] at *; omega
      have h2 : m-1-c=j.val := by dsimp [c]; omega
      rw [h0,h1,h2] at H
      simpa only [grid_cell] using H
  · intro i j j' hjj
    have hi := i.isLt
    have hj := j.isLt
    have hj' := j'.isLt
    let r := i.val+j.val+1
    have hr : 0<r := by dsimp [r]; omega
    have hrtop : r<2*m-1 := by dsimp [r]; omega
    by_cases h : r<m
    · have H := (hv.2.1 r hr h i.val (by dsimp [r]; omega)).1
      rw [value_upper x (by omega) (by omega) (by dsimp [r]; omega),
        value_upper x hr (by omega) (by dsimp [r]; omega)] at H
      have h0 : r+1-1-i.val=j'.val := by dsimp [r]; omega
      have h1 : r-1-i.val=j.val := by dsimp [r]; omega
      rw [h0,h1] at H
      simpa only [grid_cell] using H
    · let c := m-1-j'.val
      have H := (hv.2.2 r (by omega) hrtop c (by dsimp [r,c]; omega)).2
      rw [value_lower x (by omega) (by omega) (by dsimp [r,c]; omega),
        value_lower x (by omega) (by omega) (by dsimp [r,c]; omega)] at H
      have h0 : r+1-m+c=i.val := by dsimp [r,c] at *; omega
      have h1 : m-1-c=j'.val := by dsimp [c]; omega
      have h2 : r-m+(c+1)=i.val := by dsimp [r,c] at *; omega
      have h3 : m-1-(c+1)=j.val := by dsimp [c]; omega
      rw [h0,h1,h2,h3] at H
      simpa only [grid_cell] using H

/-- The displayed square directions are exactly the two continuous
interlacing chains, with the northeast reading order proved in both directions. -/
theorem shape_iff_squareShape {m : ℕ} (x : SquareCell m → ℝ) :
    Shape (fun p => x (toSquare p)) ↔ SquareShape x :=
  ⟨squareShape_of_shape x,shape_of_squareShape⟩

end
end Moments.Pyramid
