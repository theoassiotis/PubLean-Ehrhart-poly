import Moments.SquareCoordinateBridge

namespace Moments.Pyramid
open Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The §2 square is regrouped into its northeast diagonals. -/
def coefficientCoordinates (k β : ℕ) : Cell (k*β) ≃ Lattice.Cell ((k:ℤ)*β) :=
  paperSquareEquiv (k*β) ((k:ℤ)*β) (by simp)

/-- The selected row indexed by the paper's j=s+1. -/
def selectedLevel (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k) : Level (k*β) := by
  have ht := Lattice.level_bounds hβ s
  refine ⟨⟨2*(s.val+1)*β,?_⟩,?_⟩
  · apply Int.ofNat_lt.mp
    push_cast
    dsimp [Lattice.level] at ht
    nlinarith [ht.2]
  · have h : (0:ℤ)<((2*(s.val+1)*β:ℕ):ℤ) := by
      push_cast
      dsimp [Lattice.level] at ht
      nlinarith [ht.1]
    exact_mod_cast h

@[simp] theorem selectedLevel_val (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k) :
    (selectedLevel k β hβ s).val.val=2*(s.val+1)*β := rfl

 theorem coefficientCoordinates_degree (k β : ℕ) (p : Cell (k*β)) :
    ((coefficientCoordinates k β p).1:ℤ)+((coefficientCoordinates k β p).2:ℤ)=
      (p.1.val.val:ℤ)+1 := by
  change (((toSquare p).1.val:ℤ)+1)+(((toSquare p).2.val:ℤ)+1)=_
  have h := level_toSquare p
  exact_mod_cast (by omega : (toSquare p).1.val+1+((toSquare p).2.val+1)=p.1.val.val+1)

/-- Literal coordinate transport of the existing independent-coordinate system. -/
def coefficientSystem (k β : ℕ) (hβ : 0<β) :
    Elimination.System (Cell (k*β)) (Lattice.Diagonal k) :=
  (Lattice.paperSystem k β hβ).reindex (coefficientCoordinates k β)

 theorem coefficientSystem_label (k β : ℕ) (hβ : 0<β) (p : Cell (k*β))
    (s : Lattice.Diagonal k) :
    (coefficientSystem k β hβ).label p=some s ↔ p.1=selectedLevel k β hβ s := by
  change Lattice.label k β (coefficientCoordinates k β p)=some s ↔ _
  rw [Lattice.label_eq_some hβ,coefficientCoordinates_degree]
  constructor
  · intro h
    apply Subtype.ext
    apply Fin.ext
    have hs : (Lattice.level β s:ℤ)=((selectedLevel k β hβ s).val.val:ℤ) := by
      simp [Lattice.level]
    omega
  · intro h
    rw [h]
    simp [Lattice.level]

 theorem coefficientSystem_pivot_level (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k) :
    ((coefficientSystem k β hβ).pivot s).1=selectedLevel k β hβ s :=
  (coefficientSystem_label k β hβ _ s).mp ((coefficientSystem k β hβ).label_pivot s)

 theorem rowLength_pos {m : ℕ} (r : Level m) : 0<rowLength m r.val.val := by
  have h0 := r.property
  have ht := r.val.isLt
  unfold rowLength
  split_ifs <;> omega

/-- The original northwest diagonal endpoint is the first coordinate of the
increasing row, including the middle row. -/
theorem coefficientSystem_pivot_position (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k) :
    ((coefficientSystem k β hβ).pivot s).2.val=0 := by
  let p := (coefficientSystem k β hβ).pivot s
  have hp : coefficientCoordinates k β p=Lattice.pivot k β hβ s :=
    (coefficientCoordinates k β).apply_symm_apply _
  have hlev := coefficientSystem_pivot_level k β hβ s
  have hr : (p.1.val.val:ℤ)=Lattice.level β s := by
    change (((coefficientSystem k β hβ).pivot s).1.val.val:ℤ)=_
    rw [hlev]
    simp [Lattice.level]
  have hi := congrArg (fun q : Lattice.Cell ((k:ℤ)*β) => (q.1:ℤ)) hp
  have hj := congrArg (fun q : Lattice.Cell ((k:ℤ)*β) => (q.2:ℤ)) hp
  change ((toSquare p).1.val:ℤ)+1=_ at hi
  change ((toSquare p).2.val:ℤ)+1=_ at hj
  change p.2.val=0
  have hpos := position_toSquare p
  by_cases ht : Lattice.level β s≤(k:ℤ)*β
  · have hnat : p.1.val.val≤k*β := by exact_mod_cast (hr ▸ ht)
    rw [if_pos hnat] at hpos
    have hi' : ((toSquare p).1.val:ℤ)+1=1 := by simpa [Lattice.pivot,ht] using hi
    omega
  · have hnat : ¬p.1.val.val≤k*β := by
      intro h
      have hz : (p.1.val.val:ℤ)≤(k:ℤ)*β := by exact_mod_cast h
      exact ht (hr ▸ hz)
    rw [if_neg hnat] at hpos
    have hj' : ((toSquare p).2.val:ℤ)+1=(k:ℤ)*β := by simpa [Lattice.pivot,ht] using hj
    have hm : (k:ℤ)*β=((k*β:ℕ):ℤ) := by simp
    rw [hm] at hj'
    omega

 theorem coefficientSystem_pivot (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k) :
    (coefficientSystem k β hβ).pivot s=
      ⟨selectedLevel k β hβ s,⟨0,rowLength_pos _⟩⟩ := by
  have hr := coefficientSystem_pivot_level k β hβ s
  have hi := coefficientSystem_pivot_position k β hβ s
  generalize (coefficientSystem k β hβ).pivot s=p at hr hi ⊢
  cases p with | mk r i =>
    dsimp only at hr hi
    subst r
    exact congrArg (fun i => (⟨selectedLevel k β hβ s,i⟩ : Cell (k*β))) (Fin.ext hi)

/-- Each constraint fibre is one entire row, with every row position once. -/
theorem coefficientSystem_rowSum (k β : ℕ) (hβ : 0<β) (v : Cell (k*β) → ℝ)
    (s : Lattice.Diagonal k) :
    (coefficientSystem k β hβ).fibreSum v s=
      ∑ i : Fin (rowLength (k*β) (selectedLevel k β hβ s).val.val),
        v ⟨selectedLevel k β hβ s,i⟩ := by
  classical
  let S := coefficientSystem k β hβ
  let r := selectedLevel k β hβ s
  have hm (p : Cell (k*β)) : p∈S.fibre s ↔ p.1=r :=
    (S.mem_fibre p s).trans (coefficientSystem_label k β hβ p s)
  unfold Elimination.System.fibreSum
  apply sum_bij (fun p hp => (⟨p.2.val,by
    have h := (hm p).mp hp
    simpa only [h] using p.2.isLt⟩ : Fin (rowLength (k*β) r.val.val)))
  · intro p hp; exact mem_univ _
  · intro p hp q hq he
    have hp' := (hm p).mp hp
    have hq' := (hm q).mp hq
    have he' := congrArg Fin.val he
    cases p with | mk rp ip =>
      cases q with | mk rq iq =>
        dsimp only at hp' hq' he'
        subst rp; subst rq
        exact congrArg (fun i => (⟨r,i⟩ : Cell (k*β))) (Fin.ext he')
  · intro i hi
    exact ⟨⟨r,i⟩,(hm _).mpr rfl,rfl⟩
  · intro p hp
    have h := (hm p).mp hp
    cases p with | mk rp ip =>
      dsimp only at h
      subst rp
      rfl

/-- The existing leading coefficient is exactly the bounded pyramid-slice
integral, with the original pivots and no Jacobian factor. -/
theorem leadingCoefficient_eq_pyramidIntegral (k β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient k β hβ =
      ∫ v : (coefficientSystem k β hβ).Free → ℝ,
        if Shape ((coefficientSystem k β hβ).fill (fun s => (Lattice.weight k β s:ℝ)) v)
        then (1:ℝ) else 0 := by
  classical
  have h := (Lattice.paperSystem k β hβ).integral_fill_reindex
    (coefficientCoordinates k β) (fun s => (Lattice.weight k β s:ℝ))
    (fun x : Cell (k*β) → ℝ => if Shape x then (1:ℝ) else 0)
  change (∫ v : (coefficientSystem k β hβ).Free → ℝ,
    if Shape ((coefficientSystem k β hβ).fill (fun s => (Lattice.weight k β s:ℝ)) v)
    then (1:ℝ) else 0)=_ at h
  rw [h]
  rw [Lattice.leadingCoefficient_eq_sliceIntegral]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [coefficientCoordinates,pyramidShape_iff_original]

/-- All and only the prescribed row sums are restored by elimination. -/
theorem reconstructed_selected_sum (k β : ℕ) (hβ : 0<β)
    (v : (coefficientSystem k β hβ).Free → ℝ) (s : Lattice.Diagonal k) :
    (∑ i : Fin (rowLength (k*β) (selectedLevel k β hβ s).val.val),
      (coefficientSystem k β hβ).fill (fun t => (Lattice.weight k β t:ℝ)) v
        ⟨selectedLevel k β hβ s,i⟩)=(Lattice.weight k β s:ℝ) := by
  rw [← coefficientSystem_rowSum]
  exact (coefficientSystem k β hβ).fibreSum_fill _ _ s

end
end Moments.Pyramid
