import Moments.RealRegions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Continuous GT patterns of §4.1. Coordinates here increase from left to right.
`reverseRow` proves the correspondence with the decreasing signature convention.
Internal rows are genuine independent real coordinates; endpoint rows are fixed.
-/
namespace Moments.ContinuousGT
open Set MeasureTheory
noncomputable section

abbrev Row (n : ℕ) := Fin n → ℝ

private theorem dependent_apply_heq {α : Type*} {β : α → Type*} (f : ∀ a, β a)
    {a b : α} (h : a=b) : HEq (f a) (f b) := by cases h; rfl

def Chamber {n : ℕ} (x : Row n) : Prop := Monotone x

def UnitChamber {n : ℕ} (x : Row n) : Prop :=
  Chamber x ∧ ∀ i, 0≤x i ∧ x i≤1

/-- y ≺ x in §4, with the smaller row first. -/
def Interlaces {n : ℕ} (y : Row n) (x : Row (n+1)) : Prop :=
  ∀ i, x i.castSucc≤y i ∧ y i≤x i.succ

def reverseRow {n : ℕ} (x : Row n) : Row n := fun i => x i.rev

@[simp] theorem reverseRow_reverseRow {n : ℕ} (x : Row n) :
    reverseRow (reverseRow x)=x := by funext i; simp [reverseRow]

 theorem chamber_reverse_iff {n : ℕ} (x : Row n) :
    Chamber (reverseRow x) ↔ Antitone x := by
  constructor
  · intro h i j hij
    have he := h (Fin.rev_le_rev.mpr hij)
    simpa [reverseRow] using he
  · intro h i j hij
    exact h (Fin.rev_le_rev.mpr hij)

 theorem interlaces_reverse_iff {n : ℕ} (y : Row n) (x : Row (n+1)) :
    Interlaces y x ↔ ∀ i, reverseRow x i.succ≤reverseRow y i ∧
      reverseRow y i≤reverseRow x i.castSucc := by
  constructor
  · intro h i
    simpa [reverseRow,Fin.rev_succ,Fin.rev_castSucc] using h i.rev
  · intro h i
    simpa [reverseRow,Fin.rev_succ,Fin.rev_castSucc] using h i.rev

 theorem interlaces_bounds {n : ℕ} {y : Row n} {x : Row (n+1)}
    (h : Interlaces y x) {l u : ℝ} (hx : ∀ i, l≤x i ∧ x i≤u) :
    ∀ i, l≤y i ∧ y i≤u := by
  intro i
  exact ⟨(hx i.castSucc).1.trans (h i).1,(h i).2.trans (hx i.succ).2⟩

 theorem isClosed_interlaces (n : ℕ) :
    IsClosed {p : Row n × Row (n+1) | Interlaces p.1 p.2} := by
  simp only [Interlaces,setOf_forall]
  apply isClosed_iInter
  intro i
  exact (isClosed_le
    ((continuous_apply i.castSucc).comp continuous_snd)
    ((continuous_apply i).comp continuous_fst)).inter
      (isClosed_le ((continuous_apply i).comp continuous_fst)
        ((continuous_apply i.succ).comp continuous_snd))

/-- d internal rows of lengths m+1,...,m+d. -/
abbrev Interior (m d : ℕ) := (j : Fin d) → Row (m+j.val+1)

/-- Insert the two endpoint rows; values outside the indicated levels are zero. -/
def rowAt {m d : ℕ} (a : Row m) (z : Row (m+d+1)) (v : Interior m d) (r : ℕ) : Row r :=
  if h : r=m then fun i => a (Fin.cast h i)
  else if h : r=m+d+1 then fun i => z (Fin.cast h i)
  else if h : m<r ∧ r<m+d+1 then
    fun i => v ⟨r-m-1,by omega⟩ ⟨i.val,by change i.val<m+(r-m-1)+1; have := i.isLt; omega⟩
  else 0

@[simp] theorem rowAt_bottom {m d : ℕ} (a : Row m) (z : Row (m+d+1)) (v : Interior m d) :
    rowAt a z v m=a := by simp [rowAt]

@[simp] theorem rowAt_top {m d : ℕ} (a : Row m) (z : Row (m+d+1)) (v : Interior m d) :
    rowAt a z v (m+d+1)=z := by simp [rowAt,show m+d+1≠m by omega]

@[simp] theorem rowAt_interior {m d : ℕ} (a : Row m) (z : Row (m+d+1))
    (v : Interior m d) (j : Fin d) : rowAt a z v (m+j.val+1)=v j := by
  have h0 : m+j.val+1≠m := by omega
  have h1 : m+j.val+1≠m+d+1 := by have := j.isLt; omega
  have h2 : m<m+j.val+1 ∧ m+j.val+1<m+d+1 := by have := j.isLt; omega
  simp only [rowAt,dif_neg h0,dif_neg h1,dif_pos h2]
  have he : m+j.val+1-m-1=j.val := by omega
  funext i
  have hj : (⟨m+j.val+1-m-1,by omega⟩ : Fin d)=j := by
    apply Fin.ext
    change m+j.val+1-m-1=j.val
    omega
  have hf : HEq (v ⟨m+j.val+1-m-1,by omega⟩) (v j) := by
    exact dependent_apply_heq v hj
  exact congr_heq hf ((Fin.heq_ext_iff (by omega)).mpr rfl)

 theorem rowAt_continuous {m d : ℕ} (r : ℕ) :
    Continuous (fun p : Row m × Row (m+d+1) × Interior m d => rowAt p.1 p.2.1 p.2.2 r) := by
  unfold rowAt
  split_ifs <;> apply continuous_pi <;> intro i <;> fun_prop

/-- Direct interlacing conditions, with fixed bottom a and top z. -/
def Trapezoid {m d : ℕ} (z : Row (m+d+1)) (a : Row m) : Set (Interior m d) :=
  {v | ∀ r, m≤r → r<m+d+1 → Interlaces (rowAt a z v r) (rowAt a z v (r+1))}

 theorem trapezoid_closed {m d : ℕ} (z : Row (m+d+1)) (a : Row m) :
    IsClosed (Trapezoid z a) := by
  simp only [Trapezoid,setOf_forall]
  apply isClosed_iInter
  intro r
  apply isClosed_iInter
  intro hm
  apply isClosed_iInter
  intro ht
  apply (isClosed_interlaces r).preimage (f := fun v : Interior m d =>
    (rowAt a z v r,rowAt a z v (r+1)))
  apply Continuous.prodMk
  · exact (rowAt_continuous r).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  · exact (rowAt_continuous (r+1)).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

 theorem trapezoid_bounds {m d : ℕ} {z : Row (m+d+1)} {a : Row m}
    {v : Interior m d} (hv : v∈Trapezoid z a) {l u : ℝ}
    (hz : ∀ i, l≤z i ∧ z i≤u) : ∀ j i, l≤v j i ∧ v j i≤u := by
  have H : ∀ gap r, r+gap=m+d+1 → m≤r →
      ∀ i, l≤rowAt a z v r i ∧ rowAt a z v r i≤u := by
    intro gap
    induction gap with
    | zero =>
      intro r he hr
      have : r=m+d+1 := by omega
      subst r
      simpa using hz
    | succ gap ih =>
      intro r he hr
      exact interlaces_bounds (hv r hr (by omega)) (ih (r+1) (by omega) (by omega))
  intro j i
  have h := H (d-j.val) (m+j.val+1) (by have := j.isLt; omega) (by omega)
  simpa using h i

 theorem trapezoid_compact {m d : ℕ} (z : Row (m+d+1)) (a : Row m) :
    IsCompact (Trapezoid z a) := by
  let B : ℝ := ‖z‖
  have hz (i) : -B≤z i ∧ z i≤B := by
    have h := norm_le_pi_norm z i
    rw [Real.norm_eq_abs,abs_le] at h
    exact h
  have hs : Trapezoid z a ⊆ Set.Icc (fun _ _ => -B) (fun _ _ => B) := by
    intro v hv
    have h := trapezoid_bounds hv hz
    exact ⟨fun j i => (h j i).1,fun j i => (h j i).2⟩
  exact isCompact_Icc.of_isClosed_subset (trapezoid_closed z a) hs

/-- Actual Lebesgue volume of the internal coordinates, as in §4.1. -/
def trapezoidVolume {m d : ℕ} (z : Row (m+d+1)) (a : Row m) : ℝ :=
  (volume (Trapezoid z a)).toReal

 theorem trapezoidVolume_nonneg {m d : ℕ} (z : Row (m+d+1)) (a : Row m) :
    0≤trapezoidVolume z a := ENNReal.toReal_nonneg

 theorem trapezoidVolume_eq_integral {m d : ℕ} (z : Row (m+d+1)) (a : Row m) :
    trapezoidVolume z a = ∫ v : Interior m d, (Trapezoid z a).indicator (fun _ => (1:ℝ)) v := by
  simpa only [trapezoidVolume,Measure.real,Pi.one_def] using
    (integral_indicator_one (μ := volume) (trapezoid_closed z a).measurableSet).symm

/-- Standard continuous GT volume: the bottom empty row has no coordinates. -/
def gtVolume {n : ℕ} (z : Row (n+1)) : ℝ := trapezoidVolume (m := 0) (d := n) (fun i => z ⟨i.val,by have := i.isLt; omega⟩) Fin.elim0

end
end Moments.ContinuousGT
