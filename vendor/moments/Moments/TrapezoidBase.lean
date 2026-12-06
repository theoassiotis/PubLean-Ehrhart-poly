import Moments.TrapezoidRecursion

namespace Moments.ContinuousGT
open Set MeasureTheory
noncomputable section
open scoped Classical

 theorem mem_trapezoid_zero {m : ℕ} (z : Row (m+1)) (a : Row m) (v : Interior m 0) :
    v∈Trapezoid (d := 0) z a ↔ Interlaces a z := by
  constructor
  · intro h
    simpa using h m (le_refl m) (by omega)
  · intro h r hr ht
    have he : r=m := by omega
    subst r
    simpa using h

 theorem trapezoidVolume_zero {m : ℕ} (z : Row (m+1)) (a : Row m) :
    trapezoidVolume (d := 0) z a = if Interlaces a z then 1 else 0 := by
  unfold trapezoidVolume
  by_cases h : Interlaces a z
  · have he : Trapezoid (d := 0) z a=univ := by
      ext v
      simp only [mem_trapezoid_zero,mem_univ,iff_true]
      exact h
    rw [he,if_pos h]
    have hv : (volume : Measure (Interior m 0)) univ=1 := by
      rw [volume_pi]
      exact Measure.pi_empty_univ (μ := fun j : Fin 0 => (volume : Measure (Row (m+j.val+1))))
    rw [hv,ENNReal.toReal_one]
  · have he : Trapezoid (d := 0) z a=∅ := by
      ext v
      simp [mem_trapezoid_zero,h]
    simp [he,h]

 theorem gtVolume_one (z : Row 1) : gtVolume z=1 := by
  unfold gtVolume
  rw [trapezoidVolume_zero]
  have h : Interlaces (Fin.elim0 : Row 0) z := by intro i; exact Fin.elim0 i
  simp only [if_pos h]

/-- Interlacing below a fixed row is an axis-aligned box. -/
theorem interlaces_iff_mem_Icc {n : ℕ} (y : Row n) (z : Row (n+1)) :
    Interlaces y z ↔ y∈Set.Icc (fun i => z i.castSucc) (fun i => z i.succ) := by
  simp only [Interlaces,mem_Icc,Pi.le_def,forall_and]

 theorem interlaces_chamber {n : ℕ} {y : Row n} {z : Row (n+1)} (h : Interlaces y z) :
    Chamber y := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    exact (h i.castSucc).2.trans (h i.succ).1

def castRow {n p : ℕ} (h : n=p) (x : Row n) : Row p := fun i => x (Fin.cast h.symm i)

theorem integral_castRow {n p : ℕ} (h : n=p) (f : Row p → ℝ) :
    (∫ x : Row n, f (castRow h x))=∫ x : Row p,f x := by
  subst p
  rfl

theorem interlaces_castRow {n p : ℕ} (h : n=p) (y : Row n) (z : Row (n+1)) :
    Interlaces y z ↔ Interlaces (castRow h y) (castRow (congrArg Nat.succ h) z) := by
  subst p
  rfl

theorem gtVolume_cast_zero {n : ℕ} (y : Row (0+n+1)) :
    trapezoidVolume (m := 0) (d := n) y Fin.elim0 =
      gtVolume (castRow (by omega : 0+n+1=n+1) y) := by
  unfold gtVolume castRow
  congr 1

/-- Standard GT volume integrates the preceding standard volume over the interlacing box. -/
theorem gtVolume_recursion {n : ℕ} (z : Row (n+2)) :
    gtVolume z = ∫ y : Row (n+1) in Set.Icc (fun i => z i.castSucc) (fun i => z i.succ),
      gtVolume y := by
  have h := trapezoidVolume_recursion (m := 0) (d := n)
    (fun i => z ⟨i.val,by have := i.isLt; omega⟩) Fin.elim0
  have he : gtVolume z = trapezoidVolume (m := 0) (d := n+1)
      (fun i => z ⟨i.val,by have := i.isLt; omega⟩) Fin.elim0 := rfl
  rw [he,h]
  rw [← integral_indicator measurableSet_Icc]
  let hc : 0+n+1=n+1 := by omega
  calc
    _ = ∫ y : Row (0+n+1),
        (Set.Icc (fun i => z i.castSucc) (fun i => z i.succ)).indicator gtVolume (castRow hc y) := by
      apply integral_congr_ae
      filter_upwards [] with y
      have hip : Interlaces y (fun i => z ⟨i.val,by have := i.isLt; omega⟩) ↔
          Interlaces (castRow hc y) z := by
        rw [interlaces_castRow hc]
        have hzcast : castRow (congrArg Nat.succ hc)
            (fun i => z ⟨i.val,by have := i.isLt; omega⟩)=z := by
          funext i
          apply congrArg z
          apply Fin.ext
          rfl
        rw [hzcast]
      simp only [Set.indicator,← interlaces_iff_mem_Icc,← hip]
      split_ifs <;> first | contradiction | exact gtVolume_cast_zero y | rfl
    _ = _ := integral_castRow hc _

end
end Moments.ContinuousGT
