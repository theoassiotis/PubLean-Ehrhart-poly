import Moments.FirstInterior

namespace Moments.ContinuousGT
open Set MeasureTheory
noncomputable section

/-- The intervals for the row above a fixed nonempty row. The first and last
are half-lines, and the remaining intervals lie between consecutive entries. -/
def lowerIntervals {n : ℕ} (a : Row (n+1)) : Fin (n+2) → Set ℝ :=
  Fin.cons (Set.Iic (a 0))
    (Fin.lastCases (Set.Ici (a (Fin.last n)))
      (fun j : Fin n => Set.Icc (a j.castSucc) (a j.succ)))

@[simp] theorem lowerIntervals_zero {n : ℕ} (a : Row (n+1)) :
    lowerIntervals a 0=Set.Iic (a 0) := rfl

@[simp] theorem lowerIntervals_last {n : ℕ} (a : Row (n+1)) :
    lowerIntervals a (Fin.last (n+1))=Set.Ici (a (Fin.last n)) := by
  simp [lowerIntervals]

@[simp] theorem lowerIntervals_middle {n : ℕ} (a : Row (n+1)) (j : Fin n) :
    lowerIntervals a j.castSucc.succ=Set.Icc (a j.castSucc) (a j.succ) := by
  simp [lowerIntervals]

 theorem interlaces_iff_mem_lowerIntervals {n : ℕ} (a : Row (n+1)) (y : Row (n+2)) :
    Interlaces a y ↔ y∈Set.univ.pi (lowerIntervals a) := by
  constructor
  · intro h j hj
    refine Fin.cases ?_ (fun k => ?_) j
    · exact (h 0).1
    · refine Fin.lastCases ?_ (fun i => ?_) k
      · simpa only [Fin.succ_last,lowerIntervals_last,mem_Ici] using (h (Fin.last n)).2
      · rw [lowerIntervals_middle]
        exact ⟨(h i.castSucc).2,(h i.succ).1⟩
  · intro h i
    constructor
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact h 0 (mem_univ _)
      · have hh := h j.castSucc.succ (mem_univ _)
        rw [lowerIntervals_middle] at hh
        exact hh.2
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · have hh := h (Fin.last (n+1)) (mem_univ _)
        rw [lowerIntervals_last] at hh
        exact hh
      · have hh := h j.castSucc.succ (mem_univ _)
        rw [lowerIntervals_middle] at hh
        exact hh.1

 theorem lowerIntervals_measurable {n : ℕ} (a : Row (n+1)) (j : Fin (n+2)) :
    MeasurableSet (lowerIntervals a j) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact measurableSet_Iic
  · refine Fin.lastCases ?_ (fun i => ?_) k
    · rw [Fin.succ_last,lowerIntervals_last]; exact measurableSet_Ici
    · rw [lowerIntervals_middle]; exact measurableSet_Icc

end
end Moments.ContinuousGT
