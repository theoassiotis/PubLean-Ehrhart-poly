import Moments.FirstInterior

namespace Moments.ContinuousGT
open MeasureTheory
noncomputable section

/-- A tied pair in the top row forces one internal coordinate onto a null
hyperplane. This proves the boundary assertion used in §4.2. -/
theorem trapezoidVolume_zero_of_top_tie {m d : ℕ} (z : Row (m+(d+1)+1)) (a : Row m)
    (i : Fin (m+d+1)) (hi : z i.castSucc=z i.succ) :
    trapezoidVolume (m := m) (d := d+1) z a=0 := by
  rw [trapezoidVolume_recursion]
  apply integral_eq_zero_of_ae
  have h := Measure.ae_eval_ne (fun _ : Fin (m+d+1) => (volume : Measure ℝ)) i (z i.castSucc)
  rw [← volume_pi] at h
  filter_upwards [h] with y hy
  have hn : ¬Interlaces y z := by
    intro hI
    have he : y i=z i.castSucc := le_antisymm ((hI i).2.trans_eq hi.symm) (hI i).1
    exact hy he
  simp only [if_neg hn,Pi.zero_apply]

/-- On a weakly increasing top row, failure of strict increase means zero
trapezoidal volume whenever there is at least one internal row. -/
theorem trapezoidVolume_zero_of_not_strict {m d : ℕ} (z : Row (m+(d+1)+1)) (hz : Monotone z)
    (hn : ¬StrictMono z) (a : Row m) : trapezoidVolume (m := m) (d := d+1) z a=0 := by
  have ht : ∃ i : Fin (m+d+1), z i.castSucc=z i.succ := by
    by_contra h
    push_neg at h
    apply hn
    exact Fin.strictMono_iff_lt_succ.mpr (fun i =>
      lt_of_le_of_ne (hz (Fin.castSucc_le_succ i)) (h i))
  obtain ⟨i,hi⟩ := ht
  exact trapezoidVolume_zero_of_top_tie z a i hi

end
end Moments.ContinuousGT
