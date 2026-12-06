import Moments.BoundedCentral

namespace Moments.ContinuousGT
open Set Finset MeasureTheory
open scoped ENNReal
noncomputable section

/-- The unbounded central top-row domain printed in §4.1 already has infinite
volume in the smallest gap-one case, with both boundary entries equal to 1/2.
This is why the coefficient formula must retain the original [0,1] bounds. -/
theorem unbounded_central_top_volume :
    volume {z : Row 2 | Chamber z ∧ Interlaces (fun _ : Fin 1 => (1/2:ℝ)) z}=∞ := by
  have he : {z : Row 2 | Chamber z ∧ Interlaces (fun _ : Fin 1 => (1/2:ℝ)) z}=
      univ.pi (fun i : Fin 2 => if i=0 then Iic (1/2:ℝ) else Ici (1/2:ℝ)) := by
    ext z
    simp only [mem_setOf_eq,mem_univ_pi]
    constructor
    · intro h i
      have hz := h.2 0
      change z 0≤(1/2:ℝ) ∧ (1/2:ℝ)≤z 1 at hz
      fin_cases i
      · simpa using hz.1
      · simpa using hz.2
    · intro h
      have h0 : z 0≤(1/2:ℝ) := by simpa using h 0
      have h1 : (1/2:ℝ)≤z 1 := by simpa using h 1
      refine ⟨?_,?_⟩
      · apply Fin.monotone_iff_le_succ.mpr
        intro i
        fin_cases i
        exact h0.trans h1
      · intro i
        fin_cases i
        exact ⟨h0,h1⟩
  rw [he]
  change (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)))
    (univ.pi (fun i : Fin 2 => if i=0 then Iic (1/2:ℝ) else Ici (1/2:ℝ)))=∞
  rw [Measure.pi_pi,Fin.prod_univ_two]
  simp [Real.volume_Iic,Real.volume_Ici]

end
end Moments.ContinuousGT
