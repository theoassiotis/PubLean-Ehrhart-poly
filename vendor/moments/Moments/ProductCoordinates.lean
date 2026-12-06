import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

namespace Moments.Coordinates
open Set MeasureTheory
noncomputable section

/-- Regrouping finitely many independent real coordinates into rows preserves
Lebesgue measure, including empty rows. -/
theorem piCurry_preserving {ι : Type*} {κ : ι → Type*} [Fintype ι] [∀ i,Fintype (κ i)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)) volume volume := by
  let E := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)
  have h : MeasurePreserving E.symm volume volume := by
    refine ⟨E.symm.measurable,(Measure.pi_eq (fun s hs => ?_)).symm⟩
    rw [Measure.map_apply E.symm.measurable (MeasurableSet.univ_pi hs)]
    have he : E.symm ⁻¹' (univ.pi s)=univ.pi (fun i => univ.pi (fun j => s ⟨i,j⟩)) := by
      ext v
      simp only [mem_preimage,mem_univ_pi]
      exact ⟨fun h i j => h ⟨i,j⟩,fun h p => h p.1 p.2⟩
    rw [he]
    change (Measure.pi (fun _ : ι => volume)) (univ.pi (fun i => univ.pi (fun j => s ⟨i,j⟩)))=_
    rw [Measure.pi_pi]
    change (∏ i : ι, (Measure.pi (fun _ : κ i => (volume : Measure ℝ)))
      (univ.pi (fun j => s ⟨i,j⟩)))=_
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma (fun p => volume (s p))).symm
  exact h.symm E.symm

/-- The same regrouping for arbitrary sigma-finite coordinate measures. -/
theorem piCurry_measurePreserving {ι : Type*} {κ : ι → Type*}
    [Fintype ι] [∀ i,Fintype (κ i)] (X : (i : ι) → κ i → Type*)
    [∀ i j,MeasurableSpace (X i j)] (μ : (i : ι) → (j : κ i) → Measure (X i j))
    [∀ i j,SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piCurry X)
      (Measure.pi (fun p : (i : ι) × κ i => μ p.1 p.2))
      (Measure.pi (fun i => Measure.pi (μ i))) := by
  let E := MeasurableEquiv.piCurry X
  have h : MeasurePreserving E.symm (Measure.pi (fun i => Measure.pi (μ i)))
      (Measure.pi (fun p : (i : ι) × κ i => μ p.1 p.2)) := by
    refine ⟨E.symm.measurable,(Measure.pi_eq (fun s hs => ?_)).symm⟩
    rw [Measure.map_apply E.symm.measurable (MeasurableSet.univ_pi hs)]
    have he : E.symm ⁻¹' (univ.pi s)=univ.pi (fun i => univ.pi (fun j => s ⟨i,j⟩)) := by
      ext v
      simp only [mem_preimage,mem_univ_pi]
      exact ⟨fun h i j => h ⟨i,j⟩,fun h p => h p.1 p.2⟩
    rw [he,Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma (fun p => μ p.1 p.2 (s p))).symm
  exact h.symm E.symm

/-- Fubini for a finite coordinate regrouping, with arbitrary real integrands. -/
theorem integral_piCurry {ι : Type*} {κ : ι → Type*} [Fintype ι] [∀ i,Fintype (κ i)]
    (f : ((i : ι) → κ i → ℝ) → ℝ) :
    (∫ v : ((i : ι) × κ i) → ℝ, f (fun i j => v ⟨i,j⟩))=
      ∫ v : (i : ι) → κ i → ℝ, f v :=
  piCurry_preserving.integral_comp' f

end
end Moments.Coordinates
