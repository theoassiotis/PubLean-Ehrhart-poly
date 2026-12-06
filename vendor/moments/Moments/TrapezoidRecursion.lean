import Moments.ContinuousGT
import Mathlib.MeasureTheory.Integral.Prod

set_option backward.isDefEq.respectTransparency true

namespace Moments.ContinuousGT
open Set MeasureTheory
noncomputable section

/-- Adjoin the highest internal row; every coordinate is retained exactly once. -/
def joinInterior {m d : ℕ} (y : Row (m+d+1)) (v : Interior m d) : Interior m (d+1) :=
  Fin.lastCases y v

@[simp] theorem joinInterior_castSucc {m d : ℕ} (y : Row (m+d+1)) (v : Interior m d) (j : Fin d) :
    joinInterior y v j.castSucc=v j := Fin.lastCases_castSucc j

@[simp] theorem joinInterior_last {m d : ℕ} (y : Row (m+d+1)) (v : Interior m d) :
    joinInterior y v (Fin.last d)=y := Fin.lastCases_last

/-- Product-coordinate decomposition used for the row-integration recursion. -/
def splitInterior (m d : ℕ) : Interior m (d+1) ≃ᵐ Row (m+d+1) × Interior m d where
  toFun v := (v (Fin.last d),fun j => v j.castSucc)
  invFun p := joinInterior p.1 p.2
  left_inv v := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp only [joinInterior,Fin.lastCases_last,Fin.lastCases_castSucc]
  right_inv p := by
    rcases p with ⟨y,v⟩
    apply Prod.ext
    · exact joinInterior_last y v
    · funext j
      exact joinInterior_castSucc y v j
  measurable_toFun := (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr (fun j => measurable_pi_apply _))
  measurable_invFun := by
    change Measurable (fun p : Row (m+d+1) × Interior m d => joinInterior p.1 p.2)
    apply measurable_pi_iff.mpr
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [joinInterior,Fin.lastCases_last] using (measurable_fst : Measurable (fun p : Row (m+d+1) × Interior m d => p.1))
    · simpa only [joinInterior,Fin.lastCases_castSucc,Fin.coe_castSucc,Function.comp_def] using ((measurable_pi_apply i).comp measurable_snd : Measurable (fun p : Row (m+d+1) × Interior m d => p.2 i))

@[simp] theorem splitInterior_symm_apply (m d : ℕ) (p : Row (m+d+1) × Interior m d) :
    (splitInterior m d).symm p=joinInterior p.1 p.2 := rfl

 theorem splitInterior_preserving (m d : ℕ) : MeasurePreserving (splitInterior m d) volume volume := by
  have h : MeasurePreserving (splitInterior m d).symm volume volume := by
    refine ⟨(splitInterior m d).symm.measurable, (Measure.pi_eq (fun s hs => ?_)).symm⟩
    rw [Measure.map_apply (splitInterior m d).symm.measurable (MeasurableSet.univ_pi hs)]
    have he : (splitInterior m d).symm ⁻¹' (Set.univ.pi s) =
        s (Fin.last d) ×ˢ (Set.univ.pi (fun j : Fin d => s j.castSucc)) := by
      ext p
      simp only [mem_preimage,mem_univ_pi,mem_prod]
      constructor
      · intro hp
        exact ⟨by simpa only [splitInterior_symm_apply,joinInterior_last] using hp (Fin.last d),
          fun j => by simpa only [splitInterior_symm_apply,joinInterior_castSucc] using hp j.castSucc⟩
      · intro hp j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa only [splitInterior_symm_apply,joinInterior_last] using hp.1
        · simpa only [splitInterior_symm_apply,joinInterior_castSucc] using hp.2 i
    rw [he]
    change (volume.prod volume) (s (Fin.last d) ×ˢ Set.univ.pi (fun j : Fin d => s j.castSucc)) = _
    rw [Measure.prod_prod]
    change volume (s (Fin.last d)) * (Measure.pi (fun _ : Fin d => volume))
      (Set.univ.pi (fun j : Fin d => s j.castSucc)) = _
    rw [Measure.pi_pi,Fin.prod_univ_castSucc]
    exact mul_comm _ _
  exact h.symm _

 theorem rowAt_join_lower {m d r : ℕ} (a : Row m) (z : Row (m+(d+1)+1))
    (y : Row (m+d+1)) (v : Interior m d) (hr : r≤m+d+1) :
    rowAt a z (joinInterior y v) r=rowAt a y v r := by
  by_cases hb : r=m
  · subst r; simp
  by_cases ht : r=m+d+1
  · subst r
    rw [rowAt_top]
    simpa using rowAt_interior a z (joinInterior y v) (Fin.last d)
  by_cases hl : m<r
  · have hi : m<r ∧ r<m+d+1 := ⟨hl,by omega⟩
    have hi' : m<r ∧ r<m+(d+1)+1 := ⟨hl,by omega⟩
    have hn : r≠m+(d+1)+1 := by omega
    simp only [rowAt,dif_neg hb,dif_neg ht,dif_neg hn,dif_pos hi,dif_pos hi']
    funext i
    change joinInterior y v (⟨r-m-1,by omega⟩ : Fin d).castSucc _ = _
    rw [joinInterior_castSucc]
  · have hni : ¬(m<r ∧ r<m+d+1) := by omega
    have hni' : ¬(m<r ∧ r<m+(d+1)+1) := by omega
    have hn : r≠m+(d+1)+1 := by omega
    simp only [rowAt,dif_neg hb,dif_neg ht,dif_neg hn,dif_neg hni,dif_neg hni']

 theorem mem_trapezoid_join {m d : ℕ} (z : Row (m+(d+1)+1)) (a : Row m)
    (y : Row (m+d+1)) (v : Interior m d) :
    joinInterior y v∈Trapezoid z a ↔ Interlaces y z ∧ v∈Trapezoid y a := by
  constructor
  · intro h
    constructor
    · have hh := h (m+d+1) (by omega) (by omega)
      rw [rowAt_join_lower a z y v (le_refl _),rowAt_top] at hh
      change Interlaces y (rowAt a z (joinInterior y v) (m+(d+1)+1)) at hh
      rw [rowAt_top] at hh
      exact hh
    · intro r hr ht
      have hh := h r hr (by omega)
      rw [rowAt_join_lower a z y v (by omega),rowAt_join_lower a z y v (by omega)] at hh
      exact hh
  · rintro ⟨hy,hv⟩ r hr ht
    by_cases he : r=m+d+1
    · subst r
      rw [rowAt_join_lower a z y v (le_refl _),rowAt_top]
      change Interlaces y (rowAt a z (joinInterior y v) (m+(d+1)+1))
      rw [rowAt_top]
      exact hy
    · rw [rowAt_join_lower a z y v (by omega),rowAt_join_lower a z y v (by omega)]
      exact hv r hr (by omega)

 theorem trapezoid_indicator_integrable {m d : ℕ} (z : Row (m+d+1)) (a : Row m) :
    Integrable ((Trapezoid z a).indicator (fun _ => (1:ℝ))) volume :=
  (integrableOn_const ((trapezoid_compact z a).measure_lt_top.ne)).integrable_indicator
    (trapezoid_closed z a).measurableSet

open scoped Classical in
/-- The exact row-integration recursion for actual trapezoidal Lebesgue volumes. -/
theorem trapezoidVolume_recursion {m d : ℕ} (z : Row (m+(d+1)+1)) (a : Row m) :
    trapezoidVolume (m := m) (d := d+1) z a =
      ∫ y : Row (m+d+1), if Interlaces y z then trapezoidVolume (m := m) (d := d) y a else 0 := by
  let e := splitInterior m d
  have he := (splitInterior_preserving m d).symm e
  have hi : Integrable (fun p : Row (m+d+1) × Interior m d =>
      (Trapezoid z a).indicator (fun _ => (1:ℝ)) (joinInterior p.1 p.2)) volume := by
    simpa only [Function.comp_def,e,splitInterior_symm_apply] using
      (he.integrable_comp_emb e.symm.measurableEmbedding).mpr (trapezoid_indicator_integrable z a)
  calc
    _ = ∫ p : Row (m+d+1) × Interior m d,
        (Trapezoid z a).indicator (fun _ => (1:ℝ)) (joinInterior p.1 p.2) := by
      rw [trapezoidVolume_eq_integral]
      exact (he.integral_comp' _).symm
    _ = ∫ y : Row (m+d+1), ∫ v : Interior m d,
        (Trapezoid z a).indicator (fun _ => (1:ℝ)) (joinInterior y v) := integral_prod _ hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : Interlaces y z
      · simp only [if_pos hy]
        rw [trapezoidVolume_eq_integral]
        apply integral_congr_ae
        filter_upwards [] with v
        simp only [Set.indicator,mem_trapezoid_join,hy,true_and]
      · simp only [if_neg hy]
        have hz : ∀ v : Interior m d, joinInterior y v∉Trapezoid z a := by
          intro v hv
          exact hy ((mem_trapezoid_join z a y v).mp hv).1
        simp only [Set.indicator_of_notMem (hz _),integral_zero]

end
end Moments.ContinuousGT
