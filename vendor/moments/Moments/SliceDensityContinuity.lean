import Moments.CubeSliceDensity

namespace Moments.Slices
open Set Finset MeasureTheory Moments.ContinuousGT
open scoped Classical Topology
noncomputable section

/-- Nontrivial free-coordinate sum level sets are Lebesgue-null. -/
theorem freeSum_level_null {r : ℕ} (hr : 0<r) (c : ℝ) :
    volume {u : Fin r → ℝ | ∑ i,u i=c}=0 := by
  let L : (Fin r → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin r,(LinearMap.proj i : (Fin r → ℝ) →ₗ[ℝ] ℝ)
  have hval (u : Fin r → ℝ) : L u=∑ i,u i := by simp [L]
  have hL : L≠0 := by
    intro h
    have he := congrArg (fun F : (Fin r → ℝ) →ₗ[ℝ] ℝ => F (Pi.single ⟨0,hr⟩ 1)) h
    simp [hval] at he
  have hs : {u : Fin r → ℝ | ∑ i,u i=c}={u | L u=c} := by
    ext u
    change (∑ i,u i=c) ↔ L u=c
    rw [hval]
  rw [hs]
  exact linear_fiber_null L hL c

/-- An interval indicator times a continuous function is continuous away from
its two endpoints. This local statement avoids any distributional delta step. -/
theorem continuousAt_Icc_indicator {P : ℝ → ℝ} {a b c : ℝ}
    (hP : ContinuousAt P c) (ha : c≠a) (hb : c≠b) :
    ContinuousAt ((Set.Icc a b).indicator P) c := by
  by_cases hc : c∈Set.Icc a b
  · have ha' : a<c := lt_of_le_of_ne hc.1 ha.symm
    have hb' : c<b := lt_of_le_of_ne hc.2 hb
    have hN : Set.Icc a b∈𝓝 c := Filter.mem_of_superset (Ioo_mem_nhds ha' hb') Ioo_subset_Icc_self
    apply hP.congr_of_eventuallyEq
    filter_upwards [hN] with y hy
    simp only [Set.indicator_of_mem hy]
  · have hN : (Set.Icc a b)ᶜ∈𝓝 c := isClosed_Icc.isOpen_compl.mem_nhds hc
    apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) c).congr_of_eventuallyEq
    filter_upwards [hN] with y hy
    simp only [Set.indicator_of_notMem hy]

/-- For fixed free coordinates, only the two last-coordinate boundary values
can obstruct continuity in the sum parameter. -/
theorem cubeVandermonde_embed_continuousAt (r : ℕ) (c : ℝ) (u : Fin r → ℝ)
    (h0 : (∑ i,u i)≠c) (h1 : (∑ i,u i)≠c-1) :
    ContinuousAt (fun z : ℝ => cubeVandermonde (r+1) (embed r z u)) c := by
  by_cases hu : ∀ i,0≤u i ∧ u i≤1
  · have hbounds (z : ℝ) : (∀ i,0≤embed r z u i ∧ embed r z u i≤1) ↔
        z∈Set.Icc (∑ i,u i) ((∑ i,u i)+1) := by
      constructor
      · intro h
        have hl := h (Fin.last r)
        simp only [embed_last] at hl
        constructor <;> linarith
      · intro h i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [embed_last]
          constructor <;> linarith [h.1,h.2]
        · simpa only [embed_castSucc] using hu j
    have he : (fun z : ℝ => cubeVandermonde (r+1) (embed r z u))=
        (Set.Icc (∑ i,u i) ((∑ i,u i)+1)).indicator
          (fun z : ℝ => vandermondeSquared (r+1) (embed r z u)) := by
      funext z
      by_cases hz : z∈Set.Icc (∑ i,u i) ((∑ i,u i)+1)
      · rw [cubeVandermonde,if_pos ((hbounds z).mpr hz),Set.indicator_of_mem hz]
      · rw [cubeVandermonde,if_neg (fun h => hz ((hbounds z).mp h)),Set.indicator_of_notMem hz]
    rw [he]
    apply continuousAt_Icc_indicator
    · exact ((vandermondeSquared_continuous (r+1)).comp
        ((embed_joint_continuous r).comp (continuous_id.prodMk continuous_const))).continuousAt
    · exact h0.symm
    · intro he
      apply h1
      linarith
  · have huc : u∉Set.Icc (0 : Fin r → ℝ) 1 := by
      intro h
      apply hu
      intro i
      exact ⟨h.1 i,h.2 i⟩
    have he : (fun z : ℝ => cubeVandermonde (r+1) (embed r z u))=fun _ => (0:ℝ) := by
      funext z
      exact cubeVandermonde_embed_zero_of_outside r z u huc
    rw [he]
    exact continuousAt_const

/-- The cube-slice density is continuous once at least two original coordinates
are present. Null free-coordinate boundary hyperplanes justify dominated
convergence even at the integer breakpoints. -/
theorem sliceDensity_continuous {r : ℕ} (hr : 0<r) : Continuous (sliceDensity r) := by
  apply continuous_iff_continuousAt.mpr
  intro c
  have he : sliceDensity r=(fun z : ℝ => ∫ u : Fin r → ℝ,cubeVandermonde (r+1) (embed r z u)) :=
    funext (sliceDensity_eq_integral r)
  rw [he]
  apply continuousAt_of_dominated
    (bound := (Set.Icc (0 : Fin r → ℝ) 1).indicator (fun _ => (1:ℝ)))
  · exact Filter.Eventually.of_forall (fun z =>
      ((cubeVandermonde_measurable (r+1)).comp (embed_continuous r z).measurable).aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun z => Filter.Eventually.of_forall (cubeVandermonde_embed_bound r z))
  · exact freeCube_dominator_integrable r
  · have h0 := measure_eq_zero_iff_ae_notMem.mp (freeSum_level_null hr c)
    have h1 := measure_eq_zero_iff_ae_notMem.mp (freeSum_level_null hr (c-1))
    filter_upwards [h0,h1] with u hu0 hu1
    exact cubeVandermonde_embed_continuousAt r c u hu0 hu1

 theorem sliceDensity_hasCompactSupport (r : ℕ) : HasCompactSupport (sliceDensity r) := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro c hc
  by_contra hn
  exact hc (sliceDensity_support r c hn)

 theorem sliceDensity_integrable {r : ℕ} (hr : 0<r) : Integrable (sliceDensity r) :=
  (sliceDensity_continuous hr).integrable_of_hasCompactSupport (sliceDensity_hasCompactSupport r)

end
end Moments.Slices
