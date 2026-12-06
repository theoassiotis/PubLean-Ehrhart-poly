import Mathlib.Analysis.Convex.Topology

/-! Interior of finitely many affine weak inequalities, assuming an actual
strict feasible point. This supplies geometry only: no vertex rationality,
Ehrhart existence, polynomiality, or reciprocity is asserted. -/
namespace EhrhartPoly.Geometry
open Set Filter
open scoped Topology

variable {E ι : Type*} [TopologicalSpace E] [Fintype ι]

/-- The zero sublevel region of finitely many real affine constraints. -/
def weakRegion (f : ι → E → ℝ) : Set E := {x | ∀ i, f i x ≤ 0}

def strictRegion (f : ι → E → ℝ) : Set E := {x | ∀ i, f i x < 0}

omit [Fintype ι] in
theorem weakRegion_closed (f : ι → E → ℝ) (hf : ∀ i, Continuous (f i)) :
    IsClosed (weakRegion f) := by
  unfold weakRegion
  simp only [ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_le (hf i) continuous_const)

theorem strictRegion_open (f : ι → E → ℝ) (hf : ∀ i, Continuous (f i)) :
    IsOpen (strictRegion f) := by
  unfold strictRegion
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt (hf i) continuous_const)

variable [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- A strict feasible point makes every weak boundary inequality detectable
by moving a small positive distance away from that point. -/
theorem interior_weakRegion_eq_strictRegion (f : ι → E → ℝ)
    (hf : ∀ i, Continuous (f i))
    (hmix : ∀ i x y (a b : ℝ), a+b=1 →
      f i (a • x + b • y) = a*f i x + b*f i y)
    (centre : E) (hcentre : ∀ i, f i centre < 0) :
    interior (weakRegion f) = strictRegion f := by
  apply Subset.antisymm
  · intro x hx i
    have hweak := interior_subset hx i
    by_contra hnot
    have hzero : f i x = 0 := by linarith
    let g : ℝ → E := fun t => (1+t) • x + (-t) • centre
    have hcont : Continuous g := by
      unfold g
      exact (continuous_const.add continuous_id).smul continuous_const |>.add
        (continuous_neg.smul continuous_const)
    have hlim : Tendsto g (𝓝 (0:ℝ)) (𝓝 x) := by
      simpa only [g, add_zero, one_smul, neg_zero, zero_smul] using hcont.tendsto 0
    have hevent : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), g t ∈ weakRegion f :=
      hlim.eventually (mem_interior_iff_mem_nhds.mp hx)
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), g t ∈ weakRegion f :=
      hevent.filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hgt⟩ := (hpos.and hnear).exists
    have h := hgt i
    change f i ((1+t) • x + (-t) • centre) ≤ 0 at h
    rw [hmix i x centre (1+t) (-t) (by ring), hzero] at h
    nlinarith [hcentre i]
  · apply interior_maximal
    · intro x hx i
      exact (hx i).le
    · exact strictRegion_open f hf

theorem interior_weakRegion_nonempty (f : ι → E → ℝ)
    (hf : ∀ i, Continuous (f i))
    (hmix : ∀ i x y (a b : ℝ), a+b=1 →
      f i (a • x + b • y) = a*f i x + b*f i y)
    (centre : E) (hcentre : ∀ i, f i centre < 0) :
    (interior (weakRegion f)).Nonempty := by
  rw [interior_weakRegion_eq_strictRegion f hf hmix centre hcentre]
  exact ⟨centre, hcentre⟩

end EhrhartPoly.Geometry
