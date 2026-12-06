import EhrhartPoly.SpPolynomialPort.SourceSimplicialFan
import EhrhartPoly.SpPolynomialPort.SourceInteriorPoint
import EhrhartPoly.EhrhartPort.SimplicialFanTopology
import EhrhartPoly.EhrhartPort.GenericSubspaceAvoidance

/-! # A generic positive-height direction in the actual source cone -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating
open Ehrhart Set Filter
open scoped Topology
variable {k β : ℕ}

theorem sourceHomogeneousCone_interior_positive_height (hk : 0 < k) (hβ : 0 < β) :
    ∃ y : Option (SourceFreeCell k β) → ℝ,
      y ∈ interior (sourceHomogeneousCone hk hβ : Set _) ∧ 0 < y none := by
  let y : Option (SourceFreeCell k β) → ℝ := fun d => d.elim 1 (sourceInteriorPoint k β)
  let normalize : (Option (SourceFreeCell k β) → ℝ) → SourceFreeCell k β → ℝ :=
    fun x d => x (some d)/x none
  have hnorm : ContinuousAt normalize y := by
    apply continuousAt_pi.mpr
    intro d
    exact (continuous_apply (some d)).continuousAt.div (continuous_apply none).continuousAt
      (by change (1 : ℝ) ≠ 0; exact one_ne_zero)
  have hny : normalize y=sourceInteriorPoint k β := by funext d; exact div_one _
  have hregion : ∀ᶠ x in 𝓝 y, normalize x ∈ sourceRealRegion hk hβ 1 := by
    have hi := mem_interior_iff_mem_nhds.mp (sourceInteriorPoint_mem_interior hk hβ)
    rw [← hny] at hi
    exact hnorm hi
  have hpos : ∀ᶠ x in 𝓝 y, 0 < x none :=
    (continuous_apply none).continuousAt (Ioi_mem_nhds (show 0 < y none from zero_lt_one))
  refine ⟨y,mem_interior_iff_mem_nhds.mpr ?_,zero_lt_one⟩
  filter_upwards [hregion,hpos] with x hx hxp
  apply (mem_sourceHomogeneousCone_iff hk hβ x).mpr
  refine ⟨hxp.le,(sourceRealRegion_iff_integral_halfspaces hk hβ (x none) hxp.le _).mpr ?_⟩
  intro r
  have hr := (sourceRealRegion_iff_integral_halfspaces hk hβ 1 zero_le_one _).mp hx r
  change (∑ d, (sourceHalfspaceMatrix hk hβ r d : ℝ)*(x (some d)/x none)) ≤
    (sourceHalfspaceScale r : ℝ)*1 at hr
  simp_rw [← mul_div_assoc] at hr
  rw [← Finset.sum_div,mul_one] at hr
  exact (div_le_iff₀ hxp).mp hr

/-- Every finite source ray family admits a direction inside the source
cone that avoids all its proper support spans. -/
theorem sourceHomogeneousCone_generic_direction (hk : 0 < k) (hβ : 0 < β)
    {n : ℕ} (v : Fin n → Option (SourceFreeCell k β) → ℝ) :
    ∃ y : Option (SourceFreeCell k β) → ℝ,
      y ∈ sourceHomogeneousCone hk hβ ∧ 0 < y none ∧
        ∀ S ∈ lexicographicFanSupports v, supportRaySpan v S ≠ ⊤ → y ∉ supportRaySpan v S := by
  let U : Set (Option (SourceFreeCell k β) → ℝ) :=
    interior (sourceHomogeneousCone hk hβ : Set _) ∩ {x | 0 < x none}
  have hU : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const (continuous_apply none))
  obtain ⟨y,hy,hheight⟩ := sourceHomogeneousCone_interior_positive_height hk hβ
  obtain ⟨z,hz,havoid⟩ := exists_avoiding_submodules (lexicographicFanSupports v)
    (supportRaySpan v) hU ⟨y,hy,hheight⟩
  exact ⟨z,interior_subset hz.1,hz.2,havoid⟩

end BaileyKeating
