import EhrhartPoly.EhrhartPort.DirectionalLatticeCounts
import EhrhartPoly.EhrhartPort.GenericSubspaceAvoidance

set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Geometry
open BaileyKeating.Ehrhart Set Finset Filter
open scoped Topology

section ConeInterior
variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- An interior point admits a small displacement in any fixed direction. -/
theorem interior_mem_directionalConePiece (C : PointedCone ℝ E) {x y : E}
    (hx : x ∈ interior (C : Set E)) : x ∈ directionalConePiece C y := by
  have hc : Continuous (fun t : ℝ => x + t • y) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => x + t • y) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul,add_zero] using hc.tendsto 0
  have hn : ∀ᶠ t : ℝ in 𝓝 0, x+t • y ∈ C := ht (mem_interior_iff_mem_nhds.mp hx)
  have hnp : ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • y ∈ C := hn.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,htpos,htmem⟩ := (hpos.and hnp).exists
  exact ⟨interior_subset hx,t,htpos,htmem⟩

/-- Reversing an interior direction selects exactly the cone's ordinary interior. -/
theorem directionalConePiece_neg_interior (C : PointedCone ℝ E) (y : E)
    (hy : y ∈ interior (C : Set E)) :
    directionalConePiece C (-y) = interior (C : Set E) := by
  ext x
  constructor
  · rintro ⟨hx,t,ht,hwt⟩
    let w := x+t • (-y)
    let f : E → E := fun z => t⁻¹ • (z-w)
    have he : f x = y := by
      have hs : x-w = t • y := by dsimp [w]; module
      dsimp [f]
      rw [hs, inv_smul_smul₀ ht.ne']
    have hc : Continuous f := continuous_const.smul (continuous_id.sub continuous_const)
    have htend : Tendsto f (𝓝 x) (𝓝 y) := by simpa only [he] using hc.tendsto x
    have hn : ∀ᶠ z in 𝓝 x, f z ∈ C := htend (mem_interior_iff_mem_nhds.mp hy)
    apply mem_interior_iff_mem_nhds.mpr
    apply hn.mono
    intro z hz
    have hm := C.add_mem hwt (PointedCone.smul_mem C ht.le hz)
    have hform : w+t • f z = z := by
      dsimp [f]
      rw [smul_inv_smul₀ ht.ne']
      module
    rwa [hform] at hm
  · exact fun hx => interior_mem_directionalConePiece C hx

end ConeInterior

/-- A directional displacement in the whole cone can be assigned to a closed
simplicial fan cone. The direction itself need not lie in the original cone. -/
theorem fan_directional_piece_cover {κ : Type*} [Fintype κ] {n : ℕ}
    (v : Fin n → κ → ℝ) (height : κ) (h : ℝ) (hh : 0 < h) (hv : ∀ i, v i height=h)
    {x y : κ → ℝ} (hx : x ∈ directionalConePiece (finiteRayCone v) y) :
    ∃ S ∈ lexicographicFanSupports v, x ∈ directionalConePiece (supportRayCone v S) y := by
  obtain ⟨hx,t,ht,hxt⟩ := hx
  have htend : Tendsto (fun s : ℝ => x+s • y) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun s : ℝ => x+s • y) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul,add_zero] using hc.tendsto (0 : ℝ)
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, ∀ S ∈ lexicographicFanSupports v,
      x+s • y ∈ supportRayCone v S → x ∈ supportRayCone v S := by
    apply (Finset.eventually_all _).mpr
    intro S hS
    by_cases hxS : x ∈ supportRayCone v S
    · exact Eventually.of_forall (fun _ _ => hxS)
    · have he : ∀ᶠ s : ℝ in 𝓝 0, x+s • y ∉ supportRayCone v S :=
        htend ((supportRayCone_isClosed v hS).isOpen_compl.mem_nhds hxS)
      exact he.mono (fun _ hn hm => (hn hm).elim)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let s := min (ε/2) t
  have hs : 0 < s := lt_min (half_pos hε) ht
  have hse : s < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsb : s ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs]
    exact hse
  have hpoint := directionalConePiece_segment (finiteRayCone v) hx ht hxt hs.le (min_le_right _ _)
  obtain ⟨S,hS,hp⟩ := (lexicographicFanSupports_cover v height h hh hv _).mp hpoint
  exact ⟨S,hS,hball hsb S hS hp,s,hs,hp⟩

/-- Genericity gives a genuine disjoint partition for either direction. -/
theorem fan_directional_piece_partition {κ : Type*} [Fintype κ] {n : ℕ}
    (v : Fin n → κ → ℝ) (height : κ) (h : ℝ) (hh : 0 < h) (hv : ∀ i, v i height=h)
    (y : κ → ℝ)
    (hgeneric : ∀ S ∈ lexicographicFanSupports v, supportRaySpan v S ≠ ⊤ → y ∉ supportRaySpan v S)
    (x : κ → ℝ) : x ∈ directionalConePiece (finiteRayCone v) y ↔
      ∃! S : {S // S ∈ lexicographicFanSupports v},
        x ∈ directionalConePiece (supportRayCone v S.val) y := by
  constructor
  · intro hx
    obtain ⟨S,hS,hxS⟩ := fan_directional_piece_cover v height h hh hv hx
    exact ⟨⟨S,hS⟩,hxS,fun T hxT => Subtype.ext
      (lexicographicFan_directional_piece_unique v y hgeneric T.property hS hxT hxS)⟩
  · rintro ⟨S,⟨hx,t,ht,hxt⟩,_⟩
    exact ⟨supportRayCone_le v S.val hx,t,ht,supportRayCone_le v S.val hxt⟩

end EhrhartPoly.Geometry
