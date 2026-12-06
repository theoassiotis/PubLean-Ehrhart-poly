import EhrhartPoly.EhrhartPort.SimplicialFanTopology

/-! # Assigning cone boundaries by a fixed perturbation direction

A point belongs to the directional piece of a cone if it belongs to the
cone and can move a positive distance in the chosen direction while
remaining in the cone. Convexity makes this a local boundary convention.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Set Finset Filter
open scoped Topology
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def directionalConePiece (C : PointedCone ℝ E) (y : E) : Set E :=
  {x | x ∈ C ∧ ∃ t : ℝ, 0 < t ∧ x+t • y ∈ C}

theorem directionalConePiece_segment (C : PointedCone ℝ E) {x y : E}
    (hx : x ∈ C) {t : ℝ} (ht : 0 < t) (hxt : x+t • y ∈ C)
    {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : x+s • y ∈ C := by
  have hratio : 0 ≤ s/t := div_nonneg hs ht.le
  have hrle : s/t ≤ 1 := (div_le_one ht).mpr hst
  have hm := C.add_mem (PointedCone.smul_mem C (sub_nonneg.mpr hrle) hx)
    (PointedCone.smul_mem C hratio hxt)
  have he : (1-s/t) • x+(s/t) • (x+t • y)=x+s • y := by
    rw [smul_add,smul_smul,div_mul_cancel₀ _ ht.ne']
    module
  rwa [he] at hm

theorem directionalConePiece_inter (C D : PointedCone ℝ E) (y : E) :
    directionalConePiece C y ∩ directionalConePiece D y=directionalConePiece (C ⊓ D) y := by
  ext x
  constructor
  · rintro ⟨⟨hxC,t,ht,hxt⟩,hxD,u,hu,hxu⟩
    refine ⟨⟨hxC,hxD⟩,min t u,lt_min ht hu,?_⟩
    exact ⟨directionalConePiece_segment C hxC ht hxt (le_of_lt (lt_min ht hu)) (min_le_left _ _),
      directionalConePiece_segment D hxD hu hxu (le_of_lt (lt_min ht hu)) (min_le_right _ _)⟩
  · rintro ⟨hx,t,ht,hxt⟩
    exact ⟨⟨hx.1,t,ht,hxt.1⟩,hx.2,t,ht,hxt.2⟩

theorem directionalConePiece_direction_mem (C : PointedCone ℝ E) (W : Submodule ℝ E)
    (hCW : ∀ x ∈ C, x ∈ W) {x y : E} (hx : x ∈ directionalConePiece C y) : y ∈ W := by
  obtain ⟨hx,t,ht,hxt⟩ := hx
  have hd := W.sub_mem (hCW _ hxt) (hCW _ hx)
  have he : x+t • y-x=t • y := by module
  rw [he] at hd
  exact (W.smul_mem_iff ht.ne').mp hd

theorem lexicographicFan_directional_piece_unique {κ : Type*} [Fintype κ] {n : ℕ}
    (v : Fin n → κ → ℝ) (y : κ → ℝ)
    (hgeneric : ∀ S ∈ lexicographicFanSupports v, supportRaySpan v S ≠ ⊤ → y ∉ supportRaySpan v S)
    {S T : Finset (Fin n)} (hS : S ∈ lexicographicFanSupports v)
    (hT : T ∈ lexicographicFanSupports v) {x : κ → ℝ}
    (hxS : x ∈ directionalConePiece (supportRayCone v S) y)
    (hxT : x ∈ directionalConePiece (supportRayCone v T) y) : S=T := by
  have hx : x ∈ directionalConePiece (supportRayCone v (S ∩ T)) y := by
    rw [← lexicographicFanSupports_inter v hS hT,← directionalConePiece_inter]
    exact ⟨hxS,hxT⟩
  have hy := directionalConePiece_direction_mem _ (supportRaySpan v (S ∩ T))
    (fun _ h => supportRayCone_mem_span v (S ∩ T) h) hx
  have hST : S ∩ T ∈ lexicographicFanSupports v :=
    lexicographicFanSupports_subset v hS Finset.inter_subset_left
  have hspan : supportRaySpan v (S ∩ T)=⊤ := by
    by_contra hne
    exact hgeneric _ hST hne hy
  exact lexicographicFanSupports_inter_span_top v hS hT hspan

theorem lexicographicFan_directional_piece_cover {κ : Type*} {n : ℕ}
    (v : Fin n → κ → ℝ) (height : κ) (h : ℝ) (hh : 0 < h) (hv : ∀ i, v i height=h)
    {x y : κ → ℝ} (hx : x ∈ finiteRayCone v) (hy : y ∈ finiteRayCone v) :
    ∃ S ∈ lexicographicFanSupports v, x ∈ directionalConePiece (supportRayCone v S) y := by
  have htend : Tendsto (fun t : ℝ => x+t • y) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x+t • y) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul,add_zero] using
      hc.tendsto (0 : ℝ)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ S ∈ lexicographicFanSupports v,
      x+t • y ∈ supportRayCone v S → x ∈ supportRayCone v S := by
    apply (Finset.eventually_all _).mpr
    intro S hS
    by_cases hxS : x ∈ supportRayCone v S
    · exact Eventually.of_forall (fun _ _ => hxS)
    · have he : ∀ᶠ t : ℝ in 𝓝 0, x+t • y ∉ supportRayCone v S :=
        htend ((supportRayCone_isClosed v hS).isOpen_compl.mem_nhds hxS)
      exact he.mono (fun _ hnot hmem => (hnot hmem).elim)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
  have he : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    linarith only [hε]
  have hxy : x+(ε/2) • y ∈ finiteRayCone v :=
    (finiteRayCone v).add_mem hx (PointedCone.smul_mem _ (half_pos hε).le hy)
  obtain ⟨S,hS,hpoint⟩ := (lexicographicFanSupports_cover v height h hh hv _).mp hxy
  exact ⟨S,hS,hball he S hS hpoint,ε/2,half_pos hε,hpoint⟩

end BaileyKeating.Ehrhart
