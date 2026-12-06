import EhrhartPoly.SpPort.SourceReconstructionMaps
import EhrhartPoly.SpPort.RealReducedDilation

/-! # The paper's region on its free coordinates, with all pivots eliminated -/

noncomputable section
namespace BaileyKeating
open Set
variable {k β : ℕ}

/-- All original interlacing and bounding inequalities, after integral reconstruction
of the paper's determined coordinates. Balance is automatic. -/
def sourceRealRegion (hk : 0 < k) (hβ : 0 < β) (L : ℝ) : Set (SourceFreeCell k β → ℝ) :=
  {u | RealReducedPattern (2*(k*β)) L (extendCellVector (sourceReconstruct hk hβ u))}

theorem mem_sourceRealRegion_iff (hk : 0 < k) (hβ : 0 < β) (L : ℝ)
    (u : SourceFreeCell k β → ℝ) :
    u ∈ sourceRealRegion hk hβ L ↔ sourceReconstruct hk hβ u ∈ realReducedRegion k β L := by
  constructor
  · intro h
    exact ⟨h, (arrayBalanced_real_iff k β _).mp (sourceReconstruct_balanced hk hβ u)⟩
  · exact fun h => h.1

theorem sourceRealRegion_eq_image (hk : 0 < k) (hβ : 0 < β) (L : ℝ) :
    sourceRealRegion hk hβ L = sourceRestrict '' realReducedRegion k β L := by
  ext u
  constructor
  · intro hu
    exact ⟨sourceReconstruct hk hβ u, (mem_sourceRealRegion_iff hk hβ L u).mp hu,
      sourceRestrict_reconstruct hk hβ u⟩
  · rintro ⟨v, hv, rfl⟩
    rw [mem_sourceRealRegion_iff,
      sourceReconstruct_restrict hk hβ v ((arrayBalanced_real_iff k β _).mpr hv.2)]
    exact hv

/-- Projection and reconstruction preserve the actual real inequalities. -/
def sourceRealRegionEquiv (hk : 0 < k) (hβ : 0 < β) (L : ℝ) :
    realReducedRegion k β L ≃ sourceRealRegion hk hβ L where
  toFun v := ⟨sourceRestrict v.val, by
    rw [sourceRealRegion_eq_image]
    exact ⟨v.val, v.property, rfl⟩⟩
  invFun u := ⟨sourceReconstruct hk hβ u.val, (mem_sourceRealRegion_iff hk hβ L u.val).mp u.property⟩
  left_inv v := Subtype.ext (sourceReconstruct_restrict hk hβ v.val
    ((arrayBalanced_real_iff k β _).mpr v.property.2))
  right_inv u := Subtype.ext (sourceRestrict_reconstruct hk hβ u.val)

@[fun_prop] theorem continuous_sourceRestrict :
    Continuous (sourceRestrict : CellVector (2*(k*β)) ℝ → SourceFreeCell k β → ℝ) := by
  apply continuous_pi
  intro c
  exact continuous_apply c.val

theorem isCompact_sourceRealRegion (hk : 0 < k) (hβ : 0 < β) (L : ℝ) :
    IsCompact (sourceRealRegion hk hβ L) := by
  rw [sourceRealRegion_eq_image]
  exact (isCompact_realReducedRegion k β L).image continuous_sourceRestrict

theorem convex_sourceRealRegion (hk : 0 < k) (hβ : 0 < β) (L : ℝ) :
    Convex ℝ (sourceRealRegion hk hβ L) := by
  rw [sourceRealRegion_eq_image]
  exact (convex_realReducedRegion k β L).linear_image (sourceRestrictLinear ℝ k β)

theorem sourceRealRegion_subset_cube (hk : 0 < k) (hβ : 0 < β) (L : ℝ) :
    sourceRealRegion hk hβ L ⊆ Set.Icc 0 (fun _ => L) := by
  rw [sourceRealRegion_eq_image]
  rintro u ⟨v, hv, rfl⟩
  have hc := realReducedRegion_subset_cube k β L hv
  exact ⟨fun c => hc.1 c.val, fun c => hc.2 c.val⟩

theorem sourceRealRegion_dilate (hk : 0 < k) (hβ : 0 < β) (a : ℝ) (ha : 0≤a) :
    sourceRealRegion hk hβ a = (fun u => a • u) '' sourceRealRegion hk hβ 1 := by
  rw [sourceRealRegion_eq_image, realReducedRegion_dilate k β a ha, sourceRealRegion_eq_image]
  ext u
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨sourceRestrict v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨a • v, ⟨v, hv, rfl⟩, rfl⟩

theorem sourceRealRegion_nat_dilate (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :
    sourceRealRegion hk hβ (N : ℝ) = (fun u => (N : ℝ) • u) '' sourceRealRegion hk hβ 1 :=
  sourceRealRegion_dilate hk hβ N (Nat.cast_nonneg N)

end BaileyKeating
