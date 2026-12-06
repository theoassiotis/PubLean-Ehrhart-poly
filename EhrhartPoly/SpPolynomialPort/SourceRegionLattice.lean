import EhrhartPoly.SpPort.SourceRealRegion
import EhrhartPoly.SpPolynomialPort.ReducedRegionLattice

/-! # The Haar moment counts lattice points in the paper's eliminated region -/

noncomputable section
namespace BaileyKeating
variable {k β : ℕ}

abbrev SourceIntegerRegionPoints (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :=
  {z : SourceFreeCell k β → ℤ // (fun c => (z c : ℝ)) ∈ sourceRealRegion hk hβ N}

theorem integerRegionPoint_arrayBalanced (N : ℕ) (z : IntegerRegionPoints N k β) :
    ArrayBalanced k β (extendCellVector z.val) := by
  have hb := (arrayBalanced_real_iff k β _).mpr z.property.2
  change ArrayBalanced k β (extendCellVector (fun c => (Int.castRingHom ℝ) (z.val c))) at hb
  rw [extendCellVector_map (Int.castRingHom ℝ) (by simp)] at hb
  exact (arrayBalanced_map_iff (Int.castRingHom ℝ) Int.cast_injective _).mp hb

/-- A lattice-preserving equivalence with exactly the source's free entries. -/
def integerSourceRegionEquiv (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :
    IntegerRegionPoints N k β ≃ SourceIntegerRegionPoints hk hβ N where
  toFun z := ⟨sourceRestrict z.val, by
    rw [sourceRealRegion_eq_image]
    exact ⟨fun c => (z.val c : ℝ), z.property, rfl⟩⟩
  invFun u := ⟨sourceReconstruct hk hβ u.val, by
    have h := (mem_sourceRealRegion_iff hk hβ N _).mp u.property
    change sourceReconstruct hk hβ (fun c => (Int.castRingHom ℝ) (u.val c)) ∈ realReducedRegion k β N at h
    rw [sourceReconstruct_map hk hβ (Int.castRingHom ℝ)] at h
    exact h⟩
  left_inv z := Subtype.ext (sourceReconstruct_restrict hk hβ z.val
    (integerRegionPoint_arrayBalanced N z))
  right_inv u := Subtype.ext (sourceRestrict_reconstruct hk hβ u.val)

def printedSourceIntegerRegionEquiv (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :
    PrintedISp N k β ≃ SourceIntegerRegionPoints hk hβ N :=
  (printedIntegerRegionEquiv N k β).trans (integerSourceRegionEquiv hk hβ N)

instance sourceIntegerRegionPoints_finite (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :
    Finite (SourceIntegerRegionPoints hk hβ N) :=
  Finite.of_equiv (PrintedISp N k β) (printedSourceIntegerRegionEquiv hk hβ N)

theorem momentSp_eq_sourceIntegerRegionPoints (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :
    Analytic.momentSp N k β = (Nat.card (SourceIntegerRegionPoints hk hβ N) : ℝ) := by
  rw [Analytic.momentSp_eq_printed_count,
    Nat.card_congr (printedSourceIntegerRegionEquiv hk hβ N)]

abbrev SourceIntegerDilatedRegionPoints (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :=
  {z : SourceFreeCell k β → ℤ // (fun c => (z c : ℝ)) ∈
    (fun u => (N : ℝ) • u) '' sourceRealRegion hk hβ 1}

def sourceIntegerRegionDilatedEquiv (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :
    SourceIntegerRegionPoints hk hβ N ≃ SourceIntegerDilatedRegionPoints hk hβ N :=
  (Equiv.refl _).subtypeEquiv (fun z => by rw [sourceRealRegion_nat_dilate]; rfl)

/-- The actual normalized Haar moment, now in Euclidean coordinates of dimension
`k*beta*(2*k*beta+1)-k`, with the ordinary integer lattice in those coordinates. -/
theorem momentSp_eq_sourceIntegerDilatedRegionPoints (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :
    Analytic.momentSp N k β = (Nat.card (SourceIntegerDilatedRegionPoints hk hβ N) : ℝ) := by
  rw [momentSp_eq_sourceIntegerRegionPoints hk hβ,
    Nat.card_congr (sourceIntegerRegionDilatedEquiv hk hβ N)]

end BaileyKeating
