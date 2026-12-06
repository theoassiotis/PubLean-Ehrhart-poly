import EhrhartPoly.Symplectic.FreeCoordinates
import EhrhartPoly.SpPort.SourceRealRegion
import EhrhartPoly.Symplectic.Counting

set_option autoImplicit false
noncomputable section

/-! The actual free-coordinate symplectic region of Definition2.27.
The deleted-coordinate identification is proved in FreeCoordinates. Bounds and
both interlacing halves are imposed after the integral source reconstruction.
No analytic Haar/count, full-dimensionality or interior theorem is assumed. -/
namespace EhrhartPoly.Symplectic.Polytope
open BaileyKeating
open scoped Pointwise

/-- Definition2.27, in its exact free coordinates and coefficient-one reconstruction. -/
def region (k q : ℕ) (hk : 0 < k) (hq : 0 < q) : Set (SourceFreeCell k q → ℝ) :=
  sourceRealRegion hk hq 1

/-- Integer and real comparisons agree for all actual reduced-grid inequalities. -/
theorem integerReducedPattern_realCast_iff (m N : ℕ) (x : RingGrid ℤ) :
    RealReducedPattern m (N : ℝ) (fun r j => (x r j : ℝ)) ↔ IntegerReducedPattern m N x := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro r j hc; exact_mod_cast h.padding r j hc
    · intro r j; exact_mod_cast h.nonneg r j
    · intro r j; exact_mod_cast h.bound r j
    · intro r j hr hj; exact_mod_cast h.lower_up r j hr hj
    · intro r j hr hj; exact_mod_cast h.lower_down r j hr hj
    · intro r j hr hj; exact_mod_cast h.upper_up r j hr hj
    · intro r j hr hj; exact_mod_cast h.upper_down r j hr hj
  · intro h
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro r j hc; exact_mod_cast h.padding r j hc
    · intro r j; exact_mod_cast h.nonneg r j
    · intro r j; exact_mod_cast h.bound r j
    · intro r j hr hj; exact_mod_cast h.lower_up r j hr hj
    · intro r j hr hj; exact_mod_cast h.lower_down r j hr hj
    · intro r j hr hj; exact_mod_cast h.upper_up r j hr hj
    · intro r j hr hj; exact_mod_cast h.upper_down r j hr hj

/-- Reconstruction commutes with the canonical integer-to-real embedding. -/
theorem reconstructedGrid_intCast (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (u : SourceFreeCell k q → ℤ) :
    extendCellVector (sourceReconstruct hk hq (fun c => (u c : ℝ))) =
      fun r j => ((extendCellVector (R := ℤ) (sourceReconstruct (R := ℤ) hk hq u) r j : ℤ) : ℝ) := by
  have hr := sourceReconstruct_map hk hq (Int.castRingHom ℝ) u
  change sourceReconstruct hk hq (fun c => (u c : ℝ)) =
    (fun c => (sourceReconstruct (R := ℤ) hk hq u c : ℝ)) at hr
  rw [hr]
  exact extendCellVector_map (Int.castRingHom ℝ) (by simp) _

theorem int_mem_sourceRealRegion_iff (N k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (u : SourceFreeCell k q → ℤ) :
    (fun c => (u c : ℝ)) ∈ sourceRealRegion hk hq (N : ℝ) ↔ FreeAdmissible N k q hk hq u := by
  change RealReducedPattern _ _ _ ↔ _
  rw [reconstructedGrid_intCast]
  exact integerReducedPattern_realCast_iff _ _ _

/-- Literal dilation, including zero using the source's nonempty closed region. -/
theorem nat_smul_region (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    (N : ℝ) • region k q hk hq = sourceRealRegion hk hq (N : ℝ) :=
  (sourceRealRegion_nat_dilate hk hq N).symm

def LatticePoints (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :=
  {u : SourceFreeCell k q → ℤ // (fun c => (u c : ℝ)) ∈ (N : ℝ) • region k q hk hq}

/-- Exact integral source chart, rather than a renamed combinatorial count. -/
def weakPatternLatticeEquiv (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    WeakPattern N k q ≃ LatticePoints N k q hk hq :=
  (weakPatternFreeEquiv N k q hk hq).trans
    (Equiv.subtypeEquivRight (fun u => by
      rw [nat_smul_region]
      exact (int_mem_sourceRealRegion_iff N k q hk hq u).symm))

instance (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) : Finite (LatticePoints N k q hk hq) :=
  Finite.of_equiv (WeakPattern N k q) (weakPatternLatticeEquiv N k q hk hq)

theorem weak_lattice_count (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Nat.card (WeakPattern N k q) = Nat.card (LatticePoints N k q hk hq) :=
  Nat.card_congr (weakPatternLatticeEquiv N k q hk hq)

theorem lattice_card_pos (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    0 < Nat.card (LatticePoints N k q hk hq) := by
  rw [← weak_lattice_count]
  exact weak_card_pos N k q

theorem lattice_card_zero (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Nat.card (LatticePoints 0 k q hk hq) = 1 := by
  rw [← weak_lattice_count]
  exact weak_card_zero k q

theorem region_compact (k q : ℕ) (hk : 0 < k) (hq : 0 < q) : IsCompact (region k q hk hq) :=
  isCompact_sourceRealRegion hk hq 1

theorem region_closed (k q : ℕ) (hk : 0 < k) (hq : 0 < q) : IsClosed (region k q hk hq) :=
  (region_compact k q hk hq).isClosed

theorem region_convex (k q : ℕ) (hk : 0 < k) (hq : 0 < q) : Convex ℝ (region k q hk hq) :=
  convex_sourceRealRegion hk hq 1

theorem region_subset_cube (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    region k q hk hq ⊆ Set.Icc 0 (fun _ => 1) :=
  sourceRealRegion_subset_cube hk hq 1

/-- The symplectic source balances are homogeneous; the zero vector really is admissible. -/
theorem zero_mem_region (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    (0 : SourceFreeCell k q → ℝ) ∈ region k q hk hq := by
  rw [region, sourceRealRegion_eq_image]
  exact ⟨0,zero_mem_realReducedRegion k q 1 zero_le_one,rfl⟩

theorem region_nonempty (k q : ℕ) (hk : 0 < k) (hq : 0 < q) : (region k q hk hq).Nonempty :=
  ⟨0,zero_mem_region k q hk hq⟩

end EhrhartPoly.Symplectic.Polytope
