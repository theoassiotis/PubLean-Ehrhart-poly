import EhrhartPoly.SpPort.RealReducedDilation
import EhrhartPoly.SpAnalyticPort.SymplecticHaarCount

/-! # Exact natural and integer lattice points of the real reduced-array region -/

noncomputable section
namespace BaileyKeating

theorem realCastGrid_extend (m : ℕ) (v : CellVector m ℕ) :
    realCastGrid (extendCellVector v) = extendCellVector (fun c => (v c : ℝ)) := by
  exact (extendCellVector_map (fun n : ℕ => (n : ℝ)) (by simp only [Nat.cast_zero]) v).symm

theorem natVector_mem_realReducedRegion_iff (N k β : ℕ) (v : CellVector (2*(k*β)) ℕ) :
    (fun c => (v c : ℝ)) ∈ realReducedRegion k β N ↔
      ReducedPattern (2*(k*β)) N (extendCellVector v) ∧ Balanced k β (extendCellVector v) := by
  change (RealReducedPattern _ _ (extendCellVector (fun c => (v c : ℝ))) ∧
    RealBalanced k β (extendCellVector (fun c => (v c : ℝ)))) ↔ _
  rw [← realCastGrid_extend, realReducedPattern_cast_iff, realBalanced_cast_iff]

abbrev NatRegionPoints (N k β : ℕ) :=
  {v : CellVector (2*(k*β)) ℕ // (fun c => (v c : ℝ)) ∈ realReducedRegion k β N}

abbrev IntegerRegionPoints (N k β : ℕ) :=
  {v : CellVector (2*(k*β)) ℤ // (fun c => (v c : ℝ)) ∈ realReducedRegion k β N}

def iSpNatRegionEquiv (N k β : ℕ) : ISp N k β ≃ NatRegionPoints N k β where
  toFun y := ⟨cellCoordinates y.val.val, by
    apply (natVector_mem_realReducedRegion_iff N k β _).mpr
    rw [extend_cellCoordinates y.val.val y.val.property.padding]
    exact ⟨y.val.property, y.property⟩⟩
  invFun v := ⟨⟨extendCellVector v.val,
      ((natVector_mem_realReducedRegion_iff N k β v.val).mp v.property).1⟩,
      ((natVector_mem_realReducedRegion_iff N k β v.val).mp v.property).2⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact extend_cellCoordinates y.val.val y.val.property.padding
  right_inv v := by
    apply Subtype.ext
    exact cellCoordinates_extend v.val

theorem integerRegionPoint_nonneg {N k β : ℕ} (z : IntegerRegionPoints N k β)
    (c : ReducedCell (2*(k*β))) : 0 ≤ z.val c := by
  have h := z.property.1.nonneg c.val.1.val c.val.2.val
  rw [extendCellVector_cell] at h
  exact_mod_cast h

def natIntegerRegionEquiv (N k β : ℕ) : NatRegionPoints N k β ≃ IntegerRegionPoints N k β where
  toFun v := ⟨fun c => (v.val c : ℤ), by
    simpa only [Int.cast_natCast] using v.property⟩
  invFun z := ⟨fun c => (z.val c).toNat, by
    have hc : (fun c => ((z.val c).toNat : ℝ)) = fun c => (z.val c : ℝ) := by
      funext c
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (integerRegionPoint_nonneg z c)]
    rw [hc]
    exact z.property⟩
  left_inv v := by
    apply Subtype.ext
    funext c
    exact Int.toNat_natCast _
  right_inv z := by
    apply Subtype.ext
    funext c
    exact Int.toNat_of_nonneg (integerRegionPoint_nonneg z c)

/-- The printed parity-dependent arrays are exactly the integer points of the real region. -/
def printedIntegerRegionEquiv (N k β : ℕ) : PrintedISp N k β ≃ IntegerRegionPoints N k β :=
  ((uniformPrintedEquiv N k β).symm.trans (iSpNatRegionEquiv N k β)).trans (natIntegerRegionEquiv N k β)

instance integerRegionPoints_finite (N k β : ℕ) : Finite (IntegerRegionPoints N k β) :=
  Finite.of_equiv (PrintedISp N k β) (printedIntegerRegionEquiv N k β)

theorem printed_count_eq_integerRegionPoints (N k β : ℕ) :
    Nat.card (PrintedISp N k β) = Nat.card (IntegerRegionPoints N k β) :=
  Nat.card_congr (printedIntegerRegionEquiv N k β)

/-- The already defined actual Haar moment is a genuine lattice-point count. -/
theorem momentSp_eq_integerRegionPoints (N k β : ℕ) :
    Analytic.momentSp N k β = (Nat.card (IntegerRegionPoints N k β) : ℝ) := by
  rw [Analytic.momentSp_eq_printed_count, printed_count_eq_integerRegionPoints]

/-- The exact integer points of the dilated unit region, on all reduced coordinates. -/
abbrev IntegerDilatedRegionPoints (N k β : ℕ) :=
  {z : CellVector (2*(k*β)) ℤ // (fun c => (z c : ℝ)) ∈
    (fun v => (N : ℝ) • v) '' realReducedRegion k β 1}

def integerRegionDilatedEquiv (N k β : ℕ) :
    IntegerRegionPoints N k β ≃ IntegerDilatedRegionPoints N k β :=
  (Equiv.refl _).subtypeEquiv (fun z => by rw [realReducedRegion_nat_dilate]; rfl)

theorem momentSp_eq_integerDilatedRegionPoints (N k β : ℕ) :
    Analytic.momentSp N k β = (Nat.card (IntegerDilatedRegionPoints N k β) : ℝ) := by
  rw [momentSp_eq_integerRegionPoints, Nat.card_congr (integerRegionDilatedEquiv N k β)]

end BaileyKeating
