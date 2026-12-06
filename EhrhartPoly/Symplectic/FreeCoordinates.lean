import EhrhartPoly.Symplectic.BalanceBridge
import EhrhartPoly.Reuse.SymplecticElimination
import EhrhartPoly.Draft.Statements

/-! Integer free coordinates for the complete native symplectic pattern model.
The Nat/Int conversions below retain padding and prove their inverses explicitly.
No Haar-moment, real-polytope, or Ehrhart identity is asserted. -/
set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Symplectic
open BaileyKeating

/-- The actual reduced-shape inequalities, now on integer rather than natural data. -/
structure IntegerReducedPattern (m N : ℕ) (x : RingGrid ℤ) : Prop where
  padding : ∀ r j, ¬FreeCell m r j → x r j = 0
  nonneg : ∀ r j, 0 ≤ x r j
  bound : ∀ r j, x r j ≤ N
  lower_up : ∀ r j, r+1 < m → 2*j ≤ r → x r j ≤ x (r+1) j
  lower_down : ∀ r j, r+1 < m → 2*(j+1) ≤ r+1 → x (r+1) (j+1) ≤ x r j
  upper_up : ∀ r j, r+1 < m → 2*j ≤ r → x (BaileyKeating.mirror m r) j ≤ x (BaileyKeating.mirror m (r+1)) j
  upper_down : ∀ r j, r+1 < m → 2*(j+1) ≤ r+1 →
    x (BaileyKeating.mirror m (r+1)) (j+1) ≤ x (BaileyKeating.mirror m r) j

def castNatGrid (y : Grid) : RingGrid ℤ := fun r j => (y r j : ℤ)
def toNatGrid (x : RingGrid ℤ) : Grid := fun r j => (x r j).toNat

/-- Integer conversion preserves every bound and interlacing of the reduced shape. -/
theorem integerReducedPattern_cast_iff (m N : ℕ) (y : Grid) :
    IntegerReducedPattern m N (castNatGrid y) ↔ ReducedPattern m N y := by
  change IntegerReducedPattern m N (fun r j => (y r j : ℤ)) ↔ ReducedPattern m N y
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r j hc
      exact_mod_cast h.padding r j hc
    · intro r j
      exact_mod_cast h.bound r j
    · intro r j hr hj
      exact_mod_cast h.lower_up r j hr hj
    · intro r j hr hj
      exact_mod_cast h.lower_down r j hr hj
    · intro r j hr hj
      exact_mod_cast h.upper_up r j hr hj
    · intro r j hr hj
      exact_mod_cast h.upper_down r j hr hj
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r j hc
      exact_mod_cast h.padding r j hc
    · intro r j
      exact Int.natCast_nonneg _
    · intro r j
      exact_mod_cast h.bound r j
    · intro r j hr hj
      exact_mod_cast h.lower_up r j hr hj
    · intro r j hr hj
      exact_mod_cast h.lower_down r j hr hj
    · intro r j hr hj
      exact_mod_cast h.upper_up r j hr hj
    · intro r j hr hj
      exact_mod_cast h.upper_down r j hr hj

/-- The ring balance formula is exactly the original integer-valued Nat-grid formula. -/
theorem arrayBalanced_castNatGrid_iff (k q : ℕ) (y : Grid) :
    ArrayBalanced k q (castNatGrid y) ↔ BaileyKeating.Balanced k q y := by
  simp only [ArrayBalanced, arrayBalance, arrayBlock, arrayWeight, arrayRow, castNatGrid,
    BaileyKeating.Balanced, BaileyKeating.block, BaileyKeating.weight, BaileyKeating.rowSum,
    sub_eq_zero]

@[simp] theorem toNatGrid_castNatGrid (y : Grid) : toNatGrid (castNatGrid y) = y := by
  funext r j
  exact Int.toNat_natCast _

theorem castNatGrid_toNatGrid (x : RingGrid ℤ) (h : ∀ r j, 0 ≤ x r j) :
    castNatGrid (toNatGrid x) = x := by
  funext r j
  exact Int.toNat_of_nonneg (h r j)

theorem IntegerReducedPattern.toNat {m N : ℕ} {x : RingGrid ℤ}
    (h : IntegerReducedPattern m N x) : ReducedPattern m N (toNatGrid x) := by
  apply (integerReducedPattern_cast_iff m N _).mp
  rw [castNatGrid_toNatGrid x h.nonneg]
  exact h

private theorem castNatGrid_padding {m N : ℕ} {y : Grid} (h : ReducedPattern m N y) :
    ∀ r j, ¬FreeCell m r j → castNatGrid y r j = 0 := by
  intro r j hc
  simp [castNatGrid, h.padding r j hc]

/-- Reduced shapes whose complete integer cell vector satisfies the balance equations. -/
abbrev BalancedIntegerShapes (N k q : ℕ) :=
  {v : BalancedCellVectors ℤ k q // IntegerReducedPattern (2*(k*q)) N (extendCellVector v.val)}

/-- Natural reduced arrays and their bounded nonnegative balanced integer cell vectors agree exactly. -/
def balancedReducedIntegerEquiv (N k q : ℕ) :
    {y : Grid // ReducedPattern (2*(k*q)) N y ∧ BaileyKeating.Balanced k q y} ≃
      BalancedIntegerShapes N k q where
  toFun y := by
    let v : CellVector (2*(k*q)) ℤ := cellCoordinates (castNatGrid y.val)
    have he : extendCellVector v = castNatGrid y.val := extend_cellCoordinates _ (castNatGrid_padding y.property.1)
    refine ⟨⟨v, ?_⟩, ?_⟩
    · rw [he]
      exact (arrayBalanced_castNatGrid_iff k q y.val).mpr y.property.2
    · rw [he]
      exact (integerReducedPattern_cast_iff _ _ y.val).mpr y.property.1
  invFun v := by
    refine ⟨toNatGrid (extendCellVector v.val.val), v.property.toNat, ?_⟩
    apply (arrayBalanced_castNatGrid_iff k q _).mp
    rw [castNatGrid_toNatGrid _ v.property.nonneg]
    exact v.val.property
  left_inv y := by
    apply Subtype.ext
    change toNatGrid (extendCellVector (cellCoordinates (castNatGrid y.val))) = y.val
    rw [extend_cellCoordinates _ (castNatGrid_padding y.property.1), toNatGrid_castNatGrid]
  right_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    change cellCoordinates (castNatGrid (toNatGrid (extendCellVector v.val.val))) = v.val.val
    rw [castNatGrid_toNatGrid _ v.property.nonneg, cellCoordinates_extend]

/-- Actual admissibility after the proved coefficient-one integer pivot reconstruction. -/
def FreeAdmissible (N k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (u : SourceFreeCell k q → ℤ) : Prop :=
  IntegerReducedPattern (2*(k*q)) N (extendCellVector (sourceReconstruct hk hq u))

abbrev IntegerFreePoints (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :=
  {u : SourceFreeCell k q → ℤ // FreeAdmissible N k q hk hq u}

/-- Restricting the ring reconstruction equivalence retains exactly the shape inequalities. -/
def freeIntegerBalancedShapesEquiv (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    IntegerFreePoints N k q hk hq ≃ BalancedIntegerShapes N k q :=
  (sourceBalancedEquiv (R := ℤ) hk hq).subtypeEquiv (fun _ => Iff.rfl)

/-- Complete source-pattern/free-integer-coordinate correspondence, including every balance. -/
def weakPatternFreeEquiv (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    WeakPattern N k q ≃ IntegerFreePoints N k q hk hq :=
  (weakPatternBalancedReducedEquiv N k q hk).trans
    ((balancedReducedIntegerEquiv N k q).trans (freeIntegerBalancedShapesEquiv N k q hk hq).symm)

/-- Actual admissible free-coordinate sets are finite. -/
instance (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) : Finite (IntegerFreePoints N k q hk hq) :=
  Finite.of_injective (weakPatternFreeEquiv N k q hk hq).symm
    (weakPatternFreeEquiv N k q hk hq).symm.injective

theorem weak_free_count (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Nat.card (WeakPattern N k q) = Nat.card (IntegerFreePoints N k q hk hq) :=
  Nat.card_congr (weakPatternFreeEquiv N k q hk hq)

theorem free_card_eq_degreeSp (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Fintype.card (SourceFreeCell k q) = EhrhartPoly.degreeSp k q := by
  simpa only [EhrhartPoly.degreeSp, Nat.mul_assoc] using card_sourceFreeCell hk hq

/-- The deleted set D_SP of printed p.14, written with arguments (row,column).
The source presents pairs (column,row); the two arithmetic progressions have
rows4*n*q and split at floor(k/2). -/
def SourceDeleted (k q row col : ℕ) : Prop :=
  (row = 4*(k*q)-1 ∧ col = 1) ∨
  (∃ n : ℕ, 0 < n ∧ n ≤ k/2 ∧ row = 4*(n*q) ∧ col = row/2) ∨
  (∃ n : ℕ, k/2 < n ∧ n < k ∧ row = 4*(n*q) ∧ col = (4*(k*q)-row)/2)

private theorem sourceDeleted_uniform (k q row col : ℕ) :
    SourceDeleted k q row col ↔
      (row = 4*(k*q)-1 ∧ col = 1) ∨
      ∃ n : ℕ, 0 < n ∧ n < k ∧ row = 4*(n*q) ∧
        col = if n ≤ k/2 then row/2 else (4*(k*q)-row)/2 := by
  constructor
  · rintro (hf | hl | hr)
    · exact Or.inl hf
    · obtain ⟨n,hn,hnk,hrow,hcol⟩ := hl
      exact Or.inr ⟨n,hn,by omega,hrow,by simpa only [ite_eq_left hnk] using hcol⟩
    · obtain ⟨n,hn,hnk,hrow,hcol⟩ := hr
      exact Or.inr ⟨n,by omega,hnk,hrow,by simpa only [ite_eq_right (by omega : ¬n ≤ k/2)] using hcol⟩
  · rintro (hf | ⟨n,hn,hnk,hrow,hcol⟩)
    · exact Or.inl hf
    · by_cases hhalf : n ≤ k/2
      · exact Or.inr (Or.inl ⟨n,hn,hhalf,hrow,by simpa only [ite_eq_left hhalf] using hcol⟩)
      · exact Or.inr (Or.inr ⟨n,by omega,hnk,hrow,by simpa only [ite_eq_right hhalf] using hcol⟩)

private theorem pivot_column_formula (k q n : ℕ) (hnk : n < k) :
    min (2*(n*q)) (2*((k-n)*q)) =
      if n ≤ k/2 then (4*(n*q))/2 else (4*(k*q)-4*(n*q))/2 := by
  have he : k*q = n*q+(k-n)*q := by rw [← Nat.add_mul]; congr 1; omega
  by_cases hn : n ≤ k/2
  · rw [ite_eq_left hn, min_eq_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right q (by omega)))]
    omega
  · rw [ite_eq_right hn, min_eq_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right q (by omega)))]
    omega

/-- The port's deleted pivots are exactly Definition2.27's displayed deleted coordinates.
This checks both split halves and the final pivot, with one-based source indices. -/
theorem isBalancePivot_iff_sourceDeleted (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (c : ReducedCell (2*(k*q))) :
    IsBalancePivot k q c ↔ SourceDeleted k q (c.val.1.val+1) (c.val.2.val+1) := by
  rw [sourceDeleted_uniform]
  unfold IsBalancePivot
  have hm : 0 < k*q := Nat.mul_pos hk hq
  constructor
  · rintro (⟨hr,hc⟩ | ⟨n,hn,hnk,hr,hc⟩)
    · exact Or.inl ⟨by omega,by omega⟩
    · have ha : 0 < n*q := Nat.mul_pos hn hq
      have hb : 0 < (k-n)*q := Nat.mul_pos (by omega) hq
      have hmin : 0 < min (2*(n*q)) (2*((k-n)*q)) := lt_min (by omega) (by omega)
      have hrow : c.val.1.val+1 = 4*(n*q) := by omega
      refine Or.inr ⟨n,hn,hnk,hrow,?_⟩
      rw [hrow, ← pivot_column_formula k q n hnk]
      omega
  · rintro (⟨hr,hc⟩ | ⟨n,hn,hnk,hr,hc⟩)
    · exact Or.inl ⟨by omega,by omega⟩
    · refine Or.inr ⟨n,hn,hnk,by omega,?_⟩
      rw [hr, ← pivot_column_formula k q n hnk] at hc
      omega

/-- A free coordinate is precisely an actual diamond cell outside the printed deleted set. -/
theorem sourceFreeCell_coordinates (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (c : SourceFreeCell k q) :
    PatternCell (k*q) ((c.val.val.1.val : ℤ)+1) ((c.val.val.2.val : ℤ)+1) ∧
      ¬SourceDeleted k q (c.val.val.1.val+1) (c.val.val.2.val+1) := by
  refine ⟨(patternCell_freeCell_iff (k*q) _ _).mpr c.val.property, ?_⟩
  exact (isBalancePivot_iff_sourceDeleted k q hk hq c.val).not.mp c.property

/-- The forward map is the literal source coordinate projection, with one-based indices. -/
theorem weakPatternFreeEquiv_apply (N k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (p : WeakPattern N k q) (c : SourceFreeCell k q) :
    (weakPatternFreeEquiv N k q hk hq p).val c =
      p.val ((c.val.val.1.val : ℤ)+1) ((c.val.val.2.val : ℤ)+1) := by
  change (encodeReduced p.val c.val.val.1.val c.val.val.2.val : ℤ) = _
  exact encodeReduced_cast N k q p _ _

/-- The inverse restores precisely the integer coefficient-one reconstruction at every cell. -/
theorem weakPatternFreeEquiv_symm_val (N k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (u : IntegerFreePoints N k q hk hq) (r c : ℕ) :
    ((weakPatternFreeEquiv N k q hk hq).symm u).val ((r : ℤ)+1) ((c : ℤ)+1) =
      extendCellVector (sourceReconstruct hk hq u.val) r c := by
  have hx : IntegerReducedPattern (2*(k*q)) N
      (extendCellVector (sourceReconstruct hk hq u.val)) := u.property
  change decodeReduced (k*q) (toNatGrid (extendCellVector (sourceReconstruct hk hq u.val)))
    ((r : ℤ)+1) ((c : ℤ)+1) = _
  rw [decodeReduced_nat (k*q) _ hx.toNat.padding]
  exact Int.toNat_of_nonneg (hx.nonneg r c)

/-- Ambient real free-coordinate rank, without a claim of full-dimensionality of the region. -/
theorem free_ambient_finrank (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Module.finrank ℝ (SourceFreeCell k q → ℝ) = EhrhartPoly.degreeSp k q := by
  rw [Module.finrank_pi, free_card_eq_degreeSp k q hk hq]

end EhrhartPoly.Symplectic
