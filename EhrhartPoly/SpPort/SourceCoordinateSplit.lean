import EhrhartPoly.SpPort.SymplecticPivotCells
import EhrhartPoly.SpPort.PivotBalanceCoefficients

/-! # Splitting the paper's free and determined coordinates -/

noncomputable section
namespace BaileyKeating
open Finset
variable {R : Type*} [CommRing R] {k β : ℕ}

def BalancePivotCell (k β : ℕ) :=
  {c : ReducedCell (2*(k*β)) // IsBalancePivot k β c}

noncomputable instance (k β : ℕ) : Fintype (BalancePivotCell k β) := by
  classical
  unfold BalancePivotCell
  infer_instance

def balancePivotEquiv (hk : 0 < k) (hβ : 0 < β) :
    Option (Fin (k-1)) ≃ BalancePivotCell k β :=
  Equiv.ofBijective
    (fun i => ⟨balancePivotCell hk hβ i,
      (isBalancePivot_iff_mem_range hk hβ _).mpr ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => balancePivotCell_injective hk hβ (congrArg Subtype.val h),
      fun c => by
        obtain ⟨i, hi⟩ := (isBalancePivot_iff_mem_range hk hβ c.val).mp c.property
        exact ⟨i, Subtype.ext hi⟩⟩

@[simp] theorem balancePivotEquiv_val (hk : 0 < k) (hβ : 0 < β)
    (i : Option (Fin (k-1))) : (balancePivotEquiv hk hβ i).val = balancePivotCell hk hβ i := rfl

theorem card_sourceFreeCell (hk : 0 < k) (hβ : 0 < β) :
    Fintype.card (SourceFreeCell k β) = (k*β)*(2*(k*β)+1)-k := by
  classical
  have hp : Fintype.card (BalancePivotCell k β) = k := by
    rw [← Fintype.card_congr (balancePivotEquiv hk hβ)]
    simp only [Fintype.card_option, Fintype.card_fin]
    omega
  change Fintype.card {c : ReducedCell (2*(k*β)) // ¬ IsBalancePivot k β c} = _
  rw [Fintype.card_subtype_compl, card_reducedCell_even]
  exact congrArg (fun n => (k*β)*(2*(k*β)+1)-n) hp

theorem finrank_sourceFreeVector (hk : 0 < k) (hβ : 0 < β) :
    Module.finrank ℝ (SourceFreeCell k β → ℝ) = (k*β)*(2*(k*β)+1)-k := by
  rw [Module.finrank_pi, card_sourceFreeCell hk hβ]

def sourceRestrict (v : CellVector (2*(k*β)) R) : SourceFreeCell k β → R := fun c => v c.val

def sourceAssemble (hk : 0 < k) (hβ : 0 < β) (u : SourceFreeCell k β → R)
    (z : Option (Fin (k-1)) → R) : CellVector (2*(k*β)) R := by
  classical
  exact fun c => if hc : IsBalancePivot k β c then
    z ((balancePivotEquiv hk hβ).symm ⟨c, hc⟩) else u ⟨c, hc⟩

omit [CommRing R] in
@[simp] theorem sourceAssemble_free (hk : 0 < k) (hβ : 0 < β)
    (u : SourceFreeCell k β → R) (z : Option (Fin (k-1)) → R) (c : SourceFreeCell k β) :
    sourceAssemble hk hβ u z c.val = u c := by
  classical
  simp only [sourceAssemble, dite_eq_right c.property]
  apply congrArg u
  exact Subtype.ext rfl

omit [CommRing R] in
@[simp] theorem sourceAssemble_pivot (hk : 0 < k) (hβ : 0 < β)
    (u : SourceFreeCell k β → R) (z : Option (Fin (k-1)) → R) (i : Option (Fin (k-1))) :
    sourceAssemble hk hβ u z (balancePivotCell hk hβ i) = z i := by
  classical
  have hp := (balancePivotEquiv hk hβ i).property
  change IsBalancePivot k β (balancePivotCell hk hβ i) at hp
  simp only [sourceAssemble, dif_pos hp]
  change z ((balancePivotEquiv hk hβ).symm (balancePivotEquiv hk hβ i)) = _
  rw [Equiv.symm_apply_apply]

omit [CommRing R] in
@[simp] theorem sourceRestrict_assemble (hk : 0 < k) (hβ : 0 < β)
    (u : SourceFreeCell k β → R) (z : Option (Fin (k-1)) → R) :
    sourceRestrict (sourceAssemble hk hβ u z) = u := by
  funext c
  exact sourceAssemble_free hk hβ u z c

omit [CommRing R] in
theorem sourceAssemble_restrict (hk : 0 < k) (hβ : 0 < β)
    (v : CellVector (2*(k*β)) R) :
    sourceAssemble hk hβ (sourceRestrict v) (fun i => v (balancePivotCell hk hβ i)) = v := by
  classical
  funext c
  by_cases hc : IsBalancePivot k β c
  · obtain ⟨i, rfl⟩ := (isBalancePivot_iff_mem_range hk hβ c).mp hc
    exact sourceAssemble_pivot hk hβ _ _ i
  · exact sourceAssemble_free hk hβ _ _ ⟨c, hc⟩

def extendCellLinear (R : Type*) [CommRing R] (m : ℕ) :
    CellVector m R →ₗ[R] RingGrid R where
  toFun := extendCellVector
  map_add' v w := by
    funext r j
    by_cases h : FreeCell m r j <;> simp [extendCellVector, h]
  map_smul' a v := by
    funext r j
    by_cases h : FreeCell m r j <;> simp [extendCellVector, h]

@[simp] theorem extendCellLinear_apply (m : ℕ) (v : CellVector m R) :
    extendCellLinear R m v = extendCellVector v := rfl

theorem extendCellVector_single {m : ℕ} (c : ReducedCell m) (z : R) :
    extendCellVector (Pi.single c z) = arraySingle c.val.1.val c.val.2.val z := by
  classical
  have hp : ∀ r j, ¬ FreeCell m r j → arraySingle c.val.1.val c.val.2.val z r j = 0 := by
    intro r j h
    rw [arraySingle, if_neg]
    rintro ⟨rfl, rfl⟩
    exact h c.property
  rw [← extend_cellCoordinates (arraySingle c.val.1.val c.val.2.val z) hp]
  congr 1
  funext d
  by_cases he : d = c
  · subst d
    simp [cellCoordinates, arraySingle]
  · have hn : ¬ (d.val.1.val = c.val.1.val ∧ d.val.2.val = c.val.2.val) := by
      rintro ⟨hr, hj⟩
      apply he
      apply Subtype.ext
      exact Prod.ext (Fin.ext hr) (Fin.ext hj)
    simp [cellCoordinates, arraySingle, hn, he]

theorem sourceAssemble_decomposition (hk : 0 < k) (hβ : 0 < β)
    (u : SourceFreeCell k β → R) (z : Option (Fin (k-1)) → R) :
    sourceAssemble hk hβ u z = sourceAssemble hk hβ u 0 +
      ∑ i, Pi.single (balancePivotCell hk hβ i) (z i) := by
  classical
  funext c
  by_cases hc : IsBalancePivot k β c
  · obtain ⟨i, rfl⟩ := (isBalancePivot_iff_mem_range hk hβ c).mp hc
    simp only [sourceAssemble_pivot, Pi.zero_apply, Pi.add_apply, Finset.sum_apply, zero_add]
    symm
    trans (Pi.single (balancePivotCell hk hβ i) (z i) : CellVector (2*(k*β)) R) (balancePivotCell hk hβ i)
    · apply Finset.sum_eq_single i
      · intro j _ hji
        exact Pi.single_eq_of_ne (M := fun _ => R) (fun h => hji ((balancePivotCell_injective hk hβ h).symm)) (z j)
      · simp
    · simp
  · have he (i : Option (Fin (k-1))) : balancePivotCell hk hβ i ≠ c := by
      intro h
      exact hc ((isBalancePivot_iff_mem_range hk hβ c).mpr ⟨i, h⟩)
    change sourceAssemble hk hβ u z (⟨c, hc⟩ : SourceFreeCell k β).val = _
    rw [sourceAssemble_free hk hβ u z (⟨c, hc⟩ : SourceFreeCell k β)]
    change u ⟨c, hc⟩ = sourceAssemble hk hβ u 0 (⟨c, hc⟩ : SourceFreeCell k β).val + _
    rw [sourceAssemble_free hk hβ u 0 (⟨c, hc⟩ : SourceFreeCell k β)]
    simp only [Finset.sum_apply]
    have hz : (∑ i, (Pi.single (balancePivotCell hk hβ i) (z i) : CellVector (2*(k*β)) R) c) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact Pi.single_eq_of_ne (M := fun _ => R) (Ne.symm (he i)) (z i)
    rw [hz, add_zero]

end BaileyKeating
