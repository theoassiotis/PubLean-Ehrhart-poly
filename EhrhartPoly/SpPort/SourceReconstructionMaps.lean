import EhrhartPoly.SpPort.SourceCoordinateElimination

/-! # Reconstruction preserves coefficient maps and the integer lattice -/

noncomputable section
namespace BaileyKeating
open Finset
variable {R S : Type*} [CommRing R] [CommRing S] {k β : ℕ}

theorem arrayBalance_map (f : R →+* S) (x : RingGrid R) (β i : ℕ) :
    arrayBalance (fun r j => f (x r j)) β i = f (arrayBalance x β i) := by
  simp [arrayBalance, arrayBlock, arrayWeight, arrayRow, map_ofNat]

theorem ArrayBalanced.map (f : R →+* S) {x : RingGrid R} (hx : ArrayBalanced k β x) :
    ArrayBalanced k β (fun r j => f (x r j)) := by
  intro i hi
  rw [arrayBalance_map, hx i hi, map_zero]

theorem arrayBalanced_map_iff (f : R →+* S) (hf : Function.Injective f) (x : RingGrid R) :
    ArrayBalanced k β (fun r j => f (x r j)) ↔ ArrayBalanced k β x := by
  constructor
  · intro hm i hi
    apply hf
    rw [← arrayBalance_map, map_zero]
    exact hm i hi
  · exact fun hx => hx.map f

theorem sourceReconstruct_map [IsDomain R] [CharZero R] [IsDomain S] [CharZero S]
    (hk : 0 < k) (hβ : 0 < β) (f : R →+* S) (u : SourceFreeCell k β → R) :
    sourceReconstruct hk hβ (fun c => f (u c)) =
      fun c => f (sourceReconstruct hk hβ u c) := by
  let v : CellVector (2*(k*β)) S := fun c => f (sourceReconstruct hk hβ u c)
  have hb : ArrayBalanced k β (extendCellVector v) := by
    dsimp [v]
    rw [extendCellVector_map f (map_zero f)]
    exact (sourceReconstruct_balanced hk hβ u).map f
  have he := sourceReconstruct_restrict hk hβ v hb
  have hr : sourceRestrict v = fun c => f (u c) := by
    funext c
    exact congrArg f (congrFun (sourceRestrict_reconstruct hk hβ u) c)
  rw [hr] at he
  exact he

def sourceRestrictLinear (R : Type*) [CommRing R] (k β : ℕ) :
    CellVector (2*(k*β)) R →ₗ[R] (SourceFreeCell k β → R) where
  toFun := sourceRestrict
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sourceRestrictLinear_apply (v : CellVector (2*(k*β)) R) :
    sourceRestrictLinear R k β v = sourceRestrict v := rfl

/-- A submodule of genuine balanced full-coordinate arrays. -/
def balancedCellSubmodule (R : Type*) [CommRing R] (k β : ℕ) :
    Submodule R (CellVector (2*(k*β)) R) where
  carrier := {v | ArrayBalanced k β (extendCellVector v)}
  zero_mem' := by
    intro i _
    rw [← cellBalanceLinear_apply, map_zero]
  add_mem' := by
    intro v w hv hw i hi
    rw [← cellBalanceLinear_apply, map_add, cellBalanceLinear_apply, cellBalanceLinear_apply,
      hv i hi, hw i hi, add_zero]
  smul_mem' := by
    intro a v hv i hi
    rw [← cellBalanceLinear_apply, map_smul, cellBalanceLinear_apply, hv i hi, smul_zero]

/-- Integer-linear coordinate elimination, and its real-linear specialization. -/
def sourceBalancedLinearEquiv [IsDomain R] [CharZero R] (hk : 0 < k) (hβ : 0 < β) :
    (SourceFreeCell k β → R) ≃ₗ[R] balancedCellSubmodule R k β :=
  { sourceBalancedEquiv hk hβ with
    map_add' := by
      intro u w
      apply Subtype.ext
      have hv := sourceReconstruct_restrict hk hβ
        (sourceReconstruct hk hβ u + sourceReconstruct hk hβ w)
        ((balancedCellSubmodule R k β).add_mem
          (sourceReconstruct_balanced hk hβ u) (sourceReconstruct_balanced hk hβ w))
      have hr : sourceRestrict (sourceReconstruct hk hβ u + sourceReconstruct hk hβ w) = u+w := by
        change sourceRestrictLinear R k β (_+_) = _
        rw [map_add, sourceRestrictLinear_apply, sourceRestrictLinear_apply,
          sourceRestrict_reconstruct, sourceRestrict_reconstruct]
      rw [hr] at hv
      exact hv
    map_smul' := by
      intro a u
      apply Subtype.ext
      have hv := sourceReconstruct_restrict hk hβ (a • sourceReconstruct hk hβ u)
        ((balancedCellSubmodule R k β).smul_mem a (sourceReconstruct_balanced hk hβ u))
      have hr : sourceRestrict (a • sourceReconstruct hk hβ u) = a • u := by
        change sourceRestrictLinear R k β (a • _) = _
        rw [map_smul, sourceRestrictLinear_apply, sourceRestrict_reconstruct]
      rw [hr] at hv
      exact hv }

theorem finrank_balancedCellSubmodule (hk : 0 < k) (hβ : 0 < β) :
    Module.finrank ℝ (balancedCellSubmodule ℝ k β) = (k*β)*(2*(k*β)+1)-k := by
  rw [← (sourceBalancedLinearEquiv (R := ℝ) hk hβ).finrank_eq,
    finrank_sourceFreeVector hk hβ]

end BaileyKeating
