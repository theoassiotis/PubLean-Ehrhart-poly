import EhrhartPoly.Unitary.Elimination
import EhrhartPoly.Unitary.RealShape
import EhrhartPoly.Unitary.Nonempty

set_option autoImplicit false

/-! The actual reduced-coordinate unitary region from Definition 2.15 of
arXiv:2111.07879v2. Closedness, convexity, compactness and lattice correspondence
do not assert rational vertices, dimension of the region, or Ehrhart theory. -/

namespace EhrhartPoly.Unitary.Polytope
open Elimination
open scoped Pointwise

def scaledRegion (k q : ℕ) (hq : 0 < q) (N : ℝ) : Set (FreeIndex k q hq → ℝ) :=
  {u | RealShape ((k * q : ℕ) : ℤ) N (fullData (reconstruct k q hq N u))}

def region (k q : ℕ) (hq : 0 < q) : Set (FreeIndex k q hq → ℝ) :=
  scaledRegion k q hq 1

theorem continuous_fullData (m : ℕ) :
    Continuous (fullData : (FullIndex m → ℝ) → RealData) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  unfold fullData
  by_cases hcell : Cell (m : ℤ) j i
  · simpa only [dite_eq_left hcell] using
      (continuous_apply (⟨(j, i), hcell⟩ : FullIndex m))
  · simp only [dite_eq_right hcell]
    exact continuous_const

theorem continuous_reconstruct (k q : ℕ) (hq : 0 < q) (N : ℝ) :
    Continuous (reconstruct k q hq N : (FreeIndex k q hq → ℝ) → FullIndex (k * q) → ℝ) :=
  (constraintSystem k q hq).continuous_fill _

theorem fullData_mix {m : ℕ} (a b : ℝ) (x y : FullIndex m → ℝ) :
    fullData (a • x + b • y) = a • fullData x + b • fullData y := by
  funext j i
  by_cases hcell : Cell (m : ℤ) j i <;> simp [fullData, hcell]

theorem fullData_smul {m : ℕ} (a : ℝ) (x : FullIndex m → ℝ) :
    fullData (a • x) = a • fullData x := by
  funext j i
  by_cases hcell : Cell (m : ℤ) j i <;> simp [fullData, hcell]

theorem reconstruct_mix (k q : ℕ) (hq : 0 < q) (N : ℝ)
    (u v : FreeIndex k q hq → ℝ) (a b : ℝ) (hab : a + b = 1) :
    reconstruct k q hq N (a • u + b • v) =
      a • reconstruct k q hq N u + b • reconstruct k q hq N v :=
  (constraintSystem k q hq).fill_mix _ u v a b hab

theorem reconstruct_smul (k q : ℕ) (hq : 0 < q) (a N : ℝ) (u : FreeIndex k q hq → ℝ) :
    reconstruct k q hq (a * N) (a • u) = a • reconstruct k q hq N u := by
  have hb : (fun l : Constraint k => (a * N) * (constraintWeight k q l : ℝ)) =
      a • (fun l : Constraint k => N * (constraintWeight k q l : ℝ)) := by
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  unfold reconstruct
  rw [hb]
  exact (constraintSystem k q hq).fill_smul a
    (fun l => N * (constraintWeight k q l : ℝ)) u

theorem scaledRegion_closed (k q : ℕ) (hq : 0 < q) (N : ℝ) :
    IsClosed (scaledRegion k q hq N) :=
  (realShape_closed ((k * q : ℕ) : ℤ) N).preimage
    ((continuous_fullData (k * q)).comp (continuous_reconstruct k q hq N))

theorem scaledRegion_convex (k q : ℕ) (hq : 0 < q) (N : ℝ) :
    Convex ℝ (scaledRegion k q hq N) := by
  intro u hu v hv a b ha hb hab
  change RealShape _ N (fullData (reconstruct k q hq N (a • u + b • v)))
  rw [reconstruct_mix k q hq N u v a b hab, fullData_mix]
  exact realShape_convex ((k * q : ℕ) : ℤ) N hu hv ha hb hab

theorem mem_scaledRegion_bounds (k q : ℕ) (hq : 0 < q) (N : ℝ)
    {u : FreeIndex k q hq → ℝ} (hu : u ∈ scaledRegion k q hq N) (i : FreeIndex k q hq) :
    0 ≤ u i ∧ u i ≤ N := by
  have h := hu.1 i.val.val.1 i.val.val.2 i.val.property
  simpa only [fullData_at, reconstruct_free] using h

theorem scaledRegion_subset_Icc (k q : ℕ) (hq : 0 < q) (N : ℝ) :
    scaledRegion k q hq N ⊆ Set.Icc 0 (fun _ => N) := by
  intro u hu
  exact ⟨fun i => (mem_scaledRegion_bounds k q hq N hu i).1,
    fun i => (mem_scaledRegion_bounds k q hq N hu i).2⟩

theorem scaledRegion_compact (k q : ℕ) (hq : 0 < q) (N : ℝ) :
    IsCompact (scaledRegion k q hq N) :=
  isCompact_Icc.of_isClosed_subset (scaledRegion_closed k q hq N)
    (scaledRegion_subset_Icc k q hq N)

theorem region_closed (k q : ℕ) (hq : 0 < q) : IsClosed (region k q hq) :=
  scaledRegion_closed k q hq 1

theorem region_convex (k q : ℕ) (hq : 0 < q) : Convex ℝ (region k q hq) :=
  scaledRegion_convex k q hq 1

theorem region_compact (k q : ℕ) (hq : 0 < q) : IsCompact (region k q hq) :=
  scaledRegion_compact k q hq 1

theorem fullData_intCast {m : ℕ} (x : FullIndex m → ℤ) :
    fullData (fun i => (x i : ℝ)) = fun j i => ((fullData x j i : ℤ) : ℝ) := by
  funext j i
  by_cases hcell : Cell (m : ℤ) j i <;> simp [fullData, hcell]

theorem int_fullData_shape_iff {m : ℕ} (N : ℤ) (x : FullIndex m → ℤ) :
    RealShape (m : ℤ) (N : ℝ) (fullData (fun i => (x i : ℝ))) ↔
      (∀ c : FullIndex m, 0 ≤ x c ∧ x c ≤ N) ∧
        Interlaces (m : ℤ) (fullData x) (fun a b => a ≤ b) := by
  rw [fullData_intCast, ← int_shape_cast_iff]
  constructor
  · rintro ⟨hbound, hI⟩
    refine ⟨?_, hI⟩
    intro c
    simpa only [fullData_at] using hbound c.val.1 c.val.2 c.property
  · rintro ⟨hbound, hI⟩
    refine ⟨?_, hI⟩
    intro j i hcell
    simpa only [fullData, dite_eq_left hcell] using hbound (⟨(j, i), hcell⟩ : FullIndex m)

/-- Membership is exactly the source integer inequalities after coefficient-one reconstruction. -/
theorem int_mem_scaledRegion_iff (N k q : ℕ) (hq : 0 < q) (v : FreeIndex k q hq → ℤ) :
    (fun i => (v i : ℝ)) ∈ scaledRegion k q hq (N : ℝ) ↔ IntegerAdmissible N k q hq v := by
  have hcast := reconstruct_intCast k q hq (N : ℤ) v
  simp only [Int.cast_natCast] at hcast
  change RealShape ((k * q : ℕ) : ℤ) (N : ℝ)
    (fullData (reconstruct k q hq (N : ℝ) (fun i => (v i : ℝ)))) ↔ _
  rw [hcast]
  simpa only [IntegerAdmissible, Int.cast_natCast, Nat.cast_mul] using
    int_fullData_shape_iff (N : ℤ) (reconstruct k q hq (N : ℤ) v)

noncomputable def upScaledEquiv (N k q : ℕ) (hq : 0 < q) :
    UP N k q ≃ {v : FreeIndex k q hq → ℤ | (fun i => (v i : ℝ)) ∈ scaledRegion k q hq (N : ℝ)} :=
  (upFreeEquiv N k q hq).trans
    (Equiv.subtypeEquivRight (fun v => (int_mem_scaledRegion_iff N k q hq v).symm))

/-- A genuine source pattern supplies a point of the reduced-coordinate region. -/
theorem region_nonempty (k q : ℕ) (hq : 0 < q) : (region k q hq).Nonempty := by
  let p := gtUPEquiv 1 k q hq (canonicalGT 1 k q)
  let v := upFreeEquiv 1 k q hq p
  refine ⟨fun i => (v.val i : ℝ), ?_⟩
  simpa only [region, Nat.cast_one] using (int_mem_scaledRegion_iff 1 k q hq v.val).2 v.property

theorem mem_scaledRegion_smul_iff (k q : ℕ) (hq : 0 < q) (a N : ℝ) (ha : 0 < a)
    (u : FreeIndex k q hq → ℝ) :
    a • u ∈ scaledRegion k q hq (a * N) ↔ u ∈ scaledRegion k q hq N := by
  change RealShape _ (a * N) (fullData (reconstruct k q hq (a * N) (a • u))) ↔ _
  rw [reconstruct_smul, fullData_smul]
  exact realShape_smul_iff ((k * q : ℕ) : ℤ) a N ha _

/-- Positive dilation of reduced coordinates agrees with dilation of every reconstructed entry. -/
theorem smul_scaledRegion (k q : ℕ) (hq : 0 < q) (a N : ℝ) (ha : 0 < a) :
    a • scaledRegion k q hq N = scaledRegion k q hq (a * N) := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_scaledRegion_smul_iff k q hq a N ha v).2 hv
  · intro hu
    have heq : a • (a⁻¹ • u) = u := smul_inv_smul₀ ha.ne' u
    refine ⟨a⁻¹ • u, ?_, heq⟩
    exact (mem_scaledRegion_smul_iff k q hq a N ha (a⁻¹ • u)).1 (by simpa only [heq] using hu)

theorem reconstruct_zero (k q : ℕ) (hq : 0 < q) :
    reconstruct k q hq (0 : ℝ) (0 : FreeIndex k q hq → ℝ) = 0 := by
  simpa only [zero_mul, zero_smul] using
    reconstruct_smul k q hq 0 1 (0 : FreeIndex k q hq → ℝ)

theorem fullData_zero (m : ℕ) : fullData (0 : FullIndex m → ℝ) = 0 := by
  funext j i
  by_cases hcell : Cell (m : ℤ) j i <;> simp [fullData, hcell]

theorem zero_mem_scaledRegion_zero (k q : ℕ) (hq : 0 < q) :
    (0 : FreeIndex k q hq → ℝ) ∈ scaledRegion k q hq 0 := by
  change RealShape _ 0 (fullData (reconstruct k q hq (0 : ℝ) 0))
  rw [reconstruct_zero, fullData_zero]
  simp only [RealShape, RealInterlaces, Pi.zero_apply, le_refl, implies_true, and_self]

theorem scaledRegion_zero_eq (k q : ℕ) (hq : 0 < q) :
    scaledRegion k q hq 0 = {0} := by
  ext u
  constructor
  · intro hu
    apply Set.mem_singleton_iff.mpr
    funext i
    have h := mem_scaledRegion_bounds k q hq 0 hu i
    exact le_antisymm h.2 h.1
  · intro hu
    have heq := Set.mem_singleton_iff.mp hu
    rw [heq]
    exact zero_mem_scaledRegion_zero k q hq

/-- This includes zero using an actual point of the region, rather than assuming the origin lies in it. -/
theorem nat_smul_region (N k q : ℕ) (hq : 0 < q) :
    (N : ℝ) • region k q hq = scaledRegion k q hq (N : ℝ) := by
  by_cases hN : 0 < N
  · have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
    simpa only [region, mul_one] using smul_scaledRegion k q hq (N : ℝ) 1 hNr
  · have hzero : N = 0 := by omega
    subst N
    rw [Nat.cast_zero, scaledRegion_zero_eq]
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      simp
    · intro hu
      have heq := Set.mem_singleton_iff.mp hu
      obtain ⟨v, hv⟩ := region_nonempty k q hq
      exact ⟨v, hv, by simpa only [zero_smul] using heq.symm⟩

/-- Actual lattice points in a literal dilation of the source reduced-coordinate region. -/
def LatticePoints (N k q : ℕ) (hq : 0 < q) :=
  {v : FreeIndex k q hq → ℤ // (fun i => (v i : ℝ)) ∈ (N : ℝ) • region k q hq}

noncomputable def upLatticeEquiv (N k q : ℕ) (hq : 0 < q) : UP N k q ≃ LatticePoints N k q hq :=
  (upScaledEquiv N k q hq).trans
    (Equiv.subtypeEquivRight (fun _ => by rw [nat_smul_region]; rfl))

noncomputable instance latticePointsFintype (N k q : ℕ) (hq : 0 < q) :
    Fintype (LatticePoints N k q hq) :=
  Fintype.ofEquiv (Moments.GT N k q) ((gtUPEquiv N k q hq).trans (upLatticeEquiv N k q hq))

theorem up_lattice_count (N k q : ℕ) (hq : 0 < q) :
    Nat.card (UP N k q) = Nat.card (LatticePoints N k q hq) :=
  Nat.card_congr (upLatticeEquiv N k q hq)

theorem lattice_card_pos (N k q : ℕ) (hq : 0 < q) :
    0 < Nat.card (LatticePoints N k q hq) := by
  rw [← up_lattice_count, ← gt_up_count N k q hq]
  exact gt_card_pos N k q

theorem lattice_card_zero (k q : ℕ) (hq : 0 < q) :
    Nat.card (LatticePoints 0 k q hq) = 1 := by
  rw [← up_lattice_count, ← gt_up_count 0 k q hq]
  exact gt_card_zero k q

end EhrhartPoly.Unitary.Polytope
