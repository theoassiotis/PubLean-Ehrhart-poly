import EhrhartPoly.Unitary.Interior
import EhrhartPoly.Unitary.Counting

set_option autoImplicit false

/-! Actual positive dilations of the Euclidean interior of the source region.
The strict-pattern correspondence requires positive dilation. Literal zero
dilation of this nonempty interior is a singleton, so it is treated separately.
No Ehrhart quasipolynomial or reciprocity input is assumed here. -/

namespace EhrhartPoly.Unitary.Polytope
open Elimination
open scoped Pointwise

def strictScaledRegion (k q : ℕ) (hq : 0 < q) (N : ℝ) : Set (FreeIndex k q hq → ℝ) :=
  {u | RealStrictShape ((k * q : ℕ) : ℤ) N (fullData (reconstruct k q hq N u))}

def StrictIntegerAdmissible (N k q : ℕ) (hq : 0 < q) (v : FreeIndex k q hq → ℤ) : Prop :=
  (∀ c : FullIndex (k * q),
    0 < reconstruct k q hq (N : ℤ) v c ∧ reconstruct k q hq (N : ℤ) v c < (N : ℤ)) ∧
  Interlaces ((k : ℤ) * (q : ℤ)) (fullData (reconstruct k q hq (N : ℤ) v))
    (fun a b => a < b)

abbrev StrictIntegerFreePoints (N k q : ℕ) (hq : 0 < q) :=
  {v : FreeIndex k q hq → ℤ // StrictIntegerAdmissible N k q hq v}

theorem reconstruct_strictCoordinates_int {N k q : ℕ} (hq : 0 < q) (p : StrictUP N k q) :
    reconstruct k q hq (N : ℤ) (strictCoordinates hq p) = restrictData (m := k * q) p.val.val :=
  reconstruct_UP N k q hq (weakenStrictUP p)

def strictUPToFree (N k q : ℕ) (hq : 0 < q) (p : StrictUP N k q) :
    StrictIntegerFreePoints N k q hq := by
  refine ⟨strictCoordinates hq p, ?_⟩
  unfold StrictIntegerAdmissible
  rw [reconstruct_strictCoordinates_int]
  constructor
  · intro c
    exact p.val.bounds c.val.1 c.val.2 c.property
  · rw [fullData_restrict p.val.val p.val.outside]
    exact p.val.interlaces

noncomputable def strictFreeToUP (N k q : ℕ) (hq : 0 < q) (v : StrictIntegerFreePoints N k q hq) :
    StrictUP N k q := by
  let x := reconstruct k q hq (N : ℤ) v.val
  let p : Pattern true ((k : ℤ) * (q : ℤ)) (N : ℤ) := {
    val := fullData x
    outside := by intro j i hcell; exact dite_eq_right hcell
    bounds := by
      intro j i hcell
      have h := v.property.1 (⟨(j, i), hcell⟩ : FullIndex (k * q))
      have hcell' : Cell ((k * q : ℕ) : ℤ) j i := by simpa only [Nat.cast_mul] using hcell
      change 0 < fullData x j i ∧ fullData x j i < (N : ℤ)
      simpa only [fullData, dite_eq_left hcell', x] using h
    interlaces := v.property.2 }
  refine ⟨p, ?_⟩
  apply (balanced_iff_fullRowSums N k q hq p.val).2
  intro l
  have heq : restrictData p.val = x := by
    funext c
    exact fullData_at x c
  rw [heq]
  exact fullRowSum_reconstruct k q hq (N : ℤ) v.val l

noncomputable def strictUPFreeEquiv (N k q : ℕ) (hq : 0 < q) :
    StrictUP N k q ≃ StrictIntegerFreePoints N k q hq where
  toFun := strictUPToFree N k q hq
  invFun := strictFreeToUP N k q hq
  left_inv p := by
    apply Subtype.ext
    apply Pattern.ext
    change fullData (reconstruct k q hq (N : ℤ) (strictCoordinates hq p)) = p.val.val
    rw [reconstruct_strictCoordinates_int]
    exact fullData_restrict p.val.val p.val.outside
  right_inv v := by
    apply Subtype.ext
    funext i
    change fullData (reconstruct k q hq (N : ℤ) v.val) i.val.val.1 i.val.val.2 = v.val i
    rw [fullData_at]
    exact reconstruct_free k q hq (N : ℤ) v.val i

theorem int_fullData_strictShape_iff {m : ℕ} (N : ℤ) (x : FullIndex m → ℤ) :
    RealStrictShape (m : ℤ) (N : ℝ) (fullData (fun i => (x i : ℝ))) ↔
      (∀ c : FullIndex m, 0 < x c ∧ x c < N) ∧
        Interlaces (m : ℤ) (fullData x) (fun a b => a < b) := by
  rw [fullData_intCast, ← int_strictShape_cast_iff]
  constructor
  · rintro ⟨hbound, hI⟩
    refine ⟨?_, hI⟩
    intro c
    simpa only [fullData_at] using hbound c.val.1 c.val.2 c.property
  · rintro ⟨hbound, hI⟩
    refine ⟨?_, hI⟩
    intro j i hcell
    simpa only [fullData, dite_eq_left hcell] using hbound (⟨(j, i), hcell⟩ : FullIndex m)

theorem int_mem_strictScaledRegion_iff (N k q : ℕ) (hq : 0 < q) (v : FreeIndex k q hq → ℤ) :
    (fun i => (v i : ℝ)) ∈ strictScaledRegion k q hq (N : ℝ) ↔
      StrictIntegerAdmissible N k q hq v := by
  have hcast := reconstruct_intCast k q hq (N : ℤ) v
  simp only [Int.cast_natCast] at hcast
  change RealStrictShape ((k * q : ℕ) : ℤ) (N : ℝ)
    (fullData (reconstruct k q hq (N : ℝ) (fun i => (v i : ℝ)))) ↔ _
  rw [hcast]
  simpa only [StrictIntegerAdmissible, Int.cast_natCast, Nat.cast_mul] using
    int_fullData_strictShape_iff (N : ℤ) (reconstruct k q hq (N : ℤ) v)

theorem mem_strictScaledRegion_smul_iff (k q : ℕ) (hq : 0 < q) (a N : ℝ) (ha : 0 < a)
    (u : FreeIndex k q hq → ℝ) :
    a • u ∈ strictScaledRegion k q hq (a * N) ↔ u ∈ strictScaledRegion k q hq N := by
  change RealStrictShape _ (a * N) (fullData (reconstruct k q hq (a * N) (a • u))) ↔ _
  rw [reconstruct_smul, fullData_smul]
  exact realStrictShape_smul_iff ((k * q : ℕ) : ℤ) a N ha _

theorem smul_strictScaledRegion (k q : ℕ) (hq : 0 < q) (a N : ℝ) (ha : 0 < a) :
    a • strictScaledRegion k q hq N = strictScaledRegion k q hq (a * N) := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_strictScaledRegion_smul_iff k q hq a N ha v).2 hv
  · intro hu
    have heq : a • (a⁻¹ • u) = u := smul_inv_smul₀ ha.ne' u
    refine ⟨a⁻¹ • u, ?_, heq⟩
    exact (mem_strictScaledRegion_smul_iff k q hq a N ha (a⁻¹ • u)).1
      (by simpa only [heq] using hu)

/-- Only positive dilations identify strict source inequalities with actual dilated interior. -/
theorem nat_smul_interior_region (N k q : ℕ) (hN : 0 < N) (hk : 0 < k) (hq : 0 < q) :
    (N : ℝ) • interior (region k q hq) = strictScaledRegion k q hq (N : ℝ) := by
  rw [region_interior k q hk hq]
  change (N : ℝ) • strictScaledRegion k q hq 1 = strictScaledRegion k q hq (N : ℝ)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  simpa only [mul_one] using smul_strictScaledRegion k q hq (N : ℝ) 1 hNr

def InteriorLatticePoints (N k q : ℕ) (hq : 0 < q) :=
  {v : FreeIndex k q hq → ℤ // (fun i => (v i : ℝ)) ∈ (N : ℝ) • interior (region k q hq)}

/-- The positive-rank correspondence keeps the exact source strictness and lattice chart. -/
noncomputable def strictInteriorEquiv (N k q : ℕ) (hN : 0 < N) (hk : 0 < k) (hq : 0 < q) :
    StrictUP N k q ≃ InteriorLatticePoints N k q hq :=
  (strictUPFreeEquiv N k q hq).trans
    (Equiv.subtypeEquivRight (fun v => by
      rw [nat_smul_interior_region N k q hN hk hq]
      exact (int_mem_strictScaledRegion_iff N k q hq v).symm))

theorem interior_lattice_count_eq_strict (N k q : ℕ) (hN : 0 < N) (hk : 0 < k) (hq : 0 < q) :
    Nat.card (InteriorLatticePoints N k q hq) = Nat.card (StrictUP N k q) :=
  (Nat.card_congr (strictInteriorEquiv N k q hN hk hq)).symm

/-- The geometric lattice bijection behind the unitary reflection, with no reciprocity input. -/
noncomputable def closedInteriorShiftEquiv (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    LatticePoints N k q hq ≃ InteriorLatticePoints (N + 2 * k * q) k q hq :=
  (upLatticeEquiv N k q hq).symm.trans
    ((upShiftEquiv N k q hk hq).trans
      (strictInteriorEquiv (N + 2 * k * q) k q (by positivity) hk hq))

theorem interior_lattice_card_shift (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Nat.card (InteriorLatticePoints (N + 2 * k * q) k q hq) = Nat.card (LatticePoints N k q hq) :=
  (Nat.card_congr (closedInteriorShiftEquiv N k q hk hq)).symm

theorem interior_lattice_card_eq_zero_below (N k q : ℕ) (hN : 0 < N)
    (hk : 0 < k) (hq : 0 < q) (hbelow : N < 2 * k * q) :
    Nat.card (InteriorLatticePoints N k q hq) = 0 := by
  rw [interior_lattice_count_eq_strict N k q hN hk hq]
  exact strictUP_card_eq_zero_below N k q hk hq hbelow

theorem interior_lattice_card_pos_iff (N k q : ℕ) (hN : 0 < N) (hk : 0 < k) (hq : 0 < q) :
    0 < Nat.card (InteriorLatticePoints N k q hq) ↔ 2 * k * q ≤ N := by
  rw [interior_lattice_count_eq_strict N k q hN hk hq]
  exact strictUP_card_pos_iff N k q hk hq

theorem interior_lattice_card_threshold (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Nat.card (InteriorLatticePoints (2 * k * q) k q hq) = 1 := by
  rw [interior_lattice_count_eq_strict (2 * k * q) k q (by positivity) hk hq]
  exact strictUP_card_threshold k q hk hq

/-- Literal zero dilation has one lattice point; it is not the strict-pattern count at zero. -/
theorem interior_lattice_card_zero (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Nat.card (InteriorLatticePoints 0 k q hq) = 1 := by
  obtain ⟨u, hu⟩ := region_interior_nonempty k q hk hq
  let z : InteriorLatticePoints 0 k q hq := ⟨0, u, hu, by ext i; simp⟩
  let : Nonempty (InteriorLatticePoints 0 k q hq) := ⟨z⟩
  let : Subsingleton (InteriorLatticePoints 0 k q hq) := ⟨by
    intro x y
    apply Subtype.ext
    funext i
    obtain ⟨v, hv, hvx⟩ := x.property
    obtain ⟨w, hw, hwy⟩ := y.property
    have hxi := congrFun hvx i
    have hyi := congrFun hwy i
    simp only [Nat.cast_zero, zero_smul, Pi.zero_apply] at hxi hyi
    exact_mod_cast hxi.symm.trans hyi⟩
  exact Nat.card_unique

@[instance_reducible] noncomputable def interiorLatticePointsFintype
    (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Fintype (InteriorLatticePoints N k q hq) := by
  classical
  by_cases hN : 0 < N
  · by_cases hbelow : N < 2 * k * q
    · letI := strictUP_isEmpty N k q hk hq hbelow
      letI : Fintype (StrictUP N k q) := Fintype.ofIsEmpty
      exact Fintype.ofEquiv (StrictUP N k q) (strictInteriorEquiv N k q hN hk hq)
    · letI : Finite (InteriorLatticePoints N k q hq) :=
        Nat.finite_of_card_ne_zero
          (ne_of_gt ((interior_lattice_card_pos_iff N k q hN hk hq).2 (by omega)))
      exact Fintype.ofFinite _
  · have hzero : N = 0 := by omega
    subst N
    letI : Finite (InteriorLatticePoints 0 k q hq) :=
      Nat.finite_of_card_ne_zero (by rw [interior_lattice_card_zero k q hk hq]; omega)
    exact Fintype.ofFinite _

end EhrhartPoly.Unitary.Polytope
