import EhrhartPoly.Symplectic.RealStrict

/-! Actual positive dilations of the Euclidean interior of the exact source
symplectic region. The strict-pattern correspondence retains positive dilation;
literal zero dilation is handled separately as a singleton. -/
set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Symplectic
open BaileyKeating
open scoped Pointwise

private theorem strictHalf_of_nat (m : ℕ) (p : PatternData)
    (hu : ∀ r c : ℕ, r+1 < 2*m → 2*c ≤ r →
      p ((r : ℤ)+1) ((c : ℤ)+1) < p ((r : ℤ)+2) ((c : ℤ)+1))
    (hd : ∀ r c : ℕ, r+1 < 2*m → 2*(c+1) ≤ r+1 →
      p ((r : ℤ)+2) ((c : ℤ)+2) < p ((r : ℤ)+1) ((c : ℤ)+1)) :
    HalfInterlaces true m p := by
  refine ⟨?_,?_,?_⟩
  · intro t ht htm i hi hit
    have hh := hu (2*t-2) (i-1).toNat (by omega) (by omega)
    change p (2*t-1) i < p (2*t) i
    convert hh using 1 <;> congr 1 <;> omega
  · intro t ht htm i hi hit
    have hh := hd (2*t-2) (i-1).toNat (by omega) (by omega)
    change p (2*t) (i+1) < p (2*t-1) i
    convert hh using 1 <;> congr 1 <;> omega
  · intro t ht htm i hi hit
    constructor
    · have hh := hd (2*t-1) (i-1).toNat (by omega) (by omega)
      change p (2*t+1) (i+1) < p (2*t) i
      convert hh using 1 <;> congr 1 <;> omega
    · have hh := hu (2*t-1) (i-1).toNat (by omega) (by omega)
      change p (2*t) i < p (2*t+1) i
      convert hh using 1 <;> congr 1 <;> omega

/-- Strict inequalities on the relabelled real grid restore all native strict conditions. -/
def strictPatternOfRealGrid {N k q : ℕ} (p : WeakPattern N k q)
    (h : StrictRealReducedPattern (2*(k*q)) N
      (fun r c => (p.val ((r : ℤ)+1) ((c : ℤ)+1) : ℝ))) : StrictPattern N k q where
  val := p.val
  outside := p.outside
  balance := p.balance
  bounds j i hc := by
    let r := (j-1).toNat
    let c := (i-1).toNat
    have hr : (r : ℤ)+1 = j := by dsimp [r]; have := hc.1; omega
    have hi : (c : ℤ)+1 = i := by dsimp [c]; have := hc.2.2.1; omega
    have hf : FreeCell (2*(k*q)) r c := (patternCell_freeCell_iff (k*q) r c).mp (by rw [hr,hi]; exact hc)
    have hb := h.bounds r c hf
    rw [hr,hi] at hb
    change 0 < p.val j i ∧ p.val j i < (N : ℤ)
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  forward := by
    apply strictHalf_of_nat (k*q) p.val
    · intro r c hr hc
      have hh := h.lower_up r c hr hc
      have he : p.val ((r : ℤ)+1) ((c : ℤ)+1) <
          p.val (((r+1 : ℕ) : ℤ)+1) ((c : ℤ)+1) := by exact_mod_cast hh
      convert he using 1 <;> congr 1 <;> omega
    · intro r c hr hc
      have hh := h.lower_down r c hr hc
      have he : p.val (((r+1 : ℕ) : ℤ)+1) (((c+1 : ℕ) : ℤ)+1) <
          p.val ((r : ℤ)+1) ((c : ℤ)+1) := by exact_mod_cast hh
      convert he using 1 <;> congr 1 <;> omega
  reverse := by
    apply strictHalf_of_nat (k*q) (mirrorData (k*q) p.val)
    · intro r c hr hc
      have hh := h.upper_up r c hr hc
      have he : p.val ((BaileyKeating.mirror (2*(k*q)) r : ℤ)+1) ((c : ℤ)+1) <
          p.val ((BaileyKeating.mirror (2*(k*q)) (r+1) : ℤ)+1) ((c : ℤ)+1) := by exact_mod_cast hh
      dsimp [mirrorData]
      convert he using 1 <;> congr 1 <;> simp only [BaileyKeating.mirror] <;> omega
    · intro r c hr hc
      have hh := h.upper_down r c hr hc
      have he : p.val ((BaileyKeating.mirror (2*(k*q)) (r+1) : ℤ)+1) (((c+1 : ℕ) : ℤ)+1) <
          p.val ((BaileyKeating.mirror (2*(k*q)) r : ℤ)+1) ((c : ℤ)+1) := by exact_mod_cast hh
      dsimp [mirrorData]
      convert he using 1 <;> congr 1 <;> simp only [BaileyKeating.mirror] <;> omega

/-- Integer coordinates satisfying the exact reconstructed strict source inequalities. -/
abbrev StrictIntegerFreePoints (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :=
  {u : SourceFreeCell k q → ℤ // (fun c => (u c : ℝ)) ∈ strictSourceRegion hk hq (N : ℝ)}

def strictPatternToFree (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) (p : StrictPattern N k q) :
    StrictIntegerFreePoints N k q hk hq :=
  ⟨strictCoordinates hk hq p, strictCoordinates_mem_strictSourceRegion hk hq p⟩

def weakenStrictFree (N k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (v : StrictIntegerFreePoints N k q hk hq) : IntegerFreePoints N k q hk hq :=
  ⟨v.val, (Polytope.int_mem_sourceRealRegion_iff N k q hk hq v.val).mp
    (v.property.weaken (Nat.cast_nonneg N))⟩

/-- Actual inverse restoration of a strict integer free point. -/
def strictFreeToPattern (N k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (v : StrictIntegerFreePoints N k q hk hq) : StrictPattern N k q := by
  let u := weakenStrictFree N k q hk hq v
  let p := (weakPatternFreeEquiv N k q hk hq).symm u
  apply strictPatternOfRealGrid p
  have h := v.property
  change StrictRealReducedPattern _ _ _ at h
  rw [Polytope.reconstructedGrid_intCast] at h
  have he : (fun r c => ((extendCellVector (sourceReconstruct hk hq v.val) r c : ℤ) : ℝ)) =
      (fun (r c : ℕ) => (p.val ((r : ℤ)+1) ((c : ℤ)+1) : ℝ)) := by
    funext r c
    congr 1
    exact (weakPatternFreeEquiv_symm_val N k q hk hq u r c).symm
  rw [he] at h
  exact h

/-- Exact strict-pattern/strict-integer-coordinate equivalence, before interpreting dilation. -/
def strictPatternFreeEquiv (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    StrictPattern N k q ≃ StrictIntegerFreePoints N k q hk hq where
  toFun := strictPatternToFree N k q hk hq
  invFun := strictFreeToPattern N k q hk hq
  left_inv p := by
    apply SourcePattern.ext
    change ((weakPatternFreeEquiv N k q hk hq).symm
      (weakenStrictFree N k q hk hq (strictPatternToFree N k q hk hq p))).val = p.val
    have he : weakenStrictFree N k q hk hq (strictPatternToFree N k q hk hq p) =
        weakPatternFreeEquiv N k q hk hq (weakenStrictPattern p) := Subtype.ext rfl
    rw [he,(weakPatternFreeEquiv N k q hk hq).symm_apply_apply]
    rfl
  right_inv v := by
    apply Subtype.ext
    change (weakPatternFreeEquiv N k q hk hq
      (weakenStrictPattern (strictFreeToPattern N k q hk hq v))).val = v.val
    have he : weakenStrictPattern (strictFreeToPattern N k q hk hq v) =
        (weakPatternFreeEquiv N k q hk hq).symm (weakenStrictFree N k q hk hq v) := by
      apply SourcePattern.ext
      rfl
    rw [he,(weakPatternFreeEquiv N k q hk hq).apply_symm_apply]
    rfl

/-- Positive dilation preserves and reflects the exact homogeneous strict inequalities. -/
theorem smul_strictSourceRegion (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (a L : ℝ) (ha : 0 < a) :
    a • strictSourceRegion hk hq L = strictSourceRegion hk hq (a*L) := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact strictSourceRegion_smul hk hq hv a ha
  · intro hu
    have hv := strictSourceRegion_smul hk hq hu a⁻¹ (inv_pos.mpr ha)
    have hv' : a⁻¹ • u ∈ strictSourceRegion hk hq L := by
      simpa only [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] using hv
    refine ⟨a⁻¹ • u,hv',?_⟩
    simp only [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]

namespace Polytope

/-- Strict source inequalities describe literal dilated Euclidean interior only at positive height. -/
theorem nat_smul_interior_region (N k q : ℕ) (hN : 0 < N) (hk : 0 < k) (hq : 0 < q) :
    (N : ℝ) • interior (region k q hk hq) = strictSourceRegion hk hq (N : ℝ) := by
  rw [EhrhartPoly.Symplectic.region_interior]
  simpa only [mul_one] using smul_strictSourceRegion k q hk hq (N : ℝ) 1 (by exact_mod_cast hN)

/-- Actual integer points in a literal dilation of the actual source interior. -/
def InteriorLatticePoints (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :=
  {u : SourceFreeCell k q → ℤ // (fun c => (u c : ℝ)) ∈ (N : ℝ) • interior (region k q hk hq)}

/-- Positive-height strict-pattern correspondence in the exact source lattice chart. -/
def strictInteriorEquiv (N k q : ℕ) (hN : 0 < N) (hk : 0 < k) (hq : 0 < q) :
    StrictPattern N k q ≃ InteriorLatticePoints N k q hk hq :=
  (strictPatternFreeEquiv N k q hk hq).trans
    (Equiv.subtypeEquivRight (fun u => by
      rw [nat_smul_interior_region N k q hN hk hq]))

theorem interior_lattice_count_eq_strict (N k q : ℕ) (hN : 0 < N) (hk : 0 < k) (hq : 0 < q) :
    Nat.card (InteriorLatticePoints N k q hk hq) = Nat.card (StrictPattern N k q) :=
  (Nat.card_congr (strictInteriorEquiv N k q hN hk hq)).symm

/-- The corrected symplectic shift acts on actual closed and interior lattice points. -/
def closedInteriorShiftEquiv (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    LatticePoints N k q hk hq ≃ InteriorLatticePoints (N+2*(k*q)+1) k q hk hq :=
  (weakPatternLatticeEquiv N k q hk hq).symm.trans
    ((patternShiftEquiv N k q).trans
      (strictInteriorEquiv (N+2*(k*q)+1) k q (by omega) hk hq))

theorem interior_lattice_card_shift (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Nat.card (InteriorLatticePoints (N+2*(k*q)+1) k q hk hq) = Nat.card (LatticePoints N k q hk hq) :=
  (Nat.card_congr (closedInteriorShiftEquiv N k q hk hq)).symm

theorem interior_lattice_card_eq_zero_below (N k q : ℕ) (hN : 0 < N)
    (hk : 0 < k) (hq : 0 < q) (hbelow : N ≤ 2*(k*q)) :
    Nat.card (InteriorLatticePoints N k q hk hq) = 0 := by
  rw [interior_lattice_count_eq_strict N k q hN hk hq]
  exact strictPattern_card_zero N k q (Nat.mul_pos hk hq) hbelow

theorem interior_lattice_card_pos_iff (N k q : ℕ) (hN : 0 < N) (hk : 0 < k) (hq : 0 < q) :
    0 < Nat.card (InteriorLatticePoints N k q hk hq) ↔ 2*(k*q)+1 ≤ N := by
  rw [interior_lattice_count_eq_strict N k q hN hk hq]
  exact strict_card_pos_iff N k q (Nat.mul_pos hk hq)

theorem interior_lattice_card_threshold (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Nat.card (InteriorLatticePoints (2*(k*q)+1) k q hk hq) = 1 := by
  rw [interior_lattice_count_eq_strict (2*(k*q)+1) k q (by omega) hk hq]
  exact strict_card_threshold k q

/-- Literal zero dilation of the proved nonempty interior is one lattice point.
It is deliberately not identified with the empty strict-pattern set at zero. -/
theorem interior_lattice_card_zero (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Nat.card (InteriorLatticePoints 0 k q hk hq) = 1 := by
  have hu : strictPoint k q hk hq ∈ interior (region k q hk hq) := by
    rw [EhrhartPoly.Symplectic.region_interior]
    exact strictPoint_strict k q hk hq
  let z : InteriorLatticePoints 0 k q hk hq := ⟨0,strictPoint k q hk hq,hu,by ext c; simp⟩
  let : Nonempty (InteriorLatticePoints 0 k q hk hq) := ⟨z⟩
  let : Subsingleton (InteriorLatticePoints 0 k q hk hq) := ⟨by
    intro x y
    apply Subtype.ext
    funext c
    obtain ⟨v,hv,hvx⟩ := x.property
    obtain ⟨w,hw,hwy⟩ := y.property
    have hxc := congrFun hvx c
    have hyc := congrFun hwy c
    simp only [Nat.cast_zero,zero_smul,Pi.zero_apply] at hxc hyc
    exact_mod_cast hxc.symm.trans hyc⟩
  exact Nat.card_unique

instance (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) : Finite (InteriorLatticePoints N k q hk hq) := by
  by_cases hN : 0 < N
  · exact Finite.of_equiv (StrictPattern N k q) (strictInteriorEquiv N k q hN hk hq)
  · have hzero : N = 0 := by omega
    subst N
    exact Nat.finite_of_card_ne_zero (by rw [interior_lattice_card_zero k q hk hq]; omega)

end Polytope
end EhrhartPoly.Symplectic
