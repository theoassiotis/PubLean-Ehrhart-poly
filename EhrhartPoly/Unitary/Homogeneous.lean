import EhrhartPoly.Unitary.RationalPresentation

set_option autoImplicit false

namespace EhrhartPoly.Unitary.Polytope
open Elimination Finset
open scoped Pointwise

/-- The exact integral homogeneous inequalities, with height h. -/
def Homogeneous (k q : ℕ) (hq : 0 < q) (h : ℝ) (u : FreeIndex k q hq → ℝ) : Prop :=
  0 ≤ h ∧ ∀ r : InequalityIndex (k*q),
    (∑ i, (constraintCoefficients k q hq r i : ℝ) * u i) ≤
      (constraintConstants k q hq r : ℝ) * h

theorem homogeneous_one_iff (k q : ℕ) (hq : 0 < q) (u : FreeIndex k q hq → ℝ) :
    Homogeneous k q hq 1 u ↔ u ∈ region k q hq := by
  rw [region_integral_halfspaces]
  simp [Homogeneous]

theorem homogeneous_smul_iff (k q : ℕ) (hq : 0 < q) (a h : ℝ) (ha : 0 < a)
    (u : FreeIndex k q hq → ℝ) :
    Homogeneous k q hq (a*h) (a • u) ↔ Homogeneous k q hq h u := by
  unfold Homogeneous
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum (r : InequalityIndex (k*q)) :
      (∑ i, (constraintCoefficients k q hq r i : ℝ) * (a * u i)) =
        a * ∑ i, (constraintCoefficients k q hq r i : ℝ) * u i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [hsum, show ∀ r : InequalityIndex (k*q),
    (constraintConstants k q hq r : ℝ) * (a*h) =
      a * ((constraintConstants k q hq r : ℝ)*h) by intro r; ring]
  rw [mul_nonneg_iff_of_pos_left ha]
  simp only [mul_le_mul_iff_right₀ ha]

/-- At positive height the homogeneous slice is exactly the literal source dilation. -/
theorem homogeneous_pos_iff (k q : ℕ) (hq : 0 < q) (h : ℝ) (hh : 0 < h)
    (u : FreeIndex k q hq → ℝ) :
    Homogeneous k q hq h u ↔ u ∈ h • region k q hq := by
  have heq : h • (h⁻¹ • u) = u := smul_inv_smul₀ hh.ne' u
  have hx := homogeneous_smul_iff k q hq h 1 hh (h⁻¹ • u)
  rw [mul_one, heq, homogeneous_one_iff] at hx
  constructor
  · intro hu
    exact ⟨h⁻¹ • u, hx.mp hu, heq⟩
  · rintro ⟨v,hv,rfl⟩
    simpa only [mul_one] using (homogeneous_smul_iff k q hq h 1 hh v).mpr
      ((homogeneous_one_iff k q hq v).mpr hv)

/-- The zero-height cone slice is zero: a nonzero recession direction would
contradict the proved source-coordinate bounds. -/
theorem homogeneous_zero_iff (k q : ℕ) (hq : 0 < q) (u : FreeIndex k q hq → ℝ) :
    Homogeneous k q hq 0 u ↔ u = 0 := by
  constructor
  · intro hu
    obtain ⟨v,hv⟩ := region_nonempty k q hq
    have hvhalf := hv
    rw [region_integral_halfspaces] at hvhalf
    have hmove (t : ℝ) (ht : 0 ≤ t) : v + t • u ∈ region k q hq := by
      rw [region_integral_halfspaces]
      intro r
      have he : (∑ i, (constraintCoefficients k q hq r i : ℝ) * (v + t • u) i) =
          (∑ i, (constraintCoefficients k q hq r i : ℝ) * v i) +
            t * ∑ i, (constraintCoefficients k q hq r i : ℝ) * u i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib]
        rw [mul_sum]
        congr 1
        apply sum_congr rfl
        intro i _
        ring
      rw [he]
      have hr := hu.2 r
      simp only [mul_zero] at hr
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos ht hr
      have hvbound := hvhalf r
      linarith
    funext i
    have hb := mem_scaledRegion_bounds k q hq 1 hv i
    change u i = 0
    by_contra hn
    by_cases hp : 0 < u i
    · have ht : 0 ≤ 2 / u i := le_of_lt (div_pos (by norm_num) hp)
      have hm := mem_scaledRegion_bounds k q hq 1 (hmove (2 / u i) ht) i
      have he : (v + (2 / u i) • u) i = v i + 2 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ 2 hn]
      rw [he] at hm
      linarith
    · have hneg : u i < 0 := lt_of_le_of_ne (le_of_not_gt hp) hn
      have ht : 0 ≤ -2 / u i := le_of_lt (div_pos_of_neg_of_neg (by norm_num) hneg)
      have hm := mem_scaledRegion_bounds k q hq 1 (hmove (-2 / u i) ht) i
      have he : (v + (-2 / u i) • u) i = v i - 2 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ (-2) hn]
        ring
      rw [he] at hm
      linarith
  · rintro rfl
    simp [Homogeneous]

/-- Actual source lattice membership in every natural-height slice, including zero. -/
theorem homogeneous_nat_iff (N k q : ℕ) (hq : 0 < q) (u : FreeIndex k q hq → ℝ) :
    Homogeneous k q hq (N : ℝ) u ↔ u ∈ (N : ℝ) • region k q hq := by
  by_cases hN : 0 < N
  · exact homogeneous_pos_iff k q hq N (by exact_mod_cast hN) u
  · have hzero : N = 0 := by omega
    subst N
    rw [Nat.cast_zero, homogeneous_zero_iff,
      show (0 : ℝ) • region k q hq = {0} by
        have hz := nat_smul_region 0 k q hq
        simp only [Nat.cast_zero] at hz
        exact hz.trans (scaledRegion_zero_eq k q hq)]
    exact Set.mem_singleton_iff.symm

/-- Integer points in the exact homogenized source cone at a fixed height. -/
def HomogeneousLatticePoints (N k q : ℕ) (hq : 0 < q) :=
  {w : Option (FreeIndex k q hq) → ℤ // w none = (N : ℤ) ∧
    Homogeneous k q hq (w none : ℝ) (fun i => (w (some i) : ℝ))}

/-- Adding the height coordinate is an exact lattice equivalence, not merely an equality of counts. -/
def homogeneousLatticeEquiv (N k q : ℕ) (hq : 0 < q) :
    LatticePoints N k q hq ≃ HomogeneousLatticePoints N k q hq where
  toFun v := ⟨fun i => Option.elim i (N : ℤ) v.val, rfl,
    (homogeneous_nat_iff N k q hq _).mpr v.property⟩
  invFun w := ⟨fun i => w.val (some i),
    (homogeneous_nat_iff N k q hq _).mp (by
      have h := w.property.2
      rw [w.property.1, Int.cast_natCast] at h
      exact h)⟩
  left_inv v := Subtype.ext rfl
  right_inv w := by
    apply Subtype.ext
    funext i
    cases i with
    | none => exact w.property.1.symm
    | some i => rfl

theorem homogeneous_lattice_count (N k q : ℕ) (hq : 0 < q) :
    Nat.card (HomogeneousLatticePoints N k q hq) = Nat.card (LatticePoints N k q hq) :=
  (Nat.card_congr (homogeneousLatticeEquiv N k q hq)).symm

/-- Integral normals of the homogeneous cone; the extra row is nonnegative height. -/
noncomputable def homogeneousRows (k q : ℕ) (hq : 0 < q) :
    Option (InequalityIndex (k*q)) → Option (FreeIndex k q hq) → ℤ
  | none, none => 1
  | none, some _ => 0
  | some r, none => constraintConstants k q hq r
  | some r, some i => -constraintCoefficients k q hq r i

theorem homogeneousRows_none (k q : ℕ) (hq : 0 < q)
    (w : Option (FreeIndex k q hq) → ℝ) :
    (∑ i, (homogeneousRows k q hq none i : ℝ) * w i) = w none := by
  simp [Fintype.sum_option, homogeneousRows]

theorem homogeneousRows_some (k q : ℕ) (hq : 0 < q) (r : InequalityIndex (k*q))
    (w : Option (FreeIndex k q hq) → ℝ) :
    (∑ i, (homogeneousRows k q hq (some r) i : ℝ) * w i) =
      (constraintConstants k q hq r : ℝ)*w none -
        ∑ i, (constraintCoefficients k q hq r i : ℝ)*w (some i) := by
  simp [Fintype.sum_option, homogeneousRows, sub_eq_add_neg]

/-- The homogenized source is literally a finite integral homogeneous halfspace system. -/
theorem homogeneous_iff_rows (k q : ℕ) (hq : 0 < q)
    (w : Option (FreeIndex k q hq) → ℝ) :
    Homogeneous k q hq (w none) (fun i => w (some i)) ↔
      ∀ r, 0 ≤ ∑ i, (homogeneousRows k q hq r i : ℝ) * w i := by
  constructor
  · rintro ⟨hh,hineq⟩ r
    cases r with
    | none => simpa only [homogeneousRows_none] using hh
    | some r => rw [homogeneousRows_some]; exact sub_nonneg.mpr (hineq r)
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [homogeneousRows_none] using h none
    · intro r
      have hr := h (some r)
      rw [homogeneousRows_some] at hr
      exact sub_nonneg.mp hr

end EhrhartPoly.Unitary.Polytope
