import EhrhartPoly.EhrhartPort.SimplicialConeDecomposition

/-! # Scalar tiling with either endpoint convention

A closed cone facet uses [0,1), and an open cone facet uses (0,1].
Both conventions have a unique nonnegative integer translation.
-/
noncomputable section
namespace BaileyKeating.Ehrhart

def halfOpenCoefficient (o : Bool) (t : ℝ) : Prop := if o then 0 < t else 0 ≤ t

def halfOpenBoxCoefficient (o : Bool) (t : ℝ) : Prop :=
  if o then 0 < t ∧ t ≤ 1 else 0 ≤ t ∧ t < 1

theorem halfOpenBoxCoefficient_nonneg {o : Bool} {t : ℝ}
    (ht : halfOpenBoxCoefficient o t) : 0 ≤ t := by
  cases o with
  | false => exact ht.1
  | true => exact ht.1.le

theorem halfOpenBoxCoefficient_le_one {o : Bool} {t : ℝ}
    (ht : halfOpenBoxCoefficient o t) : t ≤ 1 := by
  cases o with
  | false => exact ht.2.le
  | true => exact ht.2

theorem halfOpenBoxCoefficient_add_nat {o : Bool} {t : ℝ}
    (ht : halfOpenBoxCoefficient o t) (n : ℕ) : halfOpenCoefficient o (t+n) := by
  cases o with
  | false => exact add_nonneg ht.1 (Nat.cast_nonneg n)
  | true => exact add_pos_of_pos_of_nonneg ht.1 (Nat.cast_nonneg n)

theorem exists_halfOpenBoxCoefficient {o : Bool} {t : ℝ}
    (ht : halfOpenCoefficient o t) :
    ∃ n : ℕ, halfOpenBoxCoefficient o (t-n) := by
  cases o with
  | false =>
    change 0 ≤ t at ht
    let n := (⌊t⌋ : ℤ).toNat
    have hn : (n : ℝ)=(⌊t⌋ : ℤ) := by
      exact_mod_cast (Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht))
    refine ⟨n,?_⟩
    change 0 ≤ t-n ∧ t-n < 1
    rw [hn]
    exact ⟨sub_nonneg.mpr (Int.floor_le t),by linarith only [Int.lt_floor_add_one t]⟩
  | true =>
    change 0 < t at ht
    let n := ((⌈t⌉ : ℤ)-1).toNat
    have hn0 : 0 ≤ (⌈t⌉ : ℤ)-1 := by have he := Int.ceil_pos.mpr ht; omega
    have hn : (n : ℝ)=(⌈t⌉ : ℤ)-1 := by
      exact_mod_cast (Int.toNat_of_nonneg hn0)
    have hb := Int.ceil_eq_iff.mp (rfl : (⌈t⌉ : ℤ)=⌈t⌉)
    refine ⟨n,?_⟩
    change 0 < t-n ∧ t-n ≤ 1
    rw [hn]
    constructor <;> linarith only [hb.1,hb.2]

theorem halfOpenBoxCoefficient_nat_unique {o : Bool} {t u : ℝ}
    (ht : halfOpenBoxCoefficient o t) (hu : halfOpenBoxCoefficient o u)
    (n m : ℕ) (he : t+n=u+m) : n=m := by
  cases o with
  | false =>
    have ht0 : (⌊t⌋ : ℤ)=0 := Int.floor_eq_iff.mpr (by simpa [halfOpenBoxCoefficient] using ht)
    have hu0 : (⌊u⌋ : ℤ)=0 := Int.floor_eq_iff.mpr (by simpa [halfOpenBoxCoefficient] using hu)
    have hf := congrArg (fun x : ℝ => (⌊x⌋ : ℤ)) he
    simp only [Int.floor_add_natCast,ht0,hu0,zero_add] at hf
    exact Nat.cast_injective hf
  | true =>
    have ht1 : (⌈t⌉ : ℤ)=1 := Int.ceil_eq_iff.mpr (by simpa [halfOpenBoxCoefficient] using ht)
    have hu1 : (⌈u⌉ : ℤ)=1 := Int.ceil_eq_iff.mpr (by simpa [halfOpenBoxCoefficient] using hu)
    have hf := congrArg (fun x : ℝ => (⌈x⌉ : ℤ)) he
    simp only [Int.ceil_add_natCast,ht1,hu1] at hf
    exact Nat.cast_injective (add_left_cancel hf)

end BaileyKeating.Ehrhart
