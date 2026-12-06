import EhrhartPoly.EhrhartPort.IntegralConeGeneration
import EhrhartPoly.SpPolynomialPort.SourceRationalHalfspaces

/-! # The finitely generated homogeneous cone of the actual source region

Height is the original rank parameter. The source cube bounds imply that
the only point at height zero is the origin.
-/
noncomputable section
namespace BaileyKeating
open Finset Ehrhart
variable {k β : ℕ}

def sourceHomogeneousRow (hk : 0 < k) (hβ : 0 < β) :
    Option (SourceHalfspaceIndex k β) → Option (SourceFreeCell k β) → ℤ
  | none,none => 1
  | none,some _ => 0
  | some r,none => sourceHalfspaceScale r
  | some r,some d => -sourceHalfspaceMatrix hk hβ r d

def sourceHomogeneousCone (hk : 0 < k) (hβ : 0 < β) :
    PointedCone ℝ (Option (SourceFreeCell k β) → ℝ) :=
  Finset.univ.inf (fun r => linearHalfspaceCone (integerLinearForm (sourceHomogeneousRow hk hβ r)))

theorem sourceHomogeneousRow_none_apply (hk : 0 < k) (hβ : 0 < β)
    (x : Option (SourceFreeCell k β) → ℝ) :
    integerLinearForm (sourceHomogeneousRow hk hβ none) x = x none := by
  simp only [integerLinearForm_apply,Fintype.sum_option,sourceHomogeneousRow,
    Int.cast_one,Int.cast_zero,one_mul,zero_mul,Finset.sum_const_zero,add_zero]

theorem sourceHomogeneousRow_some_apply (hk : 0 < k) (hβ : 0 < β)
    (r : SourceHalfspaceIndex k β) (x : Option (SourceFreeCell k β) → ℝ) :
    integerLinearForm (sourceHomogeneousRow hk hβ (some r)) x =
      (sourceHalfspaceScale r : ℝ)*x none-
        ∑ d, (sourceHalfspaceMatrix hk hβ r d : ℝ)*x (some d) := by
  simp only [integerLinearForm_apply,Fintype.sum_option,sourceHomogeneousRow,
    Int.cast_neg,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem mem_sourceHomogeneousCone_iff (hk : 0 < k) (hβ : 0 < β)
    (x : Option (SourceFreeCell k β) → ℝ) :
    x ∈ sourceHomogeneousCone hk hβ ↔
      0 ≤ x none ∧ (fun d => x (some d)) ∈ sourceRealRegion hk hβ (x none) := by
  simp only [sourceHomogeneousCone,Submodule.mem_finsetInf,Finset.mem_univ,forall_true_left]
  change (∀ r, 0 ≤ integerLinearForm (sourceHomogeneousRow hk hβ r) x) ↔ _
  constructor
  · intro hx
    have hn := hx none
    rw [sourceHomogeneousRow_none_apply] at hn
    refine ⟨hn,(sourceRealRegion_iff_integral_halfspaces hk hβ (x none) hn _).mpr (fun r => ?_)⟩
    have hr := hx (some r)
    rw [sourceHomogeneousRow_some_apply] at hr
    linarith only [hr]
  · rintro ⟨hn,hx⟩ r
    cases r with
    | none => rw [sourceHomogeneousRow_none_apply]; exact hn
    | some r =>
      rw [sourceHomogeneousRow_some_apply]
      have hr := (sourceRealRegion_iff_integral_halfspaces hk hβ (x none) hn _).mp hx r
      linarith only [hr]

theorem sourceHomogeneousCone_finitely_generated (hk : 0 < k) (hβ : 0 < β) :
    ∃ (I : Type) (_hI : Fintype I) (v : I → Option (SourceFreeCell k β) → ℤ),
      integralRayCone v = sourceHomogeneousCone hk hβ :=
  integral_halfspaces_finitely_generated Finset.univ (sourceHomogeneousRow hk hβ)

theorem sourceHomogeneousCone_height_zero (hk : 0 < k) (hβ : 0 < β)
    {x : Option (SourceFreeCell k β) → ℝ} (hx : x ∈ sourceHomogeneousCone hk hβ)
    (hn : x none=0) : x=0 := by
  have hr := ((mem_sourceHomogeneousCone_iff hk hβ x).mp hx).2
  rw [hn] at hr
  have hb := sourceRealRegion_subset_cube hk hβ 0 hr
  funext d
  cases d with
  | none => exact hn
  | some d => exact le_antisymm (hb.2 d) (hb.1 d)

theorem sourceHomogeneousCone_integer_height_pos (hk : 0 < k) (hβ : 0 < β)
    {z : Option (SourceFreeCell k β) → ℤ}
    (hz : castLatticeVector z ∈ sourceHomogeneousCone hk hβ) (hne : z ≠ 0) :
    0 < z none := by
  have hn := ((mem_sourceHomogeneousCone_iff hk hβ _).mp hz).1
  change 0 ≤ (z none : ℝ) at hn
  have hnZ : 0 ≤ z none := by exact_mod_cast hn
  by_contra hpos
  have hz0 : z none=0 := by omega
  have he := sourceHomogeneousCone_height_zero hk hβ hz (by
    change (z none : ℝ)=0
    exact_mod_cast hz0)
  apply hne
  funext d
  have hd := congrFun he d
  change (z d : ℝ)=0 at hd
  exact_mod_cast hd

def SourceHomogeneousLatticePoints (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :=
  {z : Option (SourceFreeCell k β) → ℤ // z none=(N : ℤ) ∧ castLatticeVector z ∈ sourceHomogeneousCone hk hβ}

def sourceHalfspaceHomogeneousEquiv (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :
    SourceHalfspaceLatticePoints hk hβ N ≃ SourceHomogeneousLatticePoints hk hβ N where
  toFun u := ⟨fun d => d.elim (N : ℤ) u.val,by
    constructor
    · rfl
    · rw [mem_sourceHomogeneousCone_iff]
      refine ⟨Nat.cast_nonneg N,?_⟩
      exact (sourceIntegerRegion_iff_integral_halfspaces hk hβ N u.val).mpr u.property⟩
  invFun z := ⟨fun d => z.val (some d),by
    apply (sourceIntegerRegion_iff_integral_halfspaces hk hβ N _).mp
    have hr := ((mem_sourceHomogeneousCone_iff hk hβ _).mp z.property.2).2
    change (fun d => (z.val (some d) : ℝ)) ∈ sourceRealRegion hk hβ (z.val none) at hr
    rw [z.property.1] at hr
    exact hr⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    funext d
    cases d with
    | none => exact z.property.1.symm
    | some _ => rfl

instance sourceHomogeneousLatticePoints_finite (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :
    Finite (SourceHomogeneousLatticePoints hk hβ N) :=
  Finite.of_equiv _ (sourceHalfspaceHomogeneousEquiv hk hβ N)

theorem momentSp_eq_sourceHomogeneousLatticePoints (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :
    Analytic.momentSp N k β = (Nat.card (SourceHomogeneousLatticePoints hk hβ N) : ℝ) := by
  rw [momentSp_eq_sourceHalfspaceLatticePoints hk hβ,
    Nat.card_congr (sourceHalfspaceHomogeneousEquiv hk hβ N)]

end BaileyKeating
