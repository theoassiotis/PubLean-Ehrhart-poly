import EhrhartPoly.SpPolynomialPort.FiniteReducedInequalities
import EhrhartPoly.SpPolynomialPort.SourceIntegralMatrix
import EhrhartPoly.SpPort.SourceRealRegion
import EhrhartPoly.SpPolynomialPort.SourceRegionLattice

/-! # The paper's region is a bounded system of integral halfspaces

The matrix is defined from the existing source reconstruction, rather than
from an unrelated polytope. Its right-hand side is homogeneous in rank.
-/
noncomputable section
namespace BaileyKeating
open Finset
variable {k β : ℕ}
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev SourceHalfspaceIndex (k β : ℕ) :=
  (ReducedCell (2*(k*β)) × Bool) ⊕
    (ReducedCell (2*(k*β)) × ReducedCell (2*(k*β)))

def sourceHalfspaceMatrix (hk : 0 < k) (hβ : 0 < β) :
    SourceHalfspaceIndex k β → SourceFreeCell k β → ℤ
  | .inl (c,b), d => if b then sourceIntegralMatrix hk hβ c d else -sourceIntegralMatrix hk hβ c d
  | .inr (a,b), d => if reducedPrecedence a b then
      sourceIntegralMatrix hk hβ a d-sourceIntegralMatrix hk hβ b d else 0

def sourceHalfspaceScale : SourceHalfspaceIndex k β → ℤ
  | .inl (_,b) => if b then 1 else 0
  | .inr _ => 0

theorem sourceHalfspace_bound_row (hk : 0 < k) (hβ : 0 < β)
    (u : SourceFreeCell k β → ℝ) (L : ℝ) (c : ReducedCell (2*(k*β))) (b : Bool) :
    (∑ d, (sourceHalfspaceMatrix hk hβ (.inl (c,b)) d : ℝ)*u d) ≤
      (sourceHalfspaceScale (.inl (c,b)) : ℝ)*L ↔
        if b then sourceReconstruct hk hβ u c ≤ L else 0 ≤ sourceReconstruct hk hβ u c := by
  cases b
  · simp only [sourceHalfspaceMatrix,sourceHalfspaceScale,Bool.false_eq_true,if_false,
      Int.cast_neg,Int.cast_zero,zero_mul,neg_mul,Finset.sum_neg_distrib,neg_nonpos]
    rw [sourceReconstruct_real_matrix]
  · simp only [sourceHalfspaceMatrix,sourceHalfspaceScale,if_true,Int.cast_one,one_mul]
    rw [sourceReconstruct_real_matrix]

theorem sourceHalfspace_order_row (hk : 0 < k) (hβ : 0 < β)
    (u : SourceFreeCell k β → ℝ) (a b : ReducedCell (2*(k*β))) (hab : reducedPrecedence a b) :
    (∑ d, (sourceHalfspaceMatrix hk hβ (.inr (a,b)) d : ℝ)*u d) =
      sourceReconstruct hk hβ u a-sourceReconstruct hk hβ u b := by
  simp only [sourceHalfspaceMatrix,if_pos hab,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  rw [sourceReconstruct_real_matrix,sourceReconstruct_real_matrix]

/-- Exact integral-halfspace description of the existing source region. -/
theorem sourceRealRegion_iff_integral_halfspaces (hk : 0 < k) (hβ : 0 < β)
    (L : ℝ) (hL : 0 ≤ L) (u : SourceFreeCell k β → ℝ) :
    u ∈ sourceRealRegion hk hβ L ↔ ∀ r : SourceHalfspaceIndex k β,
      (∑ d, (sourceHalfspaceMatrix hk hβ r d : ℝ)*u d) ≤ (sourceHalfspaceScale r : ℝ)*L := by
  change RealReducedPattern _ L (extendCellVector (sourceReconstruct hk hβ u)) ↔ _
  rw [realReducedPattern_finite_iff _ L hL]
  constructor
  · rintro ⟨hb,ho⟩ r
    rcases r with ⟨c,b⟩ | ⟨a,b⟩
    · rw [sourceHalfspace_bound_row]
      cases b
      · exact (hb c).1
      · exact (hb c).2
    · by_cases hab : reducedPrecedence a b
      · rw [sourceHalfspace_order_row hk hβ u a b hab]
        simpa only [sourceHalfspaceScale,Int.cast_zero,zero_mul,sub_nonpos] using ho a b hab
      · simp only [sourceHalfspaceMatrix,if_neg hab,Int.cast_zero,zero_mul,
          Finset.sum_const_zero,sourceHalfspaceScale,le_refl]
  · intro h
    constructor
    · intro c
      constructor
      · simpa only [sourceHalfspace_bound_row,Bool.false_eq_true,if_false] using h (.inl (c,false))
      · simpa only [sourceHalfspace_bound_row,if_true] using h (.inl (c,true))
    · intro a b hab
      have he := h (.inr (a,b))
      rw [sourceHalfspace_order_row hk hβ u a b hab] at he
      simpa only [sourceHalfspaceScale,Int.cast_zero,zero_mul,sub_nonpos] using he

theorem sourceIntegerRegion_iff_integral_halfspaces (hk : 0 < k) (hβ : 0 < β)
    (N : ℕ) (z : SourceFreeCell k β → ℤ) :
    (fun d => (z d : ℝ)) ∈ sourceRealRegion hk hβ N ↔
      ∀ r : SourceHalfspaceIndex k β,
        (∑ d, sourceHalfspaceMatrix hk hβ r d*z d) ≤ sourceHalfspaceScale r*(N : ℤ) := by
  rw [sourceRealRegion_iff_integral_halfspaces hk hβ N (Nat.cast_nonneg N)]
  constructor
  · intro h r
    have he := h r
    exact_mod_cast he
  · intro h r
    have he := h r
    exact_mod_cast he

def SourceHalfspaceLatticePoints (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :=
  {z : SourceFreeCell k β → ℤ // ∀ r : SourceHalfspaceIndex k β,
    (∑ d, sourceHalfspaceMatrix hk hβ r d*z d) ≤ sourceHalfspaceScale r*(N : ℤ)}

def sourceHalfspaceLatticeEquiv (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :
    SourceIntegerRegionPoints hk hβ N ≃ SourceHalfspaceLatticePoints hk hβ N :=
  (Equiv.refl _).subtypeEquiv (fun z => sourceIntegerRegion_iff_integral_halfspaces hk hβ N z)

instance sourceHalfspaceLatticePoints_finite (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :
    Finite (SourceHalfspaceLatticePoints hk hβ N) :=
  Finite.of_equiv _ (sourceHalfspaceLatticeEquiv hk hβ N)

/-- The actual Haar moment counts this explicit integral halfspace system. -/
theorem momentSp_eq_sourceHalfspaceLatticePoints (hk : 0 < k) (hβ : 0 < β) (N : ℕ) :
    Analytic.momentSp N k β = (Nat.card (SourceHalfspaceLatticePoints hk hβ N) : ℝ) := by
  rw [momentSp_eq_sourceIntegerRegionPoints hk hβ,
    Nat.card_congr (sourceHalfspaceLatticeEquiv hk hβ N)]

end BaileyKeating
