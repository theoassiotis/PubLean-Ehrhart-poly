import EhrhartPoly.Reuse.SymplecticHaarCount
import EhrhartPoly.Reuse.SymplecticMomentDefinition
import EhrhartPoly.Symplectic.Polytope

set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Reuse
open BaileyKeating

/-- The complete native source pattern agrees with the old uniform constrained array. -/
def weakPatternISpEquiv (N k q : ℕ) (hk : 0 < k) :
    Symplectic.WeakPattern N k q ≃ ISp N k q :=
  (Symplectic.weakPatternBalancedReducedEquiv N k q hk).trans {
    toFun := fun y => ⟨⟨y.val,y.property.1⟩,y.property.2⟩
    invFun := fun y => ⟨y.val.val,y.val.property,y.property⟩
    left_inv := fun y => rfl
    right_inv := fun y => rfl }

def weakPatternPrintedEquiv (N k q : ℕ) (hk : 0 < k) :
    Symplectic.WeakPattern N k q ≃ PrintedISp N k q :=
  (weakPatternISpEquiv N k q hk).trans (uniformPrintedEquiv N k q)

theorem momSp_eq_weak_count (N k q : ℕ) (hk : 0 < k) :
    momSp N k q = (Nat.card (Symplectic.WeakPattern N k q) : ℝ) := by
  rw [momSp_eq_ported_moment, SymplecticHaarCount.actual_haar_moment_eq_printed_count]
  exact_mod_cast (Nat.card_congr (weakPatternPrintedEquiv N k q hk)).symm

/-- Proposition2.30 in the actual source free-coordinate chart, including natural rank zero. -/
theorem momSp_eq_source_lattice_count (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    momSp N k q = (Nat.card (Symplectic.Polytope.LatticePoints N k q hk hq) : ℝ) := by
  rw [momSp_eq_weak_count N k q hk, Symplectic.Polytope.weak_lattice_count N k q hk hq]

theorem momSp_pos (N k q : ℕ) (hk : 0 < k) : 0 < momSp N k q := by
  rw [momSp_eq_weak_count N k q hk]
  exact_mod_cast Symplectic.weak_card_pos N k q

theorem momSp_zero_rank (k q : ℕ) (hk : 0 < k) : momSp 0 k q = 1 := by
  rw [momSp_eq_weak_count 0 k q hk, Symplectic.weak_card_zero]
  simp

theorem symplecticMoMPolynomial_eval_source_lattice_count (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (P : Polynomial ℂ) (hP : IsSymplecticMoMPolynomial k q P) (N : ℕ) (hN : 0 < N) :
    P.eval (N : ℂ) = (Nat.card (Symplectic.Polytope.LatticePoints N k q hk hq) : ℂ) := by
  rw [hP N hN]
  exact_mod_cast momSp_eq_source_lattice_count N k q hk hq

end EhrhartPoly.Reuse
