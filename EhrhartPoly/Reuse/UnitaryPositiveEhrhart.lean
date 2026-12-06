import EhrhartPoly.EhrhartPort.IntegralHalfspaceEhrhart
import EhrhartPoly.Unitary.Homogeneous
import EhrhartPoly.Quasipolynomial
import EhrhartPoly.Reuse.UnitaryPolytope

set_option autoImplicit false
noncomputable section

namespace EhrhartPoly.Unitary.Polytope
open Elimination Finset BaileyKeating.Ehrhart

def ehrhartCone (k q : ℕ) (hq : 0 < q) :=
  (Finset.univ : Finset (Option (InequalityIndex (k*q)))).inf
    (fun r => linearHalfspaceCone (integerLinearForm (homogeneousRows k q hq r)))

theorem mem_ehrhartCone_iff (k q : ℕ) (hq : 0 < q)
    (x : Option (FreeIndex k q hq) → ℝ) :
    x ∈ ehrhartCone k q hq ↔ Homogeneous k q hq (x none) (fun i => x (some i)) := by
  rw [ehrhartCone, Submodule.mem_finsetInf]
  simp only [Finset.mem_univ, forall_const]
  change (∀ r, 0 ≤ integerLinearForm (homogeneousRows k q hq r) x) ↔ _
  simp only [integerLinearForm_apply]
  exact (homogeneous_iff_rows k q hq x).symm

theorem ehrhartCone_height_nonneg (k q : ℕ) (hq : 0 < q)
    (x : Option (FreeIndex k q hq) → ℝ) (hx : x ∈ ehrhartCone k q hq) : 0 ≤ x none :=
  ((mem_ehrhartCone_iff k q hq x).mp hx).1

theorem ehrhartCone_height_zero (k q : ℕ) (hq : 0 < q)
    (x : Option (FreeIndex k q hq) → ℝ) (hx : x ∈ ehrhartCone k q hq)
    (hz : x none = 0) : x = 0 := by
  have h := (mem_ehrhartCone_iff k q hq x).mp hx
  rw [hz] at h
  have hu := (homogeneous_zero_iff k q hq (fun i => x (some i))).mp h
  funext i
  cases i with
  | none => exact hz
  | some i => exact congrFun hu i

def ehrhartConeLatticeEquiv (N k q : ℕ) (hq : 0 < q) :
    LatticePoints N k q hq ≃
      {z : Option (FreeIndex k q hq) → ℤ // z none = (N : ℤ) ∧
        castLatticeVector z ∈ ehrhartCone k q hq} :=
  (homogeneousLatticeEquiv N k q hq).trans
    (Equiv.subtypeEquivRight (fun z => by
      rw [mem_ehrhartCone_iff]
      rfl))

theorem source_closed_count_positive_quasipolynomial (k q : ℕ) (hq : 0 < q) :
    BaileyKeating.Polynomiality.PositiveQuasipolynomial
      (fun N => (Nat.card (LatticePoints N k q hq) : ℚ)) := by
  have h := integral_halfspaces_quasipolynomial_pos
    (Finset.univ : Finset (Option (InequalityIndex (k*q))))
    (homogeneousRows k q hq) none
    (ehrhartCone_height_nonneg k q hq) (ehrhartCone_height_zero k q hq)
  obtain ⟨period,hperiod,E,hE⟩ := h
  refine ⟨period,hperiod,E,?_⟩
  intro N hN
  change (Nat.card (LatticePoints N k q hq) : ℚ) =
    (E ⟨N % period, Nat.mod_lt N hperiod⟩).eval (N : ℚ)
  rw [Nat.card_congr (ehrhartConeLatticeEquiv N k q hq)]
  exact hE N hN

theorem source_closed_count_integer_quasipolynomial_pos (k q : ℕ) (hq : 0 < q) :
    ∃ Q : Quasipolynomial, ∀ N : ℕ, 0 < N →
      Q.eval (N : ℤ) = (Nat.card (LatticePoints N k q hq) : ℂ) := by
  obtain ⟨period,hperiod,E,hE⟩ := source_closed_count_positive_quasipolynomial k q hq
  let Q : Quasipolynomial := ⟨period,hperiod,fun r => (E r).map (algebraMap ℚ ℂ)⟩
  refine ⟨Q,?_⟩
  intro N hN
  have hres : Q.residue (N : ℤ) = ⟨N % period, Nat.mod_lt N hperiod⟩ := by
    apply Fin.ext
    exact Q.residue_nat_val N
  change ((E (Q.residue (N : ℤ))).map (algebraMap ℚ ℂ)).eval ((N : ℤ) : ℂ) = _
  rw [hres, Int.cast_natCast]
  have he := Polynomial.eval_map_apply (p := E ⟨N % period, Nat.mod_lt N hperiod⟩)
    (algebraMap ℚ ℂ) (N : ℚ)
  simp only [map_natCast] at he
  rw [he, ← hE N hN]
  simp

end EhrhartPoly.Unitary.Polytope

namespace EhrhartPoly.Reuse

theorem momU_integer_quasipolynomial_pos (k q : ℕ) (hq : 0 < q) :
    ∃ Q : Quasipolynomial, ∀ N : ℕ, 0 < N → Q.eval (N : ℤ) = (momU N k q : ℂ) := by
  obtain ⟨Q, hQ⟩ := Unitary.Polytope.source_closed_count_integer_quasipolynomial_pos k q hq
  refine ⟨Q, ?_⟩
  intro N hN
  have hm : (momU N k q : ℂ) =
      (Nat.card (Unitary.Polytope.LatticePoints N k q hq) : ℂ) := by
    exact_mod_cast momU_eq_source_lattice_count N k q hq
  exact (hQ N hN).trans hm.symm

end EhrhartPoly.Reuse
