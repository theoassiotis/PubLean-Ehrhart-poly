import Moments.SchurExpansion
import EhrhartPoly.Reuse.UnitaryMoments
import EhrhartPoly.SpPolynomialPort.EventualPolynomialTools
import EhrhartPoly.SpPolynomialPort.OrderedPhaseEmbedding

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace EhrhartPoly.Unitary.PolynomialTail
open Finset BaileyKeating.Polynomiality Moments.Tableaux

/-- The type-A tableau sum, over the source's actual rectangle. -/
def formalRectSchur {R : Type*} [CommSemiring R] (m N : ℕ) (x : Fin (2*m) → R) : R :=
  ∑ T : Rect m N, ∏ c : Fin m × Fin N, x (T.entry c.1 c.2)

def formalPhaseVariables (k q : ℕ) (hq : 0<q) : Fin (2*(k*q)) → PhaseCoefficientRing k :=
  fun t => phaseVariable k (phaseBlock k q hq t)

def formalPrefactor (N k q : ℕ) : PhaseCoefficientRing k :=
  ∏ j : Fin k, (((phaseVariableUnit k j)⁻¹ : (PhaseCoefficientRing k)ˣ) : PhaseCoefficientRing k)^(N*q)

/-- Correct type-A phase alphabet: each phase occurs `2q` times; the
prefactor has exponent `-Nq` in every phase. -/
def formalUnitaryQuotient (N k q : ℕ) (hq : 0<q) : PhaseCoefficientRing k :=
  formalPrefactor N k q * formalRectSchur (k*q) N (formalPhaseVariables k q hq)

theorem formalRectSchur_complex (m N : ℕ) (x : Fin (2*m) → ℂ) :
    formalRectSchur m N x = Moments.Tableaux.rectSchur m N x := rfl

theorem formal_tableau_monomial {N k q : ℕ} (hq : 0<q) (T : Rect (k*q) N) :
    (∏ c : Fin (k*q) × Fin N, formalPhaseVariables k q hq (T.entry c.1 c.2)) =
      ∏ j : Fin k, (phaseVariable k j)^(T.blockContent (2*j.val*q) (2*(j.val+1)*q)) := by
  classical
  let g : Fin (k*q) × Fin N → Fin k := fun c=>phaseBlock k q hq (T.entry c.1 c.2)
  change (∏ c, phaseVariable k (g c)) = _
  rw [← Finset.prod_fiberwise' univ g (fun j=>phaseVariable k j)]
  apply prod_congr rfl
  intro j _
  rw [prod_const]
  congr 1
  unfold Rect.blockContent
  congr 1
  ext c
  simp only [mem_filter,mem_univ,true_and]
  exact phaseBlock_eq hq _ j

private theorem orderedMonomial_prod (k : ℕ) {ι : Type*} (s : Finset ι) (v : ι → Fin k → ℤ) :
    (∏ j ∈ s, orderedMonomial k (v j) 1) =
      orderedMonomial k (fun i=> ∑ j ∈ s, v j i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,Finset.sum_empty] using (orderedMonomial_zero k).symm
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi,ih,orderedMonomial_mul,one_mul]

theorem formal_tableau_monomial_encoding {N k q : ℕ} (hq : 0<q) (T : Rect (k*q) N) :
    orderedPhaseEmbedding k (∏ c : Fin (k*q) × Fin N,
      formalPhaseVariables k q hq (T.entry c.1 c.2)) =
      orderedMonomial k (fun j=>(T.blockContent (2*j.val*q) (2*(j.val+1)*q):ℤ)) 1 := by
  rw [formal_tableau_monomial hq T,map_prod]
  simp_rw [map_pow,orderedPhaseEmbedding_variable,orderedMonomial_pow]
  rw [orderedMonomial_prod]
  congr 1
  funext i
  simp only [Finsupp.single_apply]
  simp

theorem formalPrefactor_encoding (N k q : ℕ) :
    orderedPhaseEmbedding k (formalPrefactor N k q) =
      orderedMonomial k (fun _=> -(N:ℤ)*q) 1 := by
  rw [formalPrefactor,map_prod]
  simp_rw [map_pow,orderedPhaseEmbedding_inverseVariable,orderedMonomial_inv,orderedMonomial_pow]
  rw [orderedMonomial_prod]
  congr 1
  funext i
  simp only [Finsupp.single_apply]
  simp

/-- The correct formal rectangle quotient is the finite content-frequency sum. -/
theorem formalUnitaryQuotient_encoding (N k q : ℕ) (hq : 0<q) :
    orderedPhaseEmbedding k (formalUnitaryQuotient N k q hq) =
      ∑ T : Rect (k*q) N, orderedMonomial k (contentFrequency T) 1 := by
  rw [formalUnitaryQuotient,map_mul,formalPrefactor_encoding,formalRectSchur,map_sum,mul_sum]
  apply sum_congr rfl
  intro T _
  rw [formal_tableau_monomial_encoding hq T,orderedMonomial_mul,one_mul]
  congr 1
  funext j
  simp only [contentFrequency]
  ring

private theorem contentFrequency_zero_iff {N k q : ℕ} (T : Rect (k*q) N) :
    (fun _ : Fin k => (0:ℤ)) = contentFrequency T ↔
      ∀ j : Fin k, T.blockContent (2*j.val*q) (2*(j.val+1)*q)=N*q := by
  constructor
  · intro he j
    have hj := congrFun he j
    simp only [contentFrequency] at hj
    have hcontent : (T.blockContent (2*j.val*q) (2*(j.val+1)*q):ℤ)=(N:ℤ)*q := by omega
    exact_mod_cast hcontent
  · intro he
    funext j
    simp only [contentFrequency,he j,Nat.cast_mul,sub_self]

theorem formalUnitaryQuotient_constantTerm (N k q : ℕ) (hq : 0<q) :
    orderedConstantTerm k (orderedPhaseEmbedding k (formalUnitaryQuotient N k q hq)) =
      (Nat.card (ContentRect N k q):ℚ) := by
  classical
  rw [formalUnitaryQuotient_encoding]
  unfold orderedConstantTerm
  rw [orderedCoeff_sum]
  simp only [orderedCoeff_monomial,contentFrequency_zero_iff]
  letI : Fintype (ContentRect N k q) := by
    unfold ContentRect
    infer_instance
  rw [Nat.card_eq_fintype_card]
  change (∑ T : Rect (k*q) N, if (∀ j : Fin k,
      T.blockContent (2*j.val*q) (2*(j.val+1)*q)=N*q) then (1:ℚ) else 0) =
    (Fintype.card {T : Rect (k*q) N // ∀ j : Fin k,
      T.blockContent (2*j.val*q) (2*(j.val+1)*q)=N*q}:ℚ)
  simp only [Fintype.card_subtype,Finset.card_filter,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

/-- The formal constant term is the actual Haar moment, at every natural rank. -/
theorem momU_eq_formalUnitaryQuotient_constantTerm (N k q : ℕ) (hq : 0<q) :
    momU N k q =
      (orderedConstantTerm k (orderedPhaseEmbedding k (formalUnitaryQuotient N k q hq)):ℝ) := by
  rw [formalUnitaryQuotient_constantTerm,Reuse.momU_eq_array_count N k q hq]
  have he := Nat.card_congr ((contentGTEquiv N k q).trans (Moments.gtArrayEquiv N k q))
  rw [← he]
  simp

end EhrhartPoly.Unitary.PolynomialTail
