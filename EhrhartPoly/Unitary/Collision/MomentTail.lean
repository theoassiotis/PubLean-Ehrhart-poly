import EhrhartPoly.Unitary.Collision.Rectangle
import EhrhartPoly.Unitary.Collision.RayPolynomiality

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace EhrhartPoly.Unitary.Collision
open Polynomial Finset Filter BaileyKeating.Polynomiality BaileyKeating.Collision

/-- A cleared ordinary alternant identity gives fixed-coefficient ray membership
at repeated nodes. It does not assume any coefficient-tail conclusion. -/
theorem rectangle_ray_mem (k m : ℕ) (a : Fin (2*m) → (TypeA.CoefficientRing k)ˣ)
    (ha : ∀ j, ∃ w : Fin k → ℤ, TypeA.orderedEmbedding k (a j : TypeA.CoefficientRing k)=
      orderedMonomial k w 1)
    (hdiff : ∀ i j, i<j → (a i:TypeA.CoefficientRing k)≠a j →
      IsUnit ((a i:TypeA.CoefficientRing k)-(a j:TypeA.CoefficientRing k)))
    (hclear : ∀ N : ℕ, vandermondeProduct (multiplicativePath a)*
      PolynomialTail.formalRectSchur m N (multiplicativePath a)=numeratorPath m N a) :
    (fun N=>TypeA.orderedEmbedding k (PolynomialTail.formalRectSchur m N
      (fun i=>(a i:TypeA.CoefficientRing k)))) ∈ raySpan k := by
  obtain ⟨u,hu⟩ := residual_eval_zero_isUnit a hdiff
  have hvalue (N : ℕ) : PolynomialTail.formalRectSchur m N (fun i=>(a i:TypeA.CoefficientRing k)) =
      ((u⁻¹ : (TypeA.CoefficientRing k)ˣ):TypeA.CoefficientRing k) *
        (numeratorPath m N a).coeff (collisionOrder a) := by
    have he := rectangle_collision_coefficient m N a (hclear N)
    rw [←hu] at he
    rw [he,←mul_assoc,u.inv_mul,one_mul]
  have he : (fun N=>TypeA.orderedEmbedding k (PolynomialTail.formalRectSchur m N
      (fun i=>(a i:TypeA.CoefficientRing k)))) =
      (fun _ : ℕ=>TypeA.orderedEmbedding k ((u⁻¹ : (TypeA.CoefficientRing k)ˣ):TypeA.CoefficientRing k)) *
        (fun N=>TypeA.orderedEmbedding k ((numeratorPath m N a).coeff (collisionOrder a))) := by
    funext N
    rw [hvalue,map_mul]
    rfl
  rw [he]
  exact raySpan_mul (raySpan_const k _) (numeratorPath_finiteJets k m a ha (collisionOrder a))

def phaseNodes (k q : ℕ) (hq : 0<q) : Fin (2*(k*q)) → (TypeA.CoefficientRing k)ˣ :=
  fun i=>TypeA.variableUnit k (Moments.Tableaux.phaseBlock k q hq i)

theorem phaseNodes_monomial (k q : ℕ) (hq : 0<q) (i : Fin (2*(k*q))) :
    ∃ w : Fin k → ℤ, TypeA.orderedEmbedding k (phaseNodes k q hq i : TypeA.CoefficientRing k)=
      orderedMonomial k w 1 := by
  refine ⟨fun j=>((Finsupp.single (Moments.Tableaux.phaseBlock k q hq i) (1:ℕ)) j:ℤ),?_⟩
  change orderedPhaseEmbedding k (TypeA.inclusion k (TypeA.phaseVar k _)) = _
  rw [TypeA.inclusion_variable,orderedPhaseEmbedding_variable]

theorem phaseNodes_difference_unit (k q : ℕ) (hq : 0<q)
    (i j : Fin (2*(k*q))) (_hij : i<j)
    (hne : (phaseNodes k q hq i:TypeA.CoefficientRing k)≠phaseNodes k q hq j) :
    IsUnit ((phaseNodes k q hq i:TypeA.CoefficientRing k)-(phaseNodes k q hq j:TypeA.CoefficientRing k)) := by
  apply TypeA.variable_sub_isUnit
  intro he
  apply hne
  change TypeA.phaseVar k _=TypeA.phaseVar k _
  rw [he]

def phasePrefactor (N k q : ℕ) : TypeA.CoefficientRing k :=
  ∏ j : Fin k, (TypeA.inverseVariable k j)^(N*q)

theorem inclusion_phasePrefactor (N k q : ℕ) :
    TypeA.inclusion k (phasePrefactor N k q)=PolynomialTail.formalPrefactor N k q := by
  simp only [phasePrefactor,PolynomialTail.formalPrefactor,map_prod,map_pow,TypeA.inclusion_inverseVariable]

theorem phasePrefactor_encoding (N k q : ℕ) :
    TypeA.orderedEmbedding k (phasePrefactor N k q)=orderedMonomial k (fun _=> -(N:ℤ)*q) 1 := by
  change orderedPhaseEmbedding k (TypeA.inclusion k (phasePrefactor N k q)) = _
  rw [inclusion_phasePrefactor,PolynomialTail.formalPrefactor_encoding]

theorem phasePrefactor_ray_mem (k q : ℕ) :
    (fun N=>TypeA.orderedEmbedding k (phasePrefactor N k q)) ∈ raySpan k := by
  have he : (fun N=>TypeA.orderedEmbedding k (phasePrefactor N k q)) =
      rayTerm k 1 (fun _=> -(q:ℤ)) 1 := by
    funext N
    simp only [phasePrefactor_encoding,rayTerm,eval_one,map_one,one_mul,mul_one]
    congr 1
    funext i
    ring
  rw [he]
  exact rayTerm_mem k _ _ _

/-- Concrete actual Haar-moment tail, conditional only on the missing
cleared rectangular Schur identity along the formal path. -/
theorem moment_polynomial_tail_of_cleared_identity (k q : ℕ) (hq : 0<q)
    (hclear : ∀ N : ℕ, vandermondeProduct (multiplicativePath (phaseNodes k q hq))*
      PolynomialTail.formalRectSchur (k*q) N (multiplicativePath (phaseNodes k q hq))=
        numeratorPath (k*q) N (phaseNodes k q hq)) :
    ∃ p : Polynomial ℚ, ∃ B : ℕ, ∀ N : ℕ, B≤N →
      momU N k q=((p.eval (N:ℚ):ℚ):ℝ) := by
  have hrect := rectangle_ray_mem k (k*q) (phaseNodes k q hq)
    (phaseNodes_monomial k q hq) (phaseNodes_difference_unit k q hq) hclear
  have hfamily := raySpan_mul (phasePrefactor_ray_mem k q) hrect
  obtain ⟨p,hp⟩ := raySpan_constantTerm hfamily
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp hp
  refine ⟨p,B,?_⟩
  intro N hN
  rw [PolynomialTail.momU_eq_formalUnitaryQuotient_constantTerm N k q hq]
  have he := hB N hN
  have hpoly : TypeA.inclusion k
      (PolynomialTail.formalRectSchur (k*q) N (fun i=>(phaseNodes k q hq i:TypeA.CoefficientRing k))) =
      PolynomialTail.formalRectSchur (k*q) N (PolynomialTail.formalPhaseVariables k q hq) := by
    rw [formalRectSchur_map]
    rfl
  change orderedConstantTerm k
    (TypeA.orderedEmbedding k (phasePrefactor N k q) * TypeA.orderedEmbedding k
      (PolynomialTail.formalRectSchur (k*q) N (fun i=>(phaseNodes k q hq i:TypeA.CoefficientRing k)))) = _ at he
  change (orderedConstantTerm k (orderedPhaseEmbedding k
    (PolynomialTail.formalPrefactor N k q * PolynomialTail.formalRectSchur (k*q) N
      (PolynomialTail.formalPhaseVariables k q hq))):ℝ) = _
  have hm : TypeA.orderedEmbedding k (phasePrefactor N k q) * TypeA.orderedEmbedding k
      (PolynomialTail.formalRectSchur (k*q) N (fun i=>(phaseNodes k q hq i:TypeA.CoefficientRing k))) =
      orderedPhaseEmbedding k (PolynomialTail.formalPrefactor N k q *
        PolynomialTail.formalRectSchur (k*q) N (PolynomialTail.formalPhaseVariables k q hq)) := by
    change orderedPhaseEmbedding k (TypeA.inclusion k (phasePrefactor N k q)) *
      orderedPhaseEmbedding k (TypeA.inclusion k _) = _
    rw [inclusion_phasePrefactor,hpoly,map_mul]
  rw [hm] at he
  exact_mod_cast he

end EhrhartPoly.Unitary.Collision
