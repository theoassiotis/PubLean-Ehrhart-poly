import EhrhartPoly.Unitary.Collision.Vandermonde
import EhrhartPoly.Unitary.Collision.RankJets
import EhrhartPoly.Unitary.PolynomialTail

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace EhrhartPoly.Unitary.Collision
open Polynomial Finset BaileyKeating.Collision BaileyKeating.Polynomiality

/-- Descending ordinary rectangular alternant exponent, on a fixed alphabet. -/
def rectangularExponent (m N : ℕ) (i : Fin (2*m)) : ℕ :=
  (if i.val<m then N else 0)+(2*m-1-i.val)

def rectangularAlternant {A : Type*} [CommRing A] (m N : ℕ) (x : Fin (2*m) → A) : A :=
  (Matrix.of (fun i j : Fin (2*m)=>x j ^ rectangularExponent m N i)).det

theorem rectangularAlternant_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (m N : ℕ) (x : Fin (2*m) → A) :
    f (rectangularAlternant m N x)=rectangularAlternant m N (fun i=>f (x i)) := by
  simp only [rectangularAlternant,RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map,Matrix.of_apply,map_pow]

theorem formalRectSchur_map {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (m N : ℕ) (x : Fin (2*m) → A) :
    f (PolynomialTail.formalRectSchur m N x)=PolynomialTail.formalRectSchur m N (fun i=>f (x i)) := by
  simp only [PolynomialTail.formalRectSchur,map_sum,map_prod]

def numeratorPath {A : Type*} [CommRing A] [Algebra ℚ A]
    (m N : ℕ) (a : Fin (2*m) → Aˣ) : A[X] :=
  rectangularAlternant m N (multiplicativePath a)

/-- Every finite numerator jet has fixed coefficients and polynomial rank weights. -/
theorem numeratorPath_finiteJets (k m : ℕ) (a : Fin (2*m) → (TypeA.CoefficientRing k)ˣ)
    (ha : ∀ j, ∃ w : Fin k → ℤ, TypeA.orderedEmbedding k (a j : TypeA.CoefficientRing k)=
      orderedMonomial k w 1) : finiteRayJets k (fun N=>numeratorPath m N a) := by
  unfold numeratorPath rectangularAlternant
  apply finiteRayJets_det
  intro i j
  change finiteRayJets k (fun N=>(multiplicativePath a j)^rectangularExponent m N i)
  obtain ⟨w,hw⟩ := ha j
  have he := finiteRayJets_affinePower k (a j : TypeA.CoefficientRing k)
    (algebraMap ℚ (TypeA.CoefficientRing k) (j.val+1)) w hw
    (if i.val<m then 1 else 0) (2*m-1-i.val)
  convert he using 1
  funext N
  dsimp only [multiplicativePath,rectangularExponent]
  split_ifs <;> simp only [one_mul,zero_mul,zero_add]

/-- Extract the regular repeated-node tableau value from a cleared polynomial identity. -/
theorem rectangle_collision_coefficient {A : Type*} [CommRing A] [Algebra ℚ A]
    (m N : ℕ) (a : Fin (2*m) → Aˣ)
    (hclear : vandermondeProduct (multiplicativePath a)*
      PolynomialTail.formalRectSchur m N (multiplicativePath a)=numeratorPath m N a) :
    (numeratorPath m N a).coeff (collisionOrder a)=
      (residual a).eval 0 * PolynomialTail.formalRectSchur m N (fun i=>(a i : A)) := by
  have he := coefficient_of_cleared_identity a
    (PolynomialTail.formalRectSchur m N (multiplicativePath a)) (numeratorPath m N a) hclear
  have hf := formalRectSchur_map (Polynomial.evalRingHom (0:A)) m N (multiplicativePath a)
  change (PolynomialTail.formalRectSchur m N (multiplicativePath a)).eval 0 =
    PolynomialTail.formalRectSchur m N (fun i=>(multiplicativePath a i).eval 0) at hf
  simp only [multiplicativePath_eval_zero] at hf
  rw [hf] at he
  exact he

end EhrhartPoly.Unitary.Collision
