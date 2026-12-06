import EhrhartPoly.Unitary.Collision.Rectangle

set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Unitary.Collision
open Polynomial Finset BaileyKeating.Collision

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]

theorem path_ne_zero {n : ℕ} (a : Fin n → Aˣ) (i : Fin n) :
    multiplicativePath a i ≠ 0 := by
  intro he
  have hz := congrArg (Polynomial.eval (0:A)) he
  rw [multiplicativePath_eval_zero,eval_zero] at hz
  exact (a i).ne_zero hz

def pathFractionUnits {n : ℕ} (a : Fin n → Aˣ) : Fin n → (FractionRing (A[X]))ˣ :=
  fun i=>Units.mk0 (algebraMap (A[X]) (FractionRing (A[X])) (multiplicativePath a i))
    (by simpa only [map_zero] using
      (IsFractionRing.injective (A[X]) (FractionRing (A[X]))).ne (path_ne_zero a i))

theorem vandermondeProduct_map {B : Type*} [CommRing B] (f : A →+* B)
    {n : ℕ} (x : Fin n → A) :
    f (vandermondeProduct x)=vandermondeProduct (fun i=>f (x i)) := by
  simp only [vandermondeProduct,map_prod,map_sub]

/-- Lift an ordinary cleared Schur identity over the fraction field back to
its exact polynomial identity along the collision path. -/
theorem path_identity_of_field_identity (m N : ℕ) (a : Fin (2*m) → Aˣ)
    (hclear : ∀ x : Fin (2*m) → (FractionRing (A[X]))ˣ,
      vandermondeProduct (fun i=>(x i:FractionRing (A[X]))) *
        PolynomialTail.formalRectSchur m N (fun i=>(x i:FractionRing (A[X]))) =
          rectangularAlternant m N (fun i=>(x i:FractionRing (A[X])))) :
    vandermondeProduct (multiplicativePath a)*
      PolynomialTail.formalRectSchur m N (multiplicativePath a)=numeratorPath m N a := by
  apply IsFractionRing.injective (A[X]) (FractionRing (A[X]))
  rw [map_mul,vandermondeProduct_map,formalRectSchur_map]
  change _=algebraMap (A[X]) (FractionRing (A[X]))
    (rectangularAlternant m N (multiplicativePath a))
  rw [rectangularAlternant_map]
  exact hclear (pathFractionUnits a)

end EhrhartPoly.Unitary.Collision
