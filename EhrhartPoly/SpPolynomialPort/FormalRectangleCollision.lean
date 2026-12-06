import EhrhartPoly.SpPolynomialPort.CFKRSClearedIdentity
import EhrhartPoly.SpPolynomialPort.MultiplicativeCollision
import Mathlib.RingTheory.LaurentSeries

/-! # Exact finite coefficient extraction for the rectangular character

The formal GT sum is regular along the path because every parameter is a
power-series unit. A division-free identity determines its constant term
from one fixed coefficient of the cleared numerator.
-/
noncomputable section
namespace BaileyKeating.TypeC
open Polynomial Finset

def rectangleUnitSum {A : Type*} [CommRing A] {m : ℕ} (N : ℕ) (x : Fin m → Aˣ) : A :=
  (∏ i, (x i : A))^N *
    ∑ p : Pattern (rectangleSignature m N),
      ∏ i, (((x i)^weight p.val (i.val+1) : Aˣ) : A)

theorem rectangleUnitSum_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) {m : ℕ} (N : ℕ) (x : Fin m → Aˣ) :
    f (rectangleUnitSum N x) = rectangleUnitSum N (fun i => Units.map f (x i)) := by
  have hz (u : Aˣ) (w : ℤ) :
      f ((u^w : Aˣ) : A) = (((Units.map f u)^w : Bˣ) : B) := by
    rw [← map_zpow]
    rfl
  simp only [rectangleUnitSum,map_mul,map_pow,map_prod,map_sum,hz,Units.coe_map]
  rfl

theorem rectangleUnitSum_field {K : Type*} [Field K] {m : ℕ} (N : ℕ) (x : Fin m → Kˣ) :
    rectangleUnitSum N x = (∏ i, (x i : K))^N*gtSymplecticSchur (rectangleSignature m N) x := by
  simp only [rectangleUnitSum,gtSymplecticSchur,patternMonomial,Units.val_zpow_eq_zpow_val]

theorem clearedWeylIdentity_of_injective {A K : Type*} [CommRing A] [Field K]
    (f : A →+* K) (hf : Function.Injective f) {m : ℕ} (N : ℕ) (x : Fin m → Aˣ) :
    clearedWeylDenominator (fun i => (x i : A))*rectangleUnitSum N x =
      clearedRectangleNumerator N (fun i => (x i : A)) := by
  apply hf
  rw [map_mul,rectangleUnitSum_map,rectangleUnitSum_field]
  have h := clearedWeylIdentity (K := K) N (fun i => Units.map f.toMonoidHom (x i))
  simp only [clearedWeylDenominator,clearedRectangleNumerator,map_mul,map_prod,map_pow,map_sub,
    map_one,RingHom.map_det,Units.coe_map,RingHom.mapMatrix_apply,Matrix.map,Matrix.of_apply,
    MonoidHom.coe_coe, RingHom.coe_coe] at h ⊢
  convert! h using 1

end BaileyKeating.TypeC

namespace BaileyKeating.Collision
open Polynomial Finset BaileyKeating.TypeC
variable {A : Type*} [CommRing A] [Algebra ℚ A]

def multiplicativePathUnit {m : ℕ} (a : Fin m → Aˣ) (i : Fin m) : (PowerSeries A)ˣ where
  val := (multiplicativePath a i : PowerSeries A)
  inv := PowerSeries.invOfUnit (multiplicativePath a i : PowerSeries A) (a i)
  val_inv := PowerSeries.mul_invOfUnit _ _ (by
    rw [Polynomial.constantCoeff_coe,coeff_zero_eq_eval_zero,multiplicativePath_eval_zero])
  inv_val := PowerSeries.invOfUnit_mul _ _ (by
    rw [Polynomial.constantCoeff_coe,coeff_zero_eq_eval_zero,multiplicativePath_eval_zero])

theorem multiplicativePathUnit_constantCoeff {m : ℕ} (a : Fin m → Aˣ) (i : Fin m) :
    Units.map (PowerSeries.constantCoeff : PowerSeries A →+* A).toMonoidHom (multiplicativePathUnit a i) = a i := by
  apply Units.ext
  change PowerSeries.constantCoeff (multiplicativePath a i : PowerSeries A) = (a i : A)
  rw [Polynomial.constantCoeff_coe,coeff_zero_eq_eval_zero]
  exact multiplicativePath_eval_zero a i

def multiplicativeNumerator {m : ℕ} (N : ℕ) (a : Fin m → Aˣ) : A[X] :=
  clearedRectangleNumerator N (multiplicativePath a)

theorem multiplicative_collision_identity {K : Type*} [Field K]
    (f : PowerSeries A →+* K) (hf : Function.Injective f)
    {m : ℕ} (N : ℕ) (a : Fin m → Aˣ) :
    (multiplicativeDenominator a : PowerSeries A)*
      rectangleUnitSum N (multiplicativePathUnit a) = (multiplicativeNumerator N a : PowerSeries A) := by
  have h := clearedWeylIdentity_of_injective f hf N (multiplicativePathUnit a)
  change Polynomial.coeToPowerSeries.ringHom (multiplicativeDenominator a)*
    rectangleUnitSum N (multiplicativePathUnit a) =
      Polynomial.coeToPowerSeries.ringHom (multiplicativeNumerator N a)
  simpa only [multiplicativeDenominator,multiplicativeNumerator,clearedWeylDenominator,
    clearedRectangleNumerator,multiplicativePathUnit,map_mul,map_prod,map_sub,map_pow,map_one,
    RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map,Matrix.of_apply,map_sub,map_pow,
    Polynomial.coeToPowerSeries.ringHom_apply] using h

theorem multiplicative_collision_coefficient {K : Type*} [Field K]
    (f : PowerSeries A →+* K) (hf : Function.Injective f)
    {m : ℕ} (N : ℕ) (a : Fin m → Aˣ) :
    (multiplicativeNumerator N a).coeff (multiplicativeCollisionOrder a) =
      (multiplicativeDenominator a).coeff (multiplicativeCollisionOrder a)*rectangleUnitSum N a := by
  have h := congrArg (PowerSeries.coeff (multiplicativeCollisionOrder a))
    (multiplicative_collision_identity f hf N a)
  rw [multiplicativeDenominator_factor,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,
    mul_assoc] at h
  have hc := rectangleUnitSum_map PowerSeries.constantCoeff N (multiplicativePathUnit a)
  have hnodes : (fun i => Units.map (PowerSeries.constantCoeff : PowerSeries A →+* A).toMonoidHom
      (multiplicativePathUnit a i)) = a := funext (multiplicativePathUnit_constantCoeff a)
  change PowerSeries.constantCoeff (rectangleUnitSum N (multiplicativePathUnit a)) =
    rectangleUnitSum N (fun i => Units.map (PowerSeries.constantCoeff : PowerSeries A →+* A).toMonoidHom
      (multiplicativePathUnit a i)) at hc
  rw [hnodes] at hc
  rw [PowerSeries.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff,map_mul,Polynomial.constantCoeff_coe,
    coeff_zero_eq_eval_zero,hc,Polynomial.coeff_coe] at h
  rw [multiplicativeDenominator_coeff_order]
  exact h.symm

end BaileyKeating.Collision
