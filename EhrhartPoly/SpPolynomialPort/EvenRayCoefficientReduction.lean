import EhrhartPoly.SpPolynomialPort.EventualPolynomialTools

/-! # Exact coefficient reductions along affine exponent rays -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating.Polynomiality
open Polynomial

def phaseRayCoefficient (k : ℕ) (x : PhaseCoefficientRing k)
    (a b : Fin k → ℤ) (N : ℕ) : ℚ :=
  orderedCoeff k (orderedPhaseEmbedding k x) (fun i => a i*(N : ℤ)+b i)

def outerRayCoefficient (k : ℕ) (f : LaurentSeries (OrderedLaurent k))
    (A c : ℤ) (a b : Fin k → ℤ) (N : ℕ) : ℚ :=
  orderedCoeff k (f.coeff (A*(N : ℤ)+c)) (fun i => a i*(N : ℤ)+b i)

theorem outerRayCoefficient_add (k : ℕ) (f g : LaurentSeries (OrderedLaurent k))
    (A c : ℤ) (a b : Fin k → ℤ) (N : ℕ) :
    outerRayCoefficient k (f+g) A c a b N =
      outerRayCoefficient k f A c a b N+outerRayCoefficient k g A c a b N := by
  exact (congrArg (fun z => orderedCoeff k z (fun i => a i*(N : ℤ)+b i))
    HahnSeries.coeff_add).trans (orderedCoeff_add ..)

theorem outerRayCoefficient_sum {ι : Type*} (s : Finset ι) (k : ℕ)
    (f : ι → LaurentSeries (OrderedLaurent k)) (A c : ℤ) (a b : Fin k → ℤ) (N : ℕ) :
    outerRayCoefficient k (∑ i ∈ s, f i) A c a b N =
      ∑ i ∈ s, outerRayCoefficient k (f i) A c a b N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,outerRayCoefficient,HahnSeries.coeff_zero,orderedCoeff_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,outerRayCoefficient_add,ih]

theorem outerPolynomial_coeff_integer (k : ℕ) (q : Polynomial (PhaseCoefficientRing k)) (t : ℤ) :
    (orderedOuterPolynomialEmbedding k q).coeff t =
      if t < 0 then 0 else orderedPhaseEmbedding k (q.coeff t.toNat) := by
  by_cases ht : t < 0
  · change (HahnSeries.ofPowerSeries ℤ (OrderedLaurent k)
      ((q.map (orderedPhaseEmbedding k)) : PowerSeries (OrderedLaurent k))).coeff t = _
    rw [PowerSeries.coeff_coe,if_pos ht,if_pos ht]
  · have hcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
    rw [if_neg ht,← hcast,orderedOuterPolynomialEmbedding_coeff,Int.toNat_natCast]

theorem pole_coeff_integer {K : Type*} [Field K] (B lambda : K) (r : ℕ) (t : ℤ) :
    (HahnSeries.C B*laurentPole lambda (r+1)).coeff t =
      if t < 0 then 0 else B*lambda^t.toNat*(((r+t.toNat).choose r : ℕ) : K) := by
  rw [HahnSeries.C_apply,laurentCoeff_single_mul,sub_zero,laurentPole_coeff]
  split_ifs
  · exact mul_zero B
  · exact (mul_assoc ..).symm

theorem outerRayPolynomial (k : ℕ) (q : Polynomial (PhaseCoefficientRing k))
    (A c : ℤ) (a b : Fin k → ℤ) (N : ℕ) :
    outerRayCoefficient k (orderedOuterPolynomialEmbedding k q) A c a b N =
      if A*(N : ℤ)+c < 0 then 0 else
        phaseRayCoefficient k (q.coeff (A*(N : ℤ)+c).toNat) a b N := by
  unfold outerRayCoefficient
  rw [outerPolynomial_coeff_integer]
  split_ifs
  · exact orderedCoeff_zero k _
  · rfl

theorem outerRayPole_negative (k : ℕ) (B lambda : OrderedLaurent k) (r : ℕ)
    (A c : ℤ) (a b : Fin k → ℤ) (N : ℕ) (ht : A*(N : ℤ)+c < 0) :
    outerRayCoefficient k (HahnSeries.C B*laurentPole lambda (r+1)) A c a b N = 0 := by
  unfold outerRayCoefficient
  rw [pole_coeff_integer,if_pos ht,orderedCoeff_zero]

theorem outerRayPole_fixed (k : ℕ) (B lambda : PhaseCoefficientRing k) (r t : ℕ)
    (a b : Fin k → ℤ) (N : ℕ) :
    outerRayCoefficient k
      (HahnSeries.C (orderedPhaseEmbedding k B)*laurentPole (orderedPhaseEmbedding k lambda) (r+1))
      0 (t : ℤ) a b N =
      phaseRayCoefficient k (B*lambda^t*(((r+t).choose r : ℕ) : PhaseCoefficientRing k)) a b N := by
  unfold outerRayCoefficient phaseRayCoefficient
  rw [zero_mul,zero_add,pole_coeff_integer,if_neg (Int.natCast_nonneg t).not_gt,Int.toNat_natCast]
  simp only [map_mul,map_pow,map_natCast]

theorem outerRayPole_encoded (k : ℕ) (B : PhaseCoefficientRing k) (s : ℚ)
    (v : Fin k → ℤ) (r : ℕ) (A c : ℤ) (a b : Fin k → ℤ) (N : ℕ)
    (ht : 0 ≤ A*(N : ℤ)+c) :
    outerRayCoefficient k
      (HahnSeries.C (orderedPhaseEmbedding k B)*
        laurentPole (orderedScalar k s*orderedMonomial k v 1) (r+1)) A c a b N =
      (s^(A*(N : ℤ)+c).toNat * (((r+(A*(N : ℤ)+c).toNat).choose r : ℕ) : ℚ)) *
        phaseRayCoefficient k B (fun i => a i-A*v i) (fun i => b i-c*v i) N := by
  unfold outerRayCoefficient
  rw [pole_coeff_integer,if_neg (by omega),mul_pow,orderedMonomial_pow,← map_pow]
  let t := (A*(N : ℤ)+c).toNat
  let Cq : ℚ := ((r+t).choose r : ℕ)
  have hmul :
      orderedPhaseEmbedding k B * (orderedScalar k (s^t)*orderedMonomial k (fun i => (t : ℤ)*v i) 1) *
          (((r+t).choose r : ℕ) : OrderedLaurent k) =
        orderedScalar k (s^t*Cq) *
          (orderedMonomial k (fun i => (t : ℤ)*v i) 1*orderedPhaseEmbedding k B) := by
    simp only [map_mul,Cq,map_natCast]
    ring
  rw [hmul,orderedCoeff_scalar_mul,orderedCoeff_monomial_mul]
  have hidx : (fun i => a i*(N : ℤ)+b i-(t : ℤ)*v i) =
      (fun i => (a i-A*v i)*(N : ℤ)+(b i-c*v i)) := by
    funext i
    dsimp only [t]
    rw [Int.toNat_of_nonneg ht]
    ring
  rw [hidx]
  rfl

theorem phaseRay_shift (k : ℕ) (x : PhaseCoefficientRing (k+1))
    (f : LaurentSeries (OrderedLaurent k)) (n : ℕ)
    (h : (orderedPhaseEmbedding (k+1) x : LaurentSeries (OrderedLaurent k)) =
      HahnSeries.single (-(n : ℤ)) 1*f)
    (a b : Fin (k+1) → ℤ) (N : ℕ) :
    phaseRayCoefficient (k+1) x a b N =
      outerRayCoefficient k f (a 0) (b 0+n) (fun i => a i.succ) (fun i => b i.succ) N := by
  change orderedCoeff k
    ((orderedPhaseEmbedding (k+1) x : LaurentSeries (OrderedLaurent k)).coeff
      (a 0*(N : ℤ)+b 0)) (fun i => a i.succ*(N : ℤ)+b i.succ) = _
  erw [h,laurentCoeff_single_mul,one_mul]
  unfold outerRayCoefficient
  congr 2
  ring

end BaileyKeating.Polynomiality
