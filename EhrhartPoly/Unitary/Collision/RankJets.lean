import EhrhartPoly.Unitary.Collision.RayAlgebra
import EhrhartPoly.SpPolynomialPort.MultiplicativeCollision
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace EhrhartPoly.Unitary.Collision
open Polynomial Finset BaileyKeating.Polynomiality

def rankChoosePolynomial (a b r : ℕ) : ℚ[X] :=
  C ((r.factorial : ℚ)⁻¹) *
    (descPochhammer ℚ r).comp (C (a : ℚ)*X+C (b : ℚ))

theorem rankChoosePolynomial_eval (a b r N : ℕ) :
    (rankChoosePolynomial a b r).eval (N : ℚ) = ((a*N+b).choose r : ℚ) := by
  simp only [rankChoosePolynomial,eval_mul,eval_C,eval_comp,eval_add,eval_X]
  rw [Nat.cast_choose_eq_descPochhammer_div]
  push_cast
  ring

def finiteRayJets (k : ℕ) (f : ℕ → (TypeA.CoefficientRing k)[X]) : Prop :=
  ∀ r, (fun N => TypeA.orderedEmbedding k ((f N).coeff r)) ∈ raySpan k

theorem finiteRayJets_const (k : ℕ) (p : (TypeA.CoefficientRing k)[X]) :
    finiteRayJets k (fun _ => p) := fun r => raySpan_const k (p.coeff r)

theorem finiteRayJets_add {k : ℕ} {f g : ℕ → (TypeA.CoefficientRing k)[X]}
    (hf : finiteRayJets k f) (hg : finiteRayJets k g) :
    finiteRayJets k (fun N => f N+g N) := by
  intro r
  convert! (raySpan k).add_mem (hf r) (hg r) using 1
  funext N
  simp only [coeff_add,map_add,Pi.add_apply]

theorem finiteRayJets_sub {k : ℕ} {f g : ℕ → (TypeA.CoefficientRing k)[X]}
    (hf : finiteRayJets k f) (hg : finiteRayJets k g) :
    finiteRayJets k (fun N => f N-g N) := by
  intro r
  convert! (raySpan k).sub_mem (hf r) (hg r) using 1
  funext N
  simp only [coeff_sub,map_sub,Pi.sub_apply]

theorem finiteRayJets_mul {k : ℕ} {f g : ℕ → (TypeA.CoefficientRing k)[X]}
    (hf : finiteRayJets k f) (hg : finiteRayJets k g) :
    finiteRayJets k (fun N => f N*g N) := by
  intro r
  have h : (fun N => TypeA.orderedEmbedding k ((f N*g N).coeff r)) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r,
        (fun N => TypeA.orderedEmbedding k ((f N).coeff ij.1)) *
        (fun N => TypeA.orderedEmbedding k ((g N).coeff ij.2)) := by
    funext N
    simp only [coeff_mul,map_sum,map_mul,Finset.sum_apply,Pi.mul_apply]
  rw [h]
  exact (raySpan k).sum_mem (fun ij _ => raySpan_mul (hf ij.1) (hg ij.2))

theorem finiteRayJets_sum {ι : Type*} (s : Finset ι) (k : ℕ)
    (f : ι → ℕ → (TypeA.CoefficientRing k)[X]) (hf : ∀ i ∈ s, finiteRayJets k (f i)) :
    finiteRayJets k (fun N => ∑ i ∈ s, f i N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using finiteRayJets_const k 0
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using finiteRayJets_add
      (hf i (Finset.mem_insert_self _ _)) (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem finiteRayJets_prod {ι : Type*} (s : Finset ι) (k : ℕ)
    (f : ι → ℕ → (TypeA.CoefficientRing k)[X]) (hf : ∀ i ∈ s, finiteRayJets k (f i)) :
    finiteRayJets k (fun N => ∏ i ∈ s, f i N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using finiteRayJets_const k 1
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using finiteRayJets_mul
      (hf i (Finset.mem_insert_self _ _)) (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem finiteRayJets_det {k m : ℕ}
    (M : ℕ → Matrix (Fin m) (Fin m) (TypeA.CoefficientRing k)[X])
    (hM : ∀ i j, finiteRayJets k (fun N => M N i j)) :
    finiteRayJets k (fun N => (M N).det) := by
  classical
  simp_rw [Matrix.det_apply']
  apply finiteRayJets_sum
  intro σ _
  apply finiteRayJets_mul (finiteRayJets_const k _)
  exact finiteRayJets_prod _ k _ (fun i _ => hM (σ i) i)

theorem affineUnitPower_coeff {A : Type*} [CommRing A] (a c : A) (n r : ℕ) :
    ((C a*(1+C c*X))^n).coeff r = a^n*(n.choose r : A)*c^r := by
  have h : (1+C c*X : A[X])^n = ((1+X)^n).comp (C c*X) := by simp
  rw [mul_pow,← C_pow,coeff_C_mul,h,comp_C_mul_X_coeff,coeff_one_add_X_pow]
  ring

theorem finiteRayJets_affinePower (k : ℕ) (a c : TypeA.CoefficientRing k)
    (w : Fin k → ℤ) (ha : TypeA.orderedEmbedding k a = orderedMonomial k w 1)
    (d b : ℕ) :
    finiteRayJets k (fun N => (C a*(1+C c*X))^(d*N+b)) := by
  intro r
  let R := a^b*c^r
  let v : Fin k → ℤ := fun i => (d : ℤ)*w i
  have h := rayTerm_mem k R v (rankChoosePolynomial d b r)
  convert h using 1
  funext N
  simp only [affineUnitPower_coeff,map_mul,map_pow,map_natCast,rayTerm,rankChoosePolynomial_eval,
    R,v]
  have hm : TypeA.orderedEmbedding k a^(d*N) =
      orderedMonomial k (fun i => (N : ℤ)*((d : ℤ)*w i)) 1 := by
    rw [ha,pow_mul,orderedMonomial_pow,orderedMonomial_pow]
  rw [pow_add,hm]
  ring

end EhrhartPoly.Unitary.Collision
