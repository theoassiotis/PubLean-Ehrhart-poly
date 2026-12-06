import Moments.WeylSliceIntegral
import Mathlib.Topology.Algebra.Group.Matrix

namespace Moments.Slices
open Set Finset MeasureTheory Moments.ContinuousGT
open scoped Classical
noncomputable section

/-- Squared Vandermonde, independent of the sign convention for differences. -/
def vandermondeSquared (n : ℕ) (x : Fin n → ℝ) : ℝ := (Matrix.det (Matrix.vandermonde x))^2

def cubeVandermonde (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if (∀ i,0≤x i ∧ x i≤1) then vandermondeSquared n x else 0

 theorem vandermondeSquared_continuous (n : ℕ) : Continuous (vandermondeSquared n) := by
  have hV : Continuous (fun x : Fin n → ℝ => Matrix.vandermonde x) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun x : Fin n → ℝ => x i^j.val)
    exact (continuous_apply i).pow _
  exact hV.matrix_det.pow 2

 theorem vandermondeSquared_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    vandermondeSquared n (rowPerm σ x)=vandermondeSquared n x := by
  have he : Matrix.vandermonde (rowPerm σ x)=
      (fun i j : Fin n => Matrix.vandermonde x (σ i) j) := by
    funext i j
    change (rowPerm σ x i)^j.val=(x (σ i))^j.val
    rw [rowPerm_apply]
  have hd : Matrix.det (Matrix.vandermonde (rowPerm σ x))=
      ((σ.sign:ℤ):ℝ)*(Matrix.det (Matrix.vandermonde x)) := by
    rw [he]
    exact Matrix.det_permute σ (Matrix.vandermonde x)
  have hs : (((σ.sign:ℤ):ℝ))^2=1 := by
    rw [pow_two,← Int.cast_mul]
    simp
  unfold vandermondeSquared
  rw [hd,mul_pow,hs,one_mul]

 theorem cubeVandermonde_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    cubeVandermonde n (rowPerm σ x)=cubeVandermonde n x := by
  have he : (∀ i,0≤rowPerm σ x i ∧ rowPerm σ x i≤1) ↔ (∀ i,0≤x i ∧ x i≤1) := by
    constructor
    · intro h i
      have hi := h (σ.symm i)
      simpa only [rowPerm_apply,Equiv.apply_symm_apply] using hi
    · intro h i
      simpa only [rowPerm_apply] using h (σ i)
  unfold cubeVandermonde
  simp only [he,vandermondeSquared_perm]

/-- Compactness in the actual free coordinates proves slice integrability of
the cube-supported polynomial weight, including the zero-dimensional slice. -/
theorem cubeVandermonde_integrable (r : ℕ) (c : ℝ) :
    Integrable (cubeVandermonde (r+1)) (sumMeasure r c) := by
  rw [sumMeasure]
  apply ((embed_continuous r c).measurableEmbedding (embed_injective r c)).integrable_map_iff.mpr
  let A : Set (Fin r → ℝ) := {u | ∀ i,0≤embed r c u i ∧ embed r c u i≤1}
  have hc : IsClosed A := by
    simp only [A,setOf_forall,setOf_and]
    exact isClosed_iInter (fun i =>
      (isClosed_le continuous_const ((continuous_apply i).comp (embed_continuous r c))).inter
        (isClosed_le ((continuous_apply i).comp (embed_continuous r c)) continuous_const))
  have hsub : A⊆Icc (0 : Fin r → ℝ) 1 := by
    intro u hu
    constructor <;> intro i
    · change (0:ℝ)≤u i
      simpa only [embed_castSucc] using (hu i.castSucc).1
    · change u i≤(1:ℝ)
      simpa only [embed_castSucc] using (hu i.castSucc).2
  have hk : IsCompact A := isCompact_Icc.of_isClosed_subset hc hsub
  have hp : Continuous (fun u : Fin r → ℝ => vandermondeSquared (r+1) (embed r c u)) :=
    (vandermondeSquared_continuous (r+1)).comp (embed_continuous r c)
  have hi : Integrable (A.indicator (fun u : Fin r → ℝ => vandermondeSquared (r+1) (embed r c u))) volume :=
    (hp.continuousOn.integrableOn_compact hk).integrable_indicator hc.measurableSet
  exact hi.congr (Filter.Eventually.of_forall (fun u => by simp [Set.indicator,A,cubeVandermonde,Function.comp_def]))

/-- The exact (r+1)! factor relating the full cube slice to its ordered chamber. -/
theorem vandermonde_slice_symmetrization (r : ℕ) (c : ℝ) :
    (∫ x,cubeVandermonde (r+1) x ∂sumMeasure r c)=
      ((r+1).factorial:ℝ)*(∫ x,if UnitChamber x then vandermondeSquared (r+1) x else 0
        ∂sumMeasure r c) := by
  have h := weyl_slice_integral r c (cubeVandermonde (r+1))
    (cubeVandermonde_integrable r c) cubeVandermonde_perm
  rw [h]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hm : Monotone x <;> by_cases hb : ∀ i,0≤x i ∧ x i≤1 <;>
    simp [hm,hb,cubeVandermonde,UnitChamber,Chamber]

end
end Moments.Slices
