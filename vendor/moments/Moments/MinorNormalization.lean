import Moments.MinorOrthogonality
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.CardEmbedding

namespace Moments.Analytic
open Matrix MeasureTheory Finset Equiv
noncomputable section

/-- Extend two embeddings into the same finite ambient set to a permutation. -/
theorem exists_extending_pair {a b : Type*} [Fintype b]
    (f g : a → b) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : Perm b, ∀ x, σ (f x) = g x := by
  classical
  refine ⟨((Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)).extendSubtype,?_⟩
  intro x
  simp [Equiv.extendSubtype_apply_of_mem]

/-- A permutation matrix, regarded as an element of U(N). -/
def permutationUnitary {N : ℕ} (σ : Perm (Fin N)) : Unitary N :=
  ⟨σ.permMatrix ℂ, by
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose,conjTranspose_permMatrix,
      PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    simp [Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,
      Matrix.one_apply]⟩

/-- Normalized Haar on a compact group is also right invariant. -/
instance unitaryHaar_isMulRightInvariant (N : ℕ) : (unitaryHaar N).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    let ν := (unitaryHaar N).map (fun U => U*g)
    haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    have h := Measure.isMulInvariant_eq_smul_of_compactSpace ν (unitaryHaar N)
    have hu := congrArg (fun μ : Measure (Unitary N) => μ Set.univ) h
    simp only [measure_univ,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,mul_one] at hu
    have hc : ν.haarScalarFactor (unitaryHaar N) = 1 := ENNReal.coe_eq_one.mp hu.symm
    rw [hc,one_smul] at h
    exact h

variable {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}

/-- Squared absolute value of a minor, written algebraically in ℂ. -/
def minorSquare (U : Unitary N) (r c : n → Fin N) : ℂ :=
  (U.val.submatrix r c).det * star (U.val.submatrix r c).det

 theorem minorSquare_continuous (r c : n → Fin N) :
    Continuous (fun U : Unitary N => minorSquare U r c) := by
  unfold minorSquare
  fun_prop

 theorem minorSquare_integrable (r c : n → Fin N) :
    Integrable (fun U : Unitary N => minorSquare U r c) (unitaryHaar N) :=
  (minorSquare_continuous r c).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

 theorem minorSquare_permutation (U : Unitary N) (r c : n → Fin N) (σ : Perm (Fin N)) :
    minorSquare (U*permutationUnitary σ) r c = minorSquare U r (σ.symm ∘ c) := by
  unfold minorSquare
  simp only [Matrix.UnitaryGroup.mul_val,permutationUnitary,
    PEquiv.mul_toMatrix_toPEquiv,submatrix_submatrix,Function.id_comp]

/-- The expected squared minor depends only on its degree, by right Haar invariance. -/
theorem integral_minorSquare_columns (r c d : n → Fin N)
    (hc : Function.Injective c) (hd : Function.Injective d) :
    (∫ U : Unitary N, minorSquare U r c ∂unitaryHaar N) =
      ∫ U : Unitary N, minorSquare U r d ∂unitaryHaar N := by
  obtain ⟨σ,hσ⟩ := exists_extending_pair d c hd hc
  have h := integral_mul_right_eq_self (fun U : Unitary N => minorSquare U r d)
    (permutationUnitary (σ⁻¹ : Perm (Fin N))) (μ := unitaryHaar N)
  have he : (σ⁻¹ : Perm (Fin N)).symm ∘ d = c := funext hσ
  simpa only [minorSquare_permutation,he] using h

 theorem minorSquare_zero_of_not_injective (U : Unitary N) (r c : n → Fin N)
    (hc : ¬Function.Injective c) : minorSquare U r c = 0 := by
  rw [Function.Injective] at hc
  push_neg at hc
  obtain ⟨i,j,hij,hn⟩ := hc
  have hdet : (U.val.submatrix r c).det = 0 :=
    det_zero_of_column_eq hn (by intro a; simp only [submatrix_apply,hij])
  simp [minorSquare,hdet]

/-- Exact normalization of the expected squared principal minor. It is stated
without division, so it also applies to the empty minor and all degenerate sizes. -/
theorem integral_minorSquare_normalization (r : n → Fin N) (hr : Function.Injective r) :
    (Fintype.card (n ↪ Fin N):ℂ) *
      (∫ U : Unitary N, minorSquare U r r ∂unitaryHaar N) =
        (Fintype.card (Perm n):ℂ) := by
  classical
  have he (U : Unitary N) : (∑ c : n → Fin N, minorSquare U r c) =
      (Fintype.card (Perm n):ℂ) :=
    RectangularDeterminant.unitary_minors_norm U r hr
  have hint := congrArg (fun f : Unitary N → ℂ => ∫ U, f U ∂unitaryHaar N) (funext he)
  change (∫ U : Unitary N, ∑ c : n → Fin N, minorSquare U r c ∂unitaryHaar N) =
    (∫ _ : Unitary N, (Fintype.card (Perm n):ℂ) ∂unitaryHaar N) at hint
  rw [integral_finsetSum] at hint
  · simp only [integral_const,probReal_univ,one_smul] at hint
    rw [← hint]
    have hval (c : n → Fin N) : (∫ U : Unitary N, minorSquare U r c ∂unitaryHaar N) =
        if Function.Injective c then (∫ U : Unitary N, minorSquare U r r ∂unitaryHaar N) else 0 := by
      split_ifs with hc
      · exact integral_minorSquare_columns r c r hc hr
      · simp only [minorSquare_zero_of_not_injective _ _ _ hc,integral_zero]
    have hs : (∑ c : n → Fin N, ∫ U : Unitary N, minorSquare U r c ∂unitaryHaar N) =
        ∑ c : n → Fin N, if Function.Injective c then
          (∫ U : Unitary N, minorSquare U r r ∂unitaryHaar N) else 0 :=
      sum_congr rfl (fun c _ => hval c)
    rw [hs]
    rw [← Finset.sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    congr 1
    have hcard : (univ.filter (Function.Injective : (n → Fin N) → Prop)).card =
        Fintype.card (n ↪ Fin N) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr
        {toFun := fun f => ⟨f.val,f.property⟩
         invFun := fun f => ⟨f,f.injective⟩
         left_inv := fun f => rfl
         right_inv := fun f => rfl}
    exact_mod_cast hcard.symm
  · intro c hc
    exact minorSquare_integrable r c

end
end Moments.Analytic
