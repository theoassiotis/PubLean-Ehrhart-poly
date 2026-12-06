import Moments.UnitarySchurOrthogonality

namespace Moments.PolynomialCharacters
open Matrix TensorPower PermutationRepresentation MeasureTheory
noncomputable section
variable {q k : ℕ}

/-- Different Schur labels of the same tensor degree have no nonzero intertwiner
for the actual unitary group. Extension by the explicit matrix-unit projection
reduces this to the proved unitary tensor-commutant theorem. -/
theorem schur_intertwiner_eq_zero {l t : IrrepLabel (Equiv.Perm (Fin k))} (hlt : l≠t)
    (F : Representation.IntertwiningMap (schurRepresentation (q := q) l)
      (schurRepresentation (q := q) t)) : F=0 := by
  let E := (Fin k → Fin q) → ℂ
  let π : E →ₗ[ℂ] multSpace q l := (Matrix.toLin' (unitOp q l)).rangeRestrict
  let i : multSpace q t →ₗ[ℂ] E := (multSpace q t).subtype
  let B := LinearMap.toMatrix' (i.comp (F.toLinearMap.comp π))
  have hB : Matrix.toLin' B = i.comp (F.toLinearMap.comp π) := by simp [B]
  have hπ (U : Matrix.unitaryGroup (Fin q) ℂ) (v : E) :
      π (tensorPow U.val*ᵥv) = schurRepresentation l U (π v) := by
    apply Subtype.ext
    change unitOp q l*ᵥ(tensorPow U.val*ᵥv) = tensorPow U.val*ᵥ(unitOp q l*ᵥv)
    rw [mulVec_mulVec,mulVec_mulVec]
    exact congrArg (fun M => M*ᵥv)
      (commute_groupAlgebraRep_of_mem_commutant (commute_permOp_copyPerm_tensorPow U.val)
        (IrrepLabel.matrixUnit l ⟨0,l.dim_pos⟩ ⟨0,l.dim_pos⟩)).eq
  have hBU : ∀ U∈unitaryGroup (Fin q) ℂ, Commute B (tensorPow (k := k) U) := by
    intro U hU
    apply Matrix.toLin'.injective
    change Matrix.toLin' (B*tensorPow U) = Matrix.toLin' (tensorPow U*B)
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul,hB]
    apply LinearMap.ext
    intro v
    let u : unitaryGroup (Fin q) ℂ := ⟨U,hU⟩
    change (F (π (tensorPow U*ᵥv))).val = tensorPow U*ᵥ(F (π v)).val
    rw [hπ u v]
    exact congrArg Subtype.val (Representation.IntertwiningMap.isIntertwining (schurRepresentation l)
      (schurRepresentation t) F u (π v))
  let P := labelProj (copyPerm (Fin q) k) l
  have hBP : Commute B P :=
    commute_of_mem_commutant_of_forall_unitary hBU P
      (fun σ => (commute_labelProj_permOp (copyPerm (Fin q) k) l σ).symm)
  have hBw (w : multSpace q l) : B*ᵥw.val = (F w).val := by
    change Matrix.toLin' B w.val = _
    rw [hB]
    change (F (π w.val)).val = _
    have hπw : π w.val=w := by apply Subtype.ext; exact unitOp_mulVec_of_mem w.property
    rw [hπw]
  apply Representation.IntertwiningMap.ext_iff.mpr
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  have h := congrArg (fun M : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ => M*ᵥw.val) hBP.eq
  rw [← mulVec_mulVec,← mulVec_mulVec] at h
  have hPw : P*ᵥw.val=w.val := labelProj_mulVec_of_mem w.property
  have hPF : P*ᵥ(F w).val=0 := by
    rw [← labelProj_mulVec_of_mem (F w).property,mulVec_mulVec,
      labelProj_mul_labelProj_of_ne (copyPerm (Fin q) k) hlt,zero_mulVec]
  rw [hPw,hBw,hPF] at h
  exact h

/-- Different actual Schur characters of the same degree are Haar-orthogonal. -/
theorem integral_schur_distinct {l t : IrrepLabel (Equiv.Perm (Fin k))} (hlt : l≠t) :
    (∫ U : Analytic.Unitary q, matrixCharacter l (U⁻¹).val * matrixCharacter t U.val
      ∂Analytic.unitaryHaar q) = 0 := by
  have hdim : Module.finrank ℂ
      (Representation.IntertwiningMap
        (HaarRepresentation.algebraic (schurContinuousRepresentation (q := q) l))
        (HaarRepresentation.algebraic (schurContinuousRepresentation (q := q) t))) = 0 := by
    rw [algebraic_schurContinuousRepresentation,algebraic_schurContinuousRepresentation]
    haveI : Subsingleton (Representation.IntertwiningMap
        (schurRepresentation (q := q) l) (schurRepresentation (q := q) t)) :=
      ⟨fun F G => (schur_intertwiner_eq_zero hlt F).trans (schur_intertwiner_eq_zero hlt G).symm⟩
    exact Module.finrank_zero_of_subsingleton
  have h := HaarRepresentation.integral_character_intertwining (Analytic.unitaryHaar q)
    (schurContinuousRepresentation (q := q) l) (schurContinuousRepresentation (q := q) t)
    (schurContinuousRepresentation_continuous l) (schurContinuousRepresentation_continuous t)
  simpa only [unitary_character_eq,hdim,Nat.cast_zero] using h

end
end Moments.PolynomialCharacters
