import Moments.UnitaryInvariantSubspace
import QICLean.Representation.WeylCharacter
import QICLean.Representation.UnitaryTwirl
import Mathlib.RepresentationTheory.Irreducible

namespace Moments.PolynomialCharacters
open Matrix TensorPower PermutationRepresentation
noncomputable section
variable {q k : ℕ}

/-- Restricting a nonzero Schur multiplicity space to U(q) preserves irreducibility. -/
theorem multSpace_unitary_simple (l : IrrepLabel (Equiv.Perm (Fin k))) (hl : HasRows q l)
    (W : Submodule ℂ ((Fin k → Fin q) → ℂ)) (hWV : W ≤ multSpace q l)
    (hW : ∀ (U : Matrix (Fin q) (Fin q) ℂ), U∈unitaryGroup (Fin q) ℂ →
      ∀ v∈W, tensorPow (k := k) U*ᵥv∈W) (hW0 : W≠⊥) : W=multSpace q l :=
  (isIrreducible_multSpace ((multSpace_ne_bot_iff_hasRows l).mpr hl)).2.2 W hWV
    (invariant_of_unitary W hW) hW0

/-- The actual unitary-group action on the tensor power, before taking a Schur summand. -/
def tensorRepresentation (q k : ℕ) : Representation ℂ (unitaryGroup (Fin q) ℂ)
    ((Fin k → Fin q) → ℂ) where
  toFun U := Matrix.toLin' (tensorPow (k := k) U.val)
  map_one' := by ext v x; simp [tensorPow_one]
  map_mul' U V := by
    ext v x
    simp only [Matrix.UnitaryGroup.mul_val,tensorPow_mul,Matrix.toLin'_mul]
    rfl

/-- Each Schur multiplicity space is a subrepresentation of the actual unitary group. -/
def schurSubrepresentation (l : IrrepLabel (Equiv.Perm (Fin k))) :
    Subrepresentation (tensorRepresentation q k) where
  toSubmodule := multSpace q l
  apply_mem_toSubmodule U v hv :=
    isInvariant_multSpace l _ (commute_permOp_copyPerm_tensorPow U.val) v hv

/-- The algebraic unitary Schur representation, with its vector space explicitly constructed. -/
def schurRepresentation (l : IrrepLabel (Equiv.Perm (Fin k))) :
    Representation ℂ (unitaryGroup (Fin q) ℂ) (multSpace q l) :=
  (schurSubrepresentation l).toRepresentation

/-- Finite-dimensional linear actions give continuous linear operators. -/
def schurContinuousRepresentation (l : IrrepLabel (Equiv.Perm (Fin k))) :
    (unitaryGroup (Fin q) ℂ) →* ((multSpace q l) →L[ℂ] (multSpace q l)) where
  toFun U := (schurRepresentation l U).toContinuousLinearMap
  map_one' := by ext v; simp
  map_mul' U V := by ext v; simp [map_mul]

 theorem schurContinuousRepresentation_continuous (l : IrrepLabel (Equiv.Perm (Fin k))) :
    Continuous (schurContinuousRepresentation (q := q) l) := by
  apply continuous_clm_apply.mpr
  intro v
  apply Continuous.subtype_mk
  change Continuous (fun U : unitaryGroup (Fin q) ℂ => tensorPow (k := k) U.val*ᵥv.val)
  apply continuous_pi
  intro x
  change Continuous (fun U : unitaryGroup (Fin q) ℂ => ∑ y, tensorPow U.val x y * v.val y)
  simp only [TensorPower.tensorPow_apply]
  apply continuous_finsetSum
  intro y hy
  apply Continuous.mul _ continuous_const
  apply continuous_finsetProd
  intro j hj
  exact TensorPower.continuous_unitary_apply (Fin q) (x j) (y j)

/-- The constructed continuous unitary Schur representation is irreducible in
Mathlib's representation-theoretic sense, without an irreducibility hypothesis. -/
theorem schurRepresentation_irreducible (l : IrrepLabel (Equiv.Perm (Fin k)))
    (hl : HasRows q l) : Representation.IsIrreducible (schurRepresentation (q := q) l) := by
  let V := multSpace q l
  let ρ := schurRepresentation (q := q) l
  have hV0 : V≠⊥ := (multSpace_ne_bot_iff_hasRows l).mpr hl
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
  letI : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⟨⊥,⊤,?_⟩⟩
    intro h
    have hz : (⟨v,hv⟩ : V) = 0 := by
      apply (Submodule.mem_bot ℂ).mp
      change (⟨v,hv⟩ : V)∈(⊥ : Subrepresentation ρ).toSubmodule
      rw [h]
      trivial
    exact hv0 (congrArg Subtype.val hz)
  apply IsSimpleOrder.of_forall_eq_top
  intro T hT0
  have hTsub : T.toSubmodule≠⊥ := by
    intro h
    exact hT0 (Subrepresentation.toSubmodule_injective h)
  let W := T.toSubmodule.map V.subtype
  have hWV : W ≤ V := by
    rintro x ⟨y,hy,rfl⟩
    exact y.property
  have hW0 : W≠⊥ := by
    intro h
    apply hTsub
    apply Submodule.map_injective_of_injective V.injective_subtype
    simpa only [Submodule.map_bot] using h
  have hWU : ∀ (U : Matrix (Fin q) (Fin q) ℂ), U∈unitaryGroup (Fin q) ℂ →
      ∀ w∈W, tensorPow (k := k) U*ᵥw∈W := by
    rintro U hU w ⟨y,hy,rfl⟩
    let u : unitaryGroup (Fin q) ℂ := ⟨U,hU⟩
    refine ⟨ρ u y,T.apply_mem_toSubmodule u hy,?_⟩
    rfl
  have hWVeq : W=V := multSpace_unitary_simple l hl W hWV hWU hW0
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.map_injective_of_injective V.injective_subtype
  change W=(⊤ : Submodule ℂ V).map V.subtype
  rw [hWVeq,Submodule.map_top,Submodule.range_subtype]

end
end Moments.PolynomialCharacters
