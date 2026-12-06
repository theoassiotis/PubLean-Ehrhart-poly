import EhrhartPoly.EhrhartPort.ConeHalfspaceCut
import EhrhartPoly.EhrhartPort.SimplicialConeDecomposition

/-! # Finite integral generators for homogeneous integral inequalities

Starting from the positive and negative coordinate rays, each halfspace
cut retains integral rays. Iterating constructs the finite generating
family; no polyhedral finite-generation result is assumed.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {ι κ : Type} [Fintype κ]

def integerLinearForm (w : κ → ℤ) : (κ → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, (w j : ℝ) • LinearMap.proj j

@[simp] theorem integerLinearForm_apply (w : κ → ℤ) (x : κ → ℝ) :
    integerLinearForm w x = ∑ j, (w j : ℝ)*x j := by
  simp only [integerLinearForm,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul]

theorem integerLinearForm_cast (w z : κ → ℤ) :
    integerLinearForm w (castLatticeVector z) = ((∑ j, w j*z j : ℤ) : ℝ) := by
  simp only [integerLinearForm_apply,castLatticeVector,Int.cast_sum,Int.cast_mul]

def integralRayCone (v : ι → κ → ℤ) : PointedCone ℝ (κ → ℝ) :=
  finiteRayCone (fun i => castLatticeVector (v i))

def integerCutRay (w : κ → ℤ) (v : ι → κ → ℤ) :
    coneCutIndex (fun i => castLatticeVector (v i)) (integerLinearForm w) → κ → ℤ
  | .inl i => v i.val
  | .inr (i,j) => fun k => -(∑ r, w r*v j.val r)*v i.val k+(∑ r, w r*v i.val r)*v j.val k

theorem integerCutRay_cast (w : κ → ℤ) (v : ι → κ → ℤ)
    (i : coneCutIndex (fun i => castLatticeVector (v i)) (integerLinearForm w)) :
    castLatticeVector (integerCutRay w v i) =
      coneCutRay (fun i => castLatticeVector (v i)) (integerLinearForm w) i := by
  rcases i with i | ⟨i,j⟩
  · rfl
  · ext k
    simp only [integerCutRay,castLatticeVector,coneCutRay,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_neg,integerLinearForm_cast]

theorem integralRayCone_cut_eq [Fintype ι] (w : κ → ℤ) (v : ι → κ → ℤ) :
    integralRayCone (integerCutRay w v) = integralRayCone v ⊓ linearHalfspaceCone (integerLinearForm w) := by
  have he : (fun i => castLatticeVector (integerCutRay w v i)) =
      coneCutRay (fun i => castLatticeVector (v i)) (integerLinearForm w) :=
    funext (integerCutRay_cast w v)
  rw [integralRayCone,he,finiteRayCone_cut_eq]
  rfl

def signedCoordinateRay (p : κ × Bool) : κ → ℤ := by
  classical
  exact if p.2 then -(Pi.single p.1 (1 : ℤ) : κ → ℤ) else Pi.single p.1 (1 : ℤ)

theorem integralRayCone_signedCoordinateRay :
    integralRayCone (signedCoordinateRay (κ := κ)) = ⊤ := by
  classical
  let C := integralRayCone (signedCoordinateRay (κ := κ))
  have hgen (j : κ) (b : Bool) : castLatticeVector (signedCoordinateRay (j,b)) ∈ C :=
    Submodule.subset_span ⟨(j,b),rfl⟩
  apply top_unique
  intro x _
  have hpos : (∑ j, max (x j) 0 • castLatticeVector (Pi.single j (1 : ℤ) : κ → ℤ)) ∈ C := by
    apply C.sum_mem
    intro j _
    apply PointedCone.smul_mem C (le_max_right _ _)
    simpa only [signedCoordinateRay,Bool.false_eq_true,if_false] using hgen j false
  have hneg : (∑ j, max (-x j) 0 • castLatticeVector (-(Pi.single j (1 : ℤ) : κ → ℤ))) ∈ C := by
    apply C.sum_mem
    intro j _
    apply PointedCone.smul_mem C (le_max_right _ _)
    simpa only [signedCoordinateRay,if_true] using hgen j true
  have he : (∑ j, max (x j) 0 • castLatticeVector (Pi.single j (1 : ℤ) : κ → ℤ))+
      (∑ j, max (-x j) 0 • castLatticeVector (-(Pi.single j (1 : ℤ) : κ → ℤ))) = x := by
    ext j
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,castLatticeVector,
      Pi.neg_apply,Int.cast_neg,Pi.single_apply]
    simp only [apply_ite Int.cast,Int.cast_one,Int.cast_zero,mul_neg,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [Finset.sum_neg_distrib,Finset.sum_ite_eq,if_pos (Finset.mem_univ j)]
    by_cases hx : 0 ≤ x j
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]
      ring
    · rw [max_eq_right (le_of_not_ge hx),max_eq_left (neg_nonneg.mpr (le_of_not_ge hx))]
      ring
  rw [← he]
  exact C.add_mem hpos hneg

/-- Every finite homogeneous integral halfspace system has an explicitly
constructed finite family of integral rays. -/
theorem integral_halfspaces_finitely_generated {γ : Type} (s : Finset γ) (row : γ → κ → ℤ) :
    ∃ (I : Type) (_hI : Fintype I) (v : I → κ → ℤ),
      integralRayCone v = s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨κ × Bool,inferInstance,signedCoordinateRay,by
      rw [Finset.inf_empty,integralRayCone_signedCoordinateRay]⟩
  | @insert r s hr ih =>
    obtain ⟨I,hI,v,hv⟩ := ih
    letI : Fintype I := hI
    refine ⟨coneCutIndex (fun i => castLatticeVector (v i)) (integerLinearForm (row r)),
      inferInstance,integerCutRay (row r) v,?_⟩
    rw [integralRayCone_cut_eq,hv,Finset.inf_insert,inf_comm]

end BaileyKeating.Ehrhart
