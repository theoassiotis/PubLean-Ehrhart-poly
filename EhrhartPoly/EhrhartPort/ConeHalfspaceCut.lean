import EhrhartPoly.EhrhartPort.ConeCutAlgebra

/-! # Constructive finite generation under a halfspace cut

Positive and negative rays are paired by their linear-form masses. The
formula also handles a vanishing positive mass, without division by zero.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

theorem finiteRayCone_cut_ge (v : ι → E) (f : E →ₗ[ℝ] ℝ) :
    finiteRayCone v ⊓ linearHalfspaceCone f ≤ finiteRayCone (coneCutRay v f) := by
  classical
  intro x hx
  obtain ⟨c,hc,he⟩ := (mem_finiteRayCone_iff v x).mp hx.1
  have hxf : 0 ≤ f x := hx.2
  let a : ι → ℝ := fun i => f (v i)
  let P := Finset.univ.filter (fun i => 0 < a i)
  let Z := Finset.univ.filter (fun i => a i=0)
  let M := Finset.univ.filter (fun i => a i<0)
  let XP := ∑ i ∈ P, c i • v i
  let XZ := ∑ i ∈ Z, c i • v i
  let XM := ∑ i ∈ M, c i • v i
  let u := ∑ i ∈ P, c i*a i
  let w := ∑ i ∈ M, c i*(-a i)
  let Q := ∑ p ∈ P, ∑ n ∈ M, (c p*c n) • ((-a n) • v p+a p • v n)
  let C := finiteRayCone (coneCutRay v f)
  have hsplit : XP+XZ+XM=x := (sign_sum_decomposition a (fun i => c i • v i)).trans he
  have hP : f XP=u := by simp only [XP,u,a,map_sum,map_smul,smul_eq_mul]
  have hZ : f XZ=0 := by
    simp only [XZ,map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have hai : a i=0 := (Finset.mem_filter.mp hi).2
    change c i*a i=0
    rw [hai,mul_zero]
  have hM : f XM= -w := by
    simp only [XM,w,a,map_sum,map_smul,smul_eq_mul,mul_neg,Finset.sum_neg_distrib,neg_neg]
  have hfx : u-w=f x := by
    rw [← hsplit,map_add,map_add,hP,hZ,hM]
    ring
  have hwu : w ≤ u := by linarith only [hfx,hxf]
  have hu : 0 ≤ u := Finset.sum_nonneg (fun i hi => mul_nonneg (hc i)
    (Finset.mem_filter.mp hi).2.le)
  have hwterms : ∀ i ∈ M, 0 ≤ c i*(-a i) := fun i hi =>
    mul_nonneg (hc i) (neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le)
  have hw : 0 ≤ w := Finset.sum_nonneg hwterms
  have hgen (i : ι) (hi : 0 ≤ a i) : v i ∈ C :=
    Submodule.subset_span ⟨(Sum.inl ⟨i,hi⟩ : coneCutIndex v f),rfl⟩
  have hXP : XP ∈ C := C.sum_mem (fun i hi =>
    PointedCone.smul_mem C (hc i) (hgen i (Finset.mem_filter.mp hi).2.le))
  have hXZ : XZ ∈ C := C.sum_mem (fun i hi =>
    PointedCone.smul_mem C (hc i) (hgen i (le_of_eq (Finset.mem_filter.mp hi).2.symm)))
  have hQ : Q=w • XP+u • XM := cone_transport_identity P M a c v
  have hQmem : Q ∈ C := by
    apply C.sum_mem
    intro p hp
    apply C.sum_mem
    intro n hn
    apply PointedCone.smul_mem C (mul_nonneg (hc p) (hc n))
    exact Submodule.subset_span
      ⟨(Sum.inr (⟨p,(Finset.mem_filter.mp hp).2⟩,⟨n,(Finset.mem_filter.mp hn).2⟩) : coneCutIndex v f),rfl⟩
  by_cases hu0 : u=0
  · have hw0 : w=0 := by linarith only [hu0,hwu,hw]
    have hXM : XM=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hterm : c i*(-a i)=0 := (Finset.sum_eq_zero_iff_of_nonneg hwterms).mp hw0 i hi
      have hcn : c i=0 := (mul_eq_zero.mp hterm).resolve_right
        (ne_of_gt (neg_pos.mpr (Finset.mem_filter.mp hi).2))
      rw [hcn,zero_smul]
    rw [← hsplit,hXM,add_zero]
    exact C.add_mem hXP hXZ
  · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hdelta : 0 ≤ 1-w/u := sub_nonneg.mpr ((div_le_one hup).mpr hwu)
    have hformula : (1-w/u) • XP+XZ+u⁻¹ • Q=x := by
      rw [hQ]
      have hscalar : 1-w/u+u⁻¹*w=1 := by rw [div_eq_mul_inv]; ring
      calc
        _ = (1-w/u+u⁻¹*w) • XP+XZ+(u⁻¹*u) • XM := by module
        _ = XP+XZ+XM := by rw [hscalar,inv_mul_cancel₀ hu0,one_smul,one_smul]
        _ = x := hsplit
    rw [← hformula]
    exact C.add_mem (C.add_mem (PointedCone.smul_mem C hdelta hXP) hXZ)
      (PointedCone.smul_mem C (inv_nonneg.mpr hu) hQmem)

/-- A finite generating family for the intersection is constructed explicitly. -/
theorem finiteRayCone_cut_eq (v : ι → E) (f : E →ₗ[ℝ] ℝ) :
    finiteRayCone (coneCutRay v f) = finiteRayCone v ⊓ linearHalfspaceCone f :=
  le_antisymm (finiteRayCone_cut_le v f) (finiteRayCone_cut_ge v f)

end BaileyKeating.Ehrhart
