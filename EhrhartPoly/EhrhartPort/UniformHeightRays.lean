import EhrhartPoly.EhrhartPort.IntegralConeGeneration

/-! # Removing zero generators and equalizing positive integer ray heights -/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
theorem integralRayCone_reindex {J : Type} (v : ι → κ → ℤ) (e : J ≃ ι) :
    integralRayCone (fun j => v (e j)) = integralRayCone v := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨e j,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨e.symm i,by
      change castLatticeVector (v (e (e.symm i)))=castLatticeVector (v i)
      rw [e.apply_symm_apply]⟩

omit [Fintype ι] in
theorem integralRayCone_remove_zero (v : ι → κ → ℤ) :
    integralRayCone (fun i : {i : ι // v i ≠ 0} => v i.val) = integralRayCone v := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i.val,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : v i=0
    · change castLatticeVector (v i) ∈ _
      rw [hi]
      have hzero : castLatticeVector (0 : κ → ℤ) = 0 := by
        ext j
        exact Int.cast_zero
      rw [hzero]
      exact (integralRayCone (fun i : {i : ι // v i ≠ 0} => v i.val)).zero_mem
    · exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

omit [Fintype ι] [Fintype κ] in
theorem integralRayCone_rescale (v : ι → κ → ℤ) (s : ι → ℕ) (hs : ∀ i, 0 < s i) :
    integralRayCone (fun i j => (s i : ℤ)*v i j) = integralRayCone v := by
  have he (i : ι) : castLatticeVector (fun j => (s i : ℤ)*v i j) =
      (s i : ℝ) • castLatticeVector (v i) := by
    ext j
    exact Int.cast_mul _ _
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change castLatticeVector (fun j => (s i : ℤ)*v i j) ∈ integralRayCone v
    rw [he]
    exact PointedCone.smul_mem _ (Nat.cast_nonneg _) (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hmem : castLatticeVector (fun j => (s i : ℤ)*v i j) ∈
        integralRayCone (fun i j => (s i : ℤ)*v i j) := Submodule.subset_span ⟨i,rfl⟩
    have hsi : (s i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hs i))
    have hi := PointedCone.smul_mem _ (inv_nonneg.mpr (Nat.cast_nonneg (s i))) hmem
    rwa [he,smul_smul,inv_mul_cancel₀ hsi,one_smul] at hi

omit [Fintype κ] in
/-- Positive integral ray heights can be replaced by one common positive
integer height without changing the generated real cone. -/
theorem integralRays_uniform_height (v : ι → κ → ℤ) (height : κ)
    (hv : ∀ i, 0 < v i height) :
    ∃ (h : ℕ) (w : ι → κ → ℤ), 0 < h ∧ (∀ i, w i height=(h : ℤ)) ∧
      integralRayCone w=integralRayCone v := by
  classical
  let a : ι → ℕ := fun i => (v i height).toNat
  have ha : ∀ i, 0 < a i := by
    intro i
    dsimp only [a]
    have hi := hv i
    omega
  have hacast (i : ι) : (a i : ℤ)=v i height := Int.toNat_of_nonneg (hv i).le
  let h := ∏ i, a i
  have hh : 0 < h := Finset.prod_pos (fun i _ => ha i)
  have hdiv (i : ι) : a i ∣ h := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  let s : ι → ℕ := fun i => h/a i
  have hs : ∀ i, 0 < s i := fun i => Nat.div_pos (Nat.le_of_dvd hh (hdiv i)) (ha i)
  refine ⟨h,(fun i j => (s i : ℤ)*v i j),hh,fun i => ?_,integralRayCone_rescale v s hs⟩
  change (s i : ℤ)*v i height=(h : ℤ)
  rw [← hacast i,← Nat.cast_mul]
  exact congrArg (fun n : ℕ => (n : ℤ)) (Nat.div_mul_cancel (hdiv i))

end BaileyKeating.Ehrhart
