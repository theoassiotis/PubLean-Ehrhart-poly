import EhrhartPoly.EhrhartPort.ConeCutAlgebra
import EhrhartPoly.EhrhartPort.CompactLexicographicMinimum

/-! # Compact coefficient fibers and unique lexicographic ray representations

Common positive height bounds every coefficient. Successive minimization
then constructs a canonical representation, with no triangulation premise.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {κ : Type*} {n : ℕ}

def rayFamilyLinearMap (v : Fin n → κ → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (κ → ℝ) :=
  Fintype.linearCombination ℝ v

@[simp] theorem rayFamilyLinearMap_apply (v : Fin n → κ → ℝ) (c : Fin n → ℝ) :
    rayFamilyLinearMap v c = ∑ i, c i • v i := Fintype.linearCombination_apply ℝ v c

def rayCoefficientFiber (v : Fin n → κ → ℝ) (x : κ → ℝ) : Set (Fin n → ℝ) :=
  {c | 0 ≤ c ∧ rayFamilyLinearMap v c=x}

theorem rayCoefficientFiber_nonempty_iff (v : Fin n → κ → ℝ) (x : κ → ℝ) :
    (rayCoefficientFiber v x).Nonempty ↔ x ∈ finiteRayCone v := by
  rw [mem_finiteRayCone_iff]
  constructor
  · rintro ⟨c,hc,he⟩
    exact ⟨c,hc,by simpa only [rayFamilyLinearMap_apply] using he⟩
  · rintro ⟨c,hc,he⟩
    exact ⟨c,hc,by simpa only [rayFamilyLinearMap_apply] using he⟩

theorem isClosed_rayCoefficientFiber (v : Fin n → κ → ℝ) (x : κ → ℝ) :
    IsClosed (rayCoefficientFiber v x) := by
  change IsClosed (Set.Ici (0 : Fin n → ℝ) ∩ {c | rayFamilyLinearMap v c=x})
  exact isClosed_Ici.inter
    (isClosed_eq (rayFamilyLinearMap v).continuous_of_finiteDimensional continuous_const)

theorem rayCoefficientFiber_subset_cube (v : Fin n → κ → ℝ) (height : κ)
    (h : ℝ) (hh : 0 < h) (hv : ∀ i, v i height=h) (x : κ → ℝ) :
    rayCoefficientFiber v x ⊆ Set.Icc 0 (fun _ => x height/h) := by
  intro c hc
  have he := congrFun hc.2 height
  simp only [rayFamilyLinearMap_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hv] at he
  rw [← Finset.sum_mul] at he
  have hsum : (∑ i, c i)=x height/h := (eq_div_iff (ne_of_gt hh)).mpr he
  refine ⟨hc.1,fun j => ?_⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun i _ => hc.1 i) (Finset.mem_univ j)

theorem isCompact_rayCoefficientFiber (v : Fin n → κ → ℝ) (height : κ)
    (h : ℝ) (hh : 0 < h) (hv : ∀ i, v i height=h) (x : κ → ℝ) :
    IsCompact (rayCoefficientFiber v x) :=
  isCompact_Icc.of_isClosed_subset (isClosed_rayCoefficientFiber v x)
    (rayCoefficientFiber_subset_cube v height h hh hv x)

/-- Every point of a common-positive-height ray cone has a unique
lexicographically minimal nonnegative coefficient vector. -/
theorem rayCoefficientFiber_exists_unique_minimum (v : Fin n → κ → ℝ) (height : κ)
    (h : ℝ) (hh : 0 < h) (hv : ∀ i, v i height=h) (x : κ → ℝ)
    (hx : x ∈ finiteRayCone v) :
    ∃! c : Fin n → ℝ, c ∈ rayCoefficientFiber v x ∧
      ∀ b ∈ rayCoefficientFiber v x, ¬ finLexLess b c := by
  obtain ⟨c,hc,hmin⟩ := compact_exists_finLex_minimum
    (isCompact_rayCoefficientFiber v height h hh hv x)
    ((rayCoefficientFiber_nonempty_iff v x).mpr hx)
  refine ⟨c,⟨hc,hmin⟩,fun b hb => ?_⟩
  exact finLex_eq_of_not_lt b c (hmin b hb.1) (hb.2 c hc)

end BaileyKeating.Ehrhart
