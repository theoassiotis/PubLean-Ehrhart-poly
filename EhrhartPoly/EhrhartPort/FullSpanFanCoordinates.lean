import EhrhartPoly.EhrhartPort.DirectionalCoefficients

/-! # The half-open facets selected by a perturbation direction

In a full-dimensional fan cone, the ray map is a linear equivalence.
Its coordinates make the directional boundary assignment explicit.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {κ : Type*} {n : ℕ}

def supportRayEquiv (v : Fin n → κ → ℝ) (S : Finset (Fin n))
    (hS : S ∈ lexicographicFanSupports v) (hspan : supportRaySpan v S=⊤) :
    (S → ℝ) ≃ₗ[ℝ] (κ → ℝ) :=
  LinearEquiv.ofBijective (supportRayLinearMap v S)
    ⟨(lexicographicFanSupports_independent v hS).fintypeLinearCombination_injective,
      LinearMap.range_eq_top.mp ((supportRaySpan_eq_range v S).symm.trans hspan)⟩

theorem supportRayEquiv_apply (v : Fin n → κ → ℝ) (S : Finset (Fin n))
    (hS : S ∈ lexicographicFanSupports v) (hspan : supportRaySpan v S=⊤) (c : S → ℝ) :
    supportRayEquiv v S hS hspan c=supportRayLinearMap v S c := rfl

theorem mem_supportRayCone_coordinates (v : Fin n → κ → ℝ) (S : Finset (Fin n))
    (hS : S ∈ lexicographicFanSupports v) (hspan : supportRaySpan v S=⊤) (x : κ → ℝ) :
    x ∈ supportRayCone v S ↔ 0 ≤ (supportRayEquiv v S hS hspan).symm x := by
  change x ∈ (supportRayCone v S : Set (κ → ℝ)) ↔ _
  rw [supportRayCone_eq_image]
  constructor
  · rintro ⟨c,hc,he⟩
    change supportRayEquiv v S hS hspan c=x at he
    rw [← he,LinearEquiv.symm_apply_apply]
    exact hc
  · intro hx
    exact ⟨(supportRayEquiv v S hS hspan).symm x,hx,
      (supportRayEquiv v S hS hspan).apply_symm_apply x⟩

def supportOpenFacet (v : Fin n → κ → ℝ) (S : Finset (Fin n))
    (hS : S ∈ lexicographicFanSupports v) (hspan : supportRaySpan v S=⊤)
    (y : κ → ℝ) : S → Bool :=
  fun i => decide ((supportRayEquiv v S hS hspan).symm y i < 0)

theorem directionalConePiece_coordinates (v : Fin n → κ → ℝ) (S : Finset (Fin n))
    (hS : S ∈ lexicographicFanSupports v) (hspan : supportRaySpan v S=⊤) (x y : κ → ℝ) :
    x ∈ directionalConePiece (supportRayCone v S) y ↔
      ∀ i, halfOpenCoefficient (supportOpenFacet v S hS hspan y i)
        ((supportRayEquiv v S hS hspan).symm x i) := by
  unfold supportOpenFacet
  rw [exists_nonnegative_directional_coefficients
    ((supportRayEquiv v S hS hspan).symm x) ((supportRayEquiv v S hS hspan).symm y)]
  change (x ∈ supportRayCone v S ∧ ∃ t : ℝ, 0 < t ∧ x+t • y ∈ supportRayCone v S) ↔ _
  simp only [mem_supportRayCone_coordinates v S hS hspan,map_add,map_smul]

theorem supportOpenFacet_exists_closed (v : Fin n → κ → ℝ) (S : Finset (Fin n))
    (hS : S ∈ lexicographicFanSupports v) (hspan : supportRaySpan v S=⊤)
    (height : κ) (h : ℝ) (hh : 0 < h) (hv : ∀ i, v i height=h)
    (y : κ → ℝ) (hy : 0 < y height) :
    ∃ i, supportOpenFacet v S hS hspan y i=false := by
  classical
  by_contra hclosed
  have hneg : ∀ i, (supportRayEquiv v S hS hspan).symm y i < 0 := by
    intro i
    have hi : supportOpenFacet v S hS hspan y i ≠ false := fun he => hclosed ⟨i,he⟩
    exact of_decide_eq_true (Bool.eq_true_of_not_eq_false hi)
  have he := congrFun ((supportRayEquiv v S hS hspan).apply_symm_apply y) height
  change (∑ i : S, (supportRayEquiv v S hS hspan).symm y i • v i.val) height=y height at he
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hv] at he
  have hn : (∑ i : S, (supportRayEquiv v S hS hspan).symm y i*h) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonpos_of_nonneg (hneg i).le hh.le)
  rw [he] at hn
  exact (not_le_of_gt hy) hn

end BaileyKeating.Ehrhart
