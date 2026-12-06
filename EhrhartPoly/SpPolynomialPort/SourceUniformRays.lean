import EhrhartPoly.SpPolynomialPort.SourceHomogeneousCone
import EhrhartPoly.EhrhartPort.UniformHeightRays

/-! # Common-height integral generators for the paper's source cone

The finite family and its positive common height are constructed from the
source's inequalities. No finite-generation or ray-height premise is
imposed on the source region.
-/
noncomputable section
namespace BaileyKeating
open Ehrhart
variable {k β : ℕ}

theorem sourceHomogeneousCone_uniform_integer_generators (hk : 0 < k) (hβ : 0 < β) :
    ∃ (n h : ℕ) (v : Fin n → Option (SourceFreeCell k β) → ℤ),
      0 < h ∧ (∀ i, v i none=(h : ℤ)) ∧ integralRayCone v=sourceHomogeneousCone hk hβ := by
  classical
  obtain ⟨I,hI,v,hv⟩ := sourceHomogeneousCone_finitely_generated hk hβ
  letI : Fintype I := hI
  let J := {i : I // v i ≠ 0}
  let w : J → Option (SourceFreeCell k β) → ℤ := fun i => v i.val
  have hw : integralRayCone w=sourceHomogeneousCone hk hβ :=
    (integralRayCone_remove_zero v).trans hv
  have hpos : ∀ i : J, 0 < w i none := by
    intro i
    apply sourceHomogeneousCone_integer_height_pos hk hβ
    · rw [← hv]
      exact Submodule.subset_span ⟨i.val,rfl⟩
    · exact i.property
  obtain ⟨h,u,hh,hu,he⟩ := integralRays_uniform_height w none hpos
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,h,(fun i => u (e i)),hh,fun i => hu (e i),?_⟩
  exact (integralRayCone_reindex u e).trans (he.trans hw)

end BaileyKeating
