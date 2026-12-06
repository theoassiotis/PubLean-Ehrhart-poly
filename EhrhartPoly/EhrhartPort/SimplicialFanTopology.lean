import EhrhartPoly.EhrhartPort.LexicographicSimplicialFan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Closed fan cones and their real linear spans -/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {κ : Type*} [Fintype κ] {n : ℕ}

def supportRayLinearMap (v : Fin n → κ → ℝ) (S : Finset (Fin n)) :
    (S → ℝ) →ₗ[ℝ] (κ → ℝ) := Fintype.linearCombination ℝ (fun i : S => v i.val)

def supportRaySpan (v : Fin n → κ → ℝ) (S : Finset (Fin n)) : Submodule ℝ (κ → ℝ) :=
  Submodule.span ℝ (Set.range (fun i : S => v i.val))

omit [Fintype κ] in
theorem supportRaySpan_eq_range (v : Fin n → κ → ℝ) (S : Finset (Fin n)) :
    supportRaySpan v S=LinearMap.range (supportRayLinearMap v S) :=
  (Fintype.range_linearCombination ℝ (fun i : S => v i.val)).symm

omit [Fintype κ] in
theorem supportRayCone_eq_image (v : Fin n → κ → ℝ) (S : Finset (Fin n)) :
    (supportRayCone v S : Set (κ → ℝ))=supportRayLinearMap v S '' Set.Ici 0 := by
  ext x
  change (x ∈ finiteRayCone (fun i : S => v i.val)) ↔
    ∃ c : S → ℝ, 0 ≤ c ∧ supportRayLinearMap v S c=x
  rw [mem_finiteRayCone_iff]
  rfl

omit [Fintype κ] in
theorem supportRayCone_isClosed (v : Fin n → κ → ℝ) {S : Finset (Fin n)}
    (hS : S ∈ lexicographicFanSupports v) : IsClosed (supportRayCone v S : Set (κ → ℝ)) := by
  rw [supportRayCone_eq_image]
  have hi := (lexicographicFanSupports_independent v hS).fintypeLinearCombination_injective
  exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)).isClosedMap
    _ isClosed_Ici

omit [Fintype κ] in
theorem supportRayCone_mem_span (v : Fin n → κ → ℝ) (S : Finset (Fin n))
    {x : κ → ℝ} (hx : x ∈ supportRayCone v S) : x ∈ supportRaySpan v S := by
  change x ∈ (supportRayCone v S : Set (κ → ℝ)) at hx
  rw [supportRayCone_eq_image] at hx
  obtain ⟨c,_,rfl⟩ := hx
  rw [supportRaySpan_eq_range]
  exact LinearMap.mem_range_self _ c

omit [Fintype κ] in
theorem supportRaySpan_top_card (v : Fin n → κ → ℝ) {S : Finset (Fin n)}
    (hS : S ∈ lexicographicFanSupports v) (hspan : supportRaySpan v S=⊤) :
    S.card=Module.finrank ℝ (κ → ℝ) := by
  have he := finrank_span_eq_card (lexicographicFanSupports_independent v hS)
  change Module.finrank ℝ (supportRaySpan v S)=Fintype.card S at he
  rw [hspan,finrank_top] at he
  simpa only [Fintype.card_coe] using he.symm

theorem lexicographicFanSupports_inter_span_top (v : Fin n → κ → ℝ)
    {S T : Finset (Fin n)} (hS : S ∈ lexicographicFanSupports v)
    (hT : T ∈ lexicographicFanSupports v) (hspan : supportRaySpan v (S ∩ T)=⊤) : S=T := by
  have hST : S ∩ T ∈ lexicographicFanSupports v :=
    lexicographicFanSupports_subset v hS Finset.inter_subset_left
  have hcard := supportRaySpan_top_card v hST hspan
  have hSle := (lexicographicFanSupports_independent v hS).fintype_card_le_finrank
  have hTle := (lexicographicFanSupports_independent v hT).fintype_card_le_finrank
  simp only [Fintype.card_coe] at hSle hTle
  have heS : S ∩ T=S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have heT : S ∩ T=T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact heS.symm.trans heT

end BaileyKeating.Ehrhart
