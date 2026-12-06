import EhrhartPoly.EhrhartPort.RationalConeEhrhart
import EhrhartPoly.EhrhartPort.PositiveQuasipolynomials

/-! # Positive Ehrhart constituents constructed from integral halfspaces -/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset Polynomial
variable {κ J : Type} [Fintype κ]

theorem integral_halfspaces_uniform_rays (s : Finset J) (row : J → κ → ℤ) (height : κ)
    (hnonneg : ∀ x∈s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))),0≤x height)
    (hzero : ∀ x∈s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))),x height=0 → x=0) :
    ∃ (n h : ℕ) (v : Fin n → κ → ℤ),0<h ∧ (∀ i,v i height=(h : ℤ)) ∧
      integralRayCone v=s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))) := by
  classical
  obtain ⟨I,hI,v,hv⟩ := integral_halfspaces_finitely_generated s row
  letI : Fintype I := hI
  let w : {i : I // v i≠0} → κ → ℤ := fun i => v i.val
  have hw : integralRayCone w=s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))) :=
    (integralRayCone_remove_zero v).trans hv
  have hpos (i : {i : I // v i≠0}) : 0<w i height := by
    have hmem : castLatticeVector (v i.val)∈s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))) := by
      rw [← hv]
      exact Submodule.subset_span ⟨i.val,rfl⟩
    have hn : 0≤(v i.val height : ℝ) := hnonneg _ hmem
    have hnZ : 0≤v i.val height := by exact_mod_cast hn
    by_contra hp
    have hz : v i.val height=0 := by change ¬0<v i.val height at hp; omega
    have he := hzero _ hmem (by change (v i.val height : ℝ)=0; exact_mod_cast hz)
    apply i.property
    funext j
    have hj := congrFun he j
    change (v i.val j : ℝ)=0 at hj
    exact_mod_cast hj
  obtain ⟨h,u,hh,hu,he⟩ := integralRays_uniform_height w height hpos
  let e : Fin (Fintype.card {i : I // v i≠0}) ≃ {i : I // v i≠0} := (Fintype.equivFin _).symm
  exact ⟨_,h,fun i => u (e i),hh,fun i => hu (e i),(integralRayCone_reindex u e).trans (he.trans hw)⟩

theorem integral_halfspaces_quasipolynomial_pos (s : Finset J) (row : J → κ → ℤ) (height : κ)
    (hnonneg : ∀ x∈s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))),0≤x height)
    (hzero : ∀ x∈s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))),x height=0 → x=0) :
    Polynomiality.PositiveQuasipolynomial (fun N =>
      (Nat.card {z : κ → ℤ // z height=(N : ℤ) ∧
        castLatticeVector z∈s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r)))} : ℚ)) := by
  obtain ⟨n,h,v,hh,hv,he⟩ := integral_halfspaces_uniform_rays s row height hnonneg hzero
  obtain ⟨E,hE⟩ := integralRayCone_quasipolynomial_pos v height h hh hv
  refine ⟨h,hh,E,?_⟩
  intro N hN
  rw [← he]
  exact hE N hN

theorem integral_halfspaces_slice_finite (s : Finset J) (row : J → κ → ℤ) (height : κ)
    (hnonneg : ∀ x∈s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))),0≤x height)
    (hzero : ∀ x∈s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))),x height=0 → x=0)
    (N : ℕ) : Finite {z : κ → ℤ // z height=(N : ℤ) ∧
      castLatticeVector z∈s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r)))} := by
  obtain ⟨n,h,v,hh,hv,he⟩ := integral_halfspaces_uniform_rays s row height hnonneg hzero
  rw [← he]
  exact integralRayCone_slice_finite v height h hh hv N

end BaileyKeating.Ehrhart
