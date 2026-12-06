import EhrhartPoly.SpPolynomialPort.StrictReducedRegion
import EhrhartPoly.SpPolynomialPort.TentArrayBalances

/-! # A strictly interior point for every positive symplectic moment and power -/

noncomputable section
namespace BaileyKeating
open Set

/-- The symmetric linear profile, scaled strictly between zero and one. -/
def tentUnitVector (m : ℕ) : CellVector m ℝ := fun c =>
  ((m : ℝ)+1)⁻¹ * tentGrid m c.val.1.val c.val.2.val

theorem extend_tentUnitVector (m : ℕ) :
    extendCellVector (tentUnitVector m) = ((m : ℝ)+1)⁻¹ • tentGrid m := by
  funext r j
  by_cases hc : FreeCell m r j
  · rw [extendCellVector, dif_pos hc]
    rfl
  · rw [extendCellVector_padding _ r j hc]
    simp only [Pi.smul_apply, smul_eq_mul, tentGrid_padding m r j hc, mul_zero]

theorem tentUnitVector_strict (m : ℕ) : tentUnitVector m ∈ strictCellRegion m 1 := by
  have hd : (0 : ℝ)<(m : ℝ)+1 := by positivity
  have hi := inv_pos.mpr hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    constructor
    · exact mul_pos hi (tentGrid_pos c.property)
    · change ((m : ℝ)+1)⁻¹ * tentGrid m c.val.1.val c.val.2.val < 1
      rw [mul_comm, ← div_eq_mul_inv, div_lt_one hd]
      exact tentGrid_lt c.property
  · intro r j hr hj
    rw [extend_tentUnitVector]
    exact mul_lt_mul_of_pos_left (tentGrid_lower_up m r.val j.val hr hj) hi
  · intro r j hr hj
    rw [extend_tentUnitVector]
    exact mul_lt_mul_of_pos_left (tentGrid_lower_down m r.val j.val hr hj) hi
  · intro r j hr hj
    rw [extend_tentUnitVector]
    exact mul_lt_mul_of_pos_left (tentGrid_upper_up m r.val j.val hr hj) hi
  · intro r j hr hj
    rw [extend_tentUnitVector]
    exact mul_lt_mul_of_pos_left (tentGrid_upper_down m r.val j.val hr hj) hi

theorem tentUnitVector_balanced (k β : ℕ) :
    RealBalanced k β (extendCellVector (tentUnitVector (2*(k*β)))) := by
  rw [extend_tentUnitVector]
  exact (tentGrid_balanced k β).smul _

variable {k β : ℕ}

/-- The explicit interior point in exactly the paper's free coordinates. -/
def sourceInteriorPoint (k β : ℕ) : SourceFreeCell k β → ℝ :=
  sourceRestrict (tentUnitVector (2*(k*β)))

theorem reconstruct_sourceInteriorPoint (hk : 0<k) (hβ : 0<β) :
    sourceReconstruct hk hβ (sourceInteriorPoint k β) = tentUnitVector (2*(k*β)) :=
  sourceReconstruct_restrict hk hβ _ ((arrayBalanced_real_iff k β _).mpr (tentUnitVector_balanced k β))

theorem sourceInteriorPoint_mem_strict (hk : 0<k) (hβ : 0<β) :
    sourceInteriorPoint k β ∈ strictSourceRegion hk hβ 1 := by
  change sourceReconstruct hk hβ (sourceInteriorPoint k β) ∈ strictCellRegion _ 1
  rw [reconstruct_sourceInteriorPoint hk hβ]
  exact tentUnitVector_strict _

theorem sourceInteriorPoint_mem_interior (hk : 0<k) (hβ : 0<β) :
    sourceInteriorPoint k β ∈ interior (sourceRealRegion hk hβ 1) := by
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset
    ((isOpen_strictSourceRegion hk hβ 1).mem_nhds (sourceInteriorPoint_mem_strict hk hβ))
    (strictSourceRegion_subset hk hβ 1 zero_le_one)

theorem sourceRealRegion_interior_nonempty (hk : 0<k) (hβ : 0<β) :
    (interior (sourceRealRegion hk hβ 1)).Nonempty :=
  ⟨sourceInteriorPoint k β, sourceInteriorPoint_mem_interior hk hβ⟩

/-- A whole cube in the ambient free coordinates lies inside the source region. -/
theorem sourceInteriorPoint_cube (hk : 0<k) (hβ : 0<β) :
    ∃ ε : ℝ, 0<ε ∧
      Set.Icc (fun c => sourceInteriorPoint k β c-ε) (fun c => sourceInteriorPoint k β c+ε)
        ⊆ sourceRealRegion hk hβ 1 := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_strictSourceRegion hk hβ 1)
    _ (sourceInteriorPoint_mem_strict hk hβ)
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro u hu
  apply strictSourceRegion_subset hk hβ 1 zero_le_one
  apply hsub
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro c
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h := hu.1 c
    linarith
  · have h := hu.2 c
    linarith

end BaileyKeating
