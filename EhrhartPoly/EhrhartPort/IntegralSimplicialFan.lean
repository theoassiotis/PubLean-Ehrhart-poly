import EhrhartPoly.EhrhartPort.IntegralConeGeneration
import EhrhartPoly.EhrhartPort.LexicographicFanFaces

noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {κ : Type} {n : ℕ}

def integralSupportRayMatrix (v : Fin n → κ → ℤ) (S : Finset (Fin n)) : Matrix κ S ℤ :=
  fun j i => v i.val j

theorem realRayMap_integralSupport (v : Fin n → κ → ℤ) (S : Finset (Fin n)) (c : S → ℝ) :
    realRayMap (integralSupportRayMatrix v S) c =
      ∑ i : S, c i • castLatticeVector (v i.val) := by
  ext j
  simp only [realRayMap,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,
    Int.coe_castRingHom,integralSupportRayMatrix,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,castLatticeVector]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem lexicographicFanSupports_realRayMap_injective (v : Fin n → κ → ℤ)
    {S : Finset (Fin n)} (hS : S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i))) :
    Function.Injective (realRayMap (integralSupportRayMatrix v S)) := by
  have hli := lexicographicFanSupports_independent (fun i => castLatticeVector (v i)) hS
  have hinj := hli.fintypeLinearCombination_injective
  have he : realRayMap (integralSupportRayMatrix v S) =
      Fintype.linearCombination ℝ (fun i : S => castLatticeVector (v i.val)) := by
    apply LinearMap.ext
    intro c
    rw [realRayMap_integralSupport,Fintype.linearCombination_apply]
  rw [he]
  exact hinj

theorem mem_integerRayCone_integralSupport (v : Fin n → κ → ℤ)
    (S : Finset (Fin n)) (z : κ → ℤ) :
    z ∈ integerRayCone (integralSupportRayMatrix v S) ↔
      castLatticeVector z ∈ supportRayCone (fun i => castLatticeVector (v i)) S := by
  change (∃ c : S → ℝ, (∀ i, 0 ≤ c i) ∧
    realRayMap (integralSupportRayMatrix v S) c=castLatticeVector z) ↔ _
  simp only [supportRayCone,mem_finiteRayCone_iff,realRayMap_integralSupport]

end BaileyKeating.Ehrhart
