import EhrhartPoly.SpPolynomialPort.StrictReducedRegion

/-! # An explicit integer matrix for the source reconstruction

Evaluating the reconstruction on the standard integer basis gives
coefficients that work over both the integers and the reals.
-/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating
open Finset
variable {k β : ℕ}

def sourceIntegralMatrix (hk : 0 < k) (hβ : 0 < β)
    (c : ReducedCell (2*(k*β))) (d : SourceFreeCell k β) : ℤ := by
  classical
  exact sourceReconstruct hk hβ (Pi.single d (1 : ℤ)) c

theorem linearMap_pi_basis_sum {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι] (f : (ι → R) →ₗ[R] M) (u : ι → R) :
    f u = ∑ i, u i • f (Pi.single i 1) := by
  have he : u = ∑ i, u i • (Pi.single i (1 : R) : ι → R) := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp
  calc
    f u = f (∑ i, u i • (Pi.single i (1 : R) : ι → R)) := congrArg f he
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact f.map_smul (u i) (Pi.single i 1)

theorem sourceReconstruct_real_matrix (hk : 0 < k) (hβ : 0 < β)
    (u : SourceFreeCell k β → ℝ) (c : ReducedCell (2*(k*β))) :
    sourceReconstruct hk hβ u c =
      ∑ d, (sourceIntegralMatrix hk hβ c d : ℝ)*u d := by
  classical
  have he := congrFun (linearMap_pi_basis_sum (sourceReconstructLinear hk hβ) u) c
  simp only [sourceReconstructLinear_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro d _
  have hmap := congrFun (sourceReconstruct_map hk hβ (Int.castRingHom ℝ) (Pi.single d (1 : ℤ))) c
  have hsingle : (fun e : SourceFreeCell k β =>
      (Int.castRingHom ℝ) ((Pi.single d (1 : ℤ) : SourceFreeCell k β → ℤ) e)) =
      (Pi.single d (1 : ℝ) : SourceFreeCell k β → ℝ) := by
    funext e
    by_cases he : e=d <;> simp [Pi.single_apply,he]
  rw [hsingle] at hmap
  change sourceReconstruct hk hβ (Pi.single d (1 : ℝ)) c =
    (sourceIntegralMatrix hk hβ c d : ℝ) at hmap
  rw [hmap,mul_comm]

end BaileyKeating
