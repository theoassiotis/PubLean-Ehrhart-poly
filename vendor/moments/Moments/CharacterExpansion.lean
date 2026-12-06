import Moments.CompactSchur

namespace Moments.HaarRepresentation
open MeasureTheory CategoryTheory Finset
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] {V : ι → Type}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)] [∀ i, CompleteSpace (V i)]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  (ρ : ∀ i, G →* (V i →L[ℂ] V i))

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [Fintype ι] [∀ i, CompleteSpace (V i)] in
theorem character_continuous (hρ : ∀ i, Continuous (ρ i)) (i : ι) :
    Continuous (character (ρ i)) :=
  (traceCLM (V := V i)).continuous.comp (hρ i)

/-- Integrating finite expansions in pairwise nonisomorphic irreducible compact-group
characters pairs equal terms. This is the integration step used after a Schur
character expansion, rather than an assumed orthogonality formula. -/
theorem integral_character_expansion
    (hρ : ∀ i, Continuous (ρ i))
    [∀ i, Simple (FDRep.of (algebraic (ρ i)))]
    (hd : ∀ i j, Nonempty (FDRep.of (algebraic (ρ i)) ≅ FDRep.of (algebraic (ρ j))) ↔ i=j)
    (a b : ι → ℂ) :
    (∫ g, (∑ i, a i * character (ρ i) g⁻¹) *
      (∑ j, b j * character (ρ j) g) ∂μ) = ∑ i, a i * b i := by
  classical
  have hi (i j : ι) : Integrable (fun g =>
      (a i * b j) * (character (ρ i) g⁻¹ * character (ρ j) g)) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul (((character_continuous ρ hρ i).comp continuous_inv).mul
      (character_continuous ρ hρ j))
  have he (g : G) : (∑ i, a i * character (ρ i) g⁻¹) *
      (∑ j, b j * character (ρ j) g) =
        ∑ i, ∑ j, (a i * b j) * (character (ρ i) g⁻¹ * character (ρ j) g) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i hi'
    rw [integral_finsetSum _ (fun j hj => hi i j)]
    simp_rw [integral_const_mul,schur_orthogonality μ (ρ i) (ρ _) (hρ i) (hρ _),hd]
    simp
  · intro i hi'
    exact integrable_finsetSum _ (fun j hj => hi i j)

end
end Moments.HaarRepresentation
