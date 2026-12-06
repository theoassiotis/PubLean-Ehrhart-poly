import Moments.ConvexLatticeBound
import Moments.RegionInterior

namespace Moments.Analytic
open Filter Asymptotics
noncomputable section

/-- The quantitative lattice estimate required in Theorem 1.1, now proved.
It follows from the unit-cube volume sandwich and an explicit interior point. -/
theorem latticeEstimate (k β : ℕ) (hk : 0 < k) (hβ : 0 < β) : LatticeEstimate k β hβ := by
  obtain ⟨c,r,hr,hball⟩ := Lattice.region_contains_ball k β hβ
  have hfinite : ∀ N : ℕ, Finite (Cubes.Points (Lattice.region k β hβ) N) := by
    intro N
    exact inferInstanceAs (Finite (Lattice.LatticePoints N k β hβ))
  have h := Cubes.lattice_isBigO_of_ball (Lattice.region k β hβ)
    (Lattice.region_convex k β hβ) (Lattice.region_compact k β hβ) c r hr hball hfinite
  have hd : Fintype.card (Lattice.Free k β hβ)-1 = k^2*β^2-k := by
    rw [Lattice.dimension]
    exact (Lattice.paper_exponents k β hk hβ).2
  simpa only [LatticeEstimate, hd, Cubes.Points, Cubes.point, Lattice.LatticePoints] using h

theorem theorem1_1_of_moment_identity (k β : ℕ) (hk : 0 < k) (hβ : 0 < β)
    (hmoment : MomentCountIdentity k β) : MainTheorem k β hβ :=
  theorem1_1_of_inputs k β hk hβ hmoment (latticeEstimate k β hk hβ)

end
end Moments.Analytic

namespace Moments.Lattice
open MeasureTheory
open scoped Topology
noncomputable section

/-- The leading coefficient is strictly positive: the reduced region has full dimension. -/
theorem coefficient_pos (k β : ℕ) (hβ : 0 < β) : 0 < leadingCoefficient k β hβ := by
  obtain ⟨c,r,hr,hball⟩ := region_contains_ball k β hβ
  have hn : region k β hβ ∈ nhds c :=
    Filter.mem_of_superset (Metric.ball_mem_nhds c hr) (fun x hx => hball (Metric.ball_subset_closedBall hx))
  have hp : 0 < volume (region k β hβ) := MeasureTheory.Measure.measure_pos_of_mem_nhds volume hn
  exact ENNReal.toReal_pos hp.ne' (region_compact k β hβ).measure_lt_top.ne

end
end Moments.Lattice
