import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Moments.Hankel

/-- Elimination of the endpoint resolvent quantities gives the sigma form of
Painlevé V. This is an algebraic lemma, subsequently instantiated with the
actual exponential-weight Gram matrix. -/
theorem painleve_sigma_elimination (n t b bp bpp c cp : ℂ)
    (hc : c^2=b-t*bp) (hd : 2*c*cp= -t*bpp)
    (hr : 4*cp^2=c^2+4*n*bp+4*bp^2) :
    (t*bpp)^2=(b+(2*n-t)*bp)^2-4*bp^2*(n^2-b+t*bp) := by
  calc
    (t*bpp)^2 = (2*c*cp)^2 := by rw [hd]; ring
    _ = c^2*(4*cp^2) := by ring
    _ = c^2*(c^2+4*n*bp+4*bp^2) := by rw [hr]
    _ = _ := by rw [hc]; ring

end Moments.Hankel
