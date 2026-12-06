import EhrhartPoly.SpAnalyticPort.SymplecticHaarCount

namespace EhrhartPoly.Reuse.SymplecticHaarCount

open BaileyKeating BaileyKeating.Analytic

/-- The actual real Haar moment equals the literal printed integer-array count. -/
theorem actual_haar_moment_eq_printed_count (N k β : ℕ) :
    momentSp N k β = (Nat.card (PrintedISp N k β) : ℝ) :=
  momentSp_eq_printed_count N k β

/-- The complex coercion of the actual Haar moment equals the full GT count. -/
theorem actual_haar_moment_complex_eq_gt_count (N k β : ℕ) :
    (momentSp N k β : ℂ) = (Nat.card (GTSp N k β) : ℂ) :=
  momentSp_complex_eq_gt_count N k β

end EhrhartPoly.Reuse.SymplecticHaarCount
