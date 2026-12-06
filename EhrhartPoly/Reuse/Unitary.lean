import Moments.LatticePoints

namespace EhrhartPoly.Reuse

/-- All natural endpoints are supported by the upstream pattern/array equivalence. -/
def gtArrayEquiv (N k q : ℕ) : Moments.GT N k q ≃ Moments.Arrays N k q :=
  Moments.gtArrayEquiv N k q

/-- The actual upstream lattice dilation requires positive N and q. -/
noncomputable def gtLatticeEquiv (N k q : ℕ) (hN : 0 < N) (hq : 0 < q) :
    Moments.GT N k q ≃ Moments.Lattice.LatticePoints N k q hq :=
  (Moments.gtArrayEquiv N k q).trans (Moments.Lattice.arrayLatticeEquiv N k q hN hq)

/-- Count transport only; no Haar/count identity or new-paper chart is assumed. -/
theorem gt_lattice_count (N k q : ℕ) (hN : 0 < N) (hq : 0 < q) :
    Nat.card (Moments.GT N k q) = Nat.card (Moments.Lattice.LatticePoints N k q hq) :=
  Nat.card_congr (gtLatticeEquiv N k q hN hq)

end EhrhartPoly.Reuse
