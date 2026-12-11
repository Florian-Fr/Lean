module

public import TopComb.Unknot.Pair
public import TopComb.Unknot.Model
public import TopComb.PLMfd.DerivedNbhd
public import TopComb.PLMfd.LinkInvariance

@[expose] public section

/-!
# Statements: spheres in the cube (U3, U3′) and complements of stars

Statement-only file. It fixes the shapes of unknotting statements for spheres in the cube, in the
forms used for the DS and LML statements of the linear-frame route, together with the input
`StarComplementStmt`.

## Main definitions

* `TopComb.IsDerivedNbhd M S N`: `N` is the simplicial neighbourhood of `S` in a derived
  subdivision of a triangulation of `M` in which `S` is the space of a full subcomplex.
* `TopComb.SphereUnknotPLStmt` (**U3**, PL): a PL `n`-sphere in the open cube `ℝ^{n+1+k}`, `k ≥ 3`,
  is carried onto the standard sphere `½ ∂[-1,1]^{n+1} × 0` by a PL homeomorphism of the cube fixed
  on the boundary.
* `TopComb.SphereNbhdStmt` (**U3′**): a derived neighbourhood of a PL `n`-sphere `S` in the open
  cube `ℝ^q`, `q − n ≥ 4`, is PL homeomorphic to `S × [-1,1]^{q−n}`, by a map that is `(p, 0) ↦ p`
  on `S`.
* `TopComb.StarComplementStmt`: the closure of the complement of a cone neighbourhood of a point in
  a PL `q`-sphere is a PL `q`-ball whose boundary is the base of the cone (the star form of RS 3.13).

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHES (1963), Ch. III–IV.
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), Cor. 3.13,
  Ch. 3 (derived neighbourhoods), Ch. 7.
-/

noncomputable section

open Set Metric Geometry

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- `N` is a **derived neighbourhood** of `S` in `M`: for some triangulation `K` of `M` having `S`
as the space of a **full** subcomplex `L` (a simplex of `K` whose vertices lie in `S` belongs to
`L`), and some derived subdivision `K'` of `K`, `N` is the simplicial neighbourhood of `S` in `K'`
(`simplicialNbhd`, `derived`). Fullness is needed: without it `N` is the derived
neighbourhood of the full closure of `L`, not of `S`. `derived_full` provides it after one
derived subdivision. -/
def IsDerivedNbhd (M S N : Set E) : Prop :=
  ∃ (K : SimplicialComplex ℝ E) (Fs : Finset (Finset E)) (b : Finset E → E)
    (hFs : ∀ s, s ∈ Fs ↔ s ∈ K.faces)
    (hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))),
    Triangulates K M ∧
      (∃ L : SimplicialComplex ℝ E, L ≤ K ∧ L.space = S ∧
        ∀ s ∈ K.faces, (s : Set E) ⊆ S → s ∈ L.faces) ∧
      N = simplicialNbhd (derived hFs hb) S

/-- **U3, PL form** (for the DS and LML statements): let `φ` be PL and injective on the unit sphere
of `ℝ^{n+1}`, with image in the open cube of `ℝ^{n+1+k}`, `k ≥ 3`. Then a PL homeomorphism `H` of
the cube, the identity on its boundary, carries the sphere `φ(∂[-1,1]^{n+1})` onto the standard
sphere `½ ∂[-1,1]^{n+1} × 0`. -/
def SphereUnknotPLStmt : Prop :=
  ∀ n k : ℕ, 3 ≤ k → ∀ φ : (Fin (n + 1) → ℝ) → Fin (n + 1 + k) → ℝ,
    TauCeti.IsPiecewiseAffineOn φ (sphere 0 1) → InjOn φ (sphere 0 1) →
    MapsTo φ (sphere 0 1) (ball 0 1) →
    ∃ H : PLEquiv (closedBall (0 : Fin (n + 1 + k) → ℝ) 1) (closedBall 0 1),
      (∀ z (hz : z ∈ sphere (0 : Fin (n + 1 + k) → ℝ) 1),
        (H.toHomeomorph ⟨z, sphere_subset_closedBall hz⟩ : Fin (n + 1 + k) → ℝ) = z) ∧
      H.MapsPair (φ '' sphere 0 1)
        (zeroExt (Nat.le_add_right (n + 1) k) '' sphere (0 : Fin (n + 1) → ℝ) (1 / 2))

/-- **U3′** (for the DS statement): a derived neighbourhood `N` of a PL `n`-sphere `S` in the
open cube of `ℝ^q`, `q − n ≥ 4`, is PL homeomorphic to `S × [-1,1]^{q−n}` by a PL homeomorphism
that is `(p, 0) ↦ p` on `S`. -/
def SphereNbhdStmt : Prop :=
  ∀ q n : ℕ, n + 4 ≤ q → ∀ S : Set (Fin q → ℝ), IsPLSphere n S → S ⊆ ball 0 1 →
    ∀ N, IsDerivedNbhd (closedBall (0 : Fin q → ℝ) 1) S N →
    ∃ e : PLEquiv (S ×ˢ closedBall (0 : Fin (q - n) → ℝ) 1) N,
      ∀ p (hp : p ∈ S), (e.toHomeomorph ⟨(p, 0), hp, mem_closedBall_self zero_le_one⟩ :
        Fin q → ℝ) = p

omit [DecidableEq E] in
/-- **Complement of a star** (the star form of RS Cor. 3.13): for a cone neighbourhood
`coneSet p L` of a point `p` in a PL `q`-sphere `S` (`q ≥ 1`), the closure of `S − coneSet p L` is
a PL `q`-ball with boundary `L`, meeting the cone exactly in `L`.

The hypothesis `p ∈ S` is needed. Without it the statement is false: for `p ∉ S` and
`L = ∅` the empty cone is a cone neighbourhood of `p` in `S`, and `closure (S \ ∅) = S` is a sphere.
Proved: `TopComb.UKCollar.starComplementStmt`. -/
def StarComplementStmt : Prop :=
  ∀ (q : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Set E) (p : E) (L : Set E), IsPLSphere (q + 1) S → IsConeNbhd S p L → p ∈ S →
      IsPLBallE (q + 1) (closure (S \ coneSet p L)) ∧
      plBoundary (q + 1) (closure (S \ coneSet p L)) = L ∧
      closure (S \ coneSet p L) ∩ coneSet p L = L

end TopComb
