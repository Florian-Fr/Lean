module

public import TopComb.Unknot.SphereForms
public import TopComb.PLMfd.Manifold

@[expose] public section

/-!
# Ambient uniqueness of stars: statements

Statements only, for a chain of reductions to the complement of a ball and the relative disc
theorem. They are not proved in the library (the complement of a ball is proved directly in
`BallComplement.lean`). The chain of reductions:

```
OutsideCollarStmt ──(nested-cone collar on pseudoRadial_core, absorption)──► ConeShrinkStmt
ConeShrinkStmt + sublevel comparison (ambient, small) ──► AmbientStarStmt
AmbientStarStmt + model caps (Model.lean) + homogeneity ──► StarComplementStmt, star-form
  BallComplementStmt (E1), and the relative disc theorem (U3)
```

## Main definitions

* `TopComb.IsPLInteriorPoint q M y`: `y` has a PL `q`-ball neighbourhood in `M` of which it is not a
  boundary point.
* `TopComb.OutsideCollarStmt` (**the core**): the base `L` of a cone neighbourhood `p * L` of an
  interior point, with `L` interior, has a PL collar in `cl(M − p * L)`.
* `TopComb.ConeShrinkStmt`: such a cone can be shrunk radially to `p * (ε L)` by a PL homeomorphism
  of `M` that is the identity on a given compact `Y` missing the cone.
* `TopComb.AmbientStarStmt`: two such cones at the same point are related by a PL homeomorphism of
  `M` preserving a given compact polyhedron `Y` (setwise) that misses both.

All three are true for PL manifolds (RS 2.26 collar theorem; RS 3.24–3.27 uniqueness of regular
neighbourhoods, ambient form). The hypothesis that `L` consists of interior points is necessary:
for `M = crossBall q`, `p = 0` and `L = crossSphere q`, the cone is all of `M` and cannot be
shrunk.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), 2.26, 3.24–3.27,
  3.34.
-/

noncomputable section

open Set Topology

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `y` is an **interior point** of the PL `q`-manifold `M`: it lies in a PL `q`-ball
neighbourhood in `M` and not on that ball's boundary. -/
def IsPLInteriorPoint (q : ℕ) (M : Set E) (y : E) : Prop :=
  ∃ B ⊆ M, IsPLBallE q B ∧ B ∈ 𝓝[M] y ∧ y ∉ plBoundary q B

/-- The radial shrink `p * (ε L)` of the cone `p * L`: the points `t • y + (1 - t) • p` with
`y ∈ L` and `0 ≤ t ≤ ε`. -/
def shrinkCone (p : E) (L : Set E) (ε : ℝ) : Set E :=
  coneSet p ((fun y => ε • y + (1 - ε) • p) '' L)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Hypotheses shared by the statements below: `p * L` is a cone neighbourhood of `p` in the PL
`(m+1)`-manifold `M`, with `L` a PL `m`-sphere of interior points. -/
def IsInteriorStar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (m : ℕ) (M : Set E) (p : E) (L : Set E) : Prop :=
  IsPLManifold (m + 1) M ∧ IsConeNbhd M p L ∧ IsPLSphere m L ∧
    ∀ y ∈ L, IsPLInteriorPoint (m + 1) M y

/-- **The outside collar** (the core of the chain of reductions; RS 2.26 applied to
`cl(M − p * L)`): the base `L` of an interior star has a PL collar in the closure of its complement.
The image `Cl` of `L × [0,1]` lies in `cl(M − p * L)`, is `L × 0 = L` on the base, and `Cl ∪ p * L`
is a neighbourhood of `p * L` in `M`. -/
def OutsideCollarStmt : Prop :=
  ∀ (m : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Set E) (p : E) (L : Set E), IsInteriorStar m M p L →
    ∃ (Cl : Set E) (c : PLEquiv (L ×ˢ Icc (0 : ℝ) 1) Cl),
      Cl ⊆ closure (M \ coneSet p L) ∧
      (∀ y (hy : y ∈ L), (c.toHomeomorph ⟨(y, 0), hy, ⟨le_rfl, zero_le_one⟩⟩ : E) = y) ∧
      ∀ x ∈ coneSet p L, Cl ∪ coneSet p L ∈ 𝓝[M] x

/-- **Shrinking an interior star** (RS 3.24 for a point): for `0 < ε ≤ 1`, a PL homeomorphism of
`M`, the identity on a compact `Y` missing the cone, carries `p * L` onto `p * (ε L)`. It follows
from `OutsideCollarStmt` by absorbing the shell `p * L − p * (ε L) ≅ L × I` into the outside
collar. -/
def ConeShrinkStmt : Prop :=
  ∀ (m : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Set E) (p : E) (L Y : Set E), IsInteriorStar m M p L → IsCompact Y →
    Disjoint Y (coneSet p L) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ h : PLEquiv M M, h.MapsPair (coneSet p L) (shrinkCone p L ε) ∧
      ∀ y (hy : y ∈ M), y ∈ Y → (h.toHomeomorph ⟨y, hy⟩ : E) = y

/-- **Ambient uniqueness of interior stars** (RS 3.24–3.27 for a point, relative form): two
interior stars at the same point are related by a PL homeomorphism of `M` that preserves a given
compact polyhedron `Y` (setwise) missing both. It follows from `ConeShrinkStmt` and the sublevel
comparison, which is ambient and preserves `Y` setwise, at a small level. -/
def AmbientStarStmt : Prop :=
  ∀ (m : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Set E) (p : E) (L₁ L₂ Y : Set E), IsInteriorStar m M p L₁ → IsInteriorStar m M p L₂ →
    Y ⊆ M → IsCompactPolyhedron Y → Disjoint Y (coneSet p L₁ ∪ coneSet p L₂) →
    ∃ h : PLEquiv M M, h.MapsPair (coneSet p L₁) (coneSet p L₂) ∧ h.MapsPair Y Y

end TopComb
