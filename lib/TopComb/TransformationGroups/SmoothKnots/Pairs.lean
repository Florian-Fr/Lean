module

public import TopComb.TransformationGroups.SmoothKnots.ModelOrbitMap
public import TopComb.TransformationGroups.SmoothActions.Submanifold
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import TopComb.TransformationGroups.KnotSpaceClass
public import TopComb.Manifold.WithBoundary

/-!
# Orthogonal knot manifolds and pairs `(X, Σ)`

Definitions of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Section VI.7 (pp. 333–335). Let `G = O(n)`, `n ≥ 2`.

* `TopComb.IsKnotManifold`: `O(n)`-knot manifolds of dimension `2n + k`. The orbit space `M/G` is a
  contractible topological manifold with boundary of dimension `k + 3`, the orbits over its interior
  have the type `O(n)/O(n - 2)`, the orbits over its boundary have the type `O(n)/O(n - 1)` or are
  fixed points, and `M^G` is a nonempty connected orientable topological manifold of dimension `k`,
  so of codimension two in the boundary.
* `TopComb.IsKnotPair`: pairs `(X, Σ)` of a compact contractible smooth manifold with boundary `X`
  of dimension `k + 3` and a closed connected orientable submanifold `Σ` of codimension two of `∂X`.
* `TopComb.IsKnotOrbitMap`: the statement that the pair `(M/G, M^G)`, with the differentiable
  structure of p. 334, is `(X, Σ)`. It is given by a map `φ : M → X` inducing `M/G ≅ X` and
  `M^G ≅ Σ`. Off `Σ` the structure is the one induced from `M`: a function on `X` is smooth if and
  only if its composite with `φ` is smooth. Near `Σ` it is given by a tubular neighbourhood
  `τ : ℂⁿ × N → M` of `M^G`, `N ≅ M^G`, and the homeomorphism of its orbit space
  `(ℂⁿ/G) × N` with `(ℝ₊ × ℂ) × N` given by `θ`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Matrix Manifold Topology Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

/-- **A closed manifold of dimension `k` that is orientable**, as a property of a topological
space: it has charts in `ℝᵏ` and a homological orientation. -/
def IsOrientableManifold (k : ℕ) (A : Type) [TopologicalSpace A] [T2Space A] : Prop :=
  ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin k)) A,
    Nonempty (HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)

variable {n k : ℕ}

/-- **`O(n)`-knot manifolds** (Bredon, *Introduction to Compact Transformation Groups*, p. 333): the
`O(n)`-space `M` has three orbit types, fixed points, spheres `O(n)/O(n - 1)` and principal orbits
`O(n)/O(n - 2)`; the orbit space `M/G` is topologically a contractible manifold with boundary, of
dimension `k + 3`, whose boundary consists of the singular orbits; and the fixed point set `M^G` is
nonempty, connected, orientable and of dimension `k`, that is, of codimension two in the boundary.
It is applied to a compact smooth manifold `M` with a smooth action of `O(n)`. -/
structure IsKnotManifold (n k : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [MulAction (orthogonalGroup (Fin n) ℝ) M] : Prop where
  contractible : ContractibleSpace (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M)
  isManifoldWithBoundary :
    IsManifoldWithBoundaryOfDim (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M) (k + 2)
  orbitTypeOf_eq : ∀ p : M, orbitTypeOf (orthogonalGroup (Fin n) ℝ) p =
    knotStructure n
      (manifoldBoundary (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M) (k + 2))
      (Quotient.mk _ '' fixedPoints (orthogonalGroup (Fin n) ℝ) M) (Quotient.mk _ p)
  fixedPoints_subset : (Quotient.mk _ '' fixedPoints (orthogonalGroup (Fin n) ℝ) M :
      Set (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M)) ⊆
    manifoldBoundary (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M) (k + 2)
  connected : IsConnected (fixedPoints (orthogonalGroup (Fin n) ℝ) M)
  orientable : IsOrientableManifold k (fixedPoints (orthogonalGroup (Fin n) ℝ) M)

section Pairs

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]

/-- **Pairs `(X, Σ)`** (Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.7.2
(p. 335)): the smooth manifold with boundary `X` of dimension `k + 3` is contractible, and `Σ` is a
closed, connected, nonempty, orientable smooth submanifold of dimension `k` of `∂X`. It is applied
to compact manifolds. -/
structure IsKnotPair (Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)) : Prop where
  contractible : ContractibleSpace X
  isClosed : IsClosed Z
  isSubmanifoldAt : ∀ z ∈ Z, IsSubmanifoldAt (𝓡 (k + 2)) Z z k
  connected : IsConnected Z
  orientable : IsOrientableManifold k Z

end Pairs

section OrbitMap

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M]

/-- **The structure of the orbit space near the fixed points** (Bredon, *Introduction to Compact
Transformation Groups*, p. 334). The equivariant map `τ : ℂⁿ × N → M` is a diffeomorphism onto an
open subset of `M`, `κ : (ℝ₊ × ℂ) × N → X` is a diffeomorphism onto an open subset of `X`,
`φ(τ(z, y)) = κ(θ(z), y)`, and `κ` maps `0 × N` onto `Σ`. -/
structure IsKnotTube (Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)) (φ : M → X) {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] (τ : FramePair n × N → M)
    (κ : (ℝ × ℂ) × N → X) : Prop where
  isLocalDiffeomorph :
    IsLocalDiffeomorph (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) ∞ τ
  injective : Injective τ
  map_smul : ∀ (g : orthogonalGroup (Fin n) ℝ) (v : FramePair n) (y : N),
    τ (g • v, y) = g • τ (v, y)
  contMDiffOn_base :
    ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) (𝓡∂ (k + 2 + 1)) ∞ κ {p | 0 ≤ p.1.1}
  isOpen_base : IsOpen (κ '' {p | 0 ≤ p.1.1})
  exists_base_inverse : ∃ κ' : X → (ℝ × ℂ) × N,
    ContMDiffOn (𝓡∂ (k + 2 + 1)) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) ∞ κ' (κ '' {p | 0 ≤ p.1.1}) ∧
      ∀ p : (ℝ × ℂ) × N, 0 ≤ p.1.1 → κ' (κ p) = p
  proj_eq : ∀ (v : FramePair n) (y : N), φ (τ (v, y)) = κ (gramTheta v, y)
  range_zero : range (fun y : N ↦ κ (0, y)) = Subtype.val '' Z

variable (n) in
/-- **The pair `(M/G, M^G)`** (Bredon, *Introduction to Compact Transformation Groups*, p. 334). The
map `φ : M → X` identifies the orbit space `M/G`, with the differentiable structure described there,
with `X`, and the fixed point set with `Σ ⊆ ∂X`:

* `φ` induces a homeomorphism `M/G ≅ X`; the fixed points are the points over `Σ`, the orbits over
  `∂X - Σ` have the type `O(n)/O(n - 1)` and those over `X - ∂X` the type `O(n)/O(n - 2)`;
* a function on an open subset of `X - Σ` is smooth if and only if its composite with `φ` is smooth;
* there is an invariant tubular neighbourhood `ℂⁿ × N` of `M^G` for which `θ × 1` is a
  diffeomorphism of the orbit space of `ℂⁿ × N`, as an open subset of `X`, with
  `(ℝ₊ × ℂ) × N`. -/
structure IsKnotOrbitMap (Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)) (φ : M → X) : Prop extends
    IsSmoothOrbitMapOff (orthogonalGroup (Fin n) ℝ) (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1))
      (Subtype.val '' Z) φ where
  orbitTypeOf_eq : ∀ p : M, orbitTypeOf (orthogonalGroup (Fin n) ℝ) p =
    knotStructure n ((𝓡∂ (k + 2 + 1)).boundary X) (Subtype.val '' Z) (φ p)
  exists_tube : ∃ (N : Type) (_ : TopologicalSpace N)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) N) (_ : IsManifold (𝓡 k) ∞ N)
    (τ : FramePair n × N → M) (κ : (ℝ × ℂ) × N → X), IsKnotTube Z φ τ κ

end OrbitMap

end TopComb
