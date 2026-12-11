module

public import TopComb.PLMfd.Collapse
public import TopComb.PLMfd.Manifold
public import TopComb.PLMfd.NbhdCompare
public import TopComb.Unknot.NbhdFn
public import TopComb.Unknot.Collapse

@[expose] public section

/-!
# Expansion invariance of neighbourhoods: statements (C2, C3, A5(c))

Statement-only file. The proofs are in `TopComb.Unknot.ExpansionInv`.

**Neighbourhoods.** `N_ε(X)` is any small sublevel set `{x ∈ P | ψ x ≤ ε}` of a neighbourhood
function `ψ` of `X` in `P` (`IsNbhdFn`: PL, `≥ 0`, zero exactly on `X`). By the sublevel comparison
(`TopComb.eventually_exists_sublevel_plEquiv_rel`), two neighbourhood functions of the same `X` have
PL homeomorphic small sublevel sets, by maps carrying given subpolyhedra onto themselves. So the
statements below hold for every choice of `ψ` at once. The canonical choice is the derived
neighbourhood function `derivedNbhdFn K hK Z` (`TopComb.Unknot.NbhdFn`, `isNbhdFn_derivedNbhdFn`),
whose sublevel sets are `N(Z; K′) = derivedNbhd K hK Z ε`. In particular **C3 (here) and the derived
neighbourhoods of the PL library give the same `N(V)` rel `V`**: `N(V; K′)`, the sublevel set in a
first derived, is one choice. No fullness condition on `V` is needed.

**Collapses.** The prism vocabulary is that of `Unknot/Collapse.lean`: `modelSimplex`,
`prism`, `prismKept`, `PrismAdmissible`. `TopComb.IsPrismCollapse X Y k φ a b` is
`TopComb.ElemCollapse X Y` with its data exposed, and `TopComb.PrismCollapse X Y` is
`ElemCollapse X Y` (`prismCollapse_iff_elemCollapse`, by `Iff.rfl`). Only the top
`prismTopSet` is local.

**Setting.** `P ⊆ E` is a compact PL manifold of codimension `0` (`IsPLManifold (finrank ℝ E) P`),
as in the cube model where both consumers work. The prism may meet `∂P = frontier P` in its kept
part, or according to a local facet model of `P` (`PrismFacetModel`: near the prism, `P` is cut out
by kept, tangent and top facets). This is the boundary case: Zeeman collapses the cube from its top
face, and collapses the base face in the presence of `X`.

## Statements

* `TopComb.ExpansionInv P X Y V`: small neighbourhoods of `X` and `Y` in `P` are PL homeomorphic,
  by maps carrying `V` onto `V`.
* `TopComb.ExpansionInvStmt E` (C2): `PrismCollapseIn P X Y` and `V ⊆ Y` give
  `ExpansionInv P X Y V`.
* `TopComb.CollapseNbhdStmt E` (C3): if `P ↘ V` by such collapses, then
  `(P, V) ≅ (N_ε(V), V)`.
* `TopComb.AbsorbStmt E` (A5(c), prism form, absolute): a full-dimensional prism `C` attached to
  `A` along its kept part, with `A` containing a collar of the kept part (the prism over the
  enlarged simplex, extended downwards, minus the removed part of `C`), is absorbed:
  `A ∪ C ≅ A` by a map supported in that collar region.
-/

noncomputable section

open Set Filter Topology Module TauCeti

namespace TopComb

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Expansion invariance relative to `V`**: for any neighbourhood functions of `X` and `Y` in
`P`, the small sublevel sets are PL homeomorphic by maps carrying `V` onto `V`. -/
def ExpansionInv (P X Y V : Set E) : Prop :=
  ∀ ψ ψ' : E → ℝ, IsNbhdFn P X ψ → IsNbhdFn P Y ψ' →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv {x ∈ P | ψ x ≤ ε} {x ∈ P | ψ' x ≤ ε},
      ∀ x, (Φ.toHomeomorph x : E) ∈ V ↔ (x : E) ∈ V

/-- Its top. -/
def prismTopSet {k : ℕ} (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) : Set ((Fin (k + 1) → ℝ) × ℝ) :=
  {p | p ∈ prism a b ∧ p.2 = b p.1}

/-- An elementary collapse with explicit prism data (`ElemCollapse`, unfolded). -/
def IsPrismCollapse (X Y : Set E) (k : ℕ) (φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E)
    (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) : Prop :=
  PrismAdmissible a b ∧ InjOn φ (prism a b) ∧ IsClosed Y ∧ X = Y ∪ φ '' prism a b ∧
    φ '' prism a b ∩ Y = φ '' prismKept a b

/-- `X ↘ Y` (elementary, by a prism). -/
def PrismCollapse (X Y : Set E) : Prop :=
  ∃ k φ a b, IsPrismCollapse X Y k φ a b

theorem prismCollapse_iff_elemCollapse {X Y : Set E} : PrismCollapse X Y ↔ ElemCollapse X Y :=
  Iff.rfl

/-- **A local facet model of `P` along a prism**. On an open set `W ⊇ φ(prism a b)`, `P` is cut
out by finitely many affine functionals `λ l ≥ 0`, each of one of three kinds (`kind l`):
* `0`, **kept**: `λ l` vanishes on the prism only in its kept part;
* `1`, **tangent**: `λ l` is invariant in the vertical direction `e = φ.linear (0, 1)`; the tangent
  facets containing the prism all increase along a common direction `w` (an inward normal);
* `2`, **top**: `λ l` decreases in the vertical direction and vanishes on the whole top
  `t = b x`; there is at most one top facet.
The corner of a column in the cube (top facet and a side facet) is covered: the side facet is
kept (it meets the column in a wall) or tangent. -/
def PrismFacetModel (P : Set E) {k : ℕ} (φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E)
    (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) : Prop :=
  ∃ (W : Set E) (ι : Type) (_ : Fintype ι) (lam : ι → E →ᴬ[ℝ] ℝ) (kind : ι → Fin 3),
    IsOpen W ∧ φ '' prism a b ⊆ W ∧ (∀ y ∈ W, y ∈ P ↔ ∀ l, 0 ≤ lam l y) ∧
    (∀ l, kind l = 0 → ∀ p ∈ prism a b, lam l (φ p) = 0 → p ∈ prismKept a b) ∧
    (∀ l, kind l = 1 → (lam l).contLinear (φ.linear (0, 1)) = 0) ∧
    (∀ l, kind l = 2 → (lam l).contLinear (φ.linear (0, 1)) < 0 ∧
      ∀ x ∈ modelSimplex k, lam l (φ (x, b x)) = 0) ∧
    (∀ l l', kind l = 2 → kind l' = 2 → l = l') ∧
    ∃ w, ∀ l, kind l = 1 → (∀ p ∈ prism a b, lam l (φ p) = 0) → 0 < (lam l).contLinear w

/-- `X ↘ Y` by a prism inside `P`, meeting `∂P` either only in its kept part, or according to a
local facet model of `P` (`PrismFacetModel`: kept, tangent and top facets). -/
def PrismCollapseIn (P X Y : Set E) : Prop :=
  ∃ k φ a b, IsPrismCollapse X Y k φ a b ∧ X ⊆ P ∧
    ((∀ p ∈ prism a b, φ p ∈ frontier P → p ∈ prismKept a b) ∨ PrismFacetModel P φ a b)

/-- The model simplex enlarged by `δ` (inside the hyperplane `∑ xᵢ = 1`). -/
def prismBaseEnl (k : ℕ) (δ : ℝ) : Set (Fin (k + 1) → ℝ) := {x | (∀ i, -δ ≤ x i) ∧ ∑ i, x i = 1}

/-- The collar region of a prism: over the enlarged simplex, from `a - δ` up to `b`, minus the
removed part `{x ∈ Δ°, a x < t}` of the prism. -/
def prismCollarSet {k : ℕ} (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) (δ : ℝ) :
    Set ((Fin (k + 1) → ℝ) × ℝ) :=
  {p | p.1 ∈ prismBaseEnl k δ ∧ a p.1 - δ ≤ p.2 ∧ p.2 ≤ b p.1 ∧
    ¬ ((∀ i, 0 < p.1 i) ∧ a p.1 < p.2)}

end Defs

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **C2, expansion invariance fixing `V`** (codimension `0`, prism collapses, boundary case
included). -/
def ExpansionInvStmt : Prop :=
  ∀ P X Y V : Set E, IsPLManifold (finrank ℝ E) P → IsCompactPolyhedron Y →
    IsCompactPolyhedron V → V ⊆ Y → PrismCollapseIn P X Y → ExpansionInv P X Y V

/-- **C3, a collapse gives the neighbourhood pair**: if `P ↘ V` by prism collapses in `P`, then
`(P, V) ≅ (N_ε(V), V)` for every neighbourhood function of `V` and all small `ε`. -/
def CollapseNbhdStmt : Prop :=
  ∀ P V : Set E, IsPLManifold (finrank ℝ E) P → IsCompactPolyhedron V →
    Relation.ReflTransGen (fun X Y => PrismCollapseIn P X Y ∧ IsCompactPolyhedron Y) P V →
    ∀ ψ : E → ℝ, IsNbhdFn P V ψ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv P {x ∈ P | ψ x ≤ ε},
        ∀ x, (Φ.toHomeomorph x : E) ∈ V ↔ (x : E) ∈ V

/-- **A5(c), absorbing a prism along its kept part** (absolute prism form). The support lies in
any given neighbourhood `W` of the prism. -/
def AbsorbStmt : Prop :=
  ∀ (A : Set E) (k : ℕ) (φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E)
    (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) (δ₀ : ℝ), k + 1 = finrank ℝ E → 0 < δ₀ →
    PrismAdmissible a b → InjOn φ (prismCollarSet a b δ₀ ∪ prism a b) → IsCompactPolyhedron A →
    A ∩ φ '' prism a b = φ '' prismKept a b → φ '' prismCollarSet a b δ₀ ⊆ A →
    ∀ W ∈ 𝓝ˢ (φ '' prism a b),
      ∃ Φ : PLEquiv (A ∪ φ '' prism a b) A,
        ∀ x : ↥(A ∪ φ '' prism a b), (x : E) ∉ W → (Φ.toHomeomorph x : E) = x

/-! ### The absorption input

The model: coordinates `(u, t) ∈ ℝⁿ × ℝ`. The prism `D` lies over the polytope base
`B = {u | ∀ i, 0 ≤ ℓᵢ u}` between `α ≤ t ≤ β`. It is attached along its bottom and along its walls
`ℓᵢ = 0` for `i ∈ J`; its top and its other walls are free. The region `R` enlarges `D` by `1`
across the attached walls and below. The cup is `R` minus the free part of `D`, i.e. a collar of
the attaching set. Absorption: `R ≅ cup` by a PL homeomorphism fixing `frontier R ∩ cup`
pointwise.

In the reduction of C2, `D` is the thickened core of the collapsed prism. Its
transverse box directions (low-dimensional prisms) are free walls. Faces of `∂P` met by the
moving region are free walls or the top. -/

section Absorb

variable {n : ℕ} {ι : Type*}

/-- The model prism over `{u | ∀ i, 0 ≤ ℓ i u}` between `α` and `β`. -/
def absPrism (ℓ : ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ) (α β : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p | (∀ i, 0 ≤ ℓ i p.1) ∧ α p.1 ≤ p.2 ∧ p.2 ≤ β p.1}

open Classical in
/-- The region: the prism enlarged by `1` across the attached walls `J` and below. -/
def absRegion (ℓ : ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ) (J : Set ι) (α β : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p | (∀ i, (if i ∈ J then (-1 : ℝ) else 0) ≤ ℓ i p.1) ∧ α p.1 - 1 ≤ p.2 ∧ p.2 ≤ β p.1}

/-- The cup: the region minus the free part of the prism (its points off the bottom and off
the attached walls). -/
def absCup (ℓ : ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ) (J : Set ι) (α β : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  absRegion ℓ J α β \ {p | (∀ i, 0 ≤ ℓ i p.1) ∧ (∀ i ∈ J, 0 < ℓ i p.1) ∧ α p.1 < p.2}

end Absorb

/-- **The absorption input** (A5(c), general prism form; C2 and C3 are proved from its corner form,
`TopComb.absorbModelCornerStmt`). For a full-dimensional base (`∃ u, ∀ i, 0 < ℓ i u`), a compact
region, and `α ≤ β` over the enlarged base, the region is PL homeomorphic to the cup by a map fixing
`frontier R ∩ cup` pointwise. -/
def AbsorbModelStmt : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] (ℓ : ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ) (J : Set ι)
    (α β : (Fin n → ℝ) →ᵃ[ℝ] ℝ),
    (∃ u, ∀ i, 0 < ℓ i u) → IsCompact (absRegion ℓ J α β) →
    (∀ p ∈ absRegion ℓ J α β, α p.1 ≤ β p.1) →
    ∃ H : PLEquiv (absRegion ℓ J α β) (absCup ℓ J α β),
      ∀ p : ↥(absRegion ℓ J α β), (p : (Fin n → ℝ) × ℝ) ∈ absCup ℓ J α β →
        (p : (Fin n → ℝ) × ℝ) ∈ frontier (absRegion ℓ J α β) →
        (H.toHomeomorph p : (Fin n → ℝ) × ℝ) = p

end TopComb
