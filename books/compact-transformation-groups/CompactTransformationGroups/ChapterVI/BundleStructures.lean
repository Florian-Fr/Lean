module

public import CompactTransformationGroups.Basic
public import TopComb.TransformationGroups.OrthogonalBundleStructures

/-!
# Orthogonal bundle structures on `X × ℝᴺ`: Proposition VI.11.1 and Exercise VI.14

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Proposition VI.11.1 (p. 359) and Exercise VI.14 (p. 368).

Encodings. `Map(G, e; O(N), I)` is `TopComb.BasedOrthogonalMaps G N`, the maps `θ : G → O(N)` with
`θ(1) = 1` in the compact-open topology, with the action `(g θ)(h) = θ(h g) θ(g)⁻¹`; `O(N)` is
`Matrix.orthogonalGroup (Fin N) ℝ`, acting on `ℝᴺ = EuclideanSpace ℝ (Fin N)`. An orthogonal
`G`-vector bundle structure on `X × ℝᴺ` over `X` is a `TopComb.OrthogonalBundleStructure G X N`: a
continuous action of `G` on `X × ℝᴺ` by which `g` maps `{x} × ℝᴺ` orthogonally to `{g x} × ℝᴺ`; it
makes the product bundle an equivariant vector bundle
(`TopComb.OrthogonalBundleStructure.toEquivariantVectorBundle`). Two such structures are
orthogonally equivalent over `X` (`TopComb.OrthogonalBundleStructure.Equivalent`) if an equivariant
homeomorphism maps every fibre `{x} × ℝᴺ` to itself orthogonally.

* Proposition VI.11.1: `proposition_VI_11_1`, with the naturality `proposition_VI_11_1_natural`.
* Exercise VI.14: `exercise_VI_14`.
-/

@[expose] public section

open Matrix TopComb

namespace CompactTransformationGroups

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {N : ℕ}

/-- **Proposition VI.11.1** (p. 359). For a `G`-space `X`, the orthogonal `G`-vector bundle
structures on `X × ℝᴺ` over `X` correspond one-one to the equivariant maps
`θ : X → Map(G, e; O(N), I)`, where the action of `G` on `X × ℝᴺ` corresponding to `θ` is given by
`g (x, v) = (g x, θ(x)(g) v)`. -/
theorem proposition_VI_11_1 :
    (∀ θ : C(X, BasedOrthogonalMaps G N), (∀ (g : G) x, θ (g • x) = g • θ x) →
      ∃! s : OrthogonalBundleStructure G X N, ∀ g x v, s.act g (x, v) = (g • x, θ x g • v)) ∧
    ∀ s : OrthogonalBundleStructure G X N,
      ∃! θ : C(X, BasedOrthogonalMaps G N), (∀ (g : G) x, θ (g • x) = g • θ x) ∧
        ∀ g x v, s.act g (x, v) = (g • x, θ x g • v) := by
  refine ⟨fun θ hθ => ⟨.ofMap θ hθ, fun _ _ _ => rfl, fun s hs =>
    OrthogonalBundleStructure.ext (funext fun g => funext fun p => hs g p.1 p.2)⟩, fun s => ?_⟩
  obtain ⟨θ, rfl⟩ := OrthogonalBundleStructure.equivMaps.surjective s
  exact ⟨θ.1, ⟨θ.2, fun _ _ _ => rfl⟩, fun θ' h => congrArg Subtype.val
    (OrthogonalBundleStructure.equivMaps.injective (a₁ := ⟨θ', h.1⟩)
      (OrthogonalBundleStructure.ext (funext fun g => funext fun p => (h.2 g p.1 p.2).symm)))⟩

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] in
/-- **Proposition VI.11.1, naturality** (p. 359). If the structure `s` on `X × ℝᴺ` corresponds to
`θ`, then for an equivariant map `f : Y → X` the pull-back of `s` to `Y × ℝᴺ` corresponds to
`θ ∘ f`. -/
theorem proposition_VI_11_1_natural {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] {θ : C(X, BasedOrthogonalMaps G N)}
    {s : OrthogonalBundleStructure G X N} (hs : ∀ g x v, s.act g (x, v) = (g • x, θ x g • v))
    (f : C(Y, X)) (hf : ∀ (g : G) y, f (g • y) = g • f y) (g : G) (y : Y)
    (v : EuclideanSpace ℝ (Fin N)) :
    (s.pullback f hf).act g (y, v) = (g • y, θ.comp f y g • v) :=
  Prod.ext rfl (show (s.act g (f y, v)).2 = θ (f y) g • v from congrArg Prod.snd (hs g (f y) v))

/-- **Exercise VI.14** (p. 368). Let `θ` and `θ'` be the equivariant maps `X → Map(G, e; O(N), I)`
corresponding to two orthogonal `G`-bundle structures on `X × ℝᴺ` over `X`. These `G`-bundles are
orthogonally equivalent over `X` if and only if there is a map `φ : X → O(N)` such that
`θ'(x)(g) = φ(g x) θ(x)(g) φ(x)⁻¹` for all `x ∈ X` and `g ∈ G`. -/
theorem exercise_VI_14 {θ θ' : C(X, BasedOrthogonalMaps G N)}
    (hθ : ∀ (g : G) x, θ (g • x) = g • θ x) (hθ' : ∀ (g : G) x, θ' (g • x) = g • θ' x)
    {s s' : OrthogonalBundleStructure G X N} (hs : ∀ g x v, s.act g (x, v) = (g • x, θ x g • v))
    (hs' : ∀ g x v, s'.act g (x, v) = (g • x, θ' x g • v)) :
    s.Equivalent s' ↔
      ∃ φ : C(X, orthogonalGroup (Fin N) ℝ), ∀ x g, θ' x g = φ (g • x) * θ x g * (φ x)⁻¹ := by
  obtain rfl : s = .ofMap θ hθ :=
    OrthogonalBundleStructure.ext (funext fun g => funext fun p => hs g p.1 p.2)
  obtain rfl : s' = .ofMap θ' hθ' :=
    OrthogonalBundleStructure.ext (funext fun g => funext fun p => hs' g p.1 p.2)
  exact OrthogonalBundleStructure.equivalent_ofMap_iff hθ hθ'

end CompactTransformationGroups
