module

public import TopComb.Cech.OrbitCovering
public import TopComb.Cech.StarRefinement
public import TopComb.Cech.FixedPoints
public import TopComb.Cech.StarRegular
public import TopComb.Cech.LimitLemma
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Colimits

/-!
# Chapter III, Section 6: `G`-coverings and Čech theory

Bredon, *Introduction to Compact Transformation Groups*, pp. 133–139. Coverings are self-indexed
and bundled: `TopComb.Cech.GCovering G X` is an invariant open covering with
`U ∩ g U ≠ ∅ ⇒ g U = U` (a `G`-covering, p. 134), and `TopComb.Cech.Covering X` an ordinary open
covering. The nerve `K(𝒰)` has the nonempty members as vertices
(`TopComb.Cech.GCovering.nerve`); `K(𝒰|A)` and `K̄(𝒰|A)` are `nerveRel 𝒰 A` and
`nerveFull 𝒰 A`. `𝒱.Refines 𝒰` is refinement, `𝒱.IsRegular` regularity of the action on the
nerve, `𝒱.DimLE n` dimension at most `n`, and `TopComb.Cech.Finitistic X` is Swan's condition
(p. 133). Star refinements and star projections are `TopComb.Cech.GCovering.IsStarRefinement`
and `TopComb.Cech.GCovering.IsStarProjection` (p. 136); a star projection is a map on the vertices
of the nerve, the nonempty members.

`G` is a finite group acting on `X` by homeomorphisms (`ContinuousConstSMul G X`); a paracompact
space is a paracompact Hausdorff space (`ParacompactSpace X`, `T2Space X`). The coverings of
Theorem III.6.1 are built as in the book: the invariant refinement `⋂_g g 𝒰`, an averaged
partition of unity, the equivariant barycentric map to the nerve and the inverse images of the
open vertex stars of the second barycentric subdivision. The star property of this covering is
proved from the barycentric coordinates of the subdivision homeomorphisms, where the book quotes
Dugundji.

The covering `𝒰_G` of `X/G` (`X/G` is `MulAction.orbitRel.Quotient G X`) is indexed by the
orbits `𝒰/G` of vertices, with sets `U* = π(U)` (`TopComb.Cech.GCovering.orbitSet`); its nerve
`K(𝒰_G)` is `TopComb.Cech.GCovering.orbitNerve`, a complex on `𝒰/G`. The assignment
`{g U} ↦ U*` is then the identity of `𝒰/G`, and the isomorphism of Proposition III.6.2 is an
equality of complexes on `𝒰/G`. The book's `K(𝒰)/G` for a regular covering is the complex of
orbits of simplices; it is the quotient complex `AbstractSimplicialComplex.quotient` (faces: the
images of faces), together with the fact that faces with the same image form one orbit.

For Proposition III.6.5, `A^G` is `A ∩ X^G` and `L^G` for a subcomplex `L` of `K(𝒱)` is
`TopComb.Smith.fixedSubcomplex G L`, the faces of `L` whose vertices are fixed, on the vertex type
of `K(𝒱)` (`TopComb.Cech.mem_preFixedComplex_iff` relates it to the fixed complex on the fixed
vertices).

* Theorem III.6.1: `theorem_III_6_1`.
* Proposition III.6.2: `proposition_III_6_2`.
* Lemma III.6.3: `lemma_III_6_3_star` (star projections) and `lemma_III_6_3_equivariant`
  (equivariant star refinements).
* Lemma III.6.4: `lemma_III_6_4_inverse` (inverse limits) and `lemma_III_6_4_direct` (direct
  limits). A directed set is a preorder `D` with `IsDirected D (· ≤ ·)`; a system of abelian
  groups based on `D` is a functor `Dᵒᵖ ⥤ AddCommGrpCat` (inverse) or `D ⥤ AddCommGrpCat`
  (direct), the bonding map `f_{α,β}` for `α ≤ β` being the image of `α ≤ β`.
* Proposition III.6.5: `proposition_III_6_5`; the remark after it: `remark_III_6_5`.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex TopComb TopComb.Cech
open scoped Pointwise

namespace CompactTransformationGroups

universe u

section Regular

variable {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X]

/-- **Theorem III.6.1** (p. 135). Let `X` be a paracompact `G`-space, `G` finite. Then the locally
finite, regular `G`-coverings of `X` are cofinal in the set of all coverings of `X`. If `X` is also
finitistic, then the finite-dimensional, regular `G`-coverings of `X` are cofinal. -/
theorem theorem_III_6_1 :
    (∀ 𝒰 : Covering X, ∃ 𝒱 : GCovering G X,
      LocallyFinite (fun V : 𝒱.sets => (V : Set X)) ∧ 𝒱.IsRegular ∧ 𝒱.Refines 𝒰) ∧
    (Finitistic X → ∀ 𝒰 : Covering X, ∃ 𝒱 : GCovering G X,
      (∃ n : ℕ, 𝒱.DimLE n) ∧ 𝒱.IsRegular ∧ 𝒱.Refines 𝒰) := by
  refine ⟨fun 𝒰 => ?_, fun hX 𝒰 => ?_⟩
  · obtain ⟨𝒱, hreg, hlf, href, -⟩ := exists_regular_refinement (G := G) 𝒰
    exact ⟨𝒱, 𝒱.locallyFinite_vertex_iff.mp hlf, hreg, href⟩
  · obtain ⟨𝒱, hreg, -, href, hdim⟩ := exists_regular_refinement_of_finitistic (G := G) hX 𝒰
    exact ⟨𝒱, hdim, hreg, href⟩

end Regular

/-- **Proposition III.6.2** (p. 135). If `𝒰` is a regular `G`-covering of `X`, then the
assignment `{g U | g ∈ G} ↦ U* = G(U)/G` gives an isomorphism of simplicial complexes
`K(𝒰)/G ≅ K(𝒰_G)`: the images of the faces of `K(𝒰)` are the faces of `K(𝒰_G)`, and two faces
of `K(𝒰)` with the same image are translates of each other. -/
theorem proposition_III_6_2 {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    (𝒰 : GCovering G X) (h𝒰 : 𝒰.IsRegular) :
    𝒰.nerve.quotient G = 𝒰.orbitNerve ∧
      ∀ s ∈ 𝒰.nerve, ∀ t ∈ 𝒰.nerve,
        s.image (orbitQuotMk G) = t.image (orbitQuotMk G) → ∃ g : G, s.image (g • ·) = t :=
  ⟨GCovering.nerve_quotient_eq_orbitNerve,
    fun _ hs _ ht hst => GCovering.exists_smul_eq_of_image_eq h𝒰 hs ht hst⟩

/-- **Lemma III.6.3, first part** (p. 136). If `𝒱` is a star refinement of a covering `𝒰` with
star projection `p : 𝒱 → 𝒰`, then for any subset `A` of `X` the image under `p` of
`K̄(𝒱|A)` is contained in `K(𝒰|A)`. -/
theorem lemma_III_6_3_star {X : Type*} [TopologicalSpace X] (𝒰 𝒱 : Covering X)
    (p : 𝒱.Vertex → 𝒰.Vertex) (hp : GCovering.IsStarProjection 𝒱 𝒰 p) (A : Set X) :
    ∀ s ∈ 𝒱.nerveFull A, s.image p ∈ 𝒰.nerveRel A :=
  fun _ hs => hp.image_mem_nerveRel hs

section Regular

variable {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X]

/-- **Lemma III.6.3, second part** (p. 137). If `X` is a paracompact `G`-space and `𝒰` is a
`G`-covering, then there exists a `G`-covering `𝒱` which is a star refinement of `𝒰` and an
equivariant star projection `p : 𝒱 → 𝒰`. -/
theorem lemma_III_6_3_equivariant (𝒰 : GCovering G X) :
    ∃ (𝒱 : GCovering G X) (p : 𝒱.Vertex → 𝒰.Vertex), GCovering.IsStarRefinement 𝒱 𝒰 ∧
      GCovering.IsStarProjection 𝒱 𝒰 p ∧ ∀ (g : G) (V : 𝒱.Vertex), p (g • V) = g • p V := by
  obtain ⟨𝒱, p, -, -, hstar, hp, hpe⟩ := GCovering.exists_isStarRefinement (G := G) 𝒰
  exact ⟨𝒱, p, hstar, hp, hpe⟩

end Regular

section Limits

open CategoryTheory Limits Opposite

variable {D : Type u} [Preorder D] [IsDirected D (· ≤ ·)]

/-- **Lemma III.6.4** (p. 137). Let `D` be a directed set and let `{A_α, f_{α,β}}` and
`{B_α, g_{α,β}}` be inverse systems of abelian groups based on `D` (so that
`f_{α,β} : A_β → A_α` and `g_{α,β} : B_β → B_α` for `β > α`). Let `{θ_α : A_α → B_α}` be a
homomorphism of inverse systems (i.e., `g_{α,β} θ_β = θ_α f_{α,β}`). Assume that for each index
`α` there is an index `β > α` and a homomorphism `h_{α,β} : B_β → A_α` such that
`h_{α,β} θ_β = f_{α,β}` and `θ_α h_{α,β} = g_{α,β}`. Then the induced map
`θ : lim A_α → lim B_α` is an isomorphism. -/
theorem lemma_III_6_4_inverse {A B : Dᵒᵖ ⥤ AddCommGrpCat.{u}} (θ : A ⟶ B)
    (h : ∀ α, ∃ (β : D) (hαβ : α < β) (k : B.obj (op β) ⟶ A.obj (op α)),
      θ.app (op β) ≫ k = A.map (homOfLE hαβ.le).op ∧
        k ≫ θ.app (op α) = B.map (homOfLE hαβ.le).op) :
    IsIso (limMap θ) :=
  TopComb.Cech.isIso_limMap_of_approx θ fun α => by
    obtain ⟨β, hαβ, k, hk⟩ := h α
    exact ⟨β, hαβ.le, k, hk⟩

/-- **Lemma III.6.4**, direct limits (p. 137): the dual statement for direct limits of direct
systems (reverse all the arrows). Let `{θ_α : A_α → B_α}` be a homomorphism of direct systems of
abelian groups based on a directed set `D`, and assume that for each index `α` there is an index
`β > α` and a homomorphism `h_{α,β} : B_α → A_β` such that `h_{α,β} θ_α = f_{α,β}` and
`θ_β h_{α,β} = g_{α,β}`. Then the induced map `θ : lim→ A_α → lim→ B_α` is an isomorphism. -/
theorem lemma_III_6_4_direct {A B : D ⥤ AddCommGrpCat.{u}} (θ : A ⟶ B)
    (h : ∀ α, ∃ (β : D) (hαβ : α < β) (k : B.obj α ⟶ A.obj β),
      θ.app α ≫ k = A.map (homOfLE hαβ.le) ∧ k ≫ θ.app β = B.map (homOfLE hαβ.le)) :
    IsIso (colimMap θ) :=
  TopComb.Cech.isIso_colimMap_of_approx θ fun α => by
    obtain ⟨β, hαβ, k, hk⟩ := h α
    exact ⟨β, hαβ.le, k, hk⟩

end Limits

/-- **Proposition III.6.5** (p. 139). Let `𝒰` be a covering of the `G`-space `X` and let
`A ⊆ X` be a closed invariant subspace. Then there exists a `G`-covering `𝒱` refining `𝒰` such
that `K(𝒱|A^G) ⊆ K(𝒱|A)^G ⊆ K̄(𝒱|A^G)` and `K(𝒱|X^G) ⊆ K(𝒱)^G = K̄(𝒱|X^G)`. -/
theorem proposition_III_6_5 {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [TopologicalSpace X] [T2Space X] [ContinuousConstSMul G X] (𝒰 : Covering X) {A : Set X}
    (hA : IsClosed A) (_hAinv : ∀ g : G, g • A = A) :
    ∃ 𝒱 : GCovering G X, 𝒱.Refines 𝒰 ∧
      𝒱.nerveRel (A ∩ MulAction.fixedPoints G X) ≤ Smith.fixedSubcomplex G (𝒱.nerveRel A) ∧
      Smith.fixedSubcomplex G (𝒱.nerveRel A) ≤ 𝒱.nerveFull (A ∩ MulAction.fixedPoints G X) ∧
      𝒱.nerveRel (MulAction.fixedPoints G X) ≤
        Smith.fixedSubcomplex G 𝒱.nerve.toPreAbstractSimplicialComplex ∧
      Smith.fixedSubcomplex G 𝒱.nerve.toPreAbstractSimplicialComplex =
        𝒱.nerveFull (MulAction.fixedPoints G X) := by
  obtain ⟨𝒱, h𝒱, h₁, h₂, h₃, h₄, -⟩ := GCovering.exists_refines_fixedPoints (G := G) 𝒰 hA
  exact ⟨𝒱, h𝒱, h₁, h₂, h₃, h₄⟩

/-- **Remark after Proposition III.6.5** (p. 139). In the situation of 6.5,
`K̄(𝒱|A)^G = K̄(𝒱|A^G)`: this holds for every `G`-covering `𝒱` with `K(𝒱|A)^G ⊆ K̄(𝒱|A^G)`. -/
theorem remark_III_6_5 {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    (𝒱 : GCovering G X) {A : Set X}
    (h : Smith.fixedSubcomplex G (𝒱.nerveRel A) ≤ 𝒱.nerveFull (A ∩ MulAction.fixedPoints G X)) :
    Smith.fixedSubcomplex G (𝒱.nerveFull A) = 𝒱.nerveFull (A ∩ MulAction.fixedPoints G X) :=
  (GCovering.fixedMeets_of_fixedSubcomplex_le h).fixedSubcomplex_nerveFull_eq

end CompactTransformationGroups
