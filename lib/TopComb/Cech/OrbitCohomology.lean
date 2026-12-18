module

public import TopComb.Cech.Cohomology
public import TopComb.Cech.OrbitCovering
public import TopComb.Cech.StarFixed
public import TopComb.Cech.LimitLemma
public import TopComb.Smith.Cochains

@[expose] public section

/-!
# Čech cohomology of orbit spaces

Bredon, *Introduction to Compact Transformation Groups*, Section III.6, Proposition III.6.2
(p. 135) and Theorem III.6.7 (p. 140). Let `X* = X/G` be the orbit space
(`MulAction.orbitRel.Quotient G X`) and `π : X → X*` the orbit map.

* `Cech.GCovering.mem_preQuotient_nerveRel_iff`: the relative form of Proposition III.6.2, for
  every `G`-covering: the faces of `K(𝒰|S)/G` are the sets of orbits of vertices whose sets
  `U* = π(U)` have a common point in `π(S)`.
* `Cech.GCovering.orbitCovering 𝒰`: the covering `𝒰* = {π(U)}` of `X*`, self-indexed, for `G`
  acting by homeomorphisms; it is monotone in `𝒰` and cofinal (`Cech.final_orbitCoveringFunctor`:
  the members of `(π⁻¹𝒲)*` are members of `𝒲`). `Cech.GCovering.orbitNerveCohomologyIso`:
  Proposition III.6.2 in cohomology, `Hⁿ(K(𝒰*), K(𝒰*|π(S))) ≅ Hⁿ(K(𝒰)/G, K(𝒰|S)/G)` for every
  `G`-covering, by `{gU} ↦ π(U)` and a section, inverse up to contiguity.
* `Cech.GCovering.IsOrbitProjection`: a vertex map `φ` from the orbits of vertices of `K(𝒰)`
  to the vertices of the nerve of a covering `𝒲` of `X*` with `π(U) ⊆ φ(U)`; such maps are
  simplicial maps of pairs `(K(𝒰)/G, K(𝒰|S)/G) → (K(𝒲), K(𝒲|π(S)))`, and any two are
  contiguous.
* `Cech.GCovering.IsProjection.quotientCohomologyMap`: the map
  `Hⁿ(K(𝒰)/G, L'/G) → Hⁿ(K(𝒱)/G, L/G)` of an equivariant refinement projection `p : 𝒱 → 𝒰`
  with `p(L) ⊆ L'`; it does not depend on `p` when `L` and `L'` are compatible with all
  equivariant projections, and it is functorial.
* `Cech.quotientDiagram G X L hL M n`: the diagram `𝒰 ↦ Hⁿ(K(𝒰)/G, L(𝒰)/G; M)` over the
  `G`-coverings, for a family `L` of subcomplexes compatible with equivariant projections;
  `Cech.orbitCohomologyDiagram G X S M n` for `L(𝒰) = K(𝒰|S)` and
  `Cech.orbitFixedCohomologyDiagram G X A M n` for `L(𝒰) = K(𝒰|A) ∪ K(𝒰)^G`
  (`Smith.fixedSupSubcomplex`), the pairs of Theorem III.6.7 in the form of (3.10);
  `Cech.orbitFixedInclusion`, the inclusions of pairs `K(𝒰|A ∪ X^G) ⊆ K(𝒰|A) ∪ K(𝒰)^G`.
* `Cech.orbitCohomologyIso`: `lim→ Hⁿ(K(𝒰)/G, K(𝒰|S)/G; M) ≅ Ȟⁿ(X*, π(S); M)` for any `S`,
  any `R` and `M`, with `G` acting by homeomorphisms.
* `Cech.orbitFixedCohomologyIso`: **Theorem III.6.7** in cohomology,
  `lim→ Hⁿ(K(𝒰)/G, (K(𝒰|A) ∪ K(𝒰)^G)/G; M) ≅ Ȟⁿ(X*, A* ∪ X^G; M)` for a paracompact Hausdorff
  `G`-space, `G` finite, with its compatibility with the maps from the nerves
  (`Cech.ι_orbitFixedCohomologyIso_hom`), and its restriction to a cofinal set of
  `G`-coverings, for instance the regular ones (`Cech.orbitFixedCohomologyIsoOfIsCofinal`).
* `Cech.orbitFixedCohomologyMap`: the map of an equivariant map `f : (X, A) → (Y, B)` on the
  limits of Theorem III.6.7, induced by the projections `f⁻¹𝒰 → 𝒰` along `f`;
  `Cech.orbitFixedCohomologyMap_comp_orbitFixedCohomologyIso_hom`: the isomorphisms of Theorem
  III.6.7 carry it to the map of `f* : X* → Y*` on Čech cohomology.

The coefficients are `M : ModuleCat.{max u v} R` for `X : Type u`, as for `Cech.cohomology`.
-/

noncomputable section

open Set Finset CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Pointwise

namespace TopComb.Cech

universe u v

namespace GCovering

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]

section Faces

variable {𝒰 : GCovering G X}

/-- A point of `π(U)` lies in a translate of `U`. -/
theorem exists_vertex_of_mem_orbitSet {o : MulAction.orbitRel.Quotient G 𝒰.Vertex} {x : X}
    (hx : Quotient.mk (MulAction.orbitRel G X) x ∈ 𝒰.orbitSet o) :
    ∃ V : 𝒰.Vertex, x ∈ V.val ∧ Quotient.mk _ V = o := by
  induction o using Quotient.inductionOn with
  | h W =>
    obtain ⟨y, hyW, hy⟩ := hx
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hy.symm)
    exact ⟨g • W, ⟨y, hyW, hg⟩,
      Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit W g))⟩

/-- **The faces of `K(𝒰|S)/G`** (relative form of Proposition III.6.2, Bredon, p. 135, for
every `G`-covering): a set of orbits of vertices is the image of a face of `K(𝒰|S)` if and only
if it is nonempty and the sets `U* = π(U)` have a common point `π(x)` with `x ∈ S`. -/
theorem mem_preQuotient_nerveRel_iff {S : Set X}
    {t : Finset (MulAction.orbitRel.Quotient G 𝒰.Vertex)} :
    t ∈ Smith.preQuotient G (𝒰.nerveRel S) ↔
      t.Nonempty ∧ ∃ x ∈ S, ∀ o ∈ t, Quotient.mk (MulAction.orbitRel G X) x ∈ 𝒰.orbitSet o := by
  classical
  constructor
  · rintro ⟨σ, ⟨hσ, x, hx, hxS⟩, hσt⟩
    refine ⟨Finset.coe_nonempty.mp (hσt ▸ (Finset.coe_nonempty.mpr hσ).image _), x, hxS,
      fun o ho => ?_⟩
    obtain ⟨V, hV, rfl⟩ : o ∈ Quotient.mk _ '' (σ : Set 𝒰.Vertex) := hσt ▸ ho
    exact ⟨x, mem_iInter₂.mp hx V hV, rfl⟩
  · rintro ⟨ht, x, hxS, hx⟩
    have : Nonempty 𝒰.Vertex :=
      let ⟨U, hU, hxU⟩ := 𝒰.exists_mem x
      ⟨⟨U, hU, x, hxU⟩⟩
    choose! f hfx hfo using fun o (ho : o ∈ t) => exists_vertex_of_mem_orbitSet (hx o ho)
    refine ⟨t.image f, ⟨Finset.image_nonempty.mpr ht, x, mem_iInter₂.mpr fun V hV => ?_, hxS⟩,
      ?_⟩
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hV
      exact hfx o ho
    · ext o
      simp only [Finset.coe_image, mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨o', ho', rfl⟩, rfl⟩
        rw [hfo o' ho']
        exact ho'
      · intro ho
        exact ⟨f o, ⟨o, ho, rfl⟩, hfo o ho⟩

/-- **The faces of `K(𝒰)/G`** (Proposition III.6.2, Bredon, p. 135, for every `G`-covering):
the nonempty sets of orbits of vertices whose sets `U* = π(U)` have a common point. -/
theorem mem_quotient_nerve_iff {t : Finset (MulAction.orbitRel.Quotient G 𝒰.Vertex)} :
    t ∈ 𝒰.nerve.quotient G ↔
      t.Nonempty ∧ ∃ x : X, ∀ o ∈ t, Quotient.mk (MulAction.orbitRel G X) x ∈ 𝒰.orbitSet o := by
  have h : t ∈ 𝒰.nerve.quotient G ↔ t ∈ Smith.preQuotient G (𝒰.nerveRel univ) := by
    refine exists_congr fun σ => and_congr_left fun _ => ?_
    exact ⟨fun hσ => ⟨hσ.1, hσ.2.mono fun x hx => ⟨hx, mem_univ x⟩⟩,
      fun hσ => 𝒰.nerveRel_le univ hσ⟩
  rw [h, mem_preQuotient_nerveRel_iff]
  simp only [mem_univ, true_and]

end Faces

section OrbitCovering

variable [ContinuousConstSMul G X]

variable (𝒰 : GCovering G X)

/-- **The covering `𝒰* = {π(U)}` of the orbit space** (Bredon, p. 135), self-indexed: the set of
the sets `π(U)`, `U ∈ 𝒰`. -/
def orbitCovering : Covering (MulAction.orbitRel.Quotient G X) :=
  ofSets (range 𝒰.orbitSet) (by rintro _ ⟨o, rfl⟩; exact 𝒰.isOpen_orbitSet o)
    (by rw [sUnion_range]; exact 𝒰.iUnion_orbitSet)

/-- The vertex `π(U)` of the nerve of `𝒰*` of an orbit of vertices of `K(𝒰)`. -/
def orbitVertex (o : MulAction.orbitRel.Quotient G 𝒰.Vertex) : 𝒰.orbitCovering.Vertex :=
  ⟨𝒰.orbitSet o, mem_range_self o, orbitSet_nonempty o⟩

/-- A chosen orbit of vertices of `K(𝒰)` over a vertex of the nerve of `𝒰*`. -/
def orbitSection (W : 𝒰.orbitCovering.Vertex) : MulAction.orbitRel.Quotient G 𝒰.Vertex :=
  Classical.choose (W.mem : W.val ∈ range 𝒰.orbitSet)

variable {𝒰}

@[simp]
theorem orbitVertex_val (o : MulAction.orbitRel.Quotient G 𝒰.Vertex) :
    (𝒰.orbitVertex o).val = 𝒰.orbitSet o :=
  rfl

theorem orbitSet_orbitSection (W : 𝒰.orbitCovering.Vertex) :
    𝒰.orbitSet (𝒰.orbitSection W) = W.val :=
  Classical.choose_spec (W.mem : W.val ∈ range 𝒰.orbitSet)

theorem orbitVertex_orbitSection (W : 𝒰.orbitCovering.Vertex) :
    𝒰.orbitVertex (𝒰.orbitSection W) = W :=
  Vertex.ext (orbitSet_orbitSection W)

/-- `𝒰 ↦ 𝒰*` is monotone: a refinement of `𝒰` gives a refinement of `𝒰*`. -/
theorem orbitCovering_mono : Monotone (orbitCovering : GCovering G X → _) := by
  rintro 𝒰 𝒱 h _ ⟨o, rfl⟩
  induction o using Quotient.inductionOn with
  | h V =>
    obtain ⟨U, hU, hVU⟩ := h V.val V.mem
    exact ⟨_, mem_range_self (Quotient.mk _ (⟨U, hU, V.nonempty.mono hVU⟩ : 𝒰.Vertex)),
      image_mono hVU⟩

/-- For a covering `𝒲` of `X*`, `(π⁻¹𝒲)*` refines `𝒲` (its members are members of `𝒲`). -/
theorem orbitCovering_orbitComap_refines (𝒲 : Covering (MulAction.orbitRel.Quotient G X)) :
    (orbitComap (G := G) 𝒲).orbitCovering.Refines 𝒲 := by
  intro W hW
  have hW' : W ∈ range (orbitComap (G := G) 𝒲).orbitSet := hW
  rw [range_orbitSet_orbitComap] at hW'
  exact ⟨W, hW'.1, subset_rfl⟩

end OrbitCovering

section OrbitProjection

variable {𝒰 : GCovering G X} {𝒲 : Covering (MulAction.orbitRel.Quotient G X)}
  {φ ψ : MulAction.orbitRel.Quotient G 𝒰.Vertex → 𝒲.Vertex}

variable (𝒰 𝒲) in
/-- **Orbit projections**: a vertex map `φ` from the orbits of vertices of `K(𝒰)` to the
vertices of the nerve of a covering `𝒲` of `X*` with `π(U) ⊆ φ({gU})`. -/
def IsOrbitProjection (φ : MulAction.orbitRel.Quotient G 𝒰.Vertex → 𝒲.Vertex) : Prop :=
  ∀ o, 𝒰.orbitSet o ⊆ (φ o).val

/-- `o ↦ π(U)` is an orbit projection to `𝒰*`. -/
theorem isOrbitProjection_orbitVertex [ContinuousConstSMul G X] (𝒰 : GCovering G X) :
    IsOrbitProjection 𝒰 𝒰.orbitCovering 𝒰.orbitVertex :=
  fun _ => subset_rfl

/-- **Two orbit projections are contiguous on pairs**: `φ(t) ∪ ψ(t)` is a face of
`K(𝒲|π(S))` for every face `t` of `K(𝒰|S)/G`. -/
theorem IsOrbitProjection.union_image_mem_nerveRel (hφ : IsOrbitProjection 𝒰 𝒲 φ)
    (hψ : IsOrbitProjection 𝒰 𝒲 ψ) {S : Set X}
    {t : Finset (MulAction.orbitRel.Quotient G 𝒰.Vertex)}
    (ht : t ∈ Smith.preQuotient G (𝒰.nerveRel S)) :
    t.image φ ∪ t.image ψ ∈ 𝒲.nerveRel (Quotient.mk (MulAction.orbitRel G X) '' S) := by
  obtain ⟨hne, x, hxS, hx⟩ := mem_preQuotient_nerveRel_iff.mp ht
  refine ⟨(Finset.image_nonempty.mpr hne).mono Finset.subset_union_left, Quotient.mk _ x,
    mem_iInter₂.mpr fun W hW => ?_, x, hxS, rfl⟩
  rcases Finset.mem_union.mp hW with h | h
  · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp h
    exact hφ o (hx o ho)
  · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp h
    exact hψ o (hx o ho)

/-- **Two orbit projections are contiguous** as maps `K(𝒰)/G → K(𝒲)`. -/
theorem IsOrbitProjection.union_image_mem_nerve (hφ : IsOrbitProjection 𝒰 𝒲 φ)
    (hψ : IsOrbitProjection 𝒰 𝒲 ψ) {t : Finset (MulAction.orbitRel.Quotient G 𝒰.Vertex)}
    (ht : t ∈ 𝒰.nerve.quotient G) : t.image φ ∪ t.image ψ ∈ 𝒲.nerve := by
  obtain ⟨hne, x, hx⟩ := mem_quotient_nerve_iff.mp ht
  have h := hφ.union_image_mem_nerveRel hψ (S := univ)
    (mem_preQuotient_nerveRel_iff.mpr ⟨hne, x, mem_univ x, hx⟩)
  exact 𝒲.nerveRel_le _ h

/-- An orbit projection maps `K(𝒰|S)/G` into `K(𝒲|π(S))`. -/
theorem IsOrbitProjection.image_mem_nerveRel (hφ : IsOrbitProjection 𝒰 𝒲 φ) {S : Set X}
    {t : Finset (MulAction.orbitRel.Quotient G 𝒰.Vertex)}
    (ht : t ∈ Smith.preQuotient G (𝒰.nerveRel S)) :
    t.image φ ∈ 𝒲.nerveRel (Quotient.mk (MulAction.orbitRel G X) '' S) := by
  simpa only [Finset.union_self] using hφ.union_image_mem_nerveRel hφ ht

/-- **The simplicial map `K(𝒰)/G → K(𝒲)`** of an orbit projection. -/
def IsOrbitProjection.simplicialMap (hφ : IsOrbitProjection 𝒰 𝒲 φ) :
    SimplicialMap (𝒰.nerve.quotient G).toPreAbstractSimplicialComplex
      𝒲.nerve.toPreAbstractSimplicialComplex :=
  ⟨φ, fun _ ht => by
    have h := hφ.union_image_mem_nerve hφ ht
    rw [Finset.union_self] at h
    exact h⟩

@[simp]
theorem IsOrbitProjection.coe_simplicialMap (hφ : IsOrbitProjection 𝒰 𝒲 φ) :
    ⇑hφ.simplicialMap = φ :=
  rfl

/-- **Any two orbit projections are contiguous** as maps `K(𝒰)/G → K(𝒲)`. -/
theorem IsOrbitProjection.areContiguous (hφ : IsOrbitProjection 𝒰 𝒲 φ)
    (hψ : IsOrbitProjection 𝒰 𝒲 ψ) : AreContiguous hφ.simplicialMap hψ.simplicialMap :=
  fun _ ht => hφ.union_image_mem_nerve hψ ht

variable {R : Type v} [CommRing R]

variable (S : Set X) (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The cohomology map of an orbit projection**:
`φ^* : Hⁿ(K(𝒲), K(𝒲|π(S)); M) → Hⁿ(K(𝒰)/G, K(𝒰|S)/G; M)`. -/
def IsOrbitProjection.cohomologyMap (hφ : IsOrbitProjection 𝒰 𝒲 φ) :
    Smith.relCohomology 𝒲.nerve (𝒲.subnerve .rel (Quotient.mk (MulAction.orbitRel G X) '' S))
        R M n ⟶
      Smith.relCohomology (𝒰.nerve.quotient G) (Smith.preQuotient G (𝒰.subnerve .rel S)) R M n :=
  Smith.cohomologyMap (Smith.relChainComplexMap R hφ.simplicialMap
    fun _ ht => hφ.image_mem_nerveRel ht) M n

/-- **The cohomology map does not depend on the orbit projection**: any two are contiguous on
the pairs. -/
theorem IsOrbitProjection.cohomologyMap_eq (hφ : IsOrbitProjection 𝒰 𝒲 φ)
    (hψ : IsOrbitProjection 𝒰 𝒲 ψ) : hφ.cohomologyMap S M n = hψ.cohomologyMap S M n :=
  Smith.cohomologyMap_eq_of_areContiguous (f := hψ.simplicialMap) (g := hφ.simplicialMap)
    (L := Smith.preQuotient G (𝒰.nerveRel S))
    (L' := 𝒲.nerveRel (Quotient.mk (MulAction.orbitRel G X) '' S))
    (fun _ ht => hψ.union_image_mem_nerveRel hφ ht) (hψ.areContiguous hφ) M n

/-- A refinement projection after an orbit projection is an orbit projection. -/
theorem IsProjection.comp_isOrbitProjection {𝒲' : Covering (MulAction.orbitRel.Quotient G X)}
    {q : 𝒲'.Vertex → 𝒲.Vertex} (hq : IsProjection 𝒲' 𝒲 q)
    {φ : MulAction.orbitRel.Quotient G 𝒰.Vertex → 𝒲'.Vertex} (hφ : IsOrbitProjection 𝒰 𝒲' φ) :
    IsOrbitProjection 𝒰 𝒲 (q ∘ φ) :=
  fun o => (hφ o).trans (hq (φ o))

/-- **Composites with refinement projections**: `q^* ≫ φ^* = (q ∘ φ)^*`. -/
theorem IsProjection.cohomologyMap_comp_isOrbitProjection
    {𝒲' : Covering (MulAction.orbitRel.Quotient G X)} {q : 𝒲'.Vertex → 𝒲.Vertex}
    (hq : IsProjection 𝒲' 𝒲 q) {φ : MulAction.orbitRel.Quotient G 𝒰.Vertex → 𝒲'.Vertex}
    (hφ : IsOrbitProjection 𝒰 𝒲' φ) :
    hq.cohomologyMap .rel (Quotient.mk (MulAction.orbitRel G X) '' S) M n ≫
        hφ.cohomologyMap S M n =
      (hq.comp_isOrbitProjection hφ).cohomologyMap S M n :=
  cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _ (fun _ => rfl) M n

/-- An orbit projection after the map of orbits of an equivariant refinement projection is an
orbit projection. -/
theorem IsOrbitProjection.comp_quotientOrbitMap {𝒱 : GCovering G X} {p : 𝒱.Vertex → 𝒰.Vertex}
    (hφ : IsOrbitProjection 𝒰 𝒲 φ) (hp : IsProjection 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V) :
    IsOrbitProjection 𝒱 𝒲 (φ ∘ Smith.quotientOrbitMap hp.simplicialMap hpe) := by
  intro o
  induction o using Quotient.inductionOn with
  | h V => exact (image_mono (hp V)).trans (hφ (Quotient.mk _ (p V)))

end OrbitProjection

section QuotientMap

variable {𝒲 𝒱 𝒰 : GCovering G X} {p q : 𝒱.Vertex → 𝒰.Vertex} {R : Type v} [CommRing R]
  {L : PreAbstractSimplicialComplex 𝒱.Vertex} {L' : PreAbstractSimplicialComplex 𝒰.Vertex}

/-- **The map of an equivariant refinement projection on the orbit complexes**: for an
equivariant projection `p : 𝒱 → 𝒰` with `p(L) ⊆ L'`, the map
`p̄^* : Hⁿ(K(𝒰)/G, L'/G; M) → Hⁿ(K(𝒱)/G, L/G; M)` of `p̄ : K(𝒱)/G → K(𝒰)/G` (Bredon, p. 141). -/
def IsProjection.quotientCohomologyMap (hp : IsProjection 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V)
    (hL : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ L → s.image p ∈ L') (M : ModuleCat.{max u v} R)
    (n : ℕ) :
    Smith.relCohomology (𝒰.nerve.quotient G) (Smith.preQuotient G L') R M n ⟶
      Smith.relCohomology (𝒱.nerve.quotient G) (Smith.preQuotient G L) R M n :=
  Smith.cohomologyMap (Smith.relChainComplexMap R
    (Smith.quotientSimplicialMap hp.simplicialMap hpe)
    (Smith.quotientSimplicialMap_mapsTo hp.simplicialMap hpe hL)) M n

variable (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The map on the orbit complexes does not depend on the projection** (Bredon, p. 141):
equivariant projections `p, q` with `p(s) ∪ q(s)` a face of `L'` for every face `s` of `L` are
contiguous, and so are the maps of the orbit complexes. -/
theorem IsProjection.quotientCohomologyMap_eq (hp : IsProjection 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V)
    (hLp : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ L → s.image p ∈ L') (hq : IsProjection 𝒱 𝒰 q)
    (hqe : ∀ (g : G) V, q (g • V) = g • q V)
    (hLq : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ L → s.image q ∈ L')
    (hL : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ L → s.image p ∪ s.image q ∈ L') :
    hp.quotientCohomologyMap hpe hLp M n = hq.quotientCohomologyMap hqe hLq M n :=
  Smith.quotientCohomologyMap_eq_of_areContiguous (f := hq.simplicialMap)
    (g := hp.simplicialMap) hqe hpe (hq.areContiguous hp)
    (fun _ hs => by rw [Finset.union_comm]; exact hL hs) M n

/-- **Functoriality**: the map of a composite of equivariant projections is the composite of
the maps. -/
theorem IsProjection.quotientCohomologyMap_comp {r : 𝒰.Vertex → 𝒲.Vertex}
    {L'' : PreAbstractSimplicialComplex 𝒲.Vertex} (hr : IsProjection 𝒰 𝒲 r)
    (hre : ∀ (g : G) U, r (g • U) = g • r U)
    (hLr : ∀ ⦃s : Finset 𝒰.Vertex⦄, s ∈ L' → s.image r ∈ L'') (hp : IsProjection 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V)
    (hLp : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ L → s.image p ∈ L')
    (hLrp : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ L → s.image (r ∘ p) ∈ L'') :
    (hr.comp hp).quotientCohomologyMap (comp_equivariant hre hpe) hLrp M n =
      hr.quotientCohomologyMap hre hLr M n ≫ hp.quotientCohomologyMap hpe hLp M n :=
  (cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _
    (fun o => by induction o using Quotient.inductionOn; rfl) M n).symm

/-- The identity projection induces the identity. -/
theorem quotientCohomologyMap_isProjection_id (𝒰 : GCovering G X)
    {L : PreAbstractSimplicialComplex 𝒰.Vertex}
    (hL : ∀ ⦃s : Finset 𝒰.Vertex⦄, s ∈ L → s.image id ∈ L) :
    (isProjection_id 𝒰).quotientCohomologyMap (fun _ _ => rfl) hL M n = 𝟙 _ :=
  cohomologyMap_relChainComplexMap_id _ _
    (fun o => by induction o using Quotient.inductionOn; rfl) M n

/-- **Composites with the maps of orbits**: `φ^* ≫ p̄^* = (φ ∘ p̄)^*` for an orbit projection
`φ` and an equivariant refinement projection `p`. -/
theorem IsOrbitProjection.cohomologyMap_comp_quotientCohomologyMap [ContinuousConstSMul G X]
    {𝒲 : Covering (MulAction.orbitRel.Quotient G X)}
    {φ : MulAction.orbitRel.Quotient G 𝒰.Vertex → 𝒲.Vertex} (hφ : IsOrbitProjection 𝒰 𝒲 φ)
    (hp : IsProjection 𝒱 𝒰 p) (hpe : ∀ (g : G) V, p (g • V) = g • p V) (S : Set X)
    (hL : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ 𝒱.subnerve .rel S → s.image p ∈ 𝒰.subnerve .rel S) :
    hφ.cohomologyMap S M n ≫ hp.quotientCohomologyMap hpe hL M n =
      (hφ.comp_quotientOrbitMap hp hpe).cohomologyMap S M n :=
  cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _ (fun _ => rfl) M n

end QuotientMap

section Compatible

variable (G X) in
/-- **Families of subcomplexes compatible with equivariant projections**: `L(𝒰) ⊆ K(𝒰)` for
every `G`-covering `𝒰`, such that for any two equivariant refinement projections `p, q : 𝒱 → 𝒰`
and every face `s` of `L(𝒱)`, `p(s) ∪ q(s)` is a face of `L(𝒰)`. -/
def ProjectionCompatible (L : ∀ 𝒰 : GCovering G X, PreAbstractSimplicialComplex 𝒰.Vertex) :
    Prop :=
  ∀ ⦃𝒱 𝒰 : GCovering G X⦄ ⦃p q : 𝒱.Vertex → 𝒰.Vertex⦄, IsProjection 𝒱 𝒰 p →
    IsProjection 𝒱 𝒰 q → (∀ (g : G) V, p (g • V) = g • p V) →
    (∀ (g : G) V, q (g • V) = g • q V) →
    ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ L 𝒱 → s.image p ∪ s.image q ∈ L 𝒰

variable {L : ∀ 𝒰 : GCovering G X, PreAbstractSimplicialComplex 𝒰.Vertex}

/-- An equivariant projection maps `L(𝒱)` into `L(𝒰)`. -/
theorem ProjectionCompatible.image_mem (hL : ProjectionCompatible G X L) {𝒱 𝒰 : GCovering G X}
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsProjection 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V) ⦃s : Finset 𝒱.Vertex⦄ (hs : s ∈ L 𝒱) :
    s.image p ∈ L 𝒰 := by
  have h := hL hp hp hpe hpe hs
  rwa [Finset.union_self] at h

/-- The subcomplexes `K(𝒰|S)` are compatible with projections. -/
theorem projectionCompatible_subnerve (S : Set X) :
    ProjectionCompatible G X fun 𝒰 => 𝒰.subnerve .rel S :=
  fun _ _ _ _ hp hq _ _ _ hs => hp.union_image_mem_nerveRel hq hs

/-- The subcomplexes `K(𝒰|A) ∪ K(𝒰)^G` are compatible with equivariant projections: an
equivariant map sends fixed vertices to fixed vertices. -/
theorem projectionCompatible_fixedSup (A : Set X) :
    ProjectionCompatible G X fun 𝒰 =>
      Smith.fixedSupSubcomplex G 𝒰.nerve (𝒰.subnerve .rel A) := by
  rintro 𝒱 𝒰 p q hp hq hpe hqe s (⟨hs, hfix⟩ | hs)
  · refine Or.inl ⟨hp.union_image_mem_nerve hq hs, fun V hV g => ?_⟩
    rcases Finset.mem_union.mp hV with h | h
    · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp h
      rw [← hpe, hfix W hW g]
    · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp h
      rw [← hqe, hfix W hW g]
  · exact Or.inr (hp.union_image_mem_nerveRel hq hs)

/-- `K(𝒰|A ∪ X^G) ⊆ K(𝒰|A) ∪ K(𝒰)^G` for every `G`-covering: a face meeting `X^G` has
fixed vertices. -/
theorem nerveRel_union_fixedPoints_le (𝒰 : GCovering G X) (A : Set X) :
    𝒰.nerveRel (A ∪ MulAction.fixedPoints G X) ≤
      Smith.fixedSupSubcomplex G 𝒰.nerve (𝒰.nerveRel A) := by
  rintro s ⟨hs, x, hx, hxA | hxf⟩
  · exact Or.inr ⟨hs, x, hx, hxA⟩
  · exact Or.inl ⟨⟨hs, x, hx⟩, fun V hV g =>
      Vertex.smul_eq_of_mem_fixedPoints (mem_iInter₂.mp hx V hV) hxf g⟩

end Compatible

section OrbitSection

variable [ContinuousConstSMul G X] {𝒰 : GCovering G X}

omit [ContinuousConstSMul G X] in
/-- Maps of orbits enlarging the sets `U*` are contiguous on the pairs `(K(𝒰)/G, K(𝒰|S)/G)`. -/
theorem union_image_mem_preQuotient_nerveRel {𝒱 : GCovering G X}
    {τ τ' : MulAction.orbitRel.Quotient G 𝒱.Vertex → MulAction.orbitRel.Quotient G 𝒰.Vertex}
    (hτ : ∀ o, 𝒱.orbitSet o ⊆ 𝒰.orbitSet (τ o)) (hτ' : ∀ o, 𝒱.orbitSet o ⊆ 𝒰.orbitSet (τ' o))
    {S : Set X} {t : Finset (MulAction.orbitRel.Quotient G 𝒱.Vertex)}
    (ht : t ∈ Smith.preQuotient G (𝒱.nerveRel S)) :
    t.image τ ∪ t.image τ' ∈ Smith.preQuotient G (𝒰.nerveRel S) := by
  obtain ⟨hne, x, hxS, hx⟩ := mem_preQuotient_nerveRel_iff.mp ht
  refine mem_preQuotient_nerveRel_iff.mpr ⟨(Finset.image_nonempty.mpr hne).mono
    Finset.subset_union_left, x, hxS, fun o ho => ?_⟩
  rcases Finset.mem_union.mp ho with h | h
  · obtain ⟨o', ho', rfl⟩ := Finset.mem_image.mp h
    exact hτ o' (hx o' ho')
  · obtain ⟨o', ho', rfl⟩ := Finset.mem_image.mp h
    exact hτ' o' (hx o' ho')

omit [ContinuousConstSMul G X] in
/-- Maps of orbits enlarging the sets `U*` are contiguous on `K(𝒰)/G`. -/
theorem union_image_mem_quotient_nerve {𝒱 : GCovering G X}
    {τ τ' : MulAction.orbitRel.Quotient G 𝒱.Vertex → MulAction.orbitRel.Quotient G 𝒰.Vertex}
    (hτ : ∀ o, 𝒱.orbitSet o ⊆ 𝒰.orbitSet (τ o)) (hτ' : ∀ o, 𝒱.orbitSet o ⊆ 𝒰.orbitSet (τ' o))
    {t : Finset (MulAction.orbitRel.Quotient G 𝒱.Vertex)} (ht : t ∈ 𝒱.nerve.quotient G) :
    t.image τ ∪ t.image τ' ∈ 𝒰.nerve.quotient G := by
  obtain ⟨hne, x, hx⟩ := mem_quotient_nerve_iff.mp ht
  obtain ⟨hne', y, -, hy⟩ := mem_preQuotient_nerveRel_iff.mp
    (union_image_mem_preQuotient_nerveRel hτ hτ' (S := univ)
      (mem_preQuotient_nerveRel_iff.mpr ⟨hne, x, mem_univ x, hx⟩))
  exact mem_quotient_nerve_iff.mpr ⟨hne', y, hy⟩

/-- The section `π(U) ↦ {gU}` maps `K(𝒰*|π(S))` into `K(𝒰|S)/G`. -/
theorem orbitSection_image_mem_preQuotient {S : Set X}
    {w : Finset 𝒰.orbitCovering.Vertex}
    (hw : w ∈ 𝒰.orbitCovering.nerveRel (Quotient.mk (MulAction.orbitRel G X) '' S)) :
    w.image 𝒰.orbitSection ∈ Smith.preQuotient G (𝒰.nerveRel S) := by
  obtain ⟨hne, _, hz, x, hxS, rfl⟩ := hw
  refine mem_preQuotient_nerveRel_iff.mpr ⟨Finset.image_nonempty.mpr hne, x, hxS, fun o ho => ?_⟩
  obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp ho
  rw [orbitSet_orbitSection]
  exact mem_iInter₂.mp hz W hW

/-- The section `π(U) ↦ {gU}` maps `K(𝒰*)` into `K(𝒰)/G`. -/
theorem orbitSection_image_mem_quotient {w : Finset 𝒰.orbitCovering.Vertex}
    (hw : w ∈ 𝒰.orbitCovering.nerve) : w.image 𝒰.orbitSection ∈ 𝒰.nerve.quotient G := by
  obtain ⟨hne, z, hz⟩ := hw
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  obtain ⟨hne', y, -, hy⟩ := mem_preQuotient_nerveRel_iff.mp
    (orbitSection_image_mem_preQuotient (𝒰 := 𝒰) (S := univ)
      ⟨hne, Quotient.mk _ x, hz, x, mem_univ x, rfl⟩)
  exact mem_quotient_nerve_iff.mpr ⟨hne', y, hy⟩

variable (𝒰) in
/-- **The simplicial map `K(𝒰*) → K(𝒰)/G`** of the section `π(U) ↦ {gU}`. -/
def orbitSectionMap :
    SimplicialMap 𝒰.orbitCovering.nerve.toPreAbstractSimplicialComplex
      (𝒰.nerve.quotient G).toPreAbstractSimplicialComplex :=
  ⟨𝒰.orbitSection, fun _ hw => orbitSection_image_mem_quotient hw⟩

@[simp]
theorem coe_orbitSectionMap : ⇑(orbitSectionMap 𝒰) = 𝒰.orbitSection :=
  rfl

variable {R : Type v} [CommRing R]

variable (𝒰) in
/-- **Proposition III.6.2 in cohomology** (Bredon, p. 135, for every `G`-covering):
`Hⁿ(K(𝒰*), K(𝒰*|π(S)); M) ≅ Hⁿ(K(𝒰)/G, K(𝒰|S)/G; M)`, induced by `{gU} ↦ π(U)`, with inverse
induced by a section. -/
def orbitNerveCohomologyIso (S : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    Smith.relCohomology 𝒰.orbitCovering.nerve
        (𝒰.orbitCovering.subnerve .rel (Quotient.mk (MulAction.orbitRel G X) '' S)) R M n ≅
      Smith.relCohomology (𝒰.nerve.quotient G) (Smith.preQuotient G (𝒰.subnerve .rel S)) R M n
    where
  hom := (isOrbitProjection_orbitVertex 𝒰).cohomologyMap S M n
  inv := Smith.cohomologyMap (Smith.relChainComplexMap R (orbitSectionMap 𝒰)
    fun _ hw => orbitSection_image_mem_preQuotient hw) M n
  hom_inv_id := by
    refine (cohomologyMap_relChainComplexMap_comp _ _ _ _ (SimplicialMap.id _)
      (fun _ hw => by simpa using hw)
      (fun W => (SimplicialMap.id_apply W).trans (orbitVertex_orbitSection W).symm) M n).trans ?_
    exact cohomologyMap_relChainComplexMap_id _ _ (fun _ => SimplicialMap.id_apply _) M n
  inv_hom_id := by
    have hid : ∀ o, 𝒰.orbitSet o ⊆
        𝒰.orbitSet ((SimplicialMap.id (𝒰.nerve.quotient G).toPreAbstractSimplicialComplex) o) :=
      fun o => by rw [SimplicialMap.id_apply]
    have hsr : ∀ o, 𝒰.orbitSet o ⊆ 𝒰.orbitSet
        (((orbitSectionMap 𝒰).comp (isOrbitProjection_orbitVertex 𝒰).simplicialMap) o) :=
      fun o => by
        rw [SimplicialMap.comp_apply]
        exact (orbitSet_orbitSection (𝒰.orbitVertex o)).symm.subset
    refine (cohomologyMap_relChainComplexMap_comp _ _ _ _
      ((orbitSectionMap 𝒰).comp (isOrbitProjection_orbitVertex 𝒰).simplicialMap)
      (fun _ ht => by
        rw [SimplicialMap.coe_comp]
        have h := union_image_mem_preQuotient_nerveRel (𝒱 := 𝒰) (𝒰 := 𝒰)
          (τ := 𝒰.orbitSection ∘ 𝒰.orbitVertex) (τ' := 𝒰.orbitSection ∘ 𝒰.orbitVertex)
          (fun o => (orbitSet_orbitSection (𝒰.orbitVertex o)).symm.subset)
          (fun o => (orbitSet_orbitSection (𝒰.orbitVertex o)).symm.subset) ht
        rwa [Finset.union_self] at h)
      (fun _ => SimplicialMap.comp_apply _ _ _) M n).trans ?_
    refine (Smith.cohomologyMap_eq_of_areContiguous (f := SimplicialMap.id _)
      (fun _ ht => union_image_mem_preQuotient_nerveRel hid hsr ht)
      (fun _ ht => union_image_mem_quotient_nerve hid hsr ht) M n).trans ?_
    exact cohomologyMap_relChainComplexMap_id _ _ (fun _ => SimplicialMap.id_apply _) M n

/-- The isomorphism `orbitNerveCohomologyIso` is induced by `{gU} ↦ π(U)`. -/
theorem orbitNerveCohomologyIso_hom (S : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    (orbitNerveCohomologyIso 𝒰 S M n).hom =
      (isOrbitProjection_orbitVertex 𝒰).cohomologyMap S M n :=
  rfl

end OrbitSection

end GCovering

open GCovering

section Diagrams

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R]

variable (G X) in
/-- **The diagram of the cohomology of the orbit complexes**: over the `G`-coverings of `X`
ordered by refinement, `𝒰 ↦ Hⁿ(K(𝒰)/G, L(𝒰)/G; M)` for a family `L` of subcomplexes compatible
with equivariant projections, with the maps of the chosen equivariant refinement projections
(Bredon, p. 141). -/
def quotientDiagram (L : ∀ 𝒰 : GCovering G X, PreAbstractSimplicialComplex 𝒰.Vertex)
    (hL : ProjectionCompatible G X L) (M : ModuleCat.{max u v} R) (n : ℕ) :
    GCovering G X ⥤ ModuleCat.{max u v} R where
  obj 𝒰 := Smith.relCohomology (𝒰.nerve.quotient G) (Smith.preQuotient G (L 𝒰)) R M n
  map h := (leOfHom h).isProjection_projection.quotientCohomologyMap (leOfHom h).projection_smul
    (hL.image_mem (leOfHom h).isProjection_projection (leOfHom h).projection_smul) M n
  map_id 𝒰 := by
    have hid := isProjection_id 𝒰
    refine ((leOfHom (𝟙 𝒰)).isProjection_projection.quotientCohomologyMap_eq M n
      (leOfHom (𝟙 𝒰)).projection_smul _ hid (fun _ _ => rfl)
      (hL.image_mem hid fun _ _ => rfl)
      (hL (leOfHom (𝟙 𝒰)).isProjection_projection hid (leOfHom (𝟙 𝒰)).projection_smul
        fun _ _ => rfl)).trans ?_
    exact quotientCohomologyMap_isProjection_id M n 𝒰 _
  map_comp {𝒰 𝒱 𝒲} h₁ h₂ := by
    have hp₁ := (leOfHom h₁).isProjection_projection
    have hp₂ := (leOfHom h₂).isProjection_projection
    have he := comp_equivariant (leOfHom h₁).projection_smul (leOfHom h₂).projection_smul
    refine ((leOfHom (h₁ ≫ h₂)).isProjection_projection.quotientCohomologyMap_eq M n
      (leOfHom (h₁ ≫ h₂)).projection_smul _ (hp₁.comp hp₂) he
      (hL.image_mem (hp₁.comp hp₂) he)
      (hL (leOfHom (h₁ ≫ h₂)).isProjection_projection (hp₁.comp hp₂)
        (leOfHom (h₁ ≫ h₂)).projection_smul he)).trans ?_
    exact IsProjection.quotientCohomologyMap_comp M n hp₁ _ _ hp₂ _ _ _

variable {L : ∀ 𝒰 : GCovering G X, PreAbstractSimplicialComplex 𝒰.Vertex}
  {hL : ProjectionCompatible G X L} {M : ModuleCat.{max u v} R} {n : ℕ}

/-- The value of the diagram at `𝒰` is `Hⁿ(K(𝒰)/G, L(𝒰)/G; M)`. -/
@[simp]
theorem quotientDiagram_obj (𝒰 : GCovering G X) :
    (quotientDiagram G X L hL M n).obj 𝒰 =
      Smith.relCohomology (𝒰.nerve.quotient G) (Smith.preQuotient G (L 𝒰)) R M n :=
  rfl

/-- **The maps of the diagram are the maps of any equivariant refinement projection**. -/
theorem quotientDiagram_map {𝒰 𝒱 : GCovering G X} (h : 𝒰 ⟶ 𝒱) {p : 𝒱.Vertex → 𝒰.Vertex}
    (hp : IsProjection 𝒱 𝒰 p) (hpe : ∀ (g : G) V, p (g • V) = g • p V) :
    (quotientDiagram G X L hL M n).map h = hp.quotientCohomologyMap hpe (hL.image_mem hp hpe) M n :=
  IsProjection.quotientCohomologyMap_eq M n (leOfHom h).isProjection_projection
    (leOfHom h).projection_smul
    (hL.image_mem (leOfHom h).isProjection_projection (leOfHom h).projection_smul) hp hpe _
    (hL (leOfHom h).isProjection_projection hp (leOfHom h).projection_smul hpe)

variable (L hL M n) in
/-- **Cofinal systems of coverings**: the colimit of the diagram over a cofinal set `S` of
`G`-coverings is the colimit over all `G`-coverings (Bredon, p. 141). -/
def quotientDiagramIsoOfIsCofinal {S : Set (GCovering G X)} (hS : IsCofinal S) :
    colimit ((Subtype.mono_coe (· ∈ S)).functor ⋙ quotientDiagram G X L hL M n) ≅
      colimit (quotientDiagram G X L hL M n) :=
  haveI := final_of_isCofinal hS
  Functor.Final.colimitIso _ _

/-- The isomorphism `Cech.quotientDiagramIsoOfIsCofinal` is compatible with the maps from the
orbit complexes. -/
@[reassoc (attr := simp)]
theorem ι_quotientDiagramIsoOfIsCofinal_hom {S : Set (GCovering G X)} (hS : IsCofinal S)
    (𝒰 : S) :
    colimit.ι ((Subtype.mono_coe (· ∈ S)).functor ⋙ quotientDiagram G X L hL M n) 𝒰 ≫
      (quotientDiagramIsoOfIsCofinal L hL M n hS).hom =
        colimit.ι (quotientDiagram G X L hL M n) 𝒰.1 := by
  have := final_of_isCofinal hS
  exact colimit.ι_pre _ _ _

variable (G X) in
/-- **The diagram `𝒰 ↦ Hⁿ(K(𝒰)/G, K(𝒰|S)/G; M)`** over the `G`-coverings of `X`. -/
abbrev orbitCohomologyDiagram (S : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    GCovering G X ⥤ ModuleCat.{max u v} R :=
  quotientDiagram G X (fun 𝒰 => 𝒰.subnerve .rel S) (projectionCompatible_subnerve S) M n

variable (G X) in
/-- **The diagram of Theorem III.6.7** (Bredon, p. 140): over the `G`-coverings of `X`,
`𝒰 ↦ Hⁿ(K(𝒰)/G, (K(𝒰|A) ∪ K(𝒰)^G)/G; M)`, with `K(𝒰|A) ∪ K(𝒰)^G` the subcomplex
`Smith.fixedSupSubcomplex G K(𝒰) K(𝒰|A)` of (3.10). -/
abbrev orbitFixedCohomologyDiagram (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    GCovering G X ⥤ ModuleCat.{max u v} R :=
  quotientDiagram G X (fun 𝒰 => Smith.fixedSupSubcomplex G 𝒰.nerve (𝒰.subnerve .rel A))
    (projectionCompatible_fixedSup A) M n

end Diagrams

section OrbitComparison

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  [ContinuousConstSMul G X] {R : Type v} [CommRing R]

variable (G X) in
/-- **The functor `𝒰 ↦ 𝒰*`** from the `G`-coverings of `X` to the coverings of `X*`. -/
def orbitCoveringFunctor : GCovering G X ⥤ Covering (MulAction.orbitRel.Quotient G X) :=
  (orbitCovering_mono (G := G) (X := X)).functor

/-- **The coverings `𝒰*` are cofinal** among the coverings of `X*` (Bredon, p. 135): a covering
`𝒲` of `X*` is refined by `(π⁻¹𝒲)*`. No hypothesis on `G` or `X` is needed. -/
theorem final_orbitCoveringFunctor : (orbitCoveringFunctor G X).Final := by
  rw [orbitCoveringFunctor, Monotone.final_functor_iff]
  exact fun 𝒲 => ⟨orbitComap 𝒲, orbitCovering_orbitComap_refines 𝒲⟩

variable (S : Set X) (M : ModuleCat.{max u v} R) (n : ℕ)

variable (G X) in
/-- **The diagram of `Ȟⁿ(X*, π(S))` over the coverings `𝒰*` is the diagram of the orbit
complexes**: the isomorphisms `Cech.GCovering.orbitNerveCohomologyIso` (Proposition III.6.2)
are natural in `𝒰`. -/
def orbitCohomologyNatIso :
    orbitCoveringFunctor G X ⋙ cohomologyDiagram PUnit.{1} (MulAction.orbitRel.Quotient G X) .rel
        (Quotient.mk (MulAction.orbitRel G X) '' S) M n ≅ orbitCohomologyDiagram G X S M n :=
  NatIso.ofComponents (fun 𝒰 => orbitNerveCohomologyIso 𝒰 S M n) fun {𝒰 𝒱} h => by
    obtain ⟨q, hq⟩ := (orbitCovering_mono (leOfHom h) :
      𝒱.orbitCovering.Refines 𝒰.orbitCovering).exists_isProjection
    have hp := (leOfHom h).isProjection_projection
    have hpe := (leOfHom h).projection_smul
    have e₁ : (orbitCoveringFunctor G X ⋙ cohomologyDiagram PUnit.{1} _ .rel
        (Quotient.mk (MulAction.orbitRel G X) '' S) M n).map h = hq.cohomologyMap .rel _ M n :=
      cohomologyDiagram_map ((orbitCoveringFunctor G X).map h) hq
    have e₂ : (orbitCohomologyDiagram G X S M n).map h =
        hp.quotientCohomologyMap hpe (fun _ hs => hp.image_mem_nerveRel hs) M n :=
      quotientDiagram_map _ hp hpe
    rw [e₁, e₂]
    exact (IsProjection.cohomologyMap_comp_isOrbitProjection S M n hq
      (isOrbitProjection_orbitVertex 𝒱)).trans ((IsOrbitProjection.cohomologyMap_eq S M n _ _).trans
        (IsOrbitProjection.cohomologyMap_comp_quotientCohomologyMap M n
          (isOrbitProjection_orbitVertex 𝒰) hp hpe S _).symm)

/-- **Čech cohomology of the orbit space from the orbit complexes** (Bredon, pp. 135 and 141):
for any `S ⊆ X`, `lim→ Hⁿ(K(𝒰)/G, K(𝒰|S)/G; M) ≅ Ȟⁿ(X*, π(S); M)`, the limit over the
`G`-coverings of `X`. The coverings `𝒰*` are cofinal and `K(𝒰)/G = K(𝒰*)` (Proposition
III.6.2), relative to `S`, up to contiguity. -/
def orbitCohomologyIso :
    colimit (orbitCohomologyDiagram G X S M n) ≅
      cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' S) M n :=
  haveI := final_orbitCoveringFunctor (G := G) (X := X)
  (HasColimit.isoOfNatIso (orbitCohomologyNatIso G X S M n)).symm ≪≫
    Functor.Final.colimitIso (orbitCoveringFunctor G X) _

/-- **The isomorphism `Cech.orbitCohomologyIso` on the orbit complexes**: on the image of
`Hⁿ(K(𝒰)/G, K(𝒰|S)/G; M)` it is the inverse of Proposition III.6.2 followed by the map of the
nerve of `𝒰*`. -/
@[reassoc]
theorem ι_orbitCohomologyIso_hom (𝒰 : GCovering G X) :
    colimit.ι (orbitCohomologyDiagram G X S M n) 𝒰 ≫ (orbitCohomologyIso S M n).hom =
      (orbitNerveCohomologyIso 𝒰 S M n).inv ≫ toCohomology .rel _ M n 𝒰.orbitCovering := by
  have := final_orbitCoveringFunctor (G := G) (X := X)
  have h₁ := HasColimit.ι_isoOfNatIso_inv (orbitCohomologyNatIso G X S M n) 𝒰
  have h₂ := Functor.Final.ι_colimitIso_hom (orbitCoveringFunctor G X)
    (cohomologyDiagram PUnit.{1} _ .rel (Quotient.mk (MulAction.orbitRel G X) '' S) M n) 𝒰
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂)))

/-- **The isomorphism `Cech.orbitCohomologyIso` on the nerves of coverings of `X*`**: for an
orbit projection `φ` from `K(𝒰)/G` to the nerve of a covering `𝒲` of `X*`, the map from
`Hⁿ(K(𝒲), K(𝒲|π(S)); M)` followed by the inverse isomorphism is `φ^*` followed by the map from
`Hⁿ(K(𝒰)/G, K(𝒰|S)/G; M)`. -/
@[reassoc]
theorem toCohomology_orbitCohomologyIso_inv {𝒰 : GCovering G X}
    {𝒲 : Covering (MulAction.orbitRel.Quotient G X)}
    {φ : MulAction.orbitRel.Quotient G 𝒰.Vertex → 𝒲.Vertex} (hφ : IsOrbitProjection 𝒰 𝒲 φ) :
    toCohomology .rel (Quotient.mk (MulAction.orbitRel G X) '' S) M n 𝒲 ≫
        (orbitCohomologyIso S M n).inv =
      hφ.cohomologyMap S M n ≫ colimit.ι (orbitCohomologyDiagram G X S M n) 𝒰 := by
  have hq : IsProjection 𝒰.orbitCovering 𝒲 (φ ∘ 𝒰.orbitSection) := fun W => by
    have h := hφ (𝒰.orbitSection W)
    rwa [orbitSet_orbitSection] at h
  have href : 𝒰.orbitCovering.Refines 𝒲 := by
    rintro _ ⟨o, rfl⟩
    exact ⟨_, (φ o).mem, hφ o⟩
  have h₁ := IsProjection.cohomologyMap_comp_toCohomology (k := .rel)
    (A := Quotient.mk (MulAction.orbitRel G X) '' S) (M := M) (n := n) href hq
  have h₂ : toCohomology .rel (Quotient.mk (MulAction.orbitRel G X) '' S) M n 𝒰.orbitCovering ≫
      (orbitCohomologyIso S M n).inv =
        (orbitNerveCohomologyIso 𝒰 S M n).hom ≫ colimit.ι (orbitCohomologyDiagram G X S M n) 𝒰 := by
    refine (Iso.comp_inv_eq _).mpr (Eq.symm ?_)
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (ι_orbitCohomologyIso_hom S M n 𝒰))).trans
      (Iso.hom_inv_id_assoc _ _)
  have h₃ : hq.cohomologyMap .rel (Quotient.mk (MulAction.orbitRel G X) '' S) M n ≫
      (orbitNerveCohomologyIso 𝒰 S M n).hom = hφ.cohomologyMap S M n :=
    (IsProjection.cohomologyMap_comp_isOrbitProjection S M n hq
      (isOrbitProjection_orbitVertex 𝒰)).trans (IsOrbitProjection.cohomologyMap_eq S M n _ _)
  exact (congrArg (· ≫ _) h₁.symm).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₃))))

end OrbitComparison

section Theorem

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R] (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ)

variable (G X) in
/-- **The inclusions of pairs** `(K(𝒰)/G, K(𝒰|A ∪ X^G)/G) ⊆ (K(𝒰)/G, (K(𝒰|A) ∪ K(𝒰)^G)/G)`
(Bredon, proof of Theorem III.6.7, p. 140), as a map of diagrams. -/
def orbitFixedInclusion :
    orbitFixedCohomologyDiagram G X A M n ⟶
      orbitCohomologyDiagram G X (A ∪ MulAction.fixedPoints G X) M n where
  app 𝒰 := (isProjection_id 𝒰).quotientCohomologyMap (fun _ _ => rfl)
    (fun s hs => by rw [Finset.image_id]; exact nerveRel_union_fixedPoints_le 𝒰 A hs) M n
  naturality {𝒰 𝒱} h := by
    have hp := (leOfHom h).isProjection_projection
    have hpe := (leOfHom h).projection_smul
    have hmaps : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ 𝒱.nerveRel (A ∪ MulAction.fixedPoints G X) →
        s.image (leOfHom h).projection ∈ Smith.fixedSupSubcomplex G 𝒰.nerve (𝒰.nerveRel A) :=
      fun s hs => nerveRel_union_fixedPoints_le 𝒰 A (hp.image_mem_nerveRel hs)
    exact (cohomologyMap_relChainComplexMap_comp _ _ _ _
      (Smith.quotientSimplicialMap hp.simplicialMap hpe)
      (Smith.quotientSimplicialMap_mapsTo _ hpe hmaps)
      (fun o => by induction o using Quotient.inductionOn; rfl) M n).trans
      (cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _
        (fun o => by induction o using Quotient.inductionOn; rfl) M n).symm

variable [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X]

/-- **The inclusions of pairs induce an isomorphism in the limit** (Bredon, proof of Theorem
III.6.7, p. 140): by Lemma III.6.3, a star refinement `𝒱` of `𝒰` whose invariant members meet
`X^G` (Proposition III.6.5) has an equivariant star projection taking
`(K(𝒱)/G, (K(𝒱|A) ∪ K(𝒱)^G)/G)` into `(K(𝒰)/G, K(𝒰|A ∪ X^G)/G)`, and Lemma III.6.4 applies. -/
theorem isIso_colimMap_orbitFixedInclusion :
    IsIso (colimMap (orbitFixedInclusion G X A M n)) := by
  refine isIso_colimMap_of_approx _ fun 𝒰 => ?_
  obtain ⟨𝒱, p, h𝒱, hstar, hpe, -, hX⟩ :=
    exists_isStarProjection_fixedMeets 𝒰 (isClosed_univ : IsClosed (univ : Set X))
  have hp := hstar.isProjection
  have hmaps : ∀ ⦃s : Finset 𝒱.Vertex⦄,
      s ∈ Smith.fixedSupSubcomplex G 𝒱.nerve (𝒱.nerveRel A) →
        s.image p ∈ 𝒰.nerveRel (A ∪ MulAction.fixedPoints G X) := by
    rintro s (⟨hs, hfix⟩ | hs)
    · have hs' : s ∈ Smith.fixedSubcomplex G 𝒱.nerve.toPreAbstractSimplicialComplex :=
        ⟨hs, hfix⟩
      rw [hX.fixedSubcomplex_nerve_eq] at hs'
      exact subnerve_mono (k := .rel) subset_union_right (hstar.image_mem_nerveRel hs')
    · exact subnerve_mono (k := .rel) subset_union_left (hp.image_mem_nerveRel hs)
  refine ⟨𝒱, h𝒱, hp.quotientCohomologyMap hpe hmaps M n, ?_, ?_⟩
  · rw [quotientDiagram_map _ hp hpe]
    exact cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _
      (fun o => by induction o using Quotient.inductionOn; rfl) M n
  · rw [quotientDiagram_map _ hp hpe]
    exact cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _
      (fun o => by induction o using Quotient.inductionOn; rfl) M n

/-- **Theorem III.6.7** (Bredon, *Introduction to Compact Transformation Groups*, Theorem
III.6.7, p. 140), in cohomology: for a paracompact Hausdorff `G`-space `X`, `G` finite,
`Ȟⁿ(X*, A* ∪ X^G; M) ≅ lim→ Hⁿ(K(𝒰)/G, (K(𝒰|A) ∪ K(𝒰)^G)/G; M)`, the limit over the
`G`-coverings of `X`, with `A* ∪ X^G = π(A ∪ X^G)`. Any `A ⊆ X` is allowed. -/
def orbitFixedCohomologyIso :
    colimit (orbitFixedCohomologyDiagram G X A M n) ≅
      cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)) M n :=
  haveI := isIso_colimMap_orbitFixedInclusion (G := G) A M n
  asIso (colimMap (orbitFixedInclusion G X A M n)) ≪≫
    orbitCohomologyIso (A ∪ MulAction.fixedPoints G X) M n

/-- **The isomorphism of Theorem III.6.7 is canonical**: on the image of
`Hⁿ(K(𝒰)/G, (K(𝒰|A) ∪ K(𝒰)^G)/G; M)` it is the map of the inclusion of pairs into
`(K(𝒰)/G, K(𝒰|A ∪ X^G)/G)`, the inverse of Proposition III.6.2 and the map of the nerve of
`𝒰*`. -/
@[reassoc]
theorem ι_orbitFixedCohomologyIso_hom (𝒰 : GCovering G X) :
    colimit.ι (orbitFixedCohomologyDiagram G X A M n) 𝒰 ≫ (orbitFixedCohomologyIso A M n).hom =
      (orbitFixedInclusion G X A M n).app 𝒰 ≫
        (orbitNerveCohomologyIso 𝒰 (A ∪ MulAction.fixedPoints G X) M n).inv ≫
          toCohomology .rel _ M n 𝒰.orbitCovering := by
  rw [orbitFixedCohomologyIso, Iso.trans_hom, asIso_hom, ι_colimMap_assoc,
    ι_orbitCohomologyIso_hom]
  rfl

/-- **Theorem III.6.7 over a cofinal set of `G`-coverings** (Bredon, remarks on p. 141): the
limit may be taken over any cofinal set `S` of `G`-coverings, for instance the regular ones
(`Cech.isCofinal_isRegular`), on which (3.10) applies. -/
def orbitFixedCohomologyIsoOfIsCofinal {S : Set (GCovering G X)} (hS : IsCofinal S) :
    colimit ((Subtype.mono_coe (· ∈ S)).functor ⋙ orbitFixedCohomologyDiagram G X A M n) ≅
      cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)) M n :=
  quotientDiagramIsoOfIsCofinal _ _ M n hS ≪≫ orbitFixedCohomologyIso A M n

/-- The isomorphism `Cech.orbitFixedCohomologyIsoOfIsCofinal` on the orbit complexes. -/
@[reassoc]
theorem ι_orbitFixedCohomologyIsoOfIsCofinal_hom {S : Set (GCovering G X)} (hS : IsCofinal S)
    (𝒰 : S) :
    colimit.ι ((Subtype.mono_coe (· ∈ S)).functor ⋙ orbitFixedCohomologyDiagram G X A M n) 𝒰 ≫
        (orbitFixedCohomologyIsoOfIsCofinal A M n hS).hom =
      (orbitFixedInclusion G X A M n).app 𝒰.1 ≫
        (orbitNerveCohomologyIso 𝒰.1 (A ∪ MulAction.fixedPoints G X) M n).inv ≫
          toCohomology .rel _ M n 𝒰.1.orbitCovering := by
  rw [orbitFixedCohomologyIsoOfIsCofinal, Iso.trans_hom, ι_quotientDiagramIsoOfIsCofinal_hom_assoc,
    ι_orbitFixedCohomologyIso_hom]

/-- **Theorem III.6.7 over the regular `G`-coverings** (Bredon, remarks on p. 141; Theorem
III.6.1). -/
abbrev orbitFixedCohomologyIsoRegular :
    colimit ((Subtype.mono_coe (· ∈ {𝒰 : GCovering G X | 𝒰.IsRegular})).functor ⋙
        orbitFixedCohomologyDiagram G X A M n) ≅
      cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)) M n :=
  orbitFixedCohomologyIsoOfIsCofinal A M n isCofinal_isRegular

end Theorem

section Along

namespace GCovering

variable {G : Type*} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] {f : X → Y} {𝒲 𝒱 : GCovering G X} {𝒰 𝒰' : GCovering G Y}
  {p q : 𝒱.Vertex → 𝒰.Vertex} {R : Type v} [CommRing R]
  {L : PreAbstractSimplicialComplex 𝒱.Vertex} {L' : PreAbstractSimplicialComplex 𝒰.Vertex}

/-- **The map of an equivariant projection along `f` on the orbit complexes**: for an
equivariant projection `p : 𝒱 → 𝒰` along an equivariant `f : X → Y` with `p(L) ⊆ L'`, the map
`p̄^* : Hⁿ(K(𝒰)/G, L'/G; M) → Hⁿ(K(𝒱)/G, L/G; M)`. -/
def IsProjectionAlong.quotientCohomologyMap (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V)
    (hL : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ L → s.image p ∈ L') (M : ModuleCat.{max u v} R)
    (n : ℕ) :
    Smith.relCohomology (𝒰.nerve.quotient G) (Smith.preQuotient G L') R M n ⟶
      Smith.relCohomology (𝒱.nerve.quotient G) (Smith.preQuotient G L) R M n :=
  Smith.cohomologyMap (Smith.relChainComplexMap R
    (Smith.quotientSimplicialMap hp.simplicialMap hpe)
    (Smith.quotientSimplicialMap_mapsTo hp.simplicialMap hpe hL)) M n

variable (M : ModuleCat.{max u v} R) (n : ℕ)

/-- The map on the orbit complexes of an equivariant projection along `f` does not depend on
the projection, under the relative contiguity condition. -/
theorem IsProjectionAlong.quotientCohomologyMap_eq (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V)
    (hLp : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ L → s.image p ∈ L') (hq : IsProjectionAlong f 𝒱 𝒰 q)
    (hqe : ∀ (g : G) V, q (g • V) = g • q V)
    (hLq : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ L → s.image q ∈ L')
    (hL : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ L → s.image p ∪ s.image q ∈ L') :
    hp.quotientCohomologyMap hpe hLp M n = hq.quotientCohomologyMap hqe hLq M n :=
  Smith.quotientCohomologyMap_eq_of_areContiguous (f := hq.simplicialMap)
    (g := hp.simplicialMap) hqe hpe (hq.areContiguous hp)
    (fun _ hs => by rw [Finset.union_comm]; exact hL hs) M n

/-- A projection along `f` after a refinement projection: `(p ∘ r)^* = p̄^* ≫ r̄^*`. -/
theorem IsProjectionAlong.quotientCohomologyMap_comp_isProjection {r : 𝒲.Vertex → 𝒱.Vertex}
    {L₀ : PreAbstractSimplicialComplex 𝒲.Vertex} (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V)
    (hLp : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ L → s.image p ∈ L') (hr : IsProjection 𝒲 𝒱 r)
    (hre : ∀ (g : G) W, r (g • W) = g • r W)
    (hLr : ∀ ⦃s : Finset 𝒲.Vertex⦄, s ∈ L₀ → s.image r ∈ L)
    (hLpr : ∀ ⦃s : Finset 𝒲.Vertex⦄, s ∈ L₀ → s.image (p ∘ r) ∈ L') :
    (hp.comp_isProjection hr).quotientCohomologyMap (comp_equivariant hpe hre) hLpr M n =
      hp.quotientCohomologyMap hpe hLp M n ≫ hr.quotientCohomologyMap hre hLr M n :=
  (cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _
    (fun o => by induction o using Quotient.inductionOn; rfl) M n).symm

/-- A refinement projection after a projection along `f`: `(r ∘ p)^* = r̄^* ≫ p̄^*`. -/
theorem IsProjection.quotientCohomologyMap_comp_isProjectionAlong {r : 𝒰.Vertex → 𝒰'.Vertex}
    {L'' : PreAbstractSimplicialComplex 𝒰'.Vertex} (hr : IsProjection 𝒰 𝒰' r)
    (hre : ∀ (g : G) U, r (g • U) = g • r U)
    (hLr : ∀ ⦃s : Finset 𝒰.Vertex⦄, s ∈ L' → s.image r ∈ L'') (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V)
    (hLp : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ L → s.image p ∈ L')
    (hLrp : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ L → s.image (r ∘ p) ∈ L'') :
    (hr.comp_isProjectionAlong hp).quotientCohomologyMap (comp_equivariant hre hpe) hLrp M n =
      hr.quotientCohomologyMap hre hLr M n ≫ hp.quotientCohomologyMap hpe hLp M n :=
  (cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _
    (fun o => by induction o using Quotient.inductionOn; rfl) M n).symm

/-- **Equivariant projections along `f` and the pairs of Theorem III.6.7**: for `A ⊆ f⁻¹(B)`,
`p(s) ∪ q(s)` is a face of `K(𝒰|B) ∪ K(𝒰)^G` for every face `s` of `K(𝒱|A) ∪ K(𝒱)^G`. -/
theorem IsProjectionAlong.union_image_mem_fixedSup (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hq : IsProjectionAlong f 𝒱 𝒰 q) (hpe : ∀ (g : G) V, p (g • V) = g • p V)
    (hqe : ∀ (g : G) V, q (g • V) = g • q V) {A : Set X} {B : Set Y} (hAB : A ⊆ f ⁻¹' B)
    {s : Finset 𝒱.Vertex} (hs : s ∈ Smith.fixedSupSubcomplex G 𝒱.nerve (𝒱.subnerve .rel A)) :
    s.image p ∪ s.image q ∈ Smith.fixedSupSubcomplex G 𝒰.nerve (𝒰.subnerve .rel B) := by
  rcases hs with ⟨hs, hfix⟩ | hs
  · refine Or.inl ⟨hp.union_image_mem_nerve hq hs, fun V hV g => ?_⟩
    rcases Finset.mem_union.mp hV with h | h
    · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp h
      rw [← hpe, hfix W hW g]
    · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp h
      rw [← hqe, hfix W hW g]
  · exact Or.inr (hp.union_image_mem_nerveRel hq (subnerve_mono (k := .rel) hAB hs))

/-- An equivariant projection along `f` maps `K(𝒱|A) ∪ K(𝒱)^G` into `K(𝒰|B) ∪ K(𝒰)^G` for
`A ⊆ f⁻¹(B)`. -/
theorem IsProjectionAlong.image_mem_fixedSup (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V) {A : Set X} {B : Set Y} (hAB : A ⊆ f ⁻¹' B)
    {s : Finset 𝒱.Vertex} (hs : s ∈ Smith.fixedSupSubcomplex G 𝒱.nerve (𝒱.subnerve .rel A)) :
    s.image p ∈ Smith.fixedSupSubcomplex G 𝒰.nerve (𝒰.subnerve .rel B) := by
  have h := hp.union_image_mem_fixedSup hp hpe hpe hAB hs
  rwa [Finset.union_self] at h

variable (G) in
/-- **The map of orbit spaces** `f* : X* → Y*` of an equivariant map `f`. -/
def orbitMap (f : X → Y) (hfe : ∀ (g : G) x, f (g • x) = g • f x) :
    MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient G Y :=
  Quotient.map' f fun _ _ ⟨g, hg⟩ => ⟨g, by
    simp only at hg ⊢
    rw [← hg, hfe]⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
@[simp]
theorem orbitMap_mk (hfe : ∀ (g : G) x, f (g • x) = g • f x) (x : X) :
    orbitMap G f hfe (Quotient.mk _ x) = Quotient.mk _ (f x) :=
  rfl

/-- The map of orbit spaces of a map is continuous. -/
theorem continuous_orbitMap (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x) :
    Continuous (orbitMap G f hfe) :=
  hf.quotient_map' _

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- `f*` maps `π(A ∪ X^G)` into `π(B ∪ Y^G)` for `A ⊆ f⁻¹(B)`. -/
theorem image_union_fixedPoints_subset (hfe : ∀ (g : G) x, f (g • x) = g • f x) {A : Set X}
    {B : Set Y} (hAB : A ⊆ f ⁻¹' B) :
    Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X) ⊆
      orbitMap G f hfe ⁻¹' (Quotient.mk (MulAction.orbitRel G Y) '' (B ∪
        MulAction.fixedPoints G Y)) := by
  rintro _ ⟨x, hx | hx, rfl⟩
  · exact ⟨f x, Or.inl (hAB hx), rfl⟩
  · exact ⟨f x, Or.inr fun g => by rw [← hfe, hx g], rfl⟩

/-- `f*(π(V)) ⊆ π(p(V))` for a projection `p` along `f`. -/
theorem image_orbitSet_subset (hfe : ∀ (g : G) x, f (g • x) = g • f x)
    (hp : IsProjectionAlong f 𝒱 𝒰 p) (hpe : ∀ (g : G) V, p (g • V) = g • p V)
    (o : MulAction.orbitRel.Quotient G 𝒱.Vertex) :
    orbitMap G f hfe '' 𝒱.orbitSet o ⊆
      𝒰.orbitSet (Smith.quotientOrbitMap hp.simplicialMap hpe o) := by
  induction o using Quotient.inductionOn with
  | h V =>
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f x, hp V hx, rfl⟩

omit [TopologicalSpace X] [MulAction G X] in
/-- **Maps into the orbit complex along a map `F` of a space into `Y*` are contiguous**: if
`F(W) ⊆ π(τ(W))` and `F(W) ⊆ π(τ'(W))` for every vertex `W` of the nerve of a covering `𝒲` of
`Z`, and `F(T) ⊆ π(S)`, then `τ(w) ∪ τ'(w)` is a face of `K(𝒰|S)/G` for every face `w` of
`K(𝒲|T)`. -/
theorem union_image_mem_preQuotient_of_image_subset {Z : Type u} [TopologicalSpace Z]
    {𝒲 : Covering Z} {F : Z → MulAction.orbitRel.Quotient G Y}
    {τ τ' : 𝒲.Vertex → MulAction.orbitRel.Quotient G 𝒰.Vertex}
    (hτ : ∀ W, F '' W.val ⊆ 𝒰.orbitSet (τ W)) (hτ' : ∀ W, F '' W.val ⊆ 𝒰.orbitSet (τ' W))
    {T : Set Z} {S : Set Y} (hTS : F '' T ⊆ Quotient.mk (MulAction.orbitRel G Y) '' S)
    {w : Finset 𝒲.Vertex} (hw : w ∈ 𝒲.nerveRel T) :
    w.image τ ∪ w.image τ' ∈ Smith.preQuotient G (𝒰.nerveRel S) := by
  obtain ⟨hne, z, hz, hzT⟩ := hw
  obtain ⟨y, hyS, hy⟩ := hTS ⟨z, hzT, rfl⟩
  refine mem_preQuotient_nerveRel_iff.mpr ⟨(Finset.image_nonempty.mpr hne).mono
    Finset.subset_union_left, y, hyS, fun o ho => ?_⟩
  rcases Finset.mem_union.mp ho with h | h
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp h
    exact hy ▸ hτ W ⟨z, mem_iInter₂.mp hz W hW, rfl⟩
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp h
    exact hy ▸ hτ' W ⟨z, mem_iInter₂.mp hz W hW, rfl⟩

omit [TopologicalSpace X] [MulAction G X] in
/-- The absolute form of `union_image_mem_preQuotient_of_image_subset`. -/
theorem union_image_mem_quotient_of_image_subset {Z : Type u} [TopologicalSpace Z]
    {𝒲 : Covering Z} {F : Z → MulAction.orbitRel.Quotient G Y}
    {τ τ' : 𝒲.Vertex → MulAction.orbitRel.Quotient G 𝒰.Vertex}
    (hτ : ∀ W, F '' W.val ⊆ 𝒰.orbitSet (τ W)) (hτ' : ∀ W, F '' W.val ⊆ 𝒰.orbitSet (τ' W))
    {w : Finset 𝒲.Vertex} (hw : w ∈ 𝒲.nerve) :
    w.image τ ∪ w.image τ' ∈ 𝒰.nerve.quotient G := by
  have hw' : w ∈ 𝒲.nerveRel univ := ⟨hw.1, hw.2.mono fun z hz => ⟨hz, mem_univ z⟩⟩
  obtain ⟨hne, y, -, hy⟩ := mem_preQuotient_nerveRel_iff.mp
    (union_image_mem_preQuotient_of_image_subset hτ hτ' (S := univ)
      (fun _ _ => (Quotient.exists_rep _).imp fun y hy => ⟨mem_univ y, hy⟩) hw')
  exact mem_quotient_nerve_iff.mpr ⟨hne, y, hy⟩

end GCovering

open GCovering

variable {G : Type*} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] {f : X → Y} {R : Type v} [CommRing R] {A : Set X}
  {B : Set Y} (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Projections along `f` agree in the limit of Theorem III.6.7**: for equivariant
projections `p, p'` along `f` from `G`-coverings `𝒱, 𝒱'` of `X` to a `G`-covering `𝒰` of `Y`,
`p̄^*` and `p̄'^*` followed by the maps to the colimit agree. -/
theorem quotientCohomologyMap_comp_ι_eq {𝒰 : GCovering G Y} {𝒱 𝒱' : GCovering G X}
    {p : 𝒱.Vertex → 𝒰.Vertex} {p' : 𝒱'.Vertex → 𝒰.Vertex} (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V) (hp' : IsProjectionAlong f 𝒱' 𝒰 p')
    (hpe' : ∀ (g : G) V, p' (g • V) = g • p' V) (hAB : A ⊆ f ⁻¹' B) :
    hp.quotientCohomologyMap hpe (fun _ hs => hp.image_mem_fixedSup hpe hAB hs) M n ≫
        colimit.ι (orbitFixedCohomologyDiagram G X A M n) 𝒱 =
      hp'.quotientCohomologyMap hpe' (fun _ hs => hp'.image_mem_fixedSup hpe' hAB hs) M n ≫
        colimit.ι (orbitFixedCohomologyDiagram G X A M n) 𝒱' := by
  have h₁ := inf_refines_left 𝒱 𝒱'
  have h₂ := inf_refines_right 𝒱 𝒱'
  have hr₁ := h₁.isProjection_projection
  have hr₂ := h₂.isProjection_projection
  have hr₁e := h₁.projection_smul
  have hr₂e := h₂.projection_smul
  have hq₁ := hp.comp_isProjection hr₁
  have hq₂ := hp'.comp_isProjection hr₂
  have hq₁e := comp_equivariant hpe hr₁e
  have hq₂e := comp_equivariant hpe' hr₂e
  have e₁ : hp.quotientCohomologyMap hpe (fun _ hs => hp.image_mem_fixedSup hpe hAB hs) M n ≫
      colimit.ι (orbitFixedCohomologyDiagram G X A M n) 𝒱 =
        hq₁.quotientCohomologyMap hq₁e (fun _ hs => hq₁.image_mem_fixedSup hq₁e hAB hs) M n ≫
          colimit.ι (orbitFixedCohomologyDiagram G X A M n) (𝒱.inf 𝒱') := by
    rw [← colimit.w (orbitFixedCohomologyDiagram G X A M n) (homOfLE h₁),
      quotientDiagram_map _ hr₁ hr₁e]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (hp.quotientCohomologyMap_comp_isProjection M n hpe _ hr₁ hr₁e _ _).symm)
  have e₂ : hp'.quotientCohomologyMap hpe' (fun _ hs => hp'.image_mem_fixedSup hpe' hAB hs) M n ≫
      colimit.ι (orbitFixedCohomologyDiagram G X A M n) 𝒱' =
        hq₂.quotientCohomologyMap hq₂e (fun _ hs => hq₂.image_mem_fixedSup hq₂e hAB hs) M n ≫
          colimit.ι (orbitFixedCohomologyDiagram G X A M n) (𝒱.inf 𝒱') := by
    rw [← colimit.w (orbitFixedCohomologyDiagram G X A M n) (homOfLE h₂),
      quotientDiagram_map _ hr₂ hr₂e]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (hp'.quotientCohomologyMap_comp_isProjection M n hpe' _ hr₂ hr₂e _ _).symm)
  rw [e₁, e₂, IsProjectionAlong.quotientCohomologyMap_eq M n hq₁ hq₁e _ hq₂ hq₂e _
    fun _ hs => hq₁.union_image_mem_fixedSup hq₂ hq₁e hq₂e hAB hs]

variable (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x)

/-- **The map of an equivariant map on the limits of Theorem III.6.7**: for an equivariant map
`f : X → Y` with `f(A) ⊆ B`, the map `lim→ Hⁿ(K(𝒰)/G, (K(𝒰|B) ∪ K(𝒰)^G)/G; M) →
lim→ Hⁿ(K(𝒱)/G, (K(𝒱|A) ∪ K(𝒱)^G)/G; M)`, induced by the projections `f⁻¹𝒰 → 𝒰` along `f`
(Bredon, p. 141). -/
def orbitFixedCohomologyMap (hAB : A ⊆ f ⁻¹' B) :
    colimit (orbitFixedCohomologyDiagram G Y B M n) ⟶
      colimit (orbitFixedCohomologyDiagram G X A M n) :=
  colimit.desc (orbitFixedCohomologyDiagram G Y B M n)
    { pt := colimit (orbitFixedCohomologyDiagram G X A M n)
      ι :=
        { app 𝒰 := (isProjectionAlong_comapProjection hf hfe 𝒰).quotientCohomologyMap
            (comapProjection_smul hf hfe 𝒰) (fun _ hs =>
              (isProjectionAlong_comapProjection hf hfe 𝒰).image_mem_fixedSup
                (comapProjection_smul hf hfe 𝒰) hAB hs) M n ≫
            colimit.ι (orbitFixedCohomologyDiagram G X A M n) (𝒰.comap f hf hfe)
          naturality {𝒰 𝒰'} h := by
            have hr := (leOfHom h : 𝒰'.Refines 𝒰).isProjection_projection
            have hre := (leOfHom h : 𝒰'.Refines 𝒰).projection_smul
            have hq := isProjectionAlong_comapProjection hf hfe 𝒰'
            have hqe := comapProjection_smul hf hfe 𝒰'
            refine ((congrArg (· ≫ _) (quotientDiagram_map h hr hre)).trans ?_).trans
              (Category.comp_id _).symm
            refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _)
              (IsProjection.quotientCohomologyMap_comp_isProjectionAlong M n hr hre _ hq hqe _
                fun _ hs => (hr.comp_isProjectionAlong hq).image_mem_fixedSup
                  (comp_equivariant hre hqe) hAB hs).symm) ?_)
            exact quotientCohomologyMap_comp_ι_eq M n _ _ _ _ hAB } }

/-- **The map of `f` on the orbit complexes**: on the image of the cohomology of the orbit
complex of `𝒰`, the map of `f` is `p̄^*` for any equivariant projection `p : 𝒱 → 𝒰` along `f`,
followed by the map of `𝒱`. -/
@[reassoc]
theorem ι_orbitFixedCohomologyMap (hAB : A ⊆ f ⁻¹' B) {𝒰 : GCovering G Y} {𝒱 : GCovering G X}
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V) :
    colimit.ι (orbitFixedCohomologyDiagram G Y B M n) 𝒰 ≫
        orbitFixedCohomologyMap M n hf hfe hAB =
      hp.quotientCohomologyMap hpe (fun _ hs => hp.image_mem_fixedSup hpe hAB hs) M n ≫
        colimit.ι (orbitFixedCohomologyDiagram G X A M n) 𝒱 :=
  (colimit.ι_desc _ _).trans (quotientCohomologyMap_comp_ι_eq M n _ _ hp hpe hAB)

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- `f(A ∪ X^G) ⊆ B ∪ Y^G` for an equivariant `f` with `f(A) ⊆ B`. -/
theorem union_fixedPoints_subset_preimage (hfe : ∀ (g : G) x, f (g • x) = g • f x)
    (hAB : A ⊆ f ⁻¹' B) :
    A ∪ MulAction.fixedPoints G X ⊆ f ⁻¹' (B ∪ MulAction.fixedPoints G Y) := by
  rintro x (hx | hx)
  · exact Or.inl (hAB hx)
  · exact Or.inr fun g => by rw [← hfe, hx g]

section Natural

variable [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-- **The maps of `f` on the nerves of the orbit coverings**: for an equivariant projection
`p : 𝒱 → 𝒰` along `f` and a projection `q : 𝒱* → 𝒰*` along `f*`, the map `p̄^*` followed by the
inclusion of pairs and the inverse of Proposition III.6.2 for `𝒱` is the inclusion of pairs and
the inverse of Proposition III.6.2 for `𝒰` followed by `q^*`: the two composite vertex maps
`K(𝒱*) → K(𝒰)/G` are contiguous on the pairs. -/
@[reassoc]
theorem quotientCohomologyMap_comp_orbitNerveCohomologyIso_inv {𝒰 : GCovering G Y}
    {𝒱 : GCovering G X} {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V)
    {q : 𝒱.orbitCovering.Vertex → 𝒰.orbitCovering.Vertex}
    (hq : IsProjectionAlong (orbitMap G f hfe) 𝒱.orbitCovering 𝒰.orbitCovering q)
    (hAB : A ⊆ f ⁻¹' B) :
    hp.quotientCohomologyMap hpe (fun _ hs => hp.image_mem_fixedSup hpe hAB hs) M n ≫
        (orbitFixedInclusion G X A M n).app 𝒱 ≫
          (orbitNerveCohomologyIso 𝒱 (A ∪ MulAction.fixedPoints G X) M n).inv =
      (orbitFixedInclusion G Y B M n).app 𝒰 ≫
        (orbitNerveCohomologyIso 𝒰 (B ∪ MulAction.fixedPoints G Y) M n).inv ≫
          hq.cohomologyMap .rel (image_union_fixedPoints_subset hfe hAB) M n := by
  have hAB' := union_fixedPoints_subset_preimage hfe hAB
  have hTS : orbitMap G f hfe '' (Quotient.mk (MulAction.orbitRel G X) ''
      (A ∪ MulAction.fixedPoints G X)) ⊆
        Quotient.mk (MulAction.orbitRel G Y) '' (B ∪ MulAction.fixedPoints G Y) :=
    image_subset_iff.mpr (image_union_fixedPoints_subset hfe hAB)
  have hu : ∀ (τ τ' : 𝒱.orbitCovering.Vertex → MulAction.orbitRel.Quotient G 𝒰.Vertex),
      (∀ W, orbitMap G f hfe '' W.val ⊆ 𝒰.orbitSet (τ W)) →
        (∀ W, orbitMap G f hfe '' W.val ⊆ 𝒰.orbitSet (τ' W)) → ∀ ⦃w⦄,
          w ∈ 𝒱.orbitCovering.subnerve .rel
            (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)) →
          w.image τ ∪ w.image τ' ∈
            Smith.preQuotient G (𝒰.subnerve .rel (B ∪ MulAction.fixedPoints G Y)) :=
    fun _ _ hτ hτ' _ hw => union_image_mem_preQuotient_of_image_subset hτ hτ' hTS hw
  have hu' : ∀ (τ τ' : 𝒱.orbitCovering.Vertex → MulAction.orbitRel.Quotient G 𝒰.Vertex),
      (∀ W, orbitMap G f hfe '' W.val ⊆ 𝒰.orbitSet (τ W)) →
        (∀ W, orbitMap G f hfe '' W.val ⊆ 𝒰.orbitSet (τ' W)) → ∀ ⦃w⦄,
          w ∈ 𝒱.orbitCovering.subnerve .rel
            (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)) →
          w.image τ ∪ w.image τ' ∈
            Smith.preQuotient G (Smith.fixedSupSubcomplex G 𝒰.nerve (𝒰.subnerve .rel B)) :=
    fun _ _ hτ hτ' _ hw =>
      Smith.preQuotient_mono (nerveRel_union_fixedPoints_le 𝒰 B) (hu _ _ hτ hτ' hw)
  set σ := Smith.quotientSimplicialMap hp.simplicialMap hpe with hσ
  set σ₁ := σ.comp (orbitSectionMap 𝒱) with hσ₁
  set σ₂ := (orbitSectionMap 𝒰).comp hq.simplicialMap with hσ₂
  have h₁ : ∀ W, orbitMap G f hfe '' W.val ⊆ 𝒰.orbitSet (σ₁ W) := fun W => by
    rw [hσ₁, SimplicialMap.comp_apply, coe_orbitSectionMap, ← orbitSet_orbitSection W]
    exact image_orbitSet_subset hfe hp hpe _
  have h₂ : ∀ W, orbitMap G f hfe '' W.val ⊆ 𝒰.orbitSet (σ₂ W) := fun W => by
    rw [hσ₂, SimplicialMap.comp_apply, coe_orbitSectionMap, orbitSet_orbitSection]
    exact image_subset_iff.mpr (hq W)
  have hσm : ∀ ⦃s⦄, s ∈ Smith.preQuotient G (𝒱.subnerve .rel (A ∪ MulAction.fixedPoints G X)) →
      s.image σ ∈ Smith.preQuotient G (Smith.fixedSupSubcomplex G 𝒰.nerve (𝒰.subnerve .rel B)) :=
    Smith.quotientSimplicialMap_mapsTo hp.simplicialMap hpe fun _ hs =>
      nerveRel_union_fixedPoints_le 𝒰 B (hp.image_mem_subnerve hAB' hs)
  have hσ₁m : ∀ ⦃w⦄, w ∈ 𝒱.orbitCovering.subnerve .rel
      (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)) →
        w.image σ₁ ∈
          Smith.preQuotient G (Smith.fixedSupSubcomplex G 𝒰.nerve (𝒰.subnerve .rel B)) :=
    fun _ hw => by
      have h := hu' _ _ h₁ h₁ hw
      rwa [Finset.union_self] at h
  have hσ₂m : ∀ ⦃w⦄, w ∈ 𝒱.orbitCovering.subnerve .rel
      (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)) →
        w.image σ₂ ∈ Smith.preQuotient G (𝒰.subnerve .rel (B ∪ MulAction.fixedPoints G Y)) :=
    fun _ hw => by
      have h := hu _ _ h₂ h₂ hw
      rwa [Finset.union_self] at h
  have hσ₂m' : ∀ ⦃w⦄, w ∈ 𝒱.orbitCovering.subnerve .rel
      (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)) →
        w.image σ₂ ∈
          Smith.preQuotient G (Smith.fixedSupSubcomplex G 𝒰.nerve (𝒰.subnerve .rel B)) :=
    fun _ hw => by
      have h := hu' _ _ h₂ h₂ hw
      rwa [Finset.union_self] at h
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (orbitNerveCohomologyIso 𝒱 (A ∪ MulAction.fixedPoints G X) M n).inv)
    (?_ : _ = Smith.cohomologyMap (Smith.relChainComplexMap R σ hσm) M n)).trans ?_
  · exact cohomologyMap_relChainComplexMap_comp _ _ _ _ σ hσm
      (fun o => by induction o using Quotient.inductionOn; rfl) M n
  refine (cohomologyMap_relChainComplexMap_comp _ _ _ _ σ₁ hσ₁m
    (fun _ => SimplicialMap.comp_apply _ _ _) M n).trans ?_
  refine (Smith.cohomologyMap_eq_of_areContiguous (f := σ₂) (g := σ₁)
    (L := 𝒱.orbitCovering.subnerve .rel
      (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)))
    (L' := Smith.preQuotient G (Smith.fixedSupSubcomplex G 𝒰.nerve (𝒰.subnerve .rel B)))
    (fun _ hw => hu' _ _ h₂ h₁ hw)
    (fun _ hw => union_image_mem_quotient_of_image_subset h₂ h₁ hw) M n).trans ?_
  refine (?_ : Smith.cohomologyMap (Smith.relChainComplexMap R σ₂ hσ₂m') M n =
    (orbitFixedInclusion G Y B M n).app 𝒰 ≫
      Smith.cohomologyMap (Smith.relChainComplexMap R σ₂ hσ₂m) M n).trans ?_
  · exact (cohomologyMap_relChainComplexMap_comp σ₂ hσ₂m _ _ σ₂ hσ₂m'
      (fun W => by generalize σ₂ W = o; induction o using Quotient.inductionOn; rfl) M n).symm
  exact congrArg (_ ≫ ·) (cohomologyMap_relChainComplexMap_comp hq.simplicialMap
    (fun _ hs => hq.image_mem_subnerve (k := .rel) (image_union_fixedPoints_subset hfe hAB) hs)
    (orbitSectionMap 𝒰) (fun _ hw => orbitSection_image_mem_preQuotient hw) σ₂ hσ₂m
    (fun _ => SimplicialMap.comp_apply _ _ _) M n).symm

variable [Finite G] [ParacompactSpace X] [T2Space X] [ParacompactSpace Y] [T2Space Y]

/-- **Naturality of Theorem III.6.7** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem III.6.7, p. 140): for an equivariant map `f : X → Y` with `f(A) ⊆ B`, the isomorphisms
of Theorem III.6.7 for `(X, A)` and `(Y, B)` carry the map of `f` on the limits
(`Cech.orbitFixedCohomologyMap`) to the map of `f* : X* → Y*` on Čech cohomology,
`Ȟⁿ(Y*, B* ∪ Y^G; M) → Ȟⁿ(X*, A* ∪ X^G; M)`. -/
theorem orbitFixedCohomologyMap_comp_orbitFixedCohomologyIso_hom (hAB : A ⊆ f ⁻¹' B) :
    orbitFixedCohomologyMap M n hf hfe hAB ≫ (orbitFixedCohomologyIso A M n).hom =
      (orbitFixedCohomologyIso B M n).hom ≫
        cohomologyMap .rel M n (continuous_orbitMap hf hfe) (fun _ _ => rfl)
          (image_union_fixedPoints_subset hfe hAB) := by
  refine colimit.hom_ext fun 𝒰 => ?_
  have hp := isProjectionAlong_comapProjection hf hfe 𝒰
  have hpe := comapProjection_smul hf hfe 𝒰
  have hq : IsProjectionAlong (orbitMap G f hfe) (𝒰.comap f hf hfe).orbitCovering
      𝒰.orbitCovering fun W => 𝒰.orbitVertex
        (Smith.quotientOrbitMap hp.simplicialMap hpe ((𝒰.comap f hf hfe).orbitSection W)) :=
    fun W => (orbitSet_orbitSection W).symm.subset.trans
      (image_subset_iff.mp (image_orbitSet_subset hfe hp hpe _))
  have e₁ := ι_orbitFixedCohomologyMap_assoc M n hf hfe hAB hp hpe
    ((orbitFixedCohomologyIso A M n).hom)
  have e₂ := ι_orbitFixedCohomologyIso_hom A M n (𝒰.comap f hf hfe)
  have e₄ := toCohomology_comp_cohomologyMap (k := .rel) (M := M) (n := n)
    (continuous_orbitMap hf hfe) (fun _ _ => rfl) hq (image_union_fixedPoints_subset hfe hAB)
  have e₃ := ι_orbitFixedCohomologyIso_hom_assoc B M n 𝒰 (cohomologyMap .rel M n
    (continuous_orbitMap hf hfe) (fun _ _ => rfl) (image_union_fixedPoints_subset hfe hAB))
  have e₅ := quotientCohomologyMap_comp_orbitNerveCohomologyIso_inv_assoc M n hfe hp hpe hq hAB
    (toCohomology .rel _ M n (𝒰.comap f hf hfe).orbitCovering)
  refine e₁.trans (Eq.trans ?_ e₃.symm)
  refine (congrArg (_ ≫ ·) e₂).trans (e₅.trans ?_)
  exact congrArg (fun x => _ ≫ _ ≫ x) e₄.symm

end Natural

end Along

section Regular

variable {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] {A : Set X} {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

variable (G A) in
/-- **`Ȟⁿ(X*, A*; M)` from the regular `G`-coverings** (Bredon, pp. 135 and 141): the colimit
of `Hⁿ(K(𝒰)/G, K(𝒰|A)/G; M)` over the regular `G`-coverings is the Čech cohomology of
`(X*, A*)` (Theorem III.6.1, Proposition III.6.2). -/
def regularOrbitCohomologyIso :
    colimit (regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n) ≅
      cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' A) M n :=
  quotientDiagramIsoOfIsCofinal _ _ M n isCofinal_isRegular ≪≫ orbitCohomologyIso A M n

@[reassoc]
theorem ι_regularOrbitCohomologyIso_hom (𝒰 : ↥{𝒰 : GCovering G X | 𝒰.IsRegular}) :
    colimit.ι (regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n) 𝒰 ≫
        (regularOrbitCohomologyIso G A M n).hom =
      colimit.ι (orbitCohomologyDiagram G X A M n) 𝒰.1 ≫ (orbitCohomologyIso A M n).hom := by
  rw [regularOrbitCohomologyIso, Iso.trans_hom, ι_quotientDiagramIsoOfIsCofinal_hom_assoc]

end Regular

end TopComb.Cech
