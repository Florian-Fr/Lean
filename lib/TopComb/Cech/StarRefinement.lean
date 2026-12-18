module

public import TopComb.Cech.Refinement

@[expose] public section

/-!
# Star refinements and star projections

Bredon, *Introduction to Compact Transformation Groups*, Section III.6, p. 136.

* `Cech.GCovering.IsStarProjection 𝒱 𝒰 p`: `V' ∩ V ≠ ∅` implies `V' ⊆ p(V)`; such a map is a
  refinement projection (`IsStarProjection.isProjection`). `Cech.GCovering.IsStarRefinement`:
  a refinement with a star projection (Dugundji's star refinements).
* `Cech.GCovering.IsStarProjection.image_mem_nerveRel`: the first part of Lemma III.6.3, a star
  projection maps `K̄(𝒱|A)` into `K(𝒰|A)` for every subset `A`; as a simplicial map,
  `IsStarProjection.fullToRelMap`.
* `Cech.GCovering.IsStarRefinement.exists_equivariant`: for `G`-coverings, a star refinement has
  an equivariant star projection, chosen on orbit representatives (p. 137).
-/

noncomputable section

open Set Finset AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Pointwise

namespace TopComb.Cech

universe u

namespace GCovering

variable {G H : Type*} {X : Type u} [Group G] [MulAction G X] [Group H] [MulAction H X]
  [TopologicalSpace X]

/-- **Star projections** (Bredon, p. 136): a vertex map `p` from `K(𝒱)` to `K(𝒰)` such that
every member `V'` meeting `V` lies in `p(V)`. -/
def IsStarProjection (𝒱 : GCovering H X) (𝒰 : GCovering G X) (p : 𝒱.Vertex → 𝒰.Vertex) : Prop :=
  ∀ V V' : 𝒱.Vertex, (V'.val ∩ V.val).Nonempty → V'.val ⊆ (p V).val

/-- **Star refinements** (Bredon, p. 136; Dugundji, p. 167): `𝒱` refines `𝒰` and has a star
projection to `𝒰`. -/
def IsStarRefinement (𝒱 : GCovering H X) (𝒰 : GCovering G X) : Prop :=
  𝒱.Refines 𝒰 ∧ ∃ p : 𝒱.Vertex → 𝒰.Vertex, IsStarProjection 𝒱 𝒰 p

variable {𝒱 : GCovering H X} {𝒰 : GCovering G X} {p : 𝒱.Vertex → 𝒰.Vertex}

/-- A star projection is a refinement projection. -/
theorem IsStarProjection.isProjection (hp : IsStarProjection 𝒱 𝒰 p) : IsProjection 𝒱 𝒰 p :=
  fun V => hp V V (by rw [inter_self]; exact V.nonempty)

/-- The star of a vertex of a face: every vertex of a face of `K(𝒱)` lies in the image under a
star projection of every other vertex of the face. -/
theorem IsStarProjection.subset_of_mem_nerve (hp : IsStarProjection 𝒱 𝒰 p)
    {s : Finset 𝒱.Vertex} (hs : s ∈ 𝒱.nerve) {V V' : 𝒱.Vertex} (hV : V ∈ s) (hV' : V' ∈ s) :
    V'.val ⊆ (p V).val := by
  obtain ⟨x, hx⟩ := hs.2
  exact hp V V' ⟨x, mem_iInter₂.mp hx V' hV', mem_iInter₂.mp hx V hV⟩

/-- **Lemma III.6.3, first part** (Bredon, p. 136): a star projection `p : 𝒱 → 𝒰` maps the
faces of `K̄(𝒱|A)` to faces of `K(𝒰|A)`, for every subset `A`. If `V₀` is a vertex of the face
meeting `A`, then `V₀ ⊆ p(Vᵢ)` for all `i`. -/
theorem IsStarProjection.image_mem_nerveRel (hp : IsStarProjection 𝒱 𝒰 p) {A : Set X}
    {s : Finset 𝒱.Vertex} (hs : s ∈ 𝒱.nerveFull A) : s.image p ∈ 𝒰.nerveRel A := by
  obtain ⟨V₀, hV₀⟩ := hs.1.1
  obtain ⟨x, hxV₀, hxA⟩ := (mem_nerveFull.mp hs).2 V₀ hV₀
  refine ⟨Finset.image_nonempty.mpr hs.1.1, x, mem_iInter₂.mpr fun W hW => ?_, hxA⟩
  obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
  exact hp.subset_of_mem_nerve hs.1 hV hV₀ hxV₀

/-- **The simplicial map `K̄(𝒱|A) → K(𝒰|A)`** of a star projection (Lemma III.6.3). -/
def IsStarProjection.fullToRelMap (hp : IsStarProjection 𝒱 𝒰 p) (A : Set X) :
    SimplicialMap (𝒱.nerveFull A) (𝒰.nerveRel A) :=
  ⟨p, fun _ hs => hp.image_mem_nerveRel hs⟩

@[simp]
theorem IsStarProjection.coe_fullToRelMap (hp : IsStarProjection 𝒱 𝒰 p) (A : Set X) :
    ⇑(hp.fullToRelMap A) = p :=
  rfl

/-- A star projection followed by a projection is a star projection. -/
theorem IsProjection.comp_isStarProjection {K : Type*} [Group K] [MulAction K X]
    {𝒲 : GCovering K X} {q : 𝒰.Vertex → 𝒲.Vertex} (hq : IsProjection 𝒰 𝒲 q)
    (hp : IsStarProjection 𝒱 𝒰 p) : IsStarProjection 𝒱 𝒲 (q ∘ p) :=
  fun V V' h => (hp V V' h).trans (hq (p V))

/-- **Equivariant star projections** (Bredon, p. 137): if a `G`-covering `𝒱` is a star refinement
of a `G`-covering `𝒰`, there is a star projection `p` with `p (g V) = g p(V)`, chosen on
representatives of the orbits of vertices. -/
theorem IsStarRefinement.exists_equivariant {𝒱 𝒰 : GCovering G X}
    (h : IsStarRefinement 𝒱 𝒰) :
    ∃ p : 𝒱.Vertex → 𝒰.Vertex, IsStarProjection 𝒱 𝒰 p ∧ ∀ (g : G) V, p (g • V) = g • p V := by
  obtain ⟨-, p₀, hp₀⟩ := h
  refine exists_equivariant_choice
    (fun V U => ∀ V' : 𝒱.Vertex, (V'.val ∩ V.val).Nonempty → V'.val ⊆ U.val)
    (fun g V U hVU V' hV' => ?_) (fun V U hVU => hVU V (by rw [inter_self]; exact V.nonempty))
    (fun V => ⟨p₀ V, hp₀ V⟩)
  -- `g⁻¹ V'` meets `V`
  have h₁ : ((g⁻¹ • V').val ∩ V.val).Nonempty := by
    obtain ⟨x, hxV', hxV⟩ := hV'
    refine ⟨g⁻¹ • x, ?_, ?_⟩
    · exact smul_mem_smul_set hxV'
    · have : g⁻¹ • x ∈ g⁻¹ • (g • V).val := smul_mem_smul_set hxV
      rwa [Vertex.smul_val, inv_smul_smul] at this
  have h₂ := smul_set_mono (a := g) (hVU _ h₁)
  rwa [Vertex.smul_val, smul_inv_smul] at h₂

end GCovering

end TopComb.Cech
