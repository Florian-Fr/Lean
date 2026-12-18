module

public import TopComb.Cech.Refinement
public import TopComb.Cech.ImageCover

@[expose] public section

/-!
# Pullbacks of `G`-coverings

Bredon, *Introduction to Compact Transformation Groups*, Section III.6, p. 141. Let
`f : X → Y` be an equivariant map of `G`-spaces.

* `Cech.GCovering.comap 𝒰 f`: the `G`-covering `f⁻¹𝒰 = {f⁻¹(U) | U ∈ 𝒰}` of `X` (without the
  empty set), an image covering (`Cech.GCovering.imageCover`). It is regular if `𝒰` is
  (`isRegular_comap`), of dimension at most `n` if `𝒰` is (`dimLE_comap`), and refinements pull
  back to refinements (`Refines.comap`).
* `Cech.GCovering.IsProjectionAlong f 𝒱 𝒰 p`: a vertex map from a covering of `X` to a
  covering of `Y` with `V ⊆ f⁻¹(p V)`; refinement projections are the projections along the
  identity. There is an equivariant projection along `f` from `f⁻¹𝒰` to `𝒰`
  (`exists_equivariant_isProjectionAlong_comap`); projections along `f` induce simplicial maps
  `K(𝒱) → K(𝒰)`, `K(𝒱|f⁻¹B) → K(𝒰|B)`, `K̄(𝒱|f⁻¹B) → K̄(𝒰|B)`, compose with refinement
  projections, and any two are contiguous on each (`IsProjectionAlong.union_image_mem_nerve`,
  `…_nerveRel`, `…_nerveFull`, `IsProjectionAlong.areContiguous`). This is the naturality of
  constructions over the directed set of `G`-coverings.
-/

noncomputable section

open Set Finset AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Pointwise

namespace TopComb.Cech

universe u

namespace GCovering

variable {G : Type*} {X : Type u} {Y : Type*} [Group G] [MulAction G Y] [TopologicalSpace X]
  [TopologicalSpace Y] {f : X → Y}

omit [TopologicalSpace X] in
/-- Faces of `K(𝒰)` from sets of vertices whose preimages have a common point. -/
theorem mem_nerve_of_preimage {𝒰 : GCovering G Y} {s : Finset 𝒰.Vertex} (hs : s.Nonempty)
    (h : (⋂ V ∈ s, f ⁻¹' V.val).Nonempty) : s ∈ 𝒰.nerve := by
  obtain ⟨x, hx⟩ := h
  exact ⟨hs, f x, mem_iInter₂.mpr fun V hV => mem_iInter₂.mp hx V hV⟩

section Comap

variable [MulAction G X]

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Preimages under an equivariant map commute with translation. -/
theorem smul_preimage_of_equivariant (hfe : ∀ (g : G) x, f (g • x) = g • f x) (g : G)
    (S : Set Y) : g • f ⁻¹' S = f ⁻¹' (g • S) := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_preimage,
    mem_smul_set_iff_inv_smul_mem, hfe]

/-- **The pullback `f⁻¹𝒰`** of a `G`-covering along an equivariant map (Bredon, p. 141): the
nonempty sets `f⁻¹(U)`, `U ∈ 𝒰`. -/
def comap (𝒰 : GCovering G Y) (f : X → Y) (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) : GCovering G X :=
  imageCover (W := 𝒰.Vertex) (fun V => f ⁻¹' V.val)
    (fun V => (𝒰.isOpen _ V.mem).preimage hf)
    (fun x => let ⟨U, hU, hxU⟩ := 𝒰.exists_mem (f x); ⟨⟨U, hU, f x, hxU⟩, hxU⟩)
    (fun g V => (smul_preimage_of_equivariant hfe g V.val).symm)
    (fun _ _ ⟨x, hx, hgx⟩ => by rw [Vertex.smul_eq_of_inter ⟨f x, hx, hgx⟩])

variable {𝒰 : GCovering G Y} {hf : Continuous f} {hfe : ∀ (g : G) x, f (g • x) = g • f x}

theorem mem_comap_sets {W : Set X} :
    W ∈ (𝒰.comap f hf hfe).sets ↔ (∃ V : 𝒰.Vertex, f ⁻¹' V.val = W) ∧ W.Nonempty :=
  mem_imageCover_sets

/-- **`f⁻¹𝒰` is regular if `𝒰` is** (Bredon, p. 141). -/
theorem isRegular_comap (h : 𝒰.IsRegular) : (𝒰.comap f hf hfe).IsRegular := by
  have : Smith.IsRegularAction 𝒰.nerve G := h
  exact isRegular_imageCover (L := 𝒰.nerve) fun _ hs hx => mem_nerve_of_preimage hs hx

/-- `f⁻¹𝒰` has dimension at most `n` if `𝒰` has. -/
theorem dimLE_comap {n : ℕ} (h : 𝒰.DimLE n) : (𝒰.comap f hf hfe).DimLE n :=
  dimLE_imageCover (L := 𝒰.nerve) (fun _ hs hx => mem_nerve_of_preimage hs hx) h

/-- Refinements pull back to refinements. -/
theorem Refines.comap {𝒱 : GCovering G Y} (h : 𝒱.Refines 𝒰) :
    (𝒱.comap f hf hfe).Refines (𝒰.comap f hf hfe) := by
  intro W hW
  obtain ⟨⟨V, rfl⟩, hne⟩ := mem_comap_sets.mp hW
  obtain ⟨U, hU, hVU⟩ := h V.val V.mem
  refine ⟨f ⁻¹' U, mem_comap_sets.mpr ⟨⟨⟨U, hU, V.nonempty.mono hVU⟩, rfl⟩, ?_⟩,
    preimage_mono hVU⟩
  exact hne.mono (preimage_mono hVU)

end Comap

section Along

variable {H : Type*} [Group H] [MulAction H X]

/-- **Projections along `f`**: a vertex map `p` from `K(𝒱)`, `𝒱` a covering of `X`, to `K(𝒰)`,
`𝒰` a covering of `Y`, with `V ⊆ f⁻¹(p V)`. -/
def IsProjectionAlong (f : X → Y) (𝒱 : GCovering H X) (𝒰 : GCovering G Y)
    (p : 𝒱.Vertex → 𝒰.Vertex) : Prop :=
  ∀ V, V.val ⊆ f ⁻¹' (p V).val

/-- Refinement projections are the projections along the identity. -/
theorem isProjectionAlong_id_iff {𝒱 : GCovering H X} {𝒰' : GCovering H X}
    {p : 𝒱.Vertex → 𝒰'.Vertex} : IsProjectionAlong id 𝒱 𝒰' p ↔ IsProjection 𝒱 𝒰' p :=
  Iff.rfl

variable {𝒰 : GCovering G Y} {𝒱 : GCovering H X} {p q : 𝒱.Vertex → 𝒰.Vertex}

/-- A refinement projection followed by a projection along `f` is a projection along `f`. -/
theorem IsProjectionAlong.comp_isProjection {K : Type*} [Group K] [MulAction K X]
    {𝒲 : GCovering K X} {r : 𝒲.Vertex → 𝒱.Vertex} (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hr : IsProjection 𝒲 𝒱 r) : IsProjectionAlong f 𝒲 𝒰 (p ∘ r) :=
  fun W => (hr W).trans (hp (r W))

/-- A projection along `f` followed by a refinement projection is a projection along `f`. -/
theorem IsProjection.comp_isProjectionAlong {K : Type*} [Group K] [MulAction K Y]
    {𝒰' : GCovering K Y} {r : 𝒰.Vertex → 𝒰'.Vertex} (hr : IsProjection 𝒰 𝒰' r)
    (hp : IsProjectionAlong f 𝒱 𝒰 p) : IsProjectionAlong f 𝒱 𝒰' (r ∘ p) :=
  fun V => (hp V).trans (preimage_mono (hr (p V)))

/-- If every vertex of `t` contains the image of a vertex of `s`, the image of `⋂ s` lies in
`⋂ t`. -/
theorem iInter_subset_preimage_iInter {s : Finset 𝒱.Vertex} {t : Finset 𝒰.Vertex}
    (h : ∀ U ∈ t, ∃ V ∈ s, V.val ⊆ f ⁻¹' U.val) : ⋂ V ∈ s, V.val ⊆ f ⁻¹' ⋂ U ∈ t, U.val := by
  intro x hx
  refine mem_iInter₂.mpr fun U hU => ?_
  obtain ⟨V, hV, hVU⟩ := h U hU
  exact hVU (mem_iInter₂.mp hx V hV)

/-- Every vertex of `p(s) ∪ q(s)` contains the image of a vertex of `s`. -/
theorem IsProjectionAlong.forall_union_image (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hq : IsProjectionAlong f 𝒱 𝒰 q) (s : Finset 𝒱.Vertex) :
    ∀ U ∈ s.image p ∪ s.image q, ∃ V ∈ s, V.val ⊆ f ⁻¹' U.val := by
  intro U hU
  rcases Finset.mem_union.mp hU with h | h <;> obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp h
  exacts [⟨V, hV, hp V⟩, ⟨V, hV, hq V⟩]

/-- **Contiguity of projections along `f`** on `K(𝒱) → K(𝒰)`. -/
theorem IsProjectionAlong.union_image_mem_nerve (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hq : IsProjectionAlong f 𝒱 𝒰 q) {s : Finset 𝒱.Vertex} (hs : s ∈ 𝒱.nerve) :
    s.image p ∪ s.image q ∈ 𝒰.nerve := by
  obtain ⟨x, hx⟩ := hs.2
  exact ⟨(hs.1.image p).mono Finset.subset_union_left, f x,
    iInter_subset_preimage_iInter (hp.forall_union_image hq s) hx⟩

/-- **Contiguity of projections along `f`** on `K(𝒱|f⁻¹B) → K(𝒰|B)`. -/
theorem IsProjectionAlong.union_image_mem_nerveRel (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hq : IsProjectionAlong f 𝒱 𝒰 q) {B : Set Y} {s : Finset 𝒱.Vertex}
    (hs : s ∈ 𝒱.nerveRel (f ⁻¹' B)) : s.image p ∪ s.image q ∈ 𝒰.nerveRel B := by
  obtain ⟨x, hx, hxB⟩ := hs.2
  exact ⟨(hs.1.image p).mono Finset.subset_union_left, f x,
    iInter_subset_preimage_iInter (hp.forall_union_image hq s) hx, hxB⟩

/-- **Contiguity of projections along `f`** on `K̄(𝒱|f⁻¹B) → K̄(𝒰|B)`. -/
theorem IsProjectionAlong.union_image_mem_nerveFull (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hq : IsProjectionAlong f 𝒱 𝒰 q) {B : Set Y} {s : Finset 𝒱.Vertex}
    (hs : s ∈ 𝒱.nerveFull (f ⁻¹' B)) : s.image p ∪ s.image q ∈ 𝒰.nerveFull B := by
  refine ⟨hp.union_image_mem_nerve hq hs.1, fun U hU => ?_⟩
  obtain ⟨V, hV, hVU⟩ := hp.forall_union_image hq s U hU
  obtain ⟨x, hxV, hxB⟩ := (mem_nerveFull.mp hs).2 V hV
  exact ⟨f x, hVU hxV, hxB⟩

/-- A projection along `f` sends faces of `K(𝒱)` to faces of `K(𝒰)`. -/
theorem IsProjectionAlong.image_mem_nerve (hp : IsProjectionAlong f 𝒱 𝒰 p)
    {s : Finset 𝒱.Vertex} (hs : s ∈ 𝒱.nerve) : s.image p ∈ 𝒰.nerve := by
  have h := hp.union_image_mem_nerve hp hs
  rwa [Finset.union_self] at h

/-- A projection along `f` sends faces of `K(𝒱|f⁻¹B)` to faces of `K(𝒰|B)`. -/
theorem IsProjectionAlong.image_mem_nerveRel (hp : IsProjectionAlong f 𝒱 𝒰 p) {B : Set Y}
    {s : Finset 𝒱.Vertex} (hs : s ∈ 𝒱.nerveRel (f ⁻¹' B)) : s.image p ∈ 𝒰.nerveRel B := by
  have h := hp.union_image_mem_nerveRel hp hs
  rwa [Finset.union_self] at h

/-- A projection along `f` sends faces of `K̄(𝒱|f⁻¹B)` to faces of `K̄(𝒰|B)`. -/
theorem IsProjectionAlong.image_mem_nerveFull (hp : IsProjectionAlong f 𝒱 𝒰 p) {B : Set Y}
    {s : Finset 𝒱.Vertex} (hs : s ∈ 𝒱.nerveFull (f ⁻¹' B)) : s.image p ∈ 𝒰.nerveFull B := by
  have h := hp.union_image_mem_nerveFull hp hs
  rwa [Finset.union_self] at h

/-- **The simplicial map `K(𝒱) → K(𝒰)`** of a projection along `f`. -/
def IsProjectionAlong.simplicialMap (hp : IsProjectionAlong f 𝒱 𝒰 p) :
    SimplicialMap 𝒱.nerve.toPreAbstractSimplicialComplex
      𝒰.nerve.toPreAbstractSimplicialComplex :=
  ⟨p, fun _ hs => hp.image_mem_nerve hs⟩

@[simp]
theorem IsProjectionAlong.coe_simplicialMap (hp : IsProjectionAlong f 𝒱 𝒰 p) :
    ⇑hp.simplicialMap = p :=
  rfl

/-- **Any two projections along `f` are contiguous** on `K(𝒱) → K(𝒰)`. -/
theorem IsProjectionAlong.areContiguous (hp : IsProjectionAlong f 𝒱 𝒰 p)
    (hq : IsProjectionAlong f 𝒱 𝒰 q) : AreContiguous hp.simplicialMap hq.simplicialMap :=
  fun _ hs => hp.union_image_mem_nerve hq hs

end Along

section Canonical

variable [MulAction G X] {𝒰 : GCovering G Y} {hf : Continuous f}
  {hfe : ∀ (g : G) x, f (g • x) = g • f x}

/-- **The canonical projection** `f⁻¹𝒰 → 𝒰`, chosen equivariantly. -/
theorem exists_equivariant_isProjectionAlong_comap :
    ∃ p : (𝒰.comap f hf hfe).Vertex → 𝒰.Vertex, IsProjectionAlong f (𝒰.comap f hf hfe) 𝒰 p ∧
      ∀ (g : G) W, p (g • W) = g • p W := by
  refine exists_equivariant_of_rel (fun (W : (𝒰.comap f hf hfe).Vertex) (V : 𝒰.Vertex) =>
      W.val ⊆ f ⁻¹' V.val)
    (fun g W V h => ?_) (fun g W V h hg => ?_) (fun W => ?_)
  · rw [Vertex.smul_val, Vertex.smul_val, ← smul_preimage_of_equivariant hfe]
    exact smul_set_mono h
  · obtain ⟨x, hx⟩ := W.nonempty
    have hgx : x ∈ (g • W).val := hg.symm ▸ hx
    rw [Vertex.smul_val] at hgx
    have h' := smul_set_mono (a := g) h
    rw [smul_preimage_of_equivariant hfe] at h'
    exact Vertex.smul_eq_of_inter ⟨f x, h hx, h' hgx⟩
  · obtain ⟨V, hV⟩ := exists_eq_of_vertex W
    exact ⟨V, hV ▸ subset_rfl⟩

end Canonical

end GCovering

end TopComb.Cech
