module

public import TopComb.Cech.Basic
public import Mathlib.CategoryTheory.Filtered.Basic

@[expose] public section

/-!
# Refinement projections of `G`-coverings

Bredon, *Introduction to Compact Transformation Groups*, Section III.6 (pp. 133–136).

* `Cech.GCovering.inf 𝒰 𝒱`: the covering `𝒰 ∩ 𝒱 = {U ∩ V}` (p. 133), again a `G`-covering,
  refining both. The `G`-coverings ordered by refinement form a directed set
  (`Cech.GCovering.isDirectedOrder`), hence a filtered category
  (`Cech.GCovering.isFiltered`).
* `Cech.GCovering.IsProjection 𝒱 𝒰 p`: `p` is a refinement projection, `V ⊆ p V` for every
  vertex `V` of `K(𝒱)`. Projections exist for every refinement
  (`Cech.GCovering.Refines.exists_isProjection`), and for `G`-coverings there are equivariant
  ones, chosen on orbit representatives (p. 135, `Cech.GCovering.Refines.exists_equivariant`).
  The construction is the general `Cech.exists_equivariant_of_rel`.
* `Cech.GCovering.IsProjection.simplicialMap`, `relMap`, `fullMap`: the simplicial maps
  `K(𝒱) → K(𝒰)`, `K(𝒱|A) → K(𝒰|A)` and `K̄(𝒱|A) → K̄(𝒰|A)` of a projection (p. 136); the
  conditions `s ∈ L → p(s) ∈ L'` of maps of pairs are `IsProjection.image_mem_nerveRel` and
  `IsProjection.image_mem_nerveFull`.
* Any two projections are contiguous on each of the three complexes
  (`IsProjection.areContiguous`, `IsProjection.areContiguous_relMap`,
  `IsProjection.areContiguous_fullMap`), as maps of pairs in the form
  `s ∈ L → p(s) ∪ q(s) ∈ L'` (`IsProjection.union_image_mem_nerve`, `…_nerveRel`,
  `…_nerveFull`).
-/

noncomputable section

open Set Finset AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Pointwise

namespace TopComb.Cech

universe u

namespace GCovering

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]

section Inf

/-- **The covering `𝒰 ∩ 𝒱`** (Bredon, p. 133): the intersections `U ∩ V` of members. For
`G`-coverings it is again a `G`-covering. -/
def inf (𝒰 𝒱 : GCovering G X) : GCovering G X where
  sets := Set.image2 (· ∩ ·) 𝒰.sets 𝒱.sets
  isOpen := by
    rintro _ ⟨U, hU, V, hV, rfl⟩
    exact (𝒰.isOpen U hU).inter (𝒱.isOpen V hV)
  sUnion_eq := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨U, hU, hxU⟩ := 𝒰.exists_mem x
    obtain ⟨V, hV, hxV⟩ := 𝒱.exists_mem x
    exact mem_sUnion.mpr ⟨U ∩ V, mem_image2_of_mem hU hV, hxU, hxV⟩
  smul_mem := by
    rintro g _ ⟨U, hU, V, hV, rfl⟩
    exact ⟨g • U, 𝒰.smul_mem g U hU, g • V, 𝒱.smul_mem g V hV, smul_set_inter.symm⟩
  eq_of_inter := by
    rintro g _ ⟨U, hU, V, hV, rfl⟩ ⟨x, ⟨hxU, hxV⟩, hx⟩
    rw [smul_set_inter] at hx ⊢
    rw [𝒰.eq_of_inter g U hU ⟨x, hxU, hx.1⟩, 𝒱.eq_of_inter g V hV ⟨x, hxV, hx.2⟩]

theorem mem_inf {𝒰 𝒱 : GCovering G X} {W : Set X} :
    W ∈ (𝒰.inf 𝒱).sets ↔ ∃ U ∈ 𝒰.sets, ∃ V ∈ 𝒱.sets, U ∩ V = W :=
  Iff.rfl

/-- `𝒰 ∩ 𝒱` refines `𝒰`. -/
theorem inf_refines_left (𝒰 𝒱 : GCovering G X) : (𝒰.inf 𝒱).Refines 𝒰 := by
  rintro _ ⟨U, hU, V, -, rfl⟩
  exact ⟨U, hU, inter_subset_left⟩

/-- `𝒰 ∩ 𝒱` refines `𝒱`. -/
theorem inf_refines_right (𝒰 𝒱 : GCovering G X) : (𝒰.inf 𝒱).Refines 𝒱 := by
  rintro _ ⟨-, -, V, hV, rfl⟩
  exact ⟨V, hV, inter_subset_right⟩

/-- A covering refining `𝒰` and `𝒱` refines `𝒰 ∩ 𝒱`. -/
theorem Refines.inf {H : Type*} [Group H] [MulAction H X] {𝒲 : GCovering H X}
    {𝒰 𝒱 : GCovering G X} (h₁ : 𝒲.Refines 𝒰) (h₂ : 𝒲.Refines 𝒱) : 𝒲.Refines (𝒰.inf 𝒱) :=
  fun W hW =>
    let ⟨U, hU, hWU⟩ := h₁ W hW
    let ⟨V, hV, hWV⟩ := h₂ W hW
    ⟨U ∩ V, mem_image2_of_mem hU hV, subset_inter hWU hWV⟩

/-- **The trivial covering** `{X}`. -/
def top : GCovering G X where
  sets := {univ}
  isOpen _ h := h ▸ isOpen_univ
  sUnion_eq := sUnion_singleton univ
  smul_mem g _ h := by rw [mem_singleton_iff.mp h, smul_set_univ]; rfl
  eq_of_inter g _ h _ := by rw [mem_singleton_iff.mp h, smul_set_univ]

/-- Every covering refines `{X}`. -/
theorem refines_top {H : Type*} [Group H] [MulAction H X] (𝒰 : GCovering H X) :
    𝒰.Refines (top : GCovering G X) :=
  fun U _ => ⟨univ, rfl, subset_univ U⟩

/-- There are `G`-coverings, `{X}` for one. -/
instance : Nonempty (GCovering G X) :=
  ⟨top⟩

/-- **`G`-coverings form a directed set** under refinement (Bredon, p. 135). -/
instance isDirectedOrder : IsDirectedOrder (GCovering G X) :=
  ⟨fun 𝒰 𝒱 => ⟨𝒰.inf 𝒱, inf_refines_left 𝒰 𝒱, inf_refines_right 𝒰 𝒱⟩⟩

/-- `G`-coverings ordered by refinement form a filtered category. -/
instance isFiltered : CategoryTheory.IsFiltered (GCovering G X) :=
  CategoryTheory.isFiltered_of_directed_le_nonempty _

end Inf

section Projection

variable {H : Type*} [Group H] [MulAction H X]

/-- **Refinement projections**: `p` sends each vertex `V` of `K(𝒱)` to a vertex of `K(𝒰)`
containing it. -/
def IsProjection (𝒱 : GCovering H X) (𝒰 : GCovering G X) (p : 𝒱.Vertex → 𝒰.Vertex) : Prop :=
  ∀ V, V.val ⊆ (p V).val

/-- Every refinement has a refinement projection. -/
theorem Refines.exists_isProjection {𝒱 : GCovering H X} {𝒰 : GCovering G X}
    (h : 𝒱.Refines 𝒰) : ∃ p : 𝒱.Vertex → 𝒰.Vertex, IsProjection 𝒱 𝒰 p := by
  have hex : ∀ V : 𝒱.Vertex, ∃ W : 𝒰.Vertex, V.val ⊆ W.val := fun V =>
    let ⟨U, hU, hVU⟩ := h V.val V.mem
    ⟨⟨U, hU, V.nonempty.mono hVU⟩, hVU⟩
  choose p hp using hex
  exact ⟨p, hp⟩

/-- The identity is a projection. -/
theorem isProjection_id (𝒰 : GCovering G X) : IsProjection 𝒰 𝒰 id :=
  fun _ => subset_rfl

/-- Projections compose. -/
theorem IsProjection.comp {K : Type*} [Group K] [MulAction K X] {𝒲 : GCovering K X}
    {𝒱 : GCovering H X} {𝒰 : GCovering G X} {p : 𝒲.Vertex → 𝒱.Vertex}
    {q : 𝒱.Vertex → 𝒰.Vertex} (hq : IsProjection 𝒱 𝒰 q) (hp : IsProjection 𝒲 𝒱 p) :
    IsProjection 𝒲 𝒰 (q ∘ p) :=
  fun W => (hp W).trans (hq (p W))

end Projection

section Equivariant

variable {𝒱 𝒰 : GCovering G X}

/-- If a vertex `W` of `K(𝒱)` fixed by `g` lies in a vertex `U` of `K(𝒰)`, then `g` fixes `U`:
`W ⊆ U ∩ g U`. -/
theorem Vertex.smul_eq_of_subset {W : 𝒱.Vertex} {U : 𝒰.Vertex} (hWU : W.val ⊆ U.val) {g : G}
    (hg : g • W = W) : g • U = U := by
  refine Vertex.smul_eq_of_inter ⟨W.nonempty.some, hWU W.nonempty.some_mem, ?_⟩
  have h : W.nonempty.some ∈ (g • W).val := hg.symm ▸ W.nonempty.some_mem
  exact smul_set_mono hWU h

/-- **Equivariant choices** (Bredon, p. 135): let `R` be an invariant relation between two
`G`-types `α` and `β` such that whenever `R a b` and `g` fixes `a`, `g` fixes `b`. If every `a`
is related to some `b`, there is an equivariant `p` with `R a (p a)` for all `a`: choose `p` on
representatives of the orbits and extend by `p (g a) = g p(a)`. -/
theorem _root_.TopComb.Cech.exists_equivariant_of_rel {α β : Type*} [MulAction G α]
    [MulAction G β] (R : α → β → Prop) (hR : ∀ (g : G) a b, R a b → R (g • a) (g • b))
    (hfix : ∀ (g : G) a b, R a b → g • a = a → g • b = b) (hex : ∀ a, ∃ b, R a b) :
    ∃ p : α → β, (∀ a, R a (p a)) ∧ ∀ (g : G) a, p (g • a) = g • p a := by
  choose u hu using hex
  -- the representative of the orbit of `a`
  let r : α → α := fun a => (Quotient.mk (MulAction.orbitRel G α) a).out
  have hr : ∀ a, ∃ γ : G, γ • r a = a := fun a => by
    have h : MulAction.orbitRel G α (r a) a := Quotient.exact (Quotient.out_eq _)
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.mp (Setoid.symm' _ h)
    exact ⟨γ, hγ⟩
  have hrg : ∀ (g : G) a, r (g • a) = r a := fun g a => by
    have h : MulAction.orbitRel G α (g • a) a :=
      MulAction.orbitRel_apply.mpr (MulAction.mem_orbit a g)
    exact congrArg Quotient.out (Quotient.sound h)
  choose γ hγ using hr
  refine ⟨fun a => γ a • u (r a), fun a => ?_, fun g a => ?_⟩
  · have h := hR (γ a) _ _ (hu (r a))
    rwa [hγ a] at h
  · simp only [hrg g a]
    -- `k = γ(ga)⁻¹ g γ(a)` fixes the representative, hence its chosen partner
    have hk : ((γ (g • a))⁻¹ * g * γ a) • r a = r a := by
      rw [mul_smul, mul_smul, hγ a, inv_smul_eq_iff, ← hrg g a, hγ]
    have hkU := hfix _ _ _ (hu (r a)) hk
    calc γ (g • a) • u (r a) = γ (g • a) • ((γ (g • a))⁻¹ * g * γ a) • u (r a) := by
          rw [hkU]
      _ = g • γ a • u (r a) := by rw [mul_smul, mul_smul, smul_inv_smul]

/-- **Equivariant choices for coverings** (Bredon, p. 135): let `R` be an invariant relation
between the vertices of `K(𝒱)` and `K(𝒰)` such that `R V U` implies `V ⊆ U`. If every `V` is
related to some `U`, then there is an equivariant `p` with `R V (p V)` for all `V`; it is well
defined on orbits since `𝒰` is a `G`-covering. -/
theorem exists_equivariant_choice (R : 𝒱.Vertex → 𝒰.Vertex → Prop)
    (hR : ∀ (g : G) V U, R V U → R (g • V) (g • U)) (hsub : ∀ V U, R V U → V.val ⊆ U.val)
    (hex : ∀ V, ∃ U, R V U) :
    ∃ p : 𝒱.Vertex → 𝒰.Vertex, (∀ V, R V (p V)) ∧ ∀ (g : G) V, p (g • V) = g • p V :=
  exists_equivariant_of_rel R hR (fun _ _ _ h hg => Vertex.smul_eq_of_subset (hsub _ _ h) hg)
    hex

/-- **Equivariant refinement projections** (Bredon, p. 135): if a `G`-covering `𝒱` refines a
`G`-covering `𝒰`, there is a projection `p : 𝒱 → 𝒰` with `p (g V) = g p(V)`. -/
theorem Refines.exists_equivariant (h : 𝒱.Refines 𝒰) :
    ∃ p : 𝒱.Vertex → 𝒰.Vertex, IsProjection 𝒱 𝒰 p ∧ ∀ (g : G) V, p (g • V) = g • p V :=
  exists_equivariant_choice (fun V U => V.val ⊆ U.val)
    (fun _ _ _ h => smul_set_mono h) (fun _ _ h => h)
    (fun V => let ⟨U, hU, hVU⟩ := h V.val V.mem; ⟨⟨U, hU, V.nonempty.mono hVU⟩, hVU⟩)

end Equivariant

section Nerve

variable {H : Type*} [Group H] [MulAction H X] {𝒱 : GCovering H X} {𝒰 : GCovering G X}

/-- If every vertex of `t` contains a vertex of `s`, then `⋂ s ⊆ ⋂ t`. -/
theorem iInter_subset_iInter {s : Finset 𝒱.Vertex} {t : Finset 𝒰.Vertex}
    (h : ∀ W ∈ t, ∃ V ∈ s, V.val ⊆ W.val) : ⋂ V ∈ s, V.val ⊆ ⋂ W ∈ t, W.val := by
  intro x hx
  refine mem_iInter₂.mpr fun W hW => ?_
  obtain ⟨V, hV, hVW⟩ := h W hW
  exact hVW (mem_iInter₂.mp hx V hV)

/-- Faces of `K(𝒱)` give faces of `K(𝒰)` along vertices that contain them. -/
theorem mem_nerve_of_forall_subset {s : Finset 𝒱.Vertex} {t : Finset 𝒰.Vertex}
    (hs : s ∈ 𝒱.nerve) (ht : t.Nonempty) (h : ∀ W ∈ t, ∃ V ∈ s, V.val ⊆ W.val) :
    t ∈ 𝒰.nerve :=
  ⟨ht, hs.2.mono (iInter_subset_iInter h)⟩

/-- Faces of `K(𝒱|A)` give faces of `K(𝒰|A)` along vertices that contain them. -/
theorem mem_nerveRel_of_forall_subset {A : Set X} {s : Finset 𝒱.Vertex} {t : Finset 𝒰.Vertex}
    (hs : s ∈ 𝒱.nerveRel A) (ht : t.Nonempty) (h : ∀ W ∈ t, ∃ V ∈ s, V.val ⊆ W.val) :
    t ∈ 𝒰.nerveRel A :=
  ⟨ht, hs.2.mono (inter_subset_inter_left A (iInter_subset_iInter h))⟩

/-- Faces of `K̄(𝒱|A)` give faces of `K̄(𝒰|A)` along vertices that contain them. -/
theorem mem_nerveFull_of_forall_subset {A : Set X} {s : Finset 𝒱.Vertex}
    {t : Finset 𝒰.Vertex} (hs : s ∈ 𝒱.nerveFull A) (ht : t.Nonempty)
    (h : ∀ W ∈ t, ∃ V ∈ s, V.val ⊆ W.val) : t ∈ 𝒰.nerveFull A := by
  refine ⟨mem_nerve_of_forall_subset hs.1 ht h, fun W hW => ?_⟩
  obtain ⟨V, hV, hVW⟩ := h W hW
  exact ((mem_nerveFull.mp hs).2 V hV).mono (inter_subset_inter_left A hVW)

variable {p q : 𝒱.Vertex → 𝒰.Vertex}

/-- Every vertex of `p(s)` contains a vertex of `s`. -/
theorem IsProjection.forall_image {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsProjection 𝒱 𝒰 p)
    (s : Finset 𝒱.Vertex) : ∀ W ∈ s.image p, ∃ V ∈ s, V.val ⊆ W.val := by
  intro W hW
  obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
  exact ⟨V, hV, hp V⟩

/-- Every vertex of `p(s) ∪ q(s)` contains a vertex of `s`. -/
theorem IsProjection.forall_union_image (hp : IsProjection 𝒱 𝒰 p)
    (hq : IsProjection 𝒱 𝒰 q) (s : Finset 𝒱.Vertex) :
    ∀ W ∈ s.image p ∪ s.image q, ∃ V ∈ s, V.val ⊆ W.val := by
  intro W hW
  rcases Finset.mem_union.mp hW with h | h
  exacts [hp.forall_image s W h, hq.forall_image s W h]

/-- A projection sends faces of `K(𝒱)` to faces of `K(𝒰)`. -/
theorem IsProjection.image_mem_nerve (hp : IsProjection 𝒱 𝒰 p) {s : Finset 𝒱.Vertex}
    (hs : s ∈ 𝒱.nerve) : s.image p ∈ 𝒰.nerve :=
  mem_nerve_of_forall_subset hs (hs.1.image p) (hp.forall_image s)

/-- A projection sends faces of `K(𝒱|A)` to faces of `K(𝒰|A)` (Bredon, p. 136). -/
theorem IsProjection.image_mem_nerveRel (hp : IsProjection 𝒱 𝒰 p) {A : Set X}
    {s : Finset 𝒱.Vertex} (hs : s ∈ 𝒱.nerveRel A) : s.image p ∈ 𝒰.nerveRel A :=
  mem_nerveRel_of_forall_subset hs (hs.1.image p) (hp.forall_image s)

/-- A projection sends faces of `K̄(𝒱|A)` to faces of `K̄(𝒰|A)` (Bredon, p. 136). -/
theorem IsProjection.image_mem_nerveFull (hp : IsProjection 𝒱 𝒰 p) {A : Set X}
    {s : Finset 𝒱.Vertex} (hs : s ∈ 𝒱.nerveFull A) : s.image p ∈ 𝒰.nerveFull A :=
  mem_nerveFull_of_forall_subset hs (hs.1.1.image p) (hp.forall_image s)

/-- **Contiguity of projections on `K(𝒱)`**: for two projections `p, q` and a face `s`,
`p(s) ∪ q(s)` is a face of `K(𝒰)`. -/
theorem IsProjection.union_image_mem_nerve (hp : IsProjection 𝒱 𝒰 p)
    (hq : IsProjection 𝒱 𝒰 q) {s : Finset 𝒱.Vertex} (hs : s ∈ 𝒱.nerve) :
    s.image p ∪ s.image q ∈ 𝒰.nerve :=
  mem_nerve_of_forall_subset hs ((hs.1.image p).mono Finset.subset_union_left)
    (hp.forall_union_image hq s)

/-- **Contiguity of projections on `K(𝒱|A)`** (Bredon, p. 136). -/
theorem IsProjection.union_image_mem_nerveRel (hp : IsProjection 𝒱 𝒰 p)
    (hq : IsProjection 𝒱 𝒰 q) {A : Set X} {s : Finset 𝒱.Vertex} (hs : s ∈ 𝒱.nerveRel A) :
    s.image p ∪ s.image q ∈ 𝒰.nerveRel A :=
  mem_nerveRel_of_forall_subset hs ((hs.1.image p).mono Finset.subset_union_left)
    (hp.forall_union_image hq s)

/-- **Contiguity of projections on `K̄(𝒱|A)`** (Bredon, p. 136). -/
theorem IsProjection.union_image_mem_nerveFull (hp : IsProjection 𝒱 𝒰 p)
    (hq : IsProjection 𝒱 𝒰 q) {A : Set X} {s : Finset 𝒱.Vertex} (hs : s ∈ 𝒱.nerveFull A) :
    s.image p ∪ s.image q ∈ 𝒰.nerveFull A :=
  mem_nerveFull_of_forall_subset hs ((hs.1.1.image p).mono Finset.subset_union_left)
    (hp.forall_union_image hq s)

/-- **The simplicial map `K(𝒱) → K(𝒰)`** of a refinement projection (Bredon, p. 135). -/
def IsProjection.simplicialMap (hp : IsProjection 𝒱 𝒰 p) :
    SimplicialMap 𝒱.nerve.toPreAbstractSimplicialComplex
      𝒰.nerve.toPreAbstractSimplicialComplex :=
  ⟨p, fun _ hs => hp.image_mem_nerve hs⟩

/-- **The simplicial map `K(𝒱|A) → K(𝒰|A)`** of a refinement projection. -/
def IsProjection.relMap (hp : IsProjection 𝒱 𝒰 p) (A : Set X) :
    SimplicialMap (𝒱.nerveRel A) (𝒰.nerveRel A) :=
  ⟨p, fun _ hs => hp.image_mem_nerveRel hs⟩

/-- **The simplicial map `K̄(𝒱|A) → K̄(𝒰|A)`** of a refinement projection. -/
def IsProjection.fullMap (hp : IsProjection 𝒱 𝒰 p) (A : Set X) :
    SimplicialMap (𝒱.nerveFull A) (𝒰.nerveFull A) :=
  ⟨p, fun _ hs => hp.image_mem_nerveFull hs⟩

@[simp]
theorem IsProjection.coe_simplicialMap (hp : IsProjection 𝒱 𝒰 p) : ⇑hp.simplicialMap = p :=
  rfl

@[simp]
theorem IsProjection.coe_relMap (hp : IsProjection 𝒱 𝒰 p) (A : Set X) : ⇑(hp.relMap A) = p :=
  rfl

@[simp]
theorem IsProjection.coe_fullMap (hp : IsProjection 𝒱 𝒰 p) (A : Set X) :
    ⇑(hp.fullMap A) = p :=
  rfl

/-- **Any two refinement projections are contiguous** on `K(𝒱) → K(𝒰)` (Bredon, p. 135). -/
theorem IsProjection.areContiguous (hp : IsProjection 𝒱 𝒰 p) (hq : IsProjection 𝒱 𝒰 q) :
    AreContiguous hp.simplicialMap hq.simplicialMap :=
  fun _ hs => hp.union_image_mem_nerve hq hs

/-- **Any two refinement projections are contiguous** on `K(𝒱|A) → K(𝒰|A)` (Bredon,
p. 136). -/
theorem IsProjection.areContiguous_relMap (hp : IsProjection 𝒱 𝒰 p)
    (hq : IsProjection 𝒱 𝒰 q) (A : Set X) : AreContiguous (hp.relMap A) (hq.relMap A) :=
  fun _ hs => hp.union_image_mem_nerveRel hq hs

/-- **Any two refinement projections are contiguous** on `K̄(𝒱|A) → K̄(𝒰|A)` (Bredon,
p. 136). -/
theorem IsProjection.areContiguous_fullMap (hp : IsProjection 𝒱 𝒰 p)
    (hq : IsProjection 𝒱 𝒰 q) (A : Set X) : AreContiguous (hp.fullMap A) (hq.fullMap A) :=
  fun _ hs => hp.union_image_mem_nerveFull hq hs

end Nerve

end GCovering

end TopComb.Cech
