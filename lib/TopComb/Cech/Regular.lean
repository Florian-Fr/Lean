module

public import TopComb.Cech.ImageCover
public import TopComb.Nerve.PartitionNerve
public import PaperLib.AlgebraicTopology.SimplicialComplex.FreeQuotientCovering
public import TauCeti.Order.Chain

@[expose] public section

/-!
# Regular `G`-coverings are cofinal

Bredon, *Introduction to Compact Transformation Groups*, Section III.6, pp. 133–135.

* The covering `k⁻¹L` for `L` the second barycentric subdivision of a simplicial `G`-complex `K`
  and an equivariant map `k : X → |K|`: the sets `Cech.sdSdStar k σ`, the inverse images of the
  open vertex stars of `|L| = |K|` (`Cech.sdSdHomeomorph`). It is a regular `G`-covering
  (`Cech.sdSdCover`, `Cech.sdSdCover_isRegular`), each member lies in the inverse image of the
  open star of every vertex of `K` of its carrier (`Cech.pos_of_mem_sdSdStar`), and the star of
  a member lies in the inverse image of the open star of one vertex of `K`
  (`Cech.exists_star_sdSdStar`); this is the star refinement of Lemma III.6.3.
* `Cech.InvIndex G 𝒰`: the families `(U_g)_{g ∈ G}` of members of a covering, indexing the
  invariant refinement `⋂_g g 𝒰 = {⋂_g g U_g}` (`Cech.invSet`); its dimension is at most
  `(n + 1)^|G| − 1` when `𝒰` has dimension at most `n` (p. 133).
* `Cech.averagePartition`: the `G`-partition of unity `f'_U(x) = |G|⁻¹ ∑_g f_{gU}(g x)`
  obtained from a partition of unity subordinate to an invariant family (p. 133).
* `Cech.exists_regular_star_refinement`: every open covering `𝒰` of a paracompact Hausdorff
  `G`-space has a locally finite regular `G`-covering refinement whose members have their stars
  in members of `𝒰`, of dimension at most `(n + 1)^|G| − 1` if `𝒰` has dimension at most `n`.
* `Cech.exists_regular_refinement`, `Cech.exists_regular_refinement_of_finitistic`:
  **Theorem III.6.1**, the locally finite regular `G`-coverings of a paracompact `G`-space are
  cofinal, and the finite-dimensional ones are cofinal when the space is finitistic.
* `Cech.GCovering.locallyFinite_vertex_iff`: local finiteness of the members and of the nonempty
  members agree.
-/

noncomputable section

open Set Finset Topology AbstractSimplicialComplex TauCeti.SetLike
open scoped Pointwise

namespace TopComb.Cech

universe u

attribute [local instance] faceMulAction realizationMulAction
  IsSimplicialAction.barycentricSubdivision

section Subdivision

/-! ### Positivity of coordinates under the subdivision homeomorphisms -/

variable {V : Type*} (K : AbstractSimplicialComplex V)

/-- The homeomorphism `|sd² K| ≅ |K|`, the composite of the two subdivision homeomorphisms. -/
def sdSdHomeomorph : K.barycentricSubdivision.barycentricSubdivision.Realization ≃ₜ K.Realization :=
  K.barycentricSubdivision.barycentricSubdivisionRealizationHomeomorph.trans
    K.barycentricSubdivisionRealizationHomeomorph

variable {K}

/-- A point of `|sd K|` with a positive coordinate at a face `τ` has positive coordinates at the
vertices of `τ` in `|K|`. -/
theorem pos_barycentricSubdivisionRealizationHomeomorph {x : K.barycentricSubdivision.Realization}
    {τ : Face K} (hτ : 0 < x.1 τ) {v : V} (hv : v ∈ τ.1) :
    0 < (K.barycentricSubdivisionRealizationHomeomorph x).1 v := by
  rw [barycentricSubdivisionRealizationHomeomorph_apply, barycentricSubdivisionRealizationMap_val,
    barycentricSubdivisionLinearMap_apply]
  refine Finset.sum_pos' (fun σ _ => mul_nonneg (Realization.nonneg _ x σ) ?_) ⟨τ, ?_, ?_⟩
  · split_ifs
    · positivity
    · exact le_rfl
  · exact Finsupp.mem_support_iff.mpr hτ.ne'
  · simp only [hv, ↓reduceIte]
    exact mul_pos hτ (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, hv⟩)))

/-- A point of `|sd² K|` with a positive coordinate at a chain `σ` has positive coordinates at
the vertices of every face of the chain. -/
theorem pos_sdSdHomeomorph {z : K.barycentricSubdivision.barycentricSubdivision.Realization}
    {σ : Face K.barycentricSubdivision} (hσ : 0 < z.1 σ) {τ : Face K} (hτ : τ ∈ σ.1) {v : V}
    (hv : v ∈ τ.1) : 0 < (sdSdHomeomorph K z).1 v :=
  pos_barycentricSubdivisionRealizationHomeomorph
    (pos_barycentricSubdivisionRealizationHomeomorph hσ hτ) hv

variable {G : Type*} [Group G] [MulAction G V] [K.IsSimplicialAction G]

/-- The coordinates of a translate. -/
theorem realization_smul_apply (g : G) (x : K.Realization) (v : V) :
    (g • x).1 (g • v) = x.1 v := by
  rw [realizationMulAction_smul_val]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

/-- The homeomorphism `|sd² K| ≅ |K|` is equivariant. -/
theorem sdSdHomeomorph_symm_smul (g : G) (y : K.Realization) :
    (sdSdHomeomorph K).symm (g • y) = g • (sdSdHomeomorph K).symm y := by
  rw [sdSdHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_trans_apply,
    barycentricSubdivisionRealizationHomeomorph_symm_smul,
    barycentricSubdivisionRealizationHomeomorph_symm_smul]

end Subdivision

section StarCover

/-! ### The covering by inverse images of open stars of the second subdivision -/

variable {V : Type*} {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]
  [K.IsSimplicialAction G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The map `X → |sd² K|` of a map `k : X → |K|`. -/
def sdSdMap (k : C(X, K.Realization)) :
    C(X, K.barycentricSubdivision.barycentricSubdivision.Realization) :=
  ⟨fun x => (sdSdHomeomorph K).symm (k x), (sdSdHomeomorph K).symm.continuous.comp k.continuous⟩

/-- **The members of `k⁻¹L`** for `L = sd² K` (Bredon, p. 134): the inverse image of the open star
of a vertex `σ` of `L`. -/
def sdSdStar (k : C(X, K.Realization)) (σ : Face K.barycentricSubdivision) : Set X :=
  sdSdMap k ⁻¹' K.barycentricSubdivision.barycentricSubdivision.openStarRealization σ

theorem mem_sdSdStar {k : C(X, K.Realization)} {σ : Face K.barycentricSubdivision} {x : X} :
    x ∈ sdSdStar k σ ↔ 0 < ((sdSdHomeomorph K).symm (k x)).1 σ := by
  rw [sdSdStar, Set.mem_preimage, mem_openStarRealization]
  rfl

theorem isOpen_sdSdStar (k : C(X, K.Realization)) (σ : Face K.barycentricSubdivision) :
    IsOpen (sdSdStar k σ) :=
  (isOpen_openStarRealization _ σ).preimage (sdSdMap k).continuous

theorem exists_mem_sdSdStar (k : C(X, K.Realization)) (x : X) : ∃ σ, x ∈ sdSdStar k σ :=
  exists_mem_openStarRealization _ _

/-- A point of a member of `k⁻¹L` is sent into the open star of every vertex of `K` of its
carrier. -/
theorem pos_of_mem_sdSdStar {k : C(X, K.Realization)} {σ : Face K.barycentricSubdivision}
    {x : X} (hx : x ∈ sdSdStar k σ) {τ : Face K} (hτ : τ ∈ σ.1) {v : V} (hv : v ∈ τ.1) :
    0 < (k x).1 v := by
  have h := pos_sdSdHomeomorph (mem_sdSdStar.mp hx) hτ hv
  rwa [Homeomorph.apply_symm_apply] at h

/-- A finite set of vertices of `L` whose members of `k⁻¹L` have a common point is a face of
`L`. -/
theorem mem_sdSd_of_nonempty (k : C(X, K.Realization))
    (s : Finset (Face K.barycentricSubdivision)) (hs : s.Nonempty)
    (h : (⋂ σ ∈ s, sdSdStar k σ).Nonempty) :
    s ∈ K.barycentricSubdivision.barycentricSubdivision := by
  obtain ⟨x, hx⟩ := h
  set z := sdSdMap k x
  refine K.barycentricSubdivision.barycentricSubdivision.isRelLowerSet_faces.mem_of_le
    (support_mem _ z) (fun σ hσ => ?_) hs
  exact (mem_openStarRealization_iff_mem_support _).mp (mem_iInter₂.mp hx σ hσ)

/-- The members of `k⁻¹L` form an equivariant family for an equivariant map `k`. -/
theorem sdSdStar_smul {k : C(X, K.Realization)} (hk : ∀ (g : G) x, k (g • x) = g • k x)
    (g : G) (σ : Face K.barycentricSubdivision) : sdSdStar k (g • σ) = g • sdSdStar k σ := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_sdSdStar, mem_sdSdStar, hk,
    sdSdHomeomorph_symm_smul]
  rw [← realization_smul_apply g (g⁻¹ • (sdSdHomeomorph K).symm (k x)) σ, smul_inv_smul]

/-- A face of `K` and a vertex of it in the carrier of every vertex of `sd K`. -/
theorem exists_mem_face (σ : Face K.barycentricSubdivision) : ∃ τ ∈ σ.1, ∃ v, v ∈ τ.1 := by
  obtain ⟨τ, hτ⟩ := K.barycentricSubdivision.isRelLowerSet_faces.prop_of_mem σ.2
  obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem τ.2
  exact ⟨τ, hτ, v, hv⟩

/-- **Local finiteness of `k⁻¹L`**: if near every point the carriers of the images under `k` lie
in one finite set of vertices, the family of members of `k⁻¹L` is locally finite. -/
theorem locallyFinite_sdSdStar (k : C(X, K.Realization))
    (hk : ∀ x, ∃ O ∈ 𝓝 x, ∃ S : Finset V, ∀ y ∈ O, (k y).1.support ⊆ S) :
    LocallyFinite (sdSdStar k) := by
  classical
  intro x
  obtain ⟨O, hO, S, hS⟩ := hk x
  refine ⟨O, hO, ?_⟩
  let f : Face K.barycentricSubdivision → Finset (Finset V) := fun σ => σ.1.image Subtype.val
  have hf : Function.Injective f := fun σ σ' h =>
    Subtype.ext (Finset.image_injective Subtype.val_injective h)
  refine ((S.powerset.powerset : Set (Finset (Finset V))).toFinite.preimage
    hf.injOn).subset ?_
  rintro σ ⟨y, hyσ, hyO⟩
  simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_powerset]
  intro t ht
  rw [Finset.mem_powerset]
  intro v hv
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp ht
  exact hS y hyO (Finsupp.mem_support_iff.mpr (pos_of_mem_sdSdStar hyσ hτ hv).ne')

/-- **Members of `k⁻¹L` are star-refining** (Bredon, p. 137): for every vertex `σ` of `L` there
is a vertex `v` of `K` such that every member of `k⁻¹L` meeting the member at `σ` is sent into the
open star of `v`. The vertex `v` lies in the least face of the chain `σ`. -/
theorem exists_star_sdSdStar (k : C(X, K.Realization)) (σ : Face K.barycentricSubdivision) :
    ∃ v : V, (∃ τ ∈ σ.1, v ∈ τ.1) ∧ ∀ σ' : Face K.barycentricSubdivision,
      (sdSdStar k σ ∩ sdSdStar k σ').Nonempty → ∀ x ∈ sdSdStar k σ', 0 < (k x).1 v := by
  classical
  have hσ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp σ.2
  obtain ⟨τ₀, hτ₀, hmin⟩ := hσ.2.exists_isLeast σ.1.finite_toSet (Finset.coe_nonempty.mpr hσ.1)
  obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem τ₀.2
  refine ⟨v, ⟨τ₀, hτ₀, hv⟩, fun σ' hσσ' x hx => ?_⟩
  have hpair : ({σ, σ'} : Finset _) ∈ K.barycentricSubdivision.barycentricSubdivision := by
    refine mem_sdSd_of_nonempty k _ (Finset.insert_nonempty _ _) ?_
    obtain ⟨y, hy, hy'⟩ := hσσ'
    refine ⟨y, mem_iInter₂.mpr fun ρ hρ => ?_⟩
    rcases Finset.mem_insert.mp hρ with rfl | hρ
    · exact hy
    · rw [Finset.mem_singleton.mp hρ]; exact hy'
  rcases (TauCeti.PreAbstractSimplicialComplex.pair_mem_barycentricSubdivision_iff σ σ').mp
    hpair with h | h
  · exact pos_of_mem_sdSdStar hx (h hτ₀) hv
  · obtain ⟨τ, hτ⟩ := K.barycentricSubdivision.isRelLowerSet_faces.prop_of_mem σ'.2
    exact pos_of_mem_sdSdStar hx hτ (hmin (h hτ) hv)

/-- The action on the second barycentric subdivision is regular (Bredon, p. 117). -/
theorem isRegularAction_sdSd :
    Smith.IsRegularAction K.barycentricSubdivision.barycentricSubdivision G :=
  Smith.isRegularAction_sd_sd

attribute [local instance] isRegularAction_sdSd

variable {k : C(X, K.Realization)} (hk : ∀ (g : G) x, k (g • x) = g • k x)

/-- **The covering `k⁻¹L`** (Bredon, p. 134) for `L = sd² K` and an equivariant map
`k : X → |K|`: the nonempty inverse images of the open vertex stars of `|L| = |K|`, a
`G`-covering. -/
def sdSdCover : GCovering G X :=
  GCovering.imageCover (sdSdStar k) (isOpen_sdSdStar k) (exists_mem_sdSdStar k)
    (sdSdStar_smul hk) (GCovering.imageCover_primitive_of_conditionA'
      (mem_sdSd_of_nonempty k) Smith.IsRegularAction.conditionA')

/-- **`k⁻¹L` is regular** (Bredon, p. 134). -/
theorem sdSdCover_isRegular : (sdSdCover hk).IsRegular :=
  GCovering.isRegular_imageCover (mem_sdSd_of_nonempty k)

/-- `k⁻¹L` is locally finite if, near every point, the carriers of the images lie in one finite
set of vertices. -/
theorem sdSdCover_locallyFinite
    (hfin : ∀ x, ∃ O ∈ 𝓝 x, ∃ S : Finset V, ∀ y ∈ O, (k y).1.support ⊆ S) :
    LocallyFinite fun V : (sdSdCover hk).Vertex => V.val :=
  GCovering.locallyFinite_imageCover (locallyFinite_sdSdStar k hfin)

/-- `k⁻¹L` has dimension at most `n` if `K` has. -/
theorem sdSdCover_dimLE {n : ℕ} (hK : ∀ s ∈ K, s.card ≤ n + 1) : (sdSdCover hk).DimLE n :=
  GCovering.dimLE_imageCover (mem_sdSd_of_nonempty k) fun _ ht =>
    TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision
      (fun _ hs => TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision
        hK hs) ht

/-- `k⁻¹L` refines a covering `𝒰` if the inverse image of the open star of each vertex of `K`
lies in a member of `𝒰`. -/
theorem sdSdCover_refines {H : Type*} [Group H] [MulAction H X] {𝒰 : GCovering H X}
    (h : ∀ v : V, ∃ U ∈ 𝒰.sets, {x | 0 < (k x).1 v} ⊆ U) : (sdSdCover hk).Refines 𝒰 :=
  GCovering.imageCover_refines fun σ => by
    obtain ⟨τ, hτ, v, hv⟩ := exists_mem_face σ
    obtain ⟨U, hU, hvU⟩ := h v
    exact ⟨U, hU, fun x hx => hvU (pos_of_mem_sdSdStar hx hτ hv)⟩

/-- **`k⁻¹L` is a star refinement** (Bredon, p. 137): if the inverse image of the open star of
each vertex of `K` lies in a member of `𝒰`, the star of every member of `k⁻¹L` lies in a member of
`𝒰`. -/
theorem sdSdCover_star {H : Type*} [Group H] [MulAction H X] {𝒰 : GCovering H X}
    (h : ∀ v : V, ∃ U ∈ 𝒰.sets, {x | 0 < (k x).1 v} ⊆ U) (W : (sdSdCover hk).Vertex) :
    ∃ U ∈ 𝒰.sets, ∀ W' : (sdSdCover hk).Vertex, (W'.val ∩ W.val).Nonempty → W'.val ⊆ U := by
  obtain ⟨σ, hσ⟩ := GCovering.exists_eq_of_vertex W
  obtain ⟨v, -, hv⟩ := exists_star_sdSdStar k σ
  obtain ⟨U, hU, hvU⟩ := h v
  refine ⟨U, hU, fun W' hW' x hx => hvU ?_⟩
  obtain ⟨σ', hσ'⟩ := GCovering.exists_eq_of_vertex W'
  rw [← hσ', ← hσ, Set.inter_comm] at hW'
  rw [← hσ'] at hx
  exact hv σ' hW' x hx

end StarCover

section Invariant

/-! ### The invariant refinement `⋂_g g 𝒰` -/

variable (G : Type*) [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- **Families `(U_g)_{g ∈ G}` of members of a covering**, the indices of the invariant
refinement `⋂_g g 𝒰 = {⋂_g g U_g}` (Bredon, p. 133). `G` acts by `(h • c) g = c (h⁻¹ g)`. -/
def InvIndex (𝒰 : Covering X) := G → 𝒰.sets

variable {G} {𝒰 : Covering X}

instance : MulAction G (InvIndex G 𝒰) where
  smul h c := fun g => c (h⁻¹ * g)
  one_smul c := funext fun g => by
    change c (1⁻¹ * g) = c g
    rw [inv_one, one_mul]
  mul_smul h₁ h₂ c := funext fun g => by
    change c ((h₁ * h₂)⁻¹ * g) = c (h₂⁻¹ * (h₁⁻¹ * g))
    rw [mul_inv_rev, mul_assoc]

omit [MulAction G X] in
theorem InvIndex.smul_apply (h : G) (c : InvIndex G 𝒰) (g : G) : (h • c) g = c (h⁻¹ * g) :=
  rfl

/-- **The members of `⋂_g g 𝒰`**: `⋂_g g U_g` for a family `(U_g)`. -/
def invSet (c : InvIndex G 𝒰) : Set X :=
  ⋂ g, g • (c g : Set X)

theorem mem_invSet {c : InvIndex G 𝒰} {x : X} :
    x ∈ invSet c ↔ ∀ g : G, g⁻¹ • x ∈ (c g : Set X) := by
  simp only [invSet, mem_iInter, Set.mem_smul_set_iff_inv_smul_mem]

/-- `⋂_g g 𝒰` is invariant: `h (⋂_g g U_g) = ⋂_g g U_{h⁻¹ g}`. -/
theorem invSet_smul (h : G) (c : InvIndex G 𝒰) : invSet (h • c) = h • invSet c := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_invSet, mem_invSet]
  constructor
  · intro H g
    have := H (h * g)
    rwa [InvIndex.smul_apply, ← mul_assoc, inv_mul_cancel, one_mul, mul_inv_rev, mul_smul] at this
  · intro H g
    have := H (h⁻¹ * g)
    rwa [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul] at this

/-- The members of `⋂_g g 𝒰` are open. -/
theorem isOpen_invSet [Finite G] [ContinuousConstSMul G X] (c : InvIndex G 𝒰) :
    IsOpen (invSet c) :=
  isOpen_iInter_of_finite fun g => (𝒰.isOpen _ (c g).2).smul g

/-- `⋂_g g 𝒰` covers `X`. -/
theorem exists_mem_invSet (x : X) : ∃ c : InvIndex G 𝒰, x ∈ invSet c :=
  ⟨fun g => ⟨(𝒰.exists_mem (g⁻¹ • x)).choose, (𝒰.exists_mem (g⁻¹ • x)).choose_spec.1⟩,
    mem_invSet.mpr fun g => (𝒰.exists_mem (g⁻¹ • x)).choose_spec.2⟩

/-- `⋂_g g 𝒰` refines `𝒰`. -/
theorem invSet_subset (c : InvIndex G 𝒰) : invSet c ⊆ (c 1 : Set X) := fun x hx => by
  simpa only [inv_one, one_smul] using mem_invSet.mp hx 1

omit [MulAction G X] in
/-- If `𝒰` has dimension at most `n`, a point lies in at most `n + 1` members of `𝒰`. -/
theorem exists_finset_mem {n : ℕ} (h𝒰 : 𝒰.DimLE n) (y : X) :
    ∃ T : Finset 𝒰.sets, T.card ≤ n + 1 ∧ ∀ U : 𝒰.sets, y ∈ (U : Set X) → U ∈ T := by
  classical
  obtain ⟨U₀, hU₀, hyU₀⟩ := 𝒰.exists_mem y
  let φ : 𝒰.sets → 𝒰.Vertex := fun U =>
    if hU : y ∈ (U : Set X) then ⟨U, U.2, y, hU⟩ else ⟨U₀, hU₀, y, hyU₀⟩
  have hφ : ∀ U : 𝒰.sets, y ∈ (φ U).val := fun U => by
    by_cases hU : y ∈ (U : Set X)
    · simp only [φ, hU, dite_true]
    · simp only [φ, hU, dite_false]; exact hyU₀
  have hinj : Set.InjOn φ {U | y ∈ (U : Set X)} := fun U hU U' hU' h => by
    have := congrArg GCovering.Vertex.val h
    simp only [φ, show y ∈ (U : Set X) from hU, show y ∈ (U' : Set X) from hU', dite_true] at this
    exact Subtype.ext this
  have hbound : ∀ t : Finset 𝒰.sets, (↑t : Set 𝒰.sets) ⊆ {U | y ∈ (U : Set X)} →
      t.card ≤ n + 1 := by
    intro t ht
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simp
    rw [← Finset.card_image_of_injOn (hinj.mono ht)]
    exact h𝒰 _ ⟨hne.image φ, y, mem_iInter₂.mpr fun V hV => by
      obtain ⟨U, -, rfl⟩ := Finset.mem_image.mp hV
      exact hφ U⟩
  have hfin : {U : 𝒰.sets | y ∈ (U : Set X)}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
    have := hbound t ht
    omega
  exact ⟨hfin.toFinset, hbound _ (by simp), fun U hU => hfin.mem_toFinset.mpr hU⟩

/-- **The dimension of `⋂_g g 𝒰`** (Bredon, p. 133): if `𝒰` has dimension at most `n`, a point
lies in `⋂_g g U_g` for at most `(n + 1)^|G|` families `(U_g)`. -/
theorem exists_finset_invSet [Fintype G] {n : ℕ} (h𝒰 : 𝒰.DimLE n) (x : X) :
    ∃ T : Finset (InvIndex G 𝒰), T.card ≤ (n + 1) ^ Fintype.card G ∧
      ∀ c : InvIndex G 𝒰, x ∈ invSet c → c ∈ T := by
  classical
  choose T hT hmem using fun g : G => exists_finset_mem h𝒰 (g⁻¹ • x)
  refine ⟨Fintype.piFinset T, ?_, fun c hc => Fintype.mem_piFinset.mpr fun g =>
    hmem g _ (mem_invSet.mp hc g)⟩
  exact (Fintype.card_piFinset T).trans_le (Finset.prod_le_pow_card _ _ _ fun g _ => hT g)

end Invariant

section Average

/-! ### `G`-partitions of unity -/

variable (G : Type*) [Group G] [Fintype G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {ι : Type*} [MulAction G ι]

/-- The averaged functions `f'_c(x) = |G|⁻¹ ∑_g f_{g c}(g x)`. -/
def averageFun (ρ : PartitionOfUnity ι X) (c : ι) : C(X, ℝ) :=
  ⟨fun x => (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ρ (g • c) (g • x),
    continuous_const.mul (continuous_finsetSum _ fun g _ =>
      (ρ (g • c)).continuous.comp (continuous_const_smul g))⟩

variable {G}

theorem averageFun_apply (ρ : PartitionOfUnity ι X) (c : ι) (x : X) :
    averageFun G ρ c x = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ρ (g • c) (g • x) :=
  rfl

theorem exists_ne_zero_of_averageFun_ne_zero {ρ : PartitionOfUnity ι X} {c : ι} {x : X}
    (h : averageFun G ρ c x ≠ 0) : ∃ g : G, ρ (g • c) (g • x) ≠ 0 := by
  rw [averageFun_apply] at h
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  exact ⟨g, hg⟩

theorem locallyFinite_averageFun [Finite G] (ρ : PartitionOfUnity ι X) :
    LocallyFinite fun c => Function.support (averageFun G ρ c) := by
  intro x
  choose O hO hfin using fun g : G => ρ.locallyFinite (g • x)
  refine ⟨⋂ g, (g • ·) ⁻¹' O g, (Filter.iInter_mem.mpr fun g =>
    (continuous_const_smul g).continuousAt.preimage_mem_nhds (hO g)), ?_⟩
  refine (Set.finite_iUnion fun g => (hfin g).image (g⁻¹ • ·)).subset ?_
  rintro c ⟨y, hyc, hyO⟩
  obtain ⟨g, hg⟩ := exists_ne_zero_of_averageFun_ne_zero hyc
  refine mem_iUnion.mpr ⟨g, g • c, ⟨g • y, hg, mem_iInter.mp hyO g⟩, inv_smul_smul g c⟩

theorem finsum_averageFun (ρ : PartitionOfUnity ι X) (x : X) : ∑ᶠ c, averageFun G ρ c x = 1 := by
  simp only [averageFun_apply]
  rw [← mul_finsum, finsum_sum_comm]
  · have h1 : ∀ g : G, ∑ᶠ c, ρ (g • c) (g • x) = 1 := fun g => by
      exact (finsum_comp_equiv (MulAction.toPerm g) (f := fun c => ρ c (g • x))).trans
        (ρ.sum_eq_one (mem_univ _))
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · intro g _
    exact ((ρ.locallyFinite.point_finite (g • x)).image (g⁻¹ • ·)).subset fun c hc =>
      ⟨g • c, hc, inv_smul_smul g c⟩

/-- **The `G`-partition of unity** `f'_c(x) = |G|⁻¹ ∑_g f_{g c}(g x)` of a partition of unity
`f` (Bredon, p. 133), for an action of `G` on the indices. -/
def averagePartition (ρ : PartitionOfUnity ι X) : PartitionOfUnity ι X where
  toFun := averageFun G ρ
  locallyFinite' := locallyFinite_averageFun ρ
  nonneg' _ _ := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => ρ.nonneg _ _)
  sum_eq_one' x _ := finsum_averageFun ρ x
  sum_le_one' x := (finsum_averageFun ρ x).le

theorem averagePartition_apply (ρ : PartitionOfUnity ι X) (c : ι) (x : X) :
    averagePartition (G := G) ρ c x = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ρ (g • c) (g • x) :=
  rfl

/-- **The averaged partition is a `G`-partition**: `f'_{h c}(h x) = f'_c(x)`. -/
theorem averagePartition_smul (ρ : PartitionOfUnity ι X) (h : G) (c : ι) (x : X) :
    averagePartition (G := G) ρ (h • c) (h • x) = averagePartition (G := G) ρ c x := by
  rw [averagePartition_apply, averagePartition_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => by
    rw [Equiv.coe_mulRight, mul_smul, mul_smul]

/-- The averaged partition of a partition subordinate to an equivariant family is nonzero only on
the members of the family. -/
theorem mem_of_averagePartition_ne_zero {W : ι → Set X} (hW : ∀ (g : G) c, W (g • c) = g • W c)
    {ρ : PartitionOfUnity ι X} (hρ : ρ.IsSubordinate W) {c : ι} {x : X}
    (h : averagePartition (G := G) ρ c x ≠ 0) : x ∈ W c := by
  obtain ⟨g, hg⟩ := exists_ne_zero_of_averageFun_ne_zero h
  have := hρ (g • c) (subset_tsupport _ hg)
  rwa [hW, Set.smul_mem_smul_set_iff] at this

end Average

section PartitionNerve

/-! ### The equivariant barycentric map of a `G`-partition of unity -/

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {ι : Type*}
  [MulAction G ι] {f : PartitionOfUnity ι X}

/-- The support of a `G`-partition at a translate is the translate of the support. -/
theorem finsupport_smul (hf : ∀ (g : G) c x, f (g • c) (g • x) = f c x) (g : G) (x : X) :
    f.finsupport (g • x) = (f.finsupport x).map ⟨(g • ·), MulAction.injective g⟩ := by
  ext c
  rw [Finset.mem_map, PartitionOfUnity.mem_finsupport]
  constructor
  · intro hc
    refine ⟨g⁻¹ • c, (f.mem_finsupport x).mpr ?_, smul_inv_smul g c⟩
    change f (g⁻¹ • c) x ≠ 0
    rwa [← hf g, smul_inv_smul]
  · rintro ⟨c, hc, rfl⟩
    change f (g • c) (g • x) ≠ 0
    rw [hf]
    exact (f.mem_finsupport x).mp hc

/-- `G` acts simplicially on the nerve of a `G`-partition. -/
theorem isSimplicialAction_partitionNerve (hf : ∀ (g : G) c x, f (g • c) (g • x) = f c x) :
    (Nerve.partitionNerve f).IsSimplicialAction G := by
  classical
  refine ⟨fun g s hs => ⟨hs.1.map, ?_⟩⟩
  rcases hs.2 with ⟨a, -, hsa⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨g • a, mem_univ _, by
      rw [finsupport_smul hf]; exact Finset.map_subset_map.mpr hsa⟩
  · exact Or.inr ⟨g • i, Finset.map_singleton _ _⟩

/-- The barycentric map of a `G`-partition is equivariant, in coordinates. -/
theorem partitionNerveMap_smul_val (hf : ∀ (g : G) c x, f (g • c) (g • x) = f c x) (g : G)
    (x : X) : (Nerve.partitionNerveMap f (g • x)).1 =
      Finsupp.mapDomain (g • ·) (Nerve.partitionNerveMap f x).1 := by
  ext c
  rw [← smul_inv_smul g c, Finsupp.mapDomain_apply_of_injective (MulAction.injective g),
    Nerve.partitionNerveMap_apply, Nerve.partitionNerveMap_apply, hf]

end PartitionNerve

section Theorem

/-! ### Theorem III.6.1 -/

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- **Regular star refinements** (Bredon, pp. 133–137): every open covering `𝒰` of a paracompact
Hausdorff `G`-space, `G` finite, has a locally finite regular `G`-covering refinement `𝒱` such that
the star of every member of `𝒱` lies in a member of `𝒰`, of dimension at most `(n + 1)^|G| − 1`
if `𝒰` has dimension at most `n`. `𝒱` is the covering `f⁻¹L` for an averaged partition of unity
`f` subordinate to `⋂_g g 𝒰` and `L` the second barycentric subdivision of its nerve. -/
theorem exists_regular_star_refinement [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X]
    [T2Space X] (𝒰 : Covering X) :
    ∃ 𝒱 : GCovering G X, 𝒱.IsRegular ∧ LocallyFinite (fun V : 𝒱.Vertex => V.val) ∧
      𝒱.Refines 𝒰 ∧
      (∀ V : 𝒱.Vertex, ∃ U ∈ 𝒰.sets, ∀ V' : 𝒱.Vertex, (V'.val ∩ V.val).Nonempty → V'.val ⊆ U) ∧
      ∀ n : ℕ, 𝒰.DimLE n → 𝒱.DimLE ((n + 1) ^ Nat.card G - 1) := by
  classical
  cases nonempty_fintype G
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (invSet (G := G) (𝒰 := 𝒰)) isOpen_invSet fun x _ => mem_iUnion.mpr (exists_mem_invSet x)
  set f := averagePartition (G := G) ρ with hf_def
  have hf : ∀ (g : G) c x, f (g • c) (g • x) = f c x := averagePartition_smul ρ
  have := isSimplicialAction_partitionNerve hf
  have hk : ∀ (g : G) x, Nerve.partitionNerveMap f (g • x) = g • Nerve.partitionNerveMap f x :=
    fun g x => Subtype.ext (by rw [realizationMulAction_smul_val, partitionNerveMap_smul_val hf])
  have hsupp : ∀ c x, f c x ≠ 0 → x ∈ invSet c := fun c x h =>
    mem_of_averagePartition_ne_zero (fun g c => invSet_smul g c) hρ h
  have hU : ∀ c : InvIndex G 𝒰, ∃ U ∈ 𝒰.sets, {x | 0 < (Nerve.partitionNerveMap f x).1 c} ⊆ U :=
    fun c => ⟨_, (c 1).2, fun x hx => invSet_subset c (hsupp c x hx.ne')⟩
  refine ⟨sdSdCover hk, sdSdCover_isRegular hk, sdSdCover_locallyFinite hk fun x => ?_,
    sdSdCover_refines hk hU, sdSdCover_star hk hU, fun n hn => sdSdCover_dimLE hk fun s hs => ?_⟩
  · obtain ⟨O, hO, hfin⟩ := f.locallyFinite x
    refine ⟨O, hO, hfin.toFinset, fun y hy c hc => hfin.mem_toFinset.mpr ⟨y, ?_, hy⟩⟩
    rw [Nerve.support_partitionNerveMap, PartitionOfUnity.mem_finsupport] at hc
    exact hc
  · have hpos : 1 ≤ (n + 1) ^ Nat.card G := Nat.one_le_pow _ _ (Nat.succ_pos n)
    rw [Nat.sub_add_cancel hpos, Nat.card_eq_fintype_card]
    rcases hs.2 with ⟨a, -, hsa⟩ | ⟨i, rfl⟩
    · obtain ⟨T, hT, hmem⟩ := exists_finset_invSet (G := G) hn a
      refine (Finset.card_le_card fun c hc => hmem c (hsupp c a ?_)).trans hT
      exact (f.mem_finsupport a).mp (hsa hc)
    · rw [Finset.card_singleton, ← Nat.card_eq_fintype_card]
      exact hpos

/-- **Theorem III.6.1**, with the dimension bound of p. 133 (Bredon, *Introduction to Compact
Transformation Groups*, p. 135): every open covering `𝒰` of a paracompact Hausdorff `G`-space,
`G` finite, has a locally finite regular `G`-covering refinement, of dimension at most
`(n + 1)^|G| − 1` if `𝒰` has dimension at most `n`. -/
theorem exists_regular_refinement [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X]
    [T2Space X] (𝒰 : Covering X) :
    ∃ 𝒱 : GCovering G X, 𝒱.IsRegular ∧ LocallyFinite (fun V : 𝒱.Vertex => V.val) ∧
      𝒱.Refines 𝒰 ∧ ∀ n : ℕ, 𝒰.DimLE n → 𝒱.DimLE ((n + 1) ^ Nat.card G - 1) := by
  obtain ⟨𝒱, hreg, hlf, href, -, hdim⟩ := exists_regular_star_refinement (G := G) 𝒰
  exact ⟨𝒱, hreg, hlf, href, hdim⟩

/-- **Theorem III.6.1, second part** (Bredon, p. 135): every open covering of a finitistic
paracompact Hausdorff `G`-space, `G` finite, has a locally finite, finite-dimensional regular
`G`-covering refinement. -/
theorem exists_regular_refinement_of_finitistic [Finite G] [ContinuousConstSMul G X]
    [ParacompactSpace X] [T2Space X] (hX : Finitistic X) (𝒰 : Covering X) :
    ∃ 𝒱 : GCovering G X, 𝒱.IsRegular ∧ LocallyFinite (fun V : 𝒱.Vertex => V.val) ∧
      𝒱.Refines 𝒰 ∧ ∃ n : ℕ, 𝒱.DimLE n := by
  obtain ⟨𝒲, h𝒲, n, hn⟩ := hX 𝒰
  obtain ⟨𝒱, hreg, hlf, href, hdim⟩ := exists_regular_refinement (G := G) 𝒲
  exact ⟨𝒱, hreg, hlf, href.trans h𝒲, _, hdim n hn⟩

end Theorem

/-- A covering is locally finite as a family of vertices (nonempty members) exactly when it is
locally finite as a family of members. -/
theorem GCovering.locallyFinite_vertex_iff {G : Type*} [Group G] {X : Type u}
    [TopologicalSpace X] [MulAction G X] (𝒰 : GCovering G X) :
    LocallyFinite (fun V : 𝒰.Vertex => V.val) ↔
      LocallyFinite (fun U : 𝒰.sets => (U : Set X)) := by
  constructor
  · intro h x
    obtain ⟨O, hO, hfin⟩ := h x
    refine ⟨O, hO, (hfin.image fun V => (⟨V.val, V.mem⟩ : 𝒰.sets)).subset ?_⟩
    rintro U ⟨y, hyU, hyO⟩
    exact ⟨⟨U.1, U.2, y, hyU⟩, ⟨y, hyU, hyO⟩, rfl⟩
  · exact fun h => h.comp_injective (g := fun V : 𝒰.Vertex => (⟨V.val, V.mem⟩ : 𝒰.sets))
      fun V V' hVV' => GCovering.Vertex.ext (congrArg Subtype.val hVV')

end TopComb.Cech
