module

public import TopComb.TransformationGroups.TubesSlices

/-!
# Chapter II: General theory of `G`-spaces (Sections 2–4)

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Chapter II, Sections 2 (twisted products), 3 (twisted products with a compact group) and 4
(tubes and slices).

Encodings. Groups and spaces are Hausdorff, as everywhere in the book, and "map" means continuous
map. A right `G`-space `X` is a left `G`-space through `g • x = x g⁻¹`; the twisted product
`X ×_G Y` of a right and a left `G`-space is `TauCeti.BalancedProduct G X Y`, with classes
`BalancedProduct.mk G x y = [x, y]`. For a subgroup `H` of `G` and an `H`-space `A`, the book's
`G ×_H A` is `TopComb.TwistedProduct H A` with classes `TwistedProduct.mk g a = [g, a]` and the
action `g • [g', a] = [g g', a]`. In Section 3 the group `G` is compact and the subgroups are
closed. Orbit spaces are `MulAction.orbitRel.Quotient` with the quotient topology, and `eH` is
the coset `((1 : G) : G ⧸ H)`.

In Section 4, `G(S) = (univ : Set G) • S` is the saturation of a set and `saturation G S` the same
set as a `G`-invariant subset; `IsTube φ P` says that `φ : G ×_H A → X` is a tube about the orbit
`P` of type `G/H` (an equivariant embedding onto an open neighborhood of `P`, where the orbit has
type `G/H` when its isotropy groups are conjugate to `H`); `IsSlice G x S` is Definition II.4.1.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise TauCeti TopComb

universe u

namespace CompactTransformationGroups

/-! ## Section II.2: twisted products -/

/-- **Proposition II.2.1** (p. 73). For an equivariant open map `f : Y → Y'` of left `G`-spaces
and a right `G`-space `X`, the induced map `X ×_G f : X ×_G Y → X ×_G Y'`, `[x, y] ↦ [x, f y]`,
is open. -/
theorem proposition_II_2_1 {G X Y Y' : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
    [TopologicalSpace Y'] [T2Space Y'] [MulAction G Y'] [ContinuousSMul G Y'] (f : Y → Y')
    (_hfc : Continuous f) (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y) (hfo : IsOpenMap f) :
    IsOpenMap (BalancedProduct.mapRight (E := X) f hf) :=
  BalancedProduct.isOpenMap_mapRight f hf hfo

/-- **Proposition II.2.2** (p. 73). For a right `G`-space `X`, the map `X ×_G G → X`,
`[x, g] ↦ x g`, is a homeomorphism with inverse `x ↦ [x, e]`, equivariant for the right actions
`[x, g] g' = [x, g g']` and `x ↦ x g'`; the right action is read as `x g = g⁻¹ • x`. -/
theorem proposition_II_2_2 {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] :
    ∃ e : BalancedProduct G X G ≃ₜ X,
      (∀ (x : X) (g : G), e (BalancedProduct.mk G x g) = g⁻¹ • x) ∧
      (∀ x : X, e.symm x = BalancedProduct.mk G x 1) ∧
      ∀ (x : X) (g g' : G),
        e (BalancedProduct.mk G x (g * g')) = g'⁻¹ • e (BalancedProduct.mk G x g) :=
  ⟨BalancedProduct.homeomorphSelf, BalancedProduct.homeomorphSelf_mk,
    BalancedProduct.homeomorphSelf_symm_apply, fun x g g' => by simp [mul_smul]⟩

/-- **Proposition II.2.3** (p. 74). For a right `H`-space `X`, a space `Y` that is a left `H`-space
and a right `K`-space with commuting actions, and a left `K`-space `Z`, the map
`(X ×_H Y) ×_K Z → X ×_H (Y ×_K Z)`, `[[x, y], z] ↦ [x, [y, z]]`, is a well-defined homeomorphism.
Here `K` acts on `X ×_H Y` by `[x, y] k = [x, y k]` and `H` acts on `Y ×_K Z` by
`h [y, z] = [h y, z]`; right actions are read as left actions through inverses. -/
theorem proposition_II_2_3 {H K X Y Z : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z] [MulAction H X] [ContinuousSMul H X] [MulAction H Y]
    [ContinuousSMul H Y] [MulAction K Y] [ContinuousSMul K Y] [SMulCommClass H K Y]
    [MulAction K Z] [ContinuousSMul K Z] :
    letI := balancedProductSMulRight H X Y K
    letI := balancedProductSMulLeft K Y Z H
    ∃ e : BalancedProduct K (BalancedProduct H X Y) Z ≃ₜ
        BalancedProduct H X (BalancedProduct K Y Z),
      ∀ (x : X) (y : Y) (z : Z), e (BalancedProduct.mk K (BalancedProduct.mk H x y) z) =
        BalancedProduct.mk H x (BalancedProduct.mk K y z) :=
  ⟨balancedProductAssocHomeomorph, balancedProductAssocHomeomorph_mk⟩

/-! ## Section II.3: twisted products with a compact group -/

/-- **Proposition II.3.1** (p. 80). For closed subgroups `K ≤ H` of `G` and a `K`-space `B`, the map
`G ×_K B → G ×_H (H ×_K B)`, `[g, b] ↦ [g, [e, b]]`, is a `G`-equivariant homeomorphism. In
`H ×_K B` the group `K` is the subgroup `K.subgroupOf H` of `H`, acting on `B` as `K` does. -/
theorem proposition_II_3_1 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {K H : Subgroup G} (_hK : IsClosed (K : Set G))
    (_hH : IsClosed (H : Set G)) (hKH : K ≤ H) (B : Type*) [TopologicalSpace B] [T2Space B]
    [MulAction K B] [ContinuousSMul K B] :
    letI := TwistedProduct.subgroupOfMulAction B hKH
    ∃ e : TwistedProduct K B ≃ₜ TwistedProduct H (TwistedProduct (K.subgroupOf H) B),
      (∀ (g : G) (z : TwistedProduct K B), e (g • z) = g • e z) ∧
      ∀ (g : G) (b : B), e (TwistedProduct.mk g b) = TwistedProduct.mk g (TwistedProduct.mk 1 b) :=
  ⟨TwistedProduct.subgroupHomeomorph B hKH, TwistedProduct.subgroupHomeomorph_smul B hKH,
    TwistedProduct.subgroupHomeomorph_mk B hKH⟩

/-- **Proposition II.3.2** (p. 80). Let `X` be a `G`-space and `f : X → G/H` an equivariant map, and
put `A = f⁻¹(eH)`. Then `A` is invariant under `H`, and `G ×_H A → X`, `[g, a] ↦ g a`, is an
equivariant homeomorphism. The `H`-space `A` is `TwistedProduct.fiberSubMulAction f hf`, whose
underlying set is `f⁻¹(eH)`. -/
theorem proposition_II_3_2 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G)) {X : Type*}
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (f : X → G ⧸ H)
    (hfc : Continuous f) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    (∀ h ∈ H, ∀ x ∈ f ⁻¹' {((1 : G) : G ⧸ H)}, h • x ∈ f ⁻¹' {((1 : G) : G ⧸ H)}) ∧
      ((TwistedProduct.fiberSubMulAction f hf : Set X) = f ⁻¹' {((1 : G) : G ⧸ H)} ∧
      ∃ e : TwistedProduct H (TwistedProduct.fiberSubMulAction f hf) ≃ₜ X,
        (∀ (g : G) z, e (g • z) = g • e z) ∧
        ∀ (g : G) (a : TwistedProduct.fiberSubMulAction f hf),
          e (TwistedProduct.mk g a) = g • (a : X)) := by
  refine ⟨fun h hh x hx => (TwistedProduct.fiberSubMulAction f hf).smul_mem ⟨h, hh⟩ hx, rfl,
    (TwistedProduct.isHomeomorph_twistedSMul_fiber hH f hfc hf).homeomorph _,
    TwistedProduct.twistedSMul_smul _, TwistedProduct.twistedSMul_mk _⟩

/-- **Proposition II.3.3** (p. 81). For an `H`-space `A`, the inclusion `a ↦ [e, a]` induces a
homeomorphism `A / H → (G ×_H A) / G`, `H(a) ↦ G([e, a])`. -/
theorem proposition_II_3_3 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {H : Subgroup G} (_hH : IsClosed (H : Set G)) (A : Type*)
    [TopologicalSpace A] [T2Space A] [MulAction H A] [ContinuousSMul H A] :
    ∃ e : orbitRel.Quotient H A ≃ₜ orbitRel.Quotient G (TwistedProduct H A),
      ∀ a : A, e (Quotient.mk _ a) = Quotient.mk _ (TwistedProduct.mk 1 a) :=
  ⟨TwistedProduct.orbitQuotientHomeomorph, TwistedProduct.orbitQuotientHomeomorph_mk⟩

/-- **(3.4) of Section II.3** (p. 82). The isotropy group of `[e, a]` in `G ×_H A` is the isotropy
group `H_a` of `a` in `H`. -/
theorem equation_II_3_4 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {H : Subgroup G} (_hH : IsClosed (H : Set G)) {A : Type*}
    [TopologicalSpace A] [T2Space A] [MulAction H A] [ContinuousSMul H A] (a : A) :
    stabilizer G (TwistedProduct.mk 1 a : TwistedProduct H A) =
      (stabilizer H a).map H.subtype :=
  TwistedProduct.stabilizer_mk_one a

/-! ## Section II.4: tubes and slices -/

/-- **Theorem II.4.2** (p. 82). For `x ∈ S ⊆ X` and `H = G_x`, the following are equivalent:
(i) there is a tube `φ : G ×_H A → X` about `G(x)` with `φ[e, A] = S`;
(ii) `S` is a slice at `x`;
(iii) `G(S)` is an open neighborhood of `G(x)` and there is an equivariant retraction
`f : G(S) → G(x)` with `f⁻¹(x) = S`. -/
theorem theorem_II_4_2 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] {x : X} {S : Set X} (hx : x ∈ S) :
    [∃ (A : Type u) (_ : TopologicalSpace A) (_ : T2Space A) (_ : MulAction (stabilizer G x) A)
        (_ : ContinuousSMul (stabilizer G x) A) (φ : TwistedProduct (stabilizer G x) A → X),
        IsTube φ (orbit G x) ∧ range (fun a => φ (TwistedProduct.mk 1 a)) = S,
      IsSlice G x S,
      IsOpen ((univ : Set G) • S) ∧ orbit G x ⊆ (univ : Set G) • S ∧
        ∃ f : C(saturation G S, orbit G x), (∀ (g : G) (y : saturation G S), f (g • y) = g • f y) ∧
          (∀ (y : saturation G S) (hy : (y : X) ∈ orbit G x), f y = ⟨y, hy⟩) ∧
          ∀ y : saturation G S, f y = ⟨x, mem_orbit_self x⟩ ↔ (y : X) ∈ S].TFAE := by
  have horbit : orbit G x ⊆ (univ : Set G) • S := by
    rintro _ ⟨g, rfl⟩
    exact mem_univ_smul_iff.mpr ⟨g, by rwa [inv_smul_smul]⟩
  tfae_have 1 → 2 := by
    rintro ⟨A, _, _, _, _, φ, hφ, hS⟩
    exact isSlice_of_isTube hφ hS hx
  tfae_have 2 → 1 := by
    intro h
    obtain ⟨-, hS, ht⟩ := h
    refine ⟨subMulActionOfSMulSubset (stabilizer G x) S hS.subset, inferInstance, inferInstance,
      inferInstance, inferInstance, _, ht, ?_⟩
    ext y
    simp only [TwistedProduct.twistedSMul_mk, one_smul, mem_range]
    exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  tfae_have 2 → 3 := by
    intro h
    refine ⟨?_, horbit, h.exists_retraction⟩
    obtain ⟨-, hS, ht⟩ := h
    have := ht.isOpenEmbedding.isOpen_range
    rwa [TwistedProduct.range_twistedSMul] at this
  tfae_have 3 → 2 := by
    rintro ⟨hopen, -, f, hf, -, hfS⟩
    exact isSlice_of_retraction hx hopen f hf hfS
  tfae_finish

/-- **Corollary II.4.3** (p. 83). If `S` is a slice at `x`, then `g S` is a slice at `g x`. -/
theorem corollary_II_4_3 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] {x : X} {S : Set X} (h : IsSlice G x S) (g : G) :
    IsSlice G (g • x) (g • S) :=
  h.smul g

/-- **Theorem II.4.4** (p. 83). For `x ∈ S ⊆ X`, the set `S` is a slice at `x` if and only if
(i) `S` is closed in `G(S)`, (ii) `G(S)` is an open neighborhood of `G(x)`, (iii) `G_x(S) = S`, and
(iv) `g S ∩ S ≠ ∅` implies `g ∈ G_x`. -/
theorem theorem_II_4_4 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] {x : X} {S : Set X} (hx : x ∈ S) :
    (IsClosed (((↑) : ↥((univ : Set G) • S) → X) ⁻¹' S) ∧
      (IsOpen ((univ : Set G) • S) ∧ orbit G x ⊆ (univ : Set G) • S) ∧
      ((stabilizer G x : Set G) • S = S) ∧
      ∀ g : G, (g • S ∩ S).Nonempty → g ∈ stabilizer G x) ↔ IsSlice G x S := by
  rw [isSlice_iff hx, isClosed_preimage_saturation_iff, smul_eq_iff_forall]
  simp only [nonempty_inter_iff_forall]
  constructor
  · rintro ⟨h1, ⟨h2, -⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ⟨h2, ?_⟩, h3, h4⟩
    rintro _ ⟨g, rfl⟩
    exact mem_univ_smul_iff.mpr ⟨g, by rwa [inv_smul_smul]⟩

/-- **Theorem II.4.5** (p. 84). Let `φ : G ×_H A → X` be a tube about `G(x)`, let `a ∈ A` with
`y = φ[e, a]`, and let `ψ : H ×_K B → A` be a tube about `H(a)` in `A`. Then the composition
`G ×_K B → G ×_H (H ×_K B) → G ×_H A → X` of the map of Proposition II.3.1, `G ×_H ψ` and `φ` is a
tube about `G(y)`. In `H ×_K B` the group `K` is the subgroup `K.subgroupOf H` of `H`. -/
theorem theorem_II_4_5 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {H K : Subgroup G} (_hH : IsClosed (H : Set G))
    (_hK : IsClosed (K : Set G)) (hKH : K ≤ H) {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] {A : Type*} [TopologicalSpace A] [T2Space A]
    [MulAction H A] [ContinuousSMul H A] {B : Type*} [TopologicalSpace B] [T2Space B]
    [MulAction K B] [ContinuousSMul K B] {φ : TwistedProduct H A → X} {x : X}
    (hφ : IsTube φ (orbit G x)) (a : A) :
    letI := TwistedProduct.subgroupOfMulAction B hKH
    ∀ (ψ : TwistedProduct (K.subgroupOf H) B → A) (hψ : IsTube ψ (orbit H a)),
      IsTube (φ ∘ TwistedProduct.map ψ hψ.equivariant ∘ TwistedProduct.subgroupHomeomorph B hKH)
        (orbit G (φ (TwistedProduct.mk 1 a))) :=
  hφ.comp hKH a

/-- **Corollary II.4.6** (p. 84). If `S` is a slice at `x` in the `G`-space `X` and `S'` is a slice
at a point `s ∈ S` for the `G_x`-space `S`, then `S'` is a slice at `s` for the `G`-space `X`. The
slice `S` is given as a `G_x`-invariant set. -/
theorem corollary_II_4_6 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] {x : X} (S : SubMulAction (stabilizer G x) X)
    (hS : IsSlice G x (S : Set X)) {s : S} {S' : Set S} (hS' : IsSlice (stabilizer G x) s S') :
    IsSlice G (s : X) (Subtype.val '' S') :=
  hS.trans S hS'

/-- **Proposition II.4.7** (p. 84). If `S` is a slice at `x`, the natural map `S / G_x → X / G`,
`G_x(s) ↦ G(s)`, is a homeomorphism onto the open subspace `G(S) / G` of `X / G`. The slice `S` is
given as a `G_x`-invariant set. -/
theorem proposition_II_4_7 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] {x : X} (S : SubMulAction (stabilizer G x) X)
    (hS : IsSlice G x (S : Set X)) :
    IsOpenEmbedding (orbitQuotientMap (stabilizer G x) S) ∧
      range (orbitQuotientMap (stabilizer G x) S) =
        Quotient.mk (orbitRel G X) '' ((univ : Set G) • (S : Set X)) :=
  hS.isOpenEmbedding_orbitQuotientMap S

end CompactTransformationGroups
