module

public import TopComb.Cech.StarRegular
public import TopComb.Cech.ProVanishing
public import TopComb.Cech.FullRel

@[expose] public section

/-!
# Tautness of Čech cohomology

Let `X` be a paracompact Hausdorff space and `F ⊆ X`. Every class of `Ȟⁿ(X, A ∪ F; M)` is the
restriction of a class of `Ȟⁿ(X, A ∪ N; M)` for a closed neighbourhood `N` of `F`, and a class of
`Ȟⁿ(X, A ∪ N; M)` restricting to `0` on `(X, A ∪ F)` already restricts to `0` on `(X, A ∪ N')`
for a smaller closed neighbourhood `N'` (`Cech.exists_restrict_eq_of_taut`,
`Cech.exists_restrict_eq_zero_of_taut`). Equivalently, the restrictions identify
`Ȟⁿ(X, A ∪ F; M)` with the direct limit of `Ȟⁿ(X, A ∪ N; M)` over the closed neighbourhoods `N`
of `F` (`Cech.tautIso`; `Cech.tautIsoAbs` for `A = ∅`).

The proof is on the nerves. For an open covering `𝒰` take a locally finite star refinement `𝒱` of
a star refinement `𝒲` of `𝒰`, and let `N` be the complement of the union of the members `V` of
`𝒱` whose star misses `F`. By local finiteness `N` is a closed neighbourhood of `F`, and the
composite of the star projections sends `K(𝒱|A ∪ N)` into `K(𝒰|A ∪ F)`
(`Cech.GCovering.exists_tautProjection`).
-/

noncomputable section

open Set Filter Topology CategoryTheory Limits AbstractSimplicialComplex
  PreAbstractSimplicialComplex

namespace TopComb.Cech

universe u v

open GCovering

section Nerve

/-- `K(𝒰|A) ⊆ K(𝒰|B)` for `A ⊆ B`. -/
theorem GCovering.mem_nerveRel_mono {G : Type*} [Group G] {X : Type u} [MulAction G X]
    [TopologicalSpace X] {𝒰 : GCovering G X} {A B : Set X} (h : A ⊆ B) {s : Finset 𝒰.Vertex}
    (hs : s ∈ 𝒰.nerveRel A) : s ∈ 𝒰.nerveRel B :=
  ⟨hs.1, hs.2.mono (inter_subset_inter_right _ h)⟩

variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]

/-- **Taut projections**: for every open covering `𝒰` of a paracompact Hausdorff space and sets
`A`, `F`, there are a refinement `𝒱` with a projection `p : 𝒱 → 𝒰` and a closed neighbourhood
`N` of `F` such that `p` sends `K(𝒱|A ∪ N)` into `K(𝒰|A ∪ F)`. -/
theorem GCovering.exists_tautProjection (A F : Set X) (𝒰 : Covering X) :
    ∃ (𝒱 : Covering X) (p : 𝒱.Vertex → 𝒰.Vertex) (N : Set X), 𝒱.Refines 𝒰 ∧
      IsProjection 𝒱 𝒰 p ∧ IsClosed N ∧ N ∈ 𝓝ˢ F ∧
      ∀ s ∈ 𝒱.nerveRel (A ∪ N), s.image p ∈ 𝒰.nerveRel (A ∪ F) := by
  obtain ⟨𝒲, q, -, -, h𝒲, hq, -⟩ := exists_isStarRefinement (G := PUnit.{1}) 𝒰
  obtain ⟨𝒱, p, -, hlf, h𝒱, hp, -⟩ := exists_isStarRefinement (G := PUnit.{1}) 𝒲
  let bad : Set 𝒱.Vertex :=
    {V | ∀ V' : 𝒱.Vertex, (V'.val ∩ V.val).Nonempty → Disjoint V'.val F}
  let O : Set X := ⋃ V : bad, V.1.val
  have hvert : ∀ x, ∃ V : 𝒱.Vertex, x ∈ V.val := fun x =>
    let ⟨U, hU, hx⟩ := 𝒱.exists_mem x
    ⟨⟨U, hU, x, hx⟩, hx⟩
  have hFO : ∀ x ∈ F, x ∉ closure O := by
    intro x hxF hxO
    rw [show closure O = ⋃ V : bad, closure V.1.val from
      (hlf.comp_injective Subtype.val_injective).closure_iUnion] at hxO
    obtain ⟨⟨V, hV⟩, hxV⟩ := mem_iUnion.mp hxO
    obtain ⟨V', hxV'⟩ := hvert x
    have hmeet : (V'.val ∩ V.val).Nonempty :=
      mem_closure_iff.mp hxV V'.val (𝒱.isOpen _ V'.mem) hxV'
    exact Set.disjoint_left.mp (hV V' hmeet) hxV' hxF
  refine ⟨𝒱, q ∘ p, Oᶜ, h𝒱.1.trans h𝒲.1, hq.isProjection.comp hp.isProjection,
    (isOpen_iUnion fun V => 𝒱.isOpen _ V.1.mem).isClosed_compl, ?_, ?_⟩
  · refine mem_nhdsSet_iff_forall.mpr fun x hx => ?_
    exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds (hFO x hx))
      (compl_subset_compl.mpr subset_closure)
  · intro s hs
    obtain ⟨hne, x, hx, hxA | hxN⟩ := hs
    · rw [← Finset.image_image]
      exact mem_nerveRel_mono subset_union_left (hq.isProjection.image_mem_nerveRel
        (hp.isProjection.image_mem_nerveRel (A := A) ⟨hne, x, hx, hxA⟩))
    · have hfull : s.image p ∈ 𝒲.nerveFull F := by
        refine ⟨hp.isProjection.image_mem_nerve ⟨hne, x, hx⟩, fun W hW => ?_⟩
        obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
        have hxV : x ∈ V.val := mem_iInter₂.mp hx V hV
        have hgood : V ∉ bad := fun hb => hxN (mem_iUnion.mpr ⟨⟨V, hb⟩, hxV⟩)
        simp only [bad, mem_ofPred_eq, not_forall, Set.not_disjoint_iff] at hgood
        obtain ⟨V', hV'V, y, hyV', hyF⟩ := hgood
        exact ⟨y, hp V V' hV'V hyV', hyF⟩
      rw [← Finset.image_image]
      exact mem_nerveRel_mono subset_union_right (hq.image_mem_nerveRel hfull)

/-- **Taut projections, absolute form**: `p` sends `K(𝒱|N)` into `K(𝒰|F)`. -/
theorem GCovering.exists_tautProjection_abs (F : Set X) (𝒰 : Covering X) :
    ∃ (𝒱 : Covering X) (p : 𝒱.Vertex → 𝒰.Vertex) (N : Set X), 𝒱.Refines 𝒰 ∧
      IsProjection 𝒱 𝒰 p ∧ IsClosed N ∧ N ∈ 𝓝ˢ F ∧
      ∀ s ∈ 𝒱.nerveRel N, s.image p ∈ 𝒰.nerveRel F := by
  simpa only [empty_union] using exists_tautProjection ∅ F 𝒰

end Nerve

section Restrict

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
  (n : ℕ)

/-- **The restriction** `Ȟⁿ(X, T; M) → Ȟⁿ(X, S; M)` for `S ⊆ T`. -/
abbrev restrictMap {S T : Set X} (h : S ⊆ T) :
    cohomology PUnit.{1} X T M n ⟶ cohomology PUnit.{1} X S M n :=
  cohomologyMapOfSubset PUnit.{1} .rel h M n

/-- Restrictions compose. -/
theorem restrictMap_comp {S T U : Set X} (h₁ : S ⊆ T) (h₂ : T ⊆ U) (h₃ : S ⊆ U) :
    restrictMap M n h₂ ≫ restrictMap M n h₁ = restrictMap M n h₃ := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  rw [toCohomology_cohomologyMapOfSubset_assoc, toCohomology_cohomologyMapOfSubset,
    toCohomology_cohomologyMapOfSubset, ← Category.assoc]
  exact congrArg (· ≫ _) (cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _
    (fun _ => by simp only [SimplicialMap.id_apply]) M n)

/-- The restriction to the same set is the identity. -/
theorem restrictMap_id (S : Set X) : restrictMap M n (subset_refl S) = 𝟙 _ := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  rw [toCohomology_cohomologyMapOfSubset, Category.comp_id]
  exact (congrArg (· ≫ _) (cohomologyMap_relChainComplexMap_id _ _
    (fun _ => SimplicialMap.id_apply _) M n)).trans
    (Category.id_comp _)

variable {M n}

/-- The map `Hⁿ(K(𝒰), K(𝒰|T)) → Hⁿ(K(𝒱), K(𝒱|S))` of a projection `p : 𝒱 → 𝒰` sending
`K(𝒱|S)` into `K(𝒰|T)`. -/
abbrev nerveMap {𝒱 𝒰 : Covering X} {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsProjection 𝒱 𝒰 p)
    {S T : Set X} (h : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ 𝒱.subnerve .rel S →
      s.image p ∈ 𝒰.subnerve .rel T) :
    Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel T) R M n ⟶
      Smith.relCohomology 𝒱.nerve (𝒱.subnerve .rel S) R M n :=
  Smith.cohomologyMap (Smith.relChainComplexMap R hp.simplicialMap h) M n

/-- **A class from `(𝒰, T)` pulled back to `(𝒱, S)` restricts to the class itself.** -/
theorem nerveMap_toCohomology_restrictMap {𝒱 𝒰 : Covering X} {p : 𝒱.Vertex → 𝒰.Vertex}
    (h𝒱 : 𝒱.Refines 𝒰) (hp : IsProjection 𝒱 𝒰 p) {S T : Set X} (hTS : T ⊆ S)
    (h : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ 𝒱.subnerve .rel S → s.image p ∈ 𝒰.subnerve .rel T) :
    nerveMap (M := M) (n := n) hp h ≫ toCohomology .rel S M n 𝒱 ≫ restrictMap M n hTS =
      toCohomology .rel T M n 𝒰 := by
  rw [toCohomology_cohomologyMapOfSubset, ← Category.assoc]
  refine Eq.trans ?_ (hp.cohomologyMap_comp_toCohomology (k := .rel) (A := T) (M := M) (n := n)
    h𝒱)
  exact congrArg (· ≫ _) (cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _
    (fun _ => by simp only [SimplicialMap.id_apply]; rfl) M n)

/-- **Factorization through a taut projection**: for a refinement `𝒲` of `𝒰` with projection
`π` and a refinement `𝒱` of `𝒲` with a projection `q` sending `K(𝒱|S)` into `K(𝒲|T)`, the
restriction of a class of `(𝒰, S₀)` to `(X, S)` factors through `(𝒲, T)`. -/
theorem toCohomology_restrictMap_eq {𝒰 𝒲 𝒱 : Covering X} {π : 𝒲.Vertex → 𝒰.Vertex}
    {q : 𝒱.Vertex → 𝒲.Vertex} (h𝒲 : 𝒲.Refines 𝒰) (h𝒱 : 𝒱.Refines 𝒲)
    (hπ : IsProjection 𝒲 𝒰 π) (hq : IsProjection 𝒱 𝒲 q) {S T S₀ : Set X} (hS : S ⊆ S₀)
    (hT : T ⊆ S₀)
    (h : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ 𝒱.subnerve .rel S → s.image q ∈ 𝒲.subnerve .rel T) :
    toCohomology .rel S₀ M n 𝒰 ≫ restrictMap M n hS =
      Smith.cohomologyMap (Smith.tripleProjection R (𝒰.subnerve_mono (k := .rel) hT)) M n ≫
        hπ.cohomologyMap .rel T M n ≫ nerveMap (M := M) (n := n) hq h ≫
          toCohomology .rel S M n 𝒱 := by
  have hπq := hπ.comp hq
  have h' : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ 𝒱.subnerve .rel S →
      s.image (π ∘ q) ∈ 𝒰.subnerve .rel T := fun s hs => by
    rw [← Finset.image_image]
    exact IsProjectionAlong.image_mem_subnerve (f := id) hπ (subset_refl T) (h hs)
  have h'' : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ 𝒱.subnerve .rel S →
      s.image (π ∘ q) ∈ 𝒰.subnerve .rel S₀ := fun s hs =>
    𝒰.subnerve_mono hS (IsProjectionAlong.image_mem_subnerve (f := id) hπq (subset_refl S) hs)
  rw [toCohomology_cohomologyMapOfSubset,
    ← hπq.cohomologyMap_comp_toCohomology (k := .rel) (A := S) (M := M) (n := n)
      (h𝒱.trans h𝒲)]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  have e₁ : hπ.cohomologyMap .rel T M n ≫ nerveMap (M := M) (n := n) hq h =
      nerveMap (M := M) (n := n) hπq h' :=
    cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _ (fun _ => rfl) M n
  have e₂ : Smith.cohomologyMap (Smith.tripleProjection R (𝒰.subnerve_mono (k := .rel) hS)) M n ≫
      hπq.cohomologyMap .rel S M n = nerveMap (M := M) (n := n) hπq h'' :=
    cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _
      (fun _ => by simp only [SimplicialMap.id_apply]; rfl) M n
  have e₃ : Smith.cohomologyMap (Smith.tripleProjection R (𝒰.subnerve_mono (k := .rel) hT)) M n ≫
      nerveMap (M := M) (n := n) hπq h' = nerveMap (M := M) (n := n) hπq h'' :=
    cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _
      (fun _ => by simp only [SimplicialMap.id_apply]) M n
  rw [Category.assoc, e₁, e₂, e₃]

end Restrict

section Filtered

/-- **Every element of a filtered colimit of modules is the image of an element of one of the
modules.** -/
theorem exists_ι_eq_of_isFiltered {J : Type u} [SmallCategory J] [IsFiltered J]
    {R : Type v} [CommRing R] (F : J ⥤ ModuleCat.{max u v} R) (x : (colimit F : _)) :
    ∃ j, ∃ y : F.obj j, (colimit.ι F j).hom y = x := by
  have : PreservesColimit F (forget₂ (ModuleCat.{max u v} R) AddCommGrpCat.{max u v}) :=
    preservesColimit_of_preserves_colimit_cocone
      (ModuleCat.FilteredColimits.colimitCoconeIsColimit.{u, v} F)
      (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit.{u, max u v}
        (F ⋙ forget₂ (ModuleCat R) AddCommGrpCat.{max u v}))
  have : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{max u v}) :=
    preservesFilteredColimitsOfSize_shrink.{u, max u v, u, max u v} _
  have : PreservesColimit F (forget (ModuleCat.{max u v} R)) :=
    preservesColimit_of_natIso _ (eqToIso (HasForget₂.forget_comp
      (C := ModuleCat.{max u v} R) (D := AddCommGrpCat.{max u v})))
  obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep F x
  exact ⟨j, y, rfl⟩

end Filtered

section Taut

variable {X : Type u} [TopologicalSpace X]

/-- **Taut systems of pairs**: a family of pairs `(X, S N)`, indexed by the closed
neighbourhoods `N` of `F` and increasing in `N`, together with a pair `(X, T)`, `T ⊆ S N`, such
that every open covering `𝒰` has a refinement `𝒱` with a projection sending `K(𝒱|S N)` into
`K(𝒰|T)` for some closed neighbourhood `N` of `F`. -/
structure TautSystem (F : Set X) (S : Set X → Set X) (T : Set X) : Prop where
  /-- `S` is increasing. -/
  mono : ∀ ⦃N N' : Set X⦄, N ⊆ N' → S N ⊆ S N'
  /-- `T ⊆ S N` for `F ⊆ N`. -/
  le : ∀ ⦃N : Set X⦄, F ⊆ N → T ⊆ S N
  /-- The nerves of suitable refinements. -/
  exists_proj : ∀ 𝒰 : Covering X, ∃ (𝒱 : Covering X) (p : 𝒱.Vertex → 𝒰.Vertex) (N : Set X),
    𝒱.Refines 𝒰 ∧ IsProjection 𝒱 𝒰 p ∧ IsClosed N ∧ N ∈ 𝓝ˢ F ∧
      ∀ s ∈ 𝒱.nerveRel (S N), s.image p ∈ 𝒰.nerveRel T

/-- **The pairs `(X, A ∪ N)` form a taut system** over `(X, A ∪ F)`, for a paracompact
Hausdorff space `X` and any sets `A`, `F`. -/
theorem tautSystem_union [ParacompactSpace X] [T2Space X] (A F : Set X) :
    TautSystem F (A ∪ ·) (A ∪ F) where
  mono _ _ h := union_subset_union_right A h
  le _ h := union_subset_union_right A h
  exists_proj 𝒰 := exists_tautProjection A F 𝒰

/-- **The pairs `(X, N)` form a taut system** over `(X, F)`, for a paracompact Hausdorff space
`X` and any set `F`. -/
theorem tautSystem_id [ParacompactSpace X] [T2Space X] (F : Set X) : TautSystem F id F where
  mono _ _ h := h
  le _ h := h
  exists_proj 𝒰 := exists_tautProjection_abs F 𝒰

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ) {F : Set X}
  {S : Set X → Set X} {T : Set X} (h : TautSystem F S T)

include h in
/-- **Tautness, surjectivity**: every class of `Ȟⁿ(X, T; M)` is the restriction of a class of
`Ȟⁿ(X, S N; M)` for a closed neighbourhood `N` of `F`. -/
theorem TautSystem.exists_restrictMap_eq (x : cohomology PUnit.{1} X T M n) :
    ∃ (N : Set X) (hN : IsClosed N ∧ N ∈ 𝓝ˢ F) (y : cohomology PUnit.{1} X (S N) M n),
      (restrictMap M n (h.le (subset_of_mem_nhdsSet hN.2))).hom y = x := by
  obtain ⟨𝒰, a, rfl⟩ := exists_ι_eq_of_isFiltered (cohomologyDiagram PUnit.{1} X .rel T M n) x
  obtain ⟨𝒱, p, N, h𝒱, hp, hN, hNF, hs⟩ := h.exists_proj 𝒰
  refine ⟨N, ⟨hN, hNF⟩, (toCohomology .rel (S N) M n 𝒱).hom
    ((nerveMap (M := M) (n := n) hp hs).hom a), ?_⟩
  exact congrArg (fun φ => φ.hom a)
    (nerveMap_toCohomology_restrictMap (M := M) (n := n) h𝒱 hp _ hs)

include h in
/-- **Tautness, injectivity**: a class of `Ȟⁿ(X, S N₀; M)`, `N₀` a closed neighbourhood of `F`,
restricting to `0` in `Ȟⁿ(X, T; M)` restricts to `0` in `Ȟⁿ(X, S N; M)` for a closed
neighbourhood `N ⊆ N₀` of `F`. -/
theorem TautSystem.exists_restrictMap_eq_zero {N₀ : Set X} (hN₀ : IsClosed N₀)
    (hN₀F : N₀ ∈ 𝓝ˢ F) (y : cohomology PUnit.{1} X (S N₀) M n)
    (hy : (restrictMap M n (h.le (subset_of_mem_nhdsSet hN₀F))).hom y = 0) :
    ∃ (N : Set X) (_ : IsClosed N ∧ N ∈ 𝓝ˢ F) (hNN₀ : N ⊆ N₀),
      (restrictMap M n (h.mono hNN₀)).hom y = 0 := by
  have hT := h.le (subset_of_mem_nhdsSet hN₀F)
  obtain ⟨𝒰, b, rfl⟩ :=
    exists_ι_eq_of_isFiltered (cohomologyDiagram PUnit.{1} X .rel (S N₀) M n) y
  have hy' : (toCohomology .rel T M n 𝒰).hom ((Smith.cohomologyMap
      (Smith.tripleProjection R (𝒰.subnerve_mono (k := .rel) hT)) M n).hom b) = 0 :=
    (congrArg (fun φ => φ.hom b) (toCohomology_cohomologyMapOfSubset .rel hT M n 𝒰)).symm.trans hy
  obtain ⟨𝒲, f, hf⟩ :=
    exists_map_eq_zero_of_ι_eq_zero (cohomologyDiagram PUnit.{1} X .rel T M n) hy'
  have h𝒲 : 𝒲.Refines 𝒰 := leOfHom f
  have hπ := h𝒲.isProjection_projection
  rw [cohomologyDiagram_map f hπ] at hf
  obtain ⟨𝒱, q, N₁, h𝒱, hq, hN₁, hN₁F, hs⟩ := h.exists_proj 𝒲
  refine ⟨N₀ ∩ N₁, ⟨hN₀.inter hN₁, inter_mem hN₀F hN₁F⟩, inter_subset_left, ?_⟩
  have hs' : ∀ ⦃s : Finset 𝒱.Vertex⦄, s ∈ 𝒱.subnerve .rel (S (N₀ ∩ N₁)) →
      s.image q ∈ 𝒲.subnerve .rel T := fun s hs₀ =>
    hs s (𝒱.subnerve_mono (k := .rel) (h.mono inter_subset_right) hs₀)
  have e := toCohomology_restrictMap_eq (M := M) (n := n) h𝒲 h𝒱 hπ hq
    (h.mono inter_subset_left) hT hs'
  refine (congrArg (fun φ => φ.hom b) e).trans ?_
  change (toCohomology .rel (S (N₀ ∩ N₁)) M n 𝒱).hom ((nerveMap (M := M) (n := n) hq hs').hom
    ((hπ.cohomologyMap .rel T M n).hom ((Smith.cohomologyMap
      (Smith.tripleProjection R (𝒰.subnerve_mono (k := .rel) hT)) M n).hom b))) = 0
  exact (congrArg (fun z => (toCohomology .rel (S (N₀ ∩ N₁)) M n 𝒱).hom
    ((nerveMap (M := M) (n := n) hq hs').hom z)) hf).trans
      ((congrArg (toCohomology .rel (S (N₀ ∩ N₁)) M n 𝒱).hom
        (map_zero (nerveMap (M := M) (n := n) hq hs').hom)).trans (map_zero _))

end Taut

section Colimit

variable {X : Type u} [TopologicalSpace X]

variable (F : Set X) in
/-- **The closed neighbourhoods of `F`**, ordered by reverse inclusion. -/
abbrev ClosedNbhd : Type u :=
  (Subtype fun N : Set X => IsClosed N ∧ N ∈ 𝓝ˢ F)ᵒᵈ

/-- The closed neighbourhoods of `F` are directed by reverse inclusion. -/
instance (F : Set X) : IsDirectedOrder (ClosedNbhd F) :=
  ⟨fun a b => ⟨OrderDual.toDual ⟨(OrderDual.ofDual a).1 ∩ (OrderDual.ofDual b).1,
    (OrderDual.ofDual a).2.1.inter (OrderDual.ofDual b).2.1,
    inter_mem (OrderDual.ofDual a).2.2 (OrderDual.ofDual b).2.2⟩,
    (inter_subset_left : _ ⊆ (OrderDual.ofDual a).1),
    (inter_subset_right : _ ⊆ (OrderDual.ofDual b).1)⟩⟩

instance (F : Set X) : Nonempty (ClosedNbhd F) :=
  ⟨OrderDual.toDual ⟨univ, isClosed_univ, univ_mem⟩⟩

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ) {F : Set X}
  {S : Set X → Set X} {T : Set X} (h : TautSystem F S T)

/-- **The direct system of a taut system**: `N ↦ Ȟⁿ(X, S N; M)` over the closed neighbourhoods
`N` of `F`, with the restrictions. -/
def tautDiagram : ClosedNbhd F ⥤ ModuleCat.{max u v} R where
  obj N := cohomology PUnit.{1} X (S (OrderDual.ofDual N).1) M n
  map f := restrictMap M n (h.mono (leOfHom f))
  map_id _ := restrictMap_id M n _
  map_comp _ _ := (restrictMap_comp M n _ _ _).symm

/-- The restrictions `Ȟⁿ(X, S N; M) → Ȟⁿ(X, T; M)`. -/
def tautCocone : Cocone (tautDiagram M n h) where
  pt := cohomology PUnit.{1} X T M n
  ι :=
    { app N := restrictMap M n (h.le (subset_of_mem_nhdsSet (OrderDual.ofDual N).2.2))
      naturality _ _ _ := (restrictMap_comp M n _ _ _).trans (Category.comp_id _).symm }

/-- **Tautness**: the restrictions identify `Ȟⁿ(X, T; M)` with the direct limit of
`Ȟⁿ(X, S N; M)` over the closed neighbourhoods `N` of `F`. -/
theorem TautSystem.isIso_desc : IsIso (colimit.desc (tautDiagram M n h) (tautCocone M n h)) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero (colimit.desc (tautDiagram M n h) (tautCocone M n h)).hom).2
      fun z hz => ?_, fun x => ?_⟩
  · obtain ⟨N, y, rfl⟩ := exists_ι_eq_of_isFiltered (tautDiagram M n h) z
    have hy : (restrictMap M n (h.le (subset_of_mem_nhdsSet (OrderDual.ofDual N).2.2))).hom y =
        0 :=
      (congrArg (fun φ => φ.hom y) (colimit.ι_desc (tautCocone M n h) N)).symm.trans hz
    obtain ⟨N', hN', hN'N, hy'⟩ :=
      h.exists_restrictMap_eq_zero M n (OrderDual.ofDual N).2.1 (OrderDual.ofDual N).2.2 y hy
    let N'' : ClosedNbhd F := OrderDual.toDual ⟨N', hN'⟩
    have f : N ⟶ N'' := homOfLE hN'N
    refine (congrArg (fun φ => φ.hom y) (colimit.w (tautDiagram M n h) f)).symm.trans ?_
    exact (congrArg (colimit.ι (tautDiagram M n h) N'').hom hy').trans (map_zero _)
  · obtain ⟨N, hN, y, hy⟩ := h.exists_restrictMap_eq M n x
    refine ⟨(colimit.ι (tautDiagram M n h) (OrderDual.toDual ⟨N, hN⟩)).hom y, ?_⟩
    have e := colimit.ι_desc (tautCocone M n h) (OrderDual.toDual ⟨N, hN⟩)
    exact (congrArg (fun φ => φ.hom y) e).trans hy

/-- **Tautness**: `colim_N Ȟⁿ(X, S N; M) ≅ Ȟⁿ(X, T; M)`, by the restrictions. -/
def TautSystem.colimitIso : colimit (tautDiagram M n h) ≅ cohomology PUnit.{1} X T M n :=
  @asIso _ _ _ _ (colimit.desc (tautDiagram M n h) (tautCocone M n h)) (h.isIso_desc M n)

@[reassoc (attr := simp)]
theorem TautSystem.ι_colimitIso_hom (N : ClosedNbhd F) :
    colimit.ι (tautDiagram M n h) N ≫ (h.colimitIso M n).hom =
      restrictMap M n (h.le (subset_of_mem_nhdsSet (OrderDual.ofDual N).2.2)) := by
  exact colimit.ι_desc (tautCocone M n h) N

variable [ParacompactSpace X] [T2Space X]

/-- **Tautness of closed pairs** (Bredon, p. 160, "well known"): for a paracompact Hausdorff
space `X` and sets `A`, `F`, `Ȟⁿ(X, A ∪ F; M)` is the direct limit of `Ȟⁿ(X, A ∪ N; M)` over the
closed neighbourhoods `N` of `F`. -/
def tautIso (A F : Set X) :
    colimit (tautDiagram M n (tautSystem_union A F)) ≅ cohomology PUnit.{1} X (A ∪ F) M n :=
  (tautSystem_union A F).colimitIso M n

/-- **Tautness**: for a paracompact Hausdorff space `X` and a set `F`, `Ȟⁿ(X, F; M)` is the
direct limit of `Ȟⁿ(X, N; M)` over the closed neighbourhoods `N` of `F`. -/
def tautIsoAbs (F : Set X) :
    colimit (tautDiagram M n (tautSystem_id F)) ≅ cohomology PUnit.{1} X F M n :=
  (tautSystem_id F).colimitIso M n

end Colimit

end TopComb.Cech
