module

public import TopComb.CechBorel.TupleOperators
public import TopComb.Cech.CupConnecting

@[expose] public section

/-!
# Čech–Borel cohomology of a `G`-pair

Let `G` be a group acting on a space `X`, and let `ρ` be a representation of `G` on an
`R`-module `M`. For a `G`-covering `𝒰` of `X` (`Cech.GCovering`) and a set `A` of points, the
*Borel nerve* `N(𝒰|A)` is the complex on the vertices `(U, g)`, `U ∈ 𝒰` nonempty, `g ∈ G`, whose
faces are the finite sets of vertices `(Uᵢ, gᵢ)` for which `⋂ Uᵢ` meets `A`. The group acts
diagonally, freely on the vertices, and the simplicial set of vertex tuples of `N(𝒰|X)` is the
product of the simplicial set of vertex tuples of the nerve of `𝒰` with the contractible simplicial
set `EG` of the tuples of elements of `G`. The equivariant tuple cochains of `(N(𝒰|A), N(𝒰|B))`
are therefore the cochains of the Borel construction of the nerve pair.

The *Čech–Borel cohomology* `Ȟⁿ_G(A, B; ρ)`, formed in `X`, is the colimit over the `G`-coverings
of `X` of the equivariant tuple cohomology of `(N(𝒰|A), N(𝒰|B))` (`CechBorel.cohomologyIn`); for
`A = X` it is the Čech–Borel cohomology `Ȟⁿ_G(X, B; ρ)` of the pair (`CechBorel.cohomology`). For
finite `G` it takes the place of the cohomology of the Borel construction `X ×_G EG` in Bredon,
*Introduction to Compact Transformation Groups*, Section VII.1 (p. 370), without the choice of a
finite-dimensional approximation. The Čech cohomology of the Borel construction itself is
`TopComb.BorelCech.cohomology`, which is defined for every topological group. For a finite group, a
paracompact Hausdorff space `X`, a closed invariant subset and trivial coefficients the two agree:
`TopComb.BorelCech.comparison` in `TopComb.BorelCech.FiniteGroups`. For infinite groups the
invariant coverings can be too coarse, and `TopComb.BorelCech.cohomology` is the group to use.

* `CechBorel.IsBorelProjection`: projections between coverings along a map `f : X → Y` equivariant
  along a homomorphism `α : G₁ → G₂`; they exist whenever the covering of `X` refines the
  pullback of the covering of `Y` (`CechBorel.exists_isBorelProjection`).
* `CechBorel.nerveMap`: the map of a projection; it depends only on the coverings, `α` and `f`
  (`CechBorel.nerveMap_eq`), and it is functorial (`CechBorel.nerveMap_comp`).
* `CechBorel.cohomologyInMap`: the map `f^* : Ȟⁿ_{G₂}(A', B'; ρ₂) → Ȟⁿ_{G₁}(A, B; ρ₁)` of an
  equivariant map and an equivariant map of coefficients, functorial
  (`CechBorel.cohomologyInMap_id`, `CechBorel.cohomologyInMap_comp`). With `α` the inclusion of the
  trivial group it is the restriction to the fibre, with `f` an inclusion the restriction to an
  invariant subspace, with `α` trivial and `f` the orbit map the map from the cohomology of the
  orbit space.
-/

noncomputable section

open CategoryTheory Limits Finset Finsupp TopComb.Smith TopComb.Cech TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Coefficients

variable {G G₁ G₂ G₃ : Type} [Group G] [Group G₁] [Group G₂] [Group G₃] {R : Type v} [CommRing R]
  {M M₁ M₂ M₃ : ModuleCat.{max u v} R}

/-- **Equivariant maps of coefficients along `α : G₁ → G₂`**: linear maps `φ : M₂ → M₁` with
`φ (ρ₂(α g) m) = ρ₁(g) φ(m)`. -/
structure CoeffHom (α : G₁ →* G₂) (ρ₂ : Representation R G₂ M₂) (ρ₁ : Representation R G₁ M₁) where
  /-- The underlying linear map. -/
  toLinearMap : M₂ →ₗ[R] M₁
  /-- Equivariance along `α`. -/
  map_smul' : ∀ g m, toLinearMap (ρ₂ (α g) m) = ρ₁ g (toLinearMap m)

/-- The identity of the coefficients. -/
def CoeffHom.id (ρ : Representation R G M) : CoeffHom (MonoidHom.id G) ρ ρ :=
  ⟨LinearMap.id, fun _ _ => rfl⟩

/-- Composites of equivariant maps of coefficients. -/
def CoeffHom.comp {α : G₁ →* G₂} {β : G₂ →* G₃} {ρ₁ : Representation R G₁ M₁}
    {ρ₂ : Representation R G₂ M₂} {ρ₃ : Representation R G₃ M₃} (φ : CoeffHom α ρ₂ ρ₁)
    (ψ : CoeffHom β ρ₃ ρ₂) : CoeffHom (β.comp α) ρ₃ ρ₁ :=
  ⟨φ.toLinearMap ∘ₗ ψ.toLinearMap, fun g m =>
    (congrArg φ.toLinearMap (ψ.map_smul' (α g) m)).trans (φ.map_smul' g _)⟩

/-- **The trivial representation** on `M`, the case of untwisted coefficients. -/
abbrev trivialCoeff (G : Type) [Group G] (M : ModuleCat.{max u v} R) : Representation R G M :=
  Representation.trivial R G M

/-- A linear map is an equivariant map of trivial coefficients along every homomorphism. -/
def CoeffHom.ofTrivial (α : G₁ →* G₂) (φ : M₂ →ₗ[R] M₁) :
    CoeffHom α (trivialCoeff G₂ M₂) (trivialCoeff G₁ M₁) :=
  ⟨φ, fun _ _ => rfl⟩

end Coefficients

section Nerve

variable {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]

/-- **The Borel nerve** `N(𝒰|A)` of a `G`-covering over a set `A`: the complex on the pairs
`(U, g)` of a nonempty member `U` and `g ∈ G`, with the diagonal action, whose faces are the
nonempty finite sets of pairs `(Uᵢ, gᵢ)` such that `⋂ Uᵢ` meets `A`. -/
def borelNerve (𝒰 : GCovering G X) (A : Set X) :
    PreAbstractSimplicialComplex (𝒰.Vertex × G) where
  faces := {s | s.Nonempty ∧ ∃ x ∈ A, ∀ w ∈ s, x ∈ w.1.val}
  isRelLowerSet_faces := by
    refine fun s hs => ⟨hs.1, fun t hts ht => ⟨ht, ?_⟩⟩
    obtain ⟨-, x, hx, h⟩ := hs
    exact ⟨x, hx, fun w hw => h w (hts hw)⟩

theorem mem_borelNerve {𝒰 : GCovering G X} {A : Set X} {s : Finset (𝒰.Vertex × G)} :
    s ∈ borelNerve 𝒰 A ↔ s.Nonempty ∧ ∃ x ∈ A, ∀ w ∈ s, x ∈ w.1.val :=
  Iff.rfl

/-- **Tuples of the Borel nerve**: a tuple `((U₀, g₀), …, (Uₙ, gₙ))` spans a face of `N(𝒰|A)`
exactly when some point of `A` lies in all `Uᵢ`. -/
theorem spans_borelNerve {𝒰 : GCovering G X} {A : Set X} {n : ℕ}
    {w : Fin (n + 1) → 𝒰.Vertex × G} :
    Spans (borelNerve 𝒰 A) w ↔ ∃ x ∈ A, ∀ i, x ∈ (w i).1.val := by
  classical
  constructor
  · rintro ⟨s, ⟨-, x, hx, h⟩, hw⟩
    exact ⟨x, hx, fun i => h _ (hw i)⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨univ.image w, ⟨univ_nonempty.image w, x, hx, fun v hv => ?_⟩,
      fun i => mem_image_of_mem w (mem_univ i)⟩
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    exact h i

theorem borelNerve_mono (𝒰 : GCovering G X) {A B : Set X} (h : B ⊆ A) :
    borelNerve 𝒰 B ≤ borelNerve 𝒰 A :=
  fun _ ⟨hs, x, hx, hw⟩ => ⟨hs, x, h hx, hw⟩

/-- For an invariant set `A` the tuples of `N(𝒰|A)` are invariant. -/
theorem spans_borelNerve_smul {𝒰 : GCovering G X} {A : Set X} (hA : ∀ g : G, g • A ⊆ A) (g : G)
    {n : ℕ} {w : Fin (n + 1) → 𝒰.Vertex × G} (h : Spans (borelNerve 𝒰 A) w) :
    Spans (borelNerve 𝒰 A) (g • w) := by
  rw [spans_borelNerve] at h ⊢
  obtain ⟨x, hx, hw⟩ := h
  exact ⟨g • x, hA g (Set.smul_mem_smul_set hx), fun i => Set.smul_mem_smul_set (hw i)⟩

/-- **The action on the vertices of the Borel nerve is free.** -/
theorem borelVertex_smul_eq_iff {𝒰 : GCovering G X} (g : G) (w : 𝒰.Vertex × G) :
    g • w = w ↔ g = 1 :=
  ⟨fun h => mul_eq_right.1 (congrArg Prod.snd h), fun h => by rw [h, one_smul]⟩

variable {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}

/-- **The Borel cohomology of a nerve pair** `Hⁿ_G(N(𝒰|A), N(𝒰|B); ρ)`. -/
abbrev nerveCohomology (𝒰 : GCovering G X) (A B : Set X) (ρ : Representation R G M) (n : ℕ) :
    ModuleCat.{max u v} R :=
  tupleCohomology (borelNerve 𝒰 A) (borelNerve 𝒰 B) ρ n

end Nerve

section Projections

variable {G₁ G₂ G₃ : Type} [Group G₁] [Group G₂] [Group G₃] {X Y Z : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G₁ X]
  [MulAction G₂ Y] [MulAction G₃ Z] {α : G₁ →* G₂} {β : G₂ →* G₃} {f : X → Y} {f' : Y → Z}
  {𝒱 : GCovering G₁ X} {𝒰 : GCovering G₂ Y} {𝒲 : GCovering G₃ Z}

variable (α f 𝒱 𝒰) in
/-- **Borel projections**: maps `p` of the vertices with `V ⊆ f⁻¹(p V)` and
`p (g V) = α(g) p(V)`. -/
structure IsBorelProjection (p : 𝒱.Vertex → 𝒰.Vertex) : Prop where
  /-- `p` is a projection along `f`. -/
  isProjectionAlong : IsProjectionAlong f 𝒱 𝒰 p
  /-- `p` is equivariant along `α`. -/
  map_smul : ∀ g V, p (g • V) = α g • p V

theorem isBorelProjection_id {G : Type} [Group G] [MulAction G X] (𝒰 : GCovering G X) :
    IsBorelProjection (MonoidHom.id G) id 𝒰 𝒰 id :=
  ⟨isProjection_id 𝒰, fun _ _ => rfl⟩

theorem IsBorelProjection.comp {r : 𝒰.Vertex → 𝒲.Vertex} {p : 𝒱.Vertex → 𝒰.Vertex}
    (hr : IsBorelProjection β f' 𝒰 𝒲 r) (hp : IsBorelProjection α f 𝒱 𝒰 p) :
    IsBorelProjection (β.comp α) (f' ∘ f) 𝒱 𝒲 (r ∘ p) :=
  ⟨hr.isProjectionAlong.comp hp.isProjectionAlong, fun g V =>
    (congrArg r (hp.map_smul g V)).trans (hr.map_smul _ _)⟩

/-- **Existence of Borel projections**: if every member of `𝒱` lies in the preimage of a member of
`𝒰` and `f` is equivariant along `α`, there is a Borel projection. Choose it on representatives of
the orbits of the vertices; it is well defined since `𝒰` is a `G₂`-covering. -/
theorem exists_isBorelProjection (hfe : ∀ g x, f (g • x) = α g • f x)
    (h : ∀ V ∈ 𝒱.sets, ∃ U ∈ 𝒰.sets, V ⊆ f ⁻¹' U) : ∃ p, IsBorelProjection α f 𝒱 𝒰 p := by
  let _ : MulAction G₁ 𝒰.Vertex := MulAction.compHom _ α
  have hsub : ∀ (g : G₁) (V : 𝒱.Vertex) (U : 𝒰.Vertex), V.val ⊆ f ⁻¹' U.val →
      (g • V).val ⊆ f ⁻¹' (α g • U).val := by
    rintro g V U hVU _ ⟨y, hy, rfl⟩
    exact ⟨f y, hVU hy, (hfe g y).symm⟩
  obtain ⟨p, hp, hpe⟩ := exists_equivariant_of_rel (G := G₁) (α := 𝒱.Vertex) (β := 𝒰.Vertex)
    (fun V U => V.val ⊆ f ⁻¹' U.val) hsub (fun g V U hVU hg => by
      obtain ⟨x, hx⟩ := V.nonempty
      have hx' : x ∈ (g • V).val := hg.symm ▸ hx
      exact Vertex.smul_eq_of_inter (g := α g) ⟨f x, hVU hx, hsub g V U hVU hx'⟩)
    (fun V => by
      obtain ⟨U, hU, hVU⟩ := h V.val V.mem
      obtain ⟨x, hx⟩ := V.nonempty
      exact ⟨⟨U, hU, ⟨f x, hVU hx⟩⟩, hVU⟩)
  exact ⟨p, hp, hpe⟩

variable {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R}
  {ρ₁ : Representation R G₁ M₁} {ρ₂ : Representation R G₂ M₂} {ρ₃ : Representation R G₃ M₃}
  {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z} {p q : 𝒱.Vertex → 𝒰.Vertex}

/-- The map `(V, g) ↦ (p V, α g)` of the vertices of the Borel nerves is equivariant. -/
theorem IsBorelProjection.map_borelVertex_smul (hp : IsBorelProjection α f 𝒱 𝒰 p) (g : G₁)
    (w : 𝒱.Vertex × G₁) : Prod.map p α (g • w) = α g • Prod.map p α w :=
  Prod.ext (hp.map_smul g w.1) (map_mul α g w.2)

/-- Two Borel projections along `f` are contiguous on the Borel nerves over `A` and `A'` for
`f(A) ⊆ A'`. -/
theorem IsBorelProjection.contiguous (hp : IsBorelProjection α f 𝒱 𝒰 p)
    (hq : IsBorelProjection α f 𝒱 𝒰 q) (hA : A ⊆ f ⁻¹' A') :
    Contiguous (Prod.map p α) (Prod.map q α) (borelNerve 𝒱 A) (borelNerve 𝒰 A') := by
  classical
  rintro s ⟨hs, x, hx, h⟩
  refine ⟨s.image (Prod.map p α) ∪ s.image (Prod.map q α),
    ⟨(hs.image _).mono subset_union_left, f x, hA hx, fun w hw => ?_⟩, fun w hw =>
      ⟨mem_union_left _ (mem_image_of_mem _ hw), mem_union_right _ (mem_image_of_mem _ hw)⟩⟩
  rcases mem_union.1 hw with hw | hw <;> obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
  · exact hp.isProjectionAlong v.1 (h v hv)
  · exact hq.isProjectionAlong v.1 (h v hv)

theorem IsBorelProjection.carries (hp : IsBorelProjection α f 𝒱 𝒰 p) (hA : A ⊆ f ⁻¹' A') :
    Carries (Prod.map p α) (borelNerve 𝒱 A) (borelNerve 𝒰 A') := fun _ hs =>
  let ⟨t, ht, h⟩ := hp.contiguous hp hA hs
  ⟨t, ht, fun w hw => (h w hw).1⟩

/-- **The map of a Borel projection** `p^* : Hⁿ_{G₂}(N(𝒰|A'), N(𝒰|B'); ρ₂) →
Hⁿ_{G₁}(N(𝒱|A), N(𝒱|B); ρ₁)` for `f(A) ⊆ A'`, `f(B) ⊆ B'` and an equivariant map of
coefficients. -/
def nerveMap (hp : IsBorelProjection α f 𝒱 𝒰 p) (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    (φ : CoeffHom α ρ₂ ρ₁) (n : ℕ) :
    nerveCohomology 𝒰 A' B' ρ₂ n ⟶ nerveCohomology 𝒱 A B ρ₁ n :=
  tupleCohomologyMap α (Prod.map p α) hp.map_borelVertex_smul (hp.carries hA) (hp.carries hB)
    φ.toLinearMap φ.map_smul' n

/-- **Independence of the projection**: two Borel projections along the same map induce the same
map in the cohomology of the Borel nerves. -/
theorem nerveMap_eq (hp : IsBorelProjection α f 𝒱 𝒰 p) (hq : IsBorelProjection α f 𝒱 𝒰 q)
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (φ : CoeffHom α ρ₂ ρ₁) (n : ℕ) :
    nerveMap hp hA hB φ n = nerveMap hq hA hB φ n :=
  tupleCohomologyMap_eq_of_contiguous _ _ _ _ _ _ (hp.contiguous hq hA) (hp.contiguous hq hB) _ _ n

/-- **Functoriality**: the map of a composite of Borel projections. -/
theorem nerveMap_comp {r : 𝒰.Vertex → 𝒲.Vertex} (hr : IsBorelProjection β f' 𝒰 𝒲 r)
    (hp : IsBorelProjection α f 𝒱 𝒰 p) (hA' : A' ⊆ f' ⁻¹' A'') (hB' : B' ⊆ f' ⁻¹' B'')
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (hA'' : A ⊆ (f' ∘ f) ⁻¹' A'')
    (hB'' : B ⊆ (f' ∘ f) ⁻¹' B'') (ψ : CoeffHom β ρ₃ ρ₂) (φ : CoeffHom α ρ₂ ρ₁) (n : ℕ) :
    nerveMap (hr.comp hp) hA'' hB'' (φ.comp ψ) n =
      nerveMap hr hA' hB' ψ n ≫ nerveMap hp hA hB φ n :=
  (tupleCohomologyMap_comp α (Prod.map p α) hp.map_borelVertex_smul (hp.carries hA) (hp.carries hB)
    φ.toLinearMap φ.map_smul' β (Prod.map r β) hr.map_borelVertex_smul (hr.carries hA')
    (hr.carries hB') ψ.toLinearMap ψ.map_smul' n).symm

/-- The identity induces the identity. -/
theorem nerveMap_id {G : Type} [Group G] [MulAction G X] (𝒰 : GCovering G X)
    {ρ : Representation R G M₁} (hA : A ⊆ id ⁻¹' A) (hB : B ⊆ id ⁻¹' B) (n : ℕ) :
    nerveMap (isBorelProjection_id 𝒰) hA hB (CoeffHom.id ρ) n = 𝟙 _ :=
  tupleCohomologyMap_id _ _ _ _ n

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Translates of preimages under a map equivariant along `α`. -/
theorem smul_preimage_along (hfe : ∀ g x, f (g • x) = α g • f x) (g : G₁) (U : Set Y) :
    g • (f ⁻¹' U) = f ⁻¹' (α g • U) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_preimage,
    Set.mem_smul_set_iff_inv_smul_mem, hfe, map_inv]

end Projections

section Colimit

variable {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}

/-- The chosen equivariant projection of a refinement is a Borel projection. -/
theorem isBorelProjection_projection {𝒱 𝒰 : GCovering G X} (h : 𝒱.Refines 𝒰) :
    IsBorelProjection (MonoidHom.id G) id 𝒱 𝒰 h.projection :=
  ⟨h.isProjection_projection, h.projection_smul⟩

variable (A B : Set X) (ρ : Representation R G M) (n : ℕ)

/-- **The diagram of the Borel cohomology of the nerves** over the `G`-coverings of `X` ordered by
refinement: `𝒰 ↦ Hⁿ_G(N(𝒰|A), N(𝒰|B); ρ)`, with the maps of refinement projections. -/
def cohomologyInDiagram : GCovering G X ⥤ ModuleCat.{max u v} R where
  obj 𝒰 := nerveCohomology 𝒰 A B ρ n
  map h := nerveMap (isBorelProjection_projection (leOfHom h)) subset_rfl subset_rfl
    (CoeffHom.id ρ) n
  map_id 𝒰 := (nerveMap_eq _ (isBorelProjection_id 𝒰) _ _ _ n).trans (nerveMap_id 𝒰 _ _ n)
  map_comp h₁ h₂ := (nerveMap_eq _ ((isBorelProjection_projection (leOfHom h₁)).comp
    (isBorelProjection_projection (leOfHom h₂))) _ _ _ n).trans
      (nerveMap_comp _ _ subset_rfl subset_rfl subset_rfl subset_rfl _ _ (CoeffHom.id ρ)
        (CoeffHom.id ρ) n)

/-- **Čech–Borel cohomology of a pair of subsets, formed in `X`**: `Ȟⁿ_G(A, B; ρ)`, the colimit
over the `G`-coverings `𝒰` of `X` of `Hⁿ_G(N(𝒰|A), N(𝒰|B); ρ)`. For `A = X` it is the cohomology
`CechBorel.cohomology` of the pair `(X, B)`. -/
def cohomologyIn : ModuleCat.{max u v} R :=
  colimit (cohomologyInDiagram A B ρ n)

/-- **Čech–Borel cohomology of a `G`-pair**: `Ȟⁿ_G(X, A; ρ)` with coefficients in the
representation `ρ`. For finite `G` it takes the place of the cohomology of the pair of Borel
constructions `(X ×_G EG, A ×_G EG)` in Bredon, *Introduction to Compact Transformation Groups*,
Section VII.1, p. 370. -/
abbrev cohomology : ModuleCat.{max u v} R :=
  cohomologyIn Set.univ A ρ n

/-- The map `Hⁿ_G(N(𝒰|A), N(𝒰|B); ρ) → Ȟⁿ_G(A, B; ρ)` of a `G`-covering. -/
def toCohomologyIn (𝒰 : GCovering G X) :
    nerveCohomology 𝒰 A B ρ n ⟶ cohomologyIn A B ρ n :=
  colimit.ι (cohomologyInDiagram A B ρ n) 𝒰

variable {A B ρ n}

/-- **The maps of the diagram are the maps of any refinement projection.** -/
theorem cohomologyInDiagram_map {𝒰 𝒱 : GCovering G X} (h : 𝒰 ⟶ 𝒱) {p : 𝒱.Vertex → 𝒰.Vertex}
    (hp : IsBorelProjection (MonoidHom.id G) id 𝒱 𝒰 p) :
    (cohomologyInDiagram A B ρ n).map h =
      nerveMap hp subset_rfl subset_rfl (CoeffHom.id ρ) n :=
  nerveMap_eq (isBorelProjection_projection (leOfHom h)) hp _ _ _ n

/-- **Compatibility with refinement**: for a refinement `𝒱` of `𝒰` and any Borel projection `p`,
`p^*` followed by the map of `𝒱` is the map of `𝒰`. -/
@[reassoc]
theorem nerveMap_toCohomologyIn {𝒰 𝒱 : GCovering G X} (h : 𝒱.Refines 𝒰)
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsBorelProjection (MonoidHom.id G) id 𝒱 𝒰 p)
    (hA : A ⊆ id ⁻¹' A) (hB : B ⊆ id ⁻¹' B) :
    nerveMap hp hA hB (CoeffHom.id ρ) n ≫ toCohomologyIn A B ρ n 𝒱 =
      toCohomologyIn A B ρ n 𝒰 :=
  (congrArg (· ≫ _) (cohomologyInDiagram_map (homOfLE h) hp).symm).trans (colimit.w _ _)

/-- Two maps out of `Ȟⁿ_G(A, B; ρ)` agree if they agree on the cohomology of every nerve. -/
theorem cohomologyIn_hom_ext {N : ModuleCat.{max u v} R} {φ ψ : cohomologyIn A B ρ n ⟶ N}
    (h : ∀ 𝒰, toCohomologyIn A B ρ n 𝒰 ≫ φ = toCohomologyIn A B ρ n 𝒰 ≫ ψ) : φ = ψ :=
  colimit.hom_ext h

/-- **Every class comes from a covering.** -/
theorem exists_toCohomologyIn_eq (x : cohomologyIn A B ρ n) :
    ∃ (𝒰 : GCovering G X) (y : nerveCohomology 𝒰 A B ρ n), (toCohomologyIn A B ρ n 𝒰).hom y = x :=
  exists_colimit_ι_eq (F := cohomologyInDiagram A B ρ n) x

end Colimit

section Naturality

variable {G₁ G₂ G₃ : Type} [Group G₁] [Group G₂] [Group G₃] {X Y Z : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G₁ X]
  [MulAction G₂ Y] [MulAction G₃ Z] {α : G₁ →* G₂} {β : G₂ →* G₃} {f : X → Y} {f' : Y → Z}

/-- **The pullback of a covering** along a map `f` equivariant along `α : G₁ → G₂`: the preimages
`f⁻¹U` of the members of a `G₂`-covering form a `G₁`-covering. -/
def comapAlong (α : G₁ →* G₂) (hf : Continuous f) (hfe : ∀ g x, f (g • x) = α g • f x)
    (𝒰 : GCovering G₂ Y) : GCovering G₁ X where
  sets := (f ⁻¹' ·) '' 𝒰.sets
  isOpen := by
    rintro _ ⟨U, hU, rfl⟩
    exact (𝒰.isOpen U hU).preimage hf
  sUnion_eq := Set.eq_univ_of_forall fun x =>
    let ⟨U, hU, hx⟩ := 𝒰.exists_mem (f x)
    ⟨_, ⟨U, hU, rfl⟩, hx⟩
  smul_mem := by
    rintro g _ ⟨U, hU, rfl⟩
    exact ⟨α g • U, 𝒰.smul_mem _ U hU, (smul_preimage_along hfe g U).symm⟩
  eq_of_inter := by
    rintro g _ ⟨U, hU, rfl⟩ ⟨x, hx, hx'⟩
    rw [smul_preimage_along hfe] at hx' ⊢
    rw [𝒰.eq_of_inter (α g) U hU ⟨f x, hx, hx'⟩]

theorem exists_isBorelProjection_comapAlong (hf : Continuous f)
    (hfe : ∀ g x, f (g • x) = α g • f x) (𝒰 : GCovering G₂ Y) :
    ∃ p, IsBorelProjection α f (comapAlong α hf hfe 𝒰) 𝒰 p :=
  exists_isBorelProjection hfe fun _ ⟨U, hU, h⟩ => ⟨U, hU, h.symm.subset⟩

variable {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R}
  {ρ₁ : Representation R G₁ M₁} {ρ₂ : Representation R G₂ M₂} {ρ₃ : Representation R G₃ M₃}
  {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z}

/-- **Borel projections along `f` agree in the colimit**: for coverings `𝒱, 𝒱'` of `X` with
Borel projections to `𝒰`, the maps to `Ȟⁿ_{G₁}(A, B; ρ₁)` agree. -/
theorem nerveMap_toCohomologyIn_eq {𝒰 : GCovering G₂ Y} {𝒱 𝒱' : GCovering G₁ X}
    {p : 𝒱.Vertex → 𝒰.Vertex} {p' : 𝒱'.Vertex → 𝒰.Vertex} (hp : IsBorelProjection α f 𝒱 𝒰 p)
    (hp' : IsBorelProjection α f 𝒱' 𝒰 p') (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    (φ : CoeffHom α ρ₂ ρ₁) (n : ℕ) :
    nerveMap hp hA hB φ n ≫ toCohomologyIn A B ρ₁ n 𝒱 =
      nerveMap hp' hA hB φ n ≫ toCohomologyIn A B ρ₁ n 𝒱' := by
  have h₁ := isBorelProjection_projection (inf_refines_left 𝒱 𝒱')
  have h₂ := isBorelProjection_projection (inf_refines_right 𝒱 𝒱')
  rw [← nerveMap_toCohomologyIn (inf_refines_left 𝒱 𝒱') h₁ subset_rfl subset_rfl,
    ← nerveMap_toCohomologyIn (inf_refines_right 𝒱 𝒱') h₂ subset_rfl subset_rfl,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  exact (nerveMap_comp hp h₁ hA hB subset_rfl subset_rfl hA hB φ (CoeffHom.id ρ₁) n).symm.trans
    ((nerveMap_eq (hp.comp h₁) (hp'.comp h₂) hA hB φ n).trans
      (nerveMap_comp hp' h₂ hA hB subset_rfl subset_rfl hA hB φ (CoeffHom.id ρ₁) n))

/-- **The map of an equivariant map of pairs**: for a map `f : X → Y` equivariant along
`α : G₁ → G₂` with `f(A) ⊆ A'`, `f(B) ⊆ B'` and an equivariant map of coefficients, the map
`f^* : Ȟⁿ_{G₂}(A', B'; ρ₂) → Ȟⁿ_{G₁}(A, B; ρ₁)`, induced by the projections `f⁻¹𝒰 → 𝒰`. -/
def cohomologyInMap (α : G₁ →* G₂) (hf : Continuous f) (hfe : ∀ g x, f (g • x) = α g • f x)
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (φ : CoeffHom α ρ₂ ρ₁) (n : ℕ) :
    cohomologyIn A' B' ρ₂ n ⟶ cohomologyIn A B ρ₁ n :=
  colimit.desc (cohomologyInDiagram A' B' ρ₂ n)
    { pt := cohomologyIn A B ρ₁ n
      ι :=
        { app 𝒰 := nerveMap (Classical.choose_spec
            (exists_isBorelProjection_comapAlong hf hfe 𝒰)) hA hB φ n ≫
              toCohomologyIn A B ρ₁ n (comapAlong α hf hfe 𝒰)
          naturality {𝒰 𝒰'} h := by
            have hr := isBorelProjection_projection (leOfHom h)
            have hp := Classical.choose_spec (exists_isBorelProjection_comapAlong hf hfe 𝒰)
            have hp' := Classical.choose_spec (exists_isBorelProjection_comapAlong hf hfe 𝒰')
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans
              (nerveMap_toCohomologyIn_eq (hr.comp hp') hp hA hB φ n))
            exact (nerveMap_comp hr hp' subset_rfl subset_rfl hA hB hA hB
              (CoeffHom.id ρ₂) φ n).symm } }

/-- **The map of `f` on the cohomology of the nerves**: for any covering `𝒱` of `X` with a Borel
projection `p` along `f` to a covering `𝒰` of `Y`, `f^*` on the image of the cohomology of the
nerve of `𝒰` is `p^*` followed by the map of `𝒱`. -/
@[reassoc]
theorem toCohomologyIn_cohomologyInMap (hf : Continuous f) (hfe : ∀ g x, f (g • x) = α g • f x)
    {𝒰 : GCovering G₂ Y} {𝒱 : GCovering G₁ X} {p : 𝒱.Vertex → 𝒰.Vertex}
    (hp : IsBorelProjection α f 𝒱 𝒰 p) (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    (φ : CoeffHom α ρ₂ ρ₁) (n : ℕ) :
    toCohomologyIn A' B' ρ₂ n 𝒰 ≫ cohomologyInMap α hf hfe hA hB φ n =
      nerveMap hp hA hB φ n ≫ toCohomologyIn A B ρ₁ n 𝒱 :=
  (colimit.ι_desc _ _).trans (nerveMap_toCohomologyIn_eq _ hp hA hB φ n)

/-- **Functoriality: the identity** induces the identity. -/
theorem cohomologyInMap_id {G : Type} [Group G] [MulAction G X] {ρ : Representation R G M₁}
    (hid : Continuous (id : X → X)) (hide : ∀ (g : G) (x : X), id (g • x) = MonoidHom.id G g • id x)
    (hA : A ⊆ id ⁻¹' A) (hB : B ⊆ id ⁻¹' B) (n : ℕ) :
    cohomologyInMap (MonoidHom.id G) hid hide hA hB (CoeffHom.id ρ) n = 𝟙 _ := by
  refine cohomologyIn_hom_ext fun 𝒰 => ?_
  rw [toCohomologyIn_cohomologyInMap hid hide (isBorelProjection_id 𝒰) hA hB, nerveMap_id,
    Category.id_comp, Category.comp_id]

/-- **Functoriality: composites**, `(f' ∘ f)^* = f^* ∘ f'^*`. -/
theorem cohomologyInMap_comp (hf : Continuous f) (hfe : ∀ g x, f (g • x) = α g • f x)
    (hf' : Continuous f') (hfe' : ∀ g y, f' (g • y) = β g • f' y) (hff : Continuous (f' ∘ f))
    (hffe : ∀ g x, (f' ∘ f) (g • x) = β.comp α g • (f' ∘ f) x) (hA : A ⊆ f ⁻¹' A')
    (hB : B ⊆ f ⁻¹' B') (hA' : A' ⊆ f' ⁻¹' A'') (hB' : B' ⊆ f' ⁻¹' B'')
    (hA'' : A ⊆ (f' ∘ f) ⁻¹' A'') (hB'' : B ⊆ (f' ∘ f) ⁻¹' B'') (ψ : CoeffHom β ρ₃ ρ₂)
    (φ : CoeffHom α ρ₂ ρ₁) (n : ℕ) :
    cohomologyInMap (β.comp α) hff hffe hA'' hB'' (φ.comp ψ) n =
      cohomologyInMap β hf' hfe' hA' hB' ψ n ≫ cohomologyInMap α hf hfe hA hB φ n := by
  refine cohomologyIn_hom_ext fun 𝒲 => ?_
  obtain ⟨r, hr⟩ := exists_isBorelProjection_comapAlong hf' hfe' 𝒲
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong hf hfe (comapAlong β hf' hfe' 𝒲)
  rw [toCohomologyIn_cohomologyInMap_assoc hf' hfe' hr, toCohomologyIn_cohomologyInMap hf hfe hp,
    toCohomologyIn_cohomologyInMap hff hffe (hr.comp hp), ← Category.assoc,
    nerveMap_comp hr hp hA' hB' hA hB]

end Naturality

end TopComb.CechBorel
