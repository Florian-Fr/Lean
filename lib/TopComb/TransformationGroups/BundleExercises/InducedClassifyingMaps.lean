module

public import TopComb.TransformationGroups.BundleExercises.StructureExtension

/-!
# Maps of classifying spaces induced by homomorphisms

Let `ρ : G → G'` be a continuous homomorphism, `E → B` a `(Γ, G)`-bundle and `E' → B'` a
`(Γ, G')`-bundle. The predicate `CoversAlong ρ p p' f` says that the `Γ`-map `f : B → B'` is covered
by a `Γ`-map `E → E'` which is equivariant along `ρ`; equivalently (`coversAlong_iff`), `f` is
covered by a bundle map from the extension `G' ×_G E` of the structure group. For universal bundles
these are the maps `B(ρ) : B(Γ, G) → B(Γ, G')` of (8.22), Exercise 11, in Chapter I of T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987):

* `IsTwistedBundle.IsUniversal.exists_coversAlong`: they exist;
* `IsTwistedBundle.IsUniversal.coversAlong_homotopic`: they are unique up to `Γ`-homotopy;
* `CoversAlong.comp`: `B(σ) B(ρ)` is a map `B(σ ρ)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function TauCeti

namespace TopComb

open TwistedBundle

variable {Γ G G' : Type*} [Group Γ] [Group G] [Group G']

section Defs

variable {E B E' B' E'' B'' : Type*} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace E'] [TopologicalSpace B'] [TopologicalSpace E''] [TopologicalSpace B'']
  [MulAction G E] [MulAction Γ E] [MulAction Γ B] [MulAction G' E'] [MulAction Γ E']
  [MulAction Γ B']

/-- The `Γ`-map `f : B → B'` is covered by a map `E → E'` of total spaces which commutes with `Γ`
and is equivariant along `ρ : G → G'`. If `E → B` and `E' → B'` are universal bundles, then `f` is a
map `B(ρ) : B(Γ, G) → B(Γ, G')` (tom Dieck, *Transformation Groups*, (8.22), Exercise 11). -/
def CoversAlong (ρ : G →* G') (p : E → B) (p' : E' → B') (f : EquivariantMap Γ B B') : Prop :=
  ∃ F : C(E, E'), (∀ (g : G) x, F (g • x) = ρ g • F x) ∧ (∀ (γ : Γ) x, F (γ • x) = γ • F x) ∧
    ∀ x, p' (F x) = f (p x)

/-- The identity map is covered along the identity of the structure group. -/
theorem CoversAlong.id (p : E → B) :
    CoversAlong (MonoidHom.id G) p p (EquivariantMap.id Γ B) :=
  ⟨.id E, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- **Composition**: if `f` is covered along `ρ` and `f'` along `σ`, then `f' ∘ f` is covered along
`σ ∘ ρ`; for universal bundles, `B(σ) B(ρ)` is a map `B(σ ρ)`. -/
theorem CoversAlong.comp {G'' : Type*} [Group G''] [MulAction G'' E''] [MulAction Γ E'']
    [MulAction Γ B''] {ρ : G →* G'} {σ : G' →* G''} {p : E → B} {p' : E' → B'} {p'' : E'' → B''}
    {f : EquivariantMap Γ B B'} {f' : EquivariantMap Γ B' B''} (hf' : CoversAlong σ p' p'' f')
    (hf : CoversAlong ρ p p' f) : CoversAlong (σ.comp ρ) p p'' (f'.comp f) := by
  obtain ⟨F, h1, h2, h3⟩ := hf
  obtain ⟨F', h1', h2', h3'⟩ := hf'
  exact ⟨F'.comp F, fun g x => (congrArg F' (h1 g x)).trans (h1' _ _),
    fun γ x => (congrArg F' (h2 γ x)).trans (h2' _ _),
    fun x => (h3' (F x)).trans (congrArg f' (h3 x))⟩

end Defs

variable [TopologicalSpace Γ] [TopologicalSpace G] [TopologicalSpace G']
  {E B E' B' : Type*} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace E'] [TopologicalSpace B']
  [MulAction G E] [MulAction Γ E] [MulAction Γ B] [MulAction G' E'] [MulAction Γ E']
  [MulAction Γ B'] {p : E → B} {p' : E' → B'}

/-- Maps covered along `ρ` are the maps of the bases of the bundle maps from the extension
`G' ×_G E`. -/
theorem coversAlong_iff {ρ : G →* G'}
    (h : IsTwistedBundle (1 : Γ →* MulAut G) p) (h' : IsTwistedBundle (1 : Γ →* MulAut G') p')
    (f : EquivariantMap Γ B B') :
    letI := StructureExtension.actingAction (ρ := ρ) h.twist
    CoversAlong ρ p p' f ↔ ∃ φ : TwistedBundleMap Γ G'
      (StructureExtension.proj (ρ := ρ) h.principal.proj_smul) p', φ.base = f.toContinuousMap := by
  let := StructureExtension.actingAction (ρ := ρ) h.twist
  have := h.continuous_fiber
  have := h'.continuous_fiber
  constructor
  · rintro ⟨F, h1, h2, h3⟩
    refine ⟨⟨⟨StructureExtension.lift (fun a x => a • F x) fun a g x => by rw [h1, mul_smul],
      StructureExtension.isQuotientMap_mk.continuous_iff.2
        (continuous_fst.smul (F.continuous.comp continuous_snd))⟩, f.toContinuousMap, ?_, ?_,
        f.map_smul, ?_⟩, rfl⟩
    · intro b z
      obtain ⟨a, x, rfl⟩ := z.mk_surjective
      exact mul_smul b a (F x)
    · intro γ z
      obtain ⟨a, x, rfl⟩ := z.mk_surjective
      exact (congrArg (a • ·) (h2 γ x)).trans (h'.twist γ a (F x)).symm
    · intro z
      obtain ⟨a, x, rfl⟩ := z.mk_surjective
      exact (h'.principal.proj_smul a (F x)).trans (h3 x)
  · rintro ⟨φ, hφ⟩
    refine ⟨⟨fun x => φ.total (StructureExtension.mk ρ 1 x), φ.total.continuous.comp
      (StructureExtension.continuous_mk continuous_const continuous_id)⟩, fun g x => ?_,
      fun γ x => ?_, fun x => ?_⟩
    · change φ.total (StructureExtension.mk ρ 1 (g • x)) = ρ g • _
      rw [← StructureExtension.mk_mul, one_mul]
      refine Eq.trans (congrArg φ.total ?_) (φ.map_left (ρ g) (StructureExtension.mk ρ 1 x))
      rw [StructureExtension.smul_mk, mul_one]
    · exact φ.map_right γ (StructureExtension.mk ρ 1 x)
    · exact (φ.proj (StructureExtension.mk ρ 1 x)).trans (DFunLike.congr_fun hφ (p x))

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G] [IsTopologicalGroup G'] [CompactSpace Γ]
  [T2Space G'] {h : IsTwistedBundle (1 : Γ →* MulAut G) p}
  {h' : IsTwistedBundle (1 : Γ →* MulAut G') p'}

/-- **Existence of `B(ρ)`.** For a numerable `(Γ, G)`-bundle `E → B` and a universal
`(Γ, G')`-bundle `E' → B'`, a continuous homomorphism `ρ : G → G'` gives a `Γ`-map `B → B'` covered
along `ρ`. -/
theorem IsTwistedBundle.IsUniversal.exists_coversAlong (hu : h'.IsUniversal)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {ρ : G →* G'} (hρ : Continuous ρ)
    (hn : h.IsNumerable) : ∃ f : EquivariantMap Γ B B', CoversAlong ρ p p' f := by
  let := StructureExtension.actingAction (ρ := ρ) h.twist
  obtain ⟨k, hk⟩ := isNumerable_structureExtension hΓ hρ h hn
  obtain ⟨φ⟩ := hu.nonempty_bundleMap k hk
  exact ⟨⟨φ.base, φ.map_base⟩, (coversAlong_iff h h' _).2 ⟨φ, rfl⟩⟩

/-- **Uniqueness of `B(ρ)`.** Two `Γ`-maps from the base of a numerable `(Γ, G)`-bundle to the base
of a universal `(Γ, G')`-bundle which are covered along `ρ` are `Γ`-homotopic. -/
theorem IsTwistedBundle.IsUniversal.coversAlong_homotopic (hu : h'.IsUniversal)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {ρ : G →* G'} (hρ : Continuous ρ)
    (hn : h.IsNumerable) {f₀ f₁ : EquivariantMap Γ B B'} (h₀ : CoversAlong ρ p p' f₀)
    (h₁ : CoversAlong ρ p p' f₁) : EquivariantHomotopic f₀ f₁ := by
  let := StructureExtension.actingAction (ρ := ρ) h.twist
  obtain ⟨k, hk⟩ := isNumerable_structureExtension hΓ hρ h hn
  obtain ⟨φ₀, hφ₀⟩ := (coversAlong_iff h h' _).1 h₀
  obtain ⟨φ₁, hφ₁⟩ := (coversAlong_iff h h' _).1 h₁
  have := (hu.homotopic k φ₀ φ₁).base
  have e₀ : (⟨φ₀.base, φ₀.map_base⟩ : EquivariantMap Γ B B') = f₀ :=
    EquivariantMap.ext fun x => DFunLike.congr_fun hφ₀ x
  have e₁ : (⟨φ₁.base, φ₁.map_base⟩ : EquivariantMap Γ B B') = f₁ :=
    EquivariantMap.ext fun x => DFunLike.congr_fun hφ₁ x
  rwa [e₀, e₁] at this

end TopComb
