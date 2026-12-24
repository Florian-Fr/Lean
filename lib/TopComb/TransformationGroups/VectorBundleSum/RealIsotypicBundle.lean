module

public import TopComb.TransformationGroups.VectorBundle.Isotypic
public import TopComb.TransformationGroups.VectorBundleSum.RealIsotypic

/-!
# The isotypic decomposition of real equivariant vector bundles

Let the compact group `G` act trivially on `X`, let `E` be a `G`-vector bundle over `X` with the
scalars `𝕜 = ℝ` or `ℂ`, and let `V` be an irreducible representation of `G` with endomorphism
algebra `D(V) = Hom_G(V, V)`.

* `EquivariantVectorBundle.balancedPart`: the `G`-vector bundle `Hom_G(V, E) ⊗_{D(V)} V` with the
  fibres `Hom_G(V, E_x) ⊗_{D(V)} V`.
* `EquivariantVectorBundle.isOpenQuotientMap_balancedProj`: its total space carries the quotient
  topology of `Hom_G(V, E) ⊗ V`.
* `EquivariantVectorBundle.balancedHomeomorph`, `EquivariantVectorBundle.balancedIso`: for a
  skeleton `V_j` of the irreducible representations of `G`, evaluation is an isomorphism
  `⨁_j Hom_G(V_j, E) ⊗_{D(V_j)} V_j ≅ E` of `G`-vector bundles
  (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, I.(9.6)).
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function Representation TauCeti
open scoped TensorProduct

namespace TopComb

universe u v v' w t

open LinearBundle

namespace EquivariantVectorBundle

/-! ### The bundle `Hom_G(V, E) ⊗_{D(V)} V` -/

section Balanced

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)
  (hX : ∀ (g : G) (x : X), g • x = x) {V : Type v'} [AddCommGroup V] [Module 𝕜 V]
  [FiniteDimensional 𝕜 V] (σ : Representation 𝕜 G V) (hσ : σ.IsIrreducible)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem finiteDimensional_balancedTensor {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    [FiniteDimensional 𝕜 W] (ρ : Representation 𝕜 G W) :
    FiniteDimensional 𝕜 (BalancedTensor σ ρ) :=
  haveI := finiteDimensional_intertwiningMap σ ρ
  .of_surjective (balancedMk σ ρ) (surjective_balancedMk σ ρ)

/-- The composition `f ↦ f ∘ d` of `Hom_G(V, E)` with an endomorphism `d` of `V`: the right action
of `D(V)` on the bundle `Hom_G(V, E)`. -/
def homBundleComp (d : IntertwiningMap σ σ) (e : (E.homBundle hX σ).Total) :
    (E.homBundle hX σ).Total :=
  ⟨e.proj, (show IntertwiningMap σ (E.trivialRep hX e.proj) from e.2).comp d⟩

/-- The right action of `D(V)` on `Hom_G(V, E)` is continuous. -/
theorem continuous_homBundleComp (d : IntertwiningMap σ σ) :
    Continuous (E.homBundleComp hX σ d) :=
  continuous_homBundle_iff.2 ⟨(E.homBundle hX σ).continuous_proj, fun v =>
    E.continuous_homBundleEval hX σ (d v)⟩

/-- The vector bundle underlying `Hom_G(V, E) ⊗_{D(V)} V`: the topology is the coarsest one for
which the projection and evaluation `Hom_G(V, E) ⊗_{D(V)} V → E` are continuous. -/
def balancedVectorBundle : TopVectorBundle.{u, max v v', w} 𝕜 X :=
  haveI := fun x => finiteDimensional_balancedTensor σ (E.trivialRep hX x)
  TopVectorBundle.ofProbes (fun _ : Unit => E.toTopVectorBundle)
    (A := fun x => BalancedTensor σ (E.trivialRep hX x))
    (fun _ x => balancedEval σ (E.trivialRep hX x))
    (fun x _ h => (injective_iff_map_eq_zero _).1
      (injective_balancedEval (E.trivialRep hX x) hσ) _ (h ())) fun x => by
      obtain ⟨c, hx, hc⟩ := E.exists_equivariant_localFrame hX x
      exact ⟨c.base, c.isOpen_base, hx, fun _ => c, fun _ => subset_rfl, fun y hy =>
        ⟨balancedCongr σ (c.equivAt hy) (hc y hy), fun _ a =>
          (balancedEval_balancedCongr σ (c.equivAt hy) (hc y hy) a).symm⟩⟩

/-- Evaluation `Hom_G(V, E) ⊗_{D(V)} V → E`. -/
def balancedTotalEval (e : (E.balancedVectorBundle hX σ hσ).Total) : E.Total :=
  ⟨e.proj, balancedEval σ (E.trivialRep hX e.proj) e.2⟩

variable {E hX σ hσ} in
/-- A map to `Hom_G(V, E) ⊗_{D(V)} V` is continuous if and only if its projection to `X` and its
composition with evaluation are continuous. -/
theorem continuous_balanced_iff {Z : Type*} [TopologicalSpace Z]
    {T : Z → (E.balancedVectorBundle hX σ hσ).Total} :
    Continuous T ↔ Continuous (fun z => (T z).proj) ∧
      Continuous fun z => E.balancedTotalEval hX σ hσ (T z) :=
  (TopVectorBundle.continuous_probeTopology_iff (fun _ : Unit => E.toTopVectorBundle)
    (A := fun x => BalancedTensor σ (E.trivialRep hX x))
    fun _ x => balancedEval σ (E.trivialRep hX x)).trans
      (and_congr Iff.rfl ⟨fun h => h (), fun h _ => h⟩)

theorem continuous_balancedTotalEval : Continuous (E.balancedTotalEval hX σ hσ) :=
  (continuous_balanced_iff.1 continuous_id).2

/-- The action of `G` on `Hom_G(V, E) ⊗_{D(V)} V`: `g (f ⊗ v) = f ⊗ g v`. -/
abbrev balancedAction : MulAction G (E.balancedVectorBundle hX σ hσ).Total where
  smul g e := ⟨e.proj, balancedRep σ (E.trivialRep hX e.proj) g e.2⟩
  one_smul e := congrArg (TotalSpace.mk e.proj)
    (LinearMap.congr_fun (map_one (balancedRep σ (E.trivialRep hX e.proj))) e.2)
  mul_smul g h e := congrArg (TotalSpace.mk e.proj)
    (LinearMap.congr_fun (map_mul (balancedRep σ (E.trivialRep hX e.proj)) g h) e.2)

theorem continuous_balancedAction :
    Continuous fun p : G × (E.balancedVectorBundle hX σ hσ).Total =>
      (⟨p.2.proj, balancedRep σ (E.trivialRep hX p.2.proj) p.1 p.2.2⟩ :
        (E.balancedVectorBundle hX σ hσ).Total) := by
  have hp : Continuous fun p : G × (E.balancedVectorBundle hX σ hσ).Total => p.2.proj :=
    (E.balancedVectorBundle hX σ hσ).continuous_proj.comp continuous_snd
  refine continuous_balanced_iff.2 ⟨hp, ?_⟩
  refine (continuous_fst.smul ((E.continuous_balancedTotalEval hX σ hσ).comp
    continuous_snd)).congr fun p => ?_
  refine (E.mk_trivialRep hX p.2.proj p.1 _).symm.trans ?_
  exact congrArg (TotalSpace.mk p.2.proj)
    (balancedEval_balancedRep σ (E.trivialRep hX p.2.proj) p.1 p.2.2).symm

/-- **The `G`-vector bundle `Hom_G(V, E) ⊗_{D(V)} V`** over the trivial `G`-space `X`, for an
irreducible representation `V` of `G`. -/
def balancedPart : EquivariantVectorBundle.{u, max v v', w, t} 𝕜 G X :=
  letI := E.balancedAction hX σ hσ
  { E.balancedVectorBundle hX σ hσ with
    mulAction := E.balancedAction hX σ hσ
    continuousSMul := ⟨E.continuous_balancedAction hX σ hσ⟩
    linearAt_smul := fun g x => by
      rw [hX g x]
      exact ⟨balancedRep σ (E.trivialRep hX x) g, fun _ => rfl⟩ }

theorem balancedPart_smul_mk (g : G) (x : X) (a : BalancedTensor σ (E.trivialRep hX x)) :
    (g • ⟨x, a⟩ : (E.balancedPart hX σ hσ).Total) = ⟨x, balancedRep σ (E.trivialRep hX x) g a⟩ :=
  rfl

/-! ### The projection from `Hom_G(V, E) ⊗ V` -/

/-- The projection `Hom_G(V, E) ⊗ V → Hom_G(V, E) ⊗_{D(V)} V`. -/
def balancedProj (e : ((E.homBundle hX σ).tensor V).Total) :
    (E.balancedVectorBundle hX σ hσ).Total :=
  ⟨e.proj, balancedMk σ (E.trivialRep hX e.proj) e.2⟩

theorem continuous_balancedProj : Continuous (E.balancedProj hX σ hσ) :=
  continuous_balanced_iff.2 ⟨((E.homBundle hX σ).tensor V).continuous_proj,
    E.continuous_tensorEval hX σ⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [FiniteDimensional 𝕜 V] in
theorem intertwiningEval_tensorForm_congr_symm {W W' : Type*} [AddCommGroup W] [Module 𝕜 W]
    [AddCommGroup W'] [Module 𝕜 W'] {ρ : Representation 𝕜 G W} {ρ' : Representation 𝕜 G W'}
    (e : W ≃ₗ[𝕜] W') (he : ∀ g w, e (ρ g w) = ρ' g (e w)) (ℓ : Module.Dual 𝕜 V) (v : V)
    (t : IntertwiningMap σ ρ' ⊗[𝕜] V) :
    intertwiningEval σ ρ v (TopVectorBundle.tensorForm ℓ
      ((TensorProduct.congr (intertwiningCongr σ e he) (.refl 𝕜 V)).symm t)) =
        e.symm (intertwiningEval σ ρ' v (TopVectorBundle.tensorForm ℓ t)) := by
  have h : intertwiningEval σ ρ v ∘ₗ TopVectorBundle.tensorForm ℓ ∘ₗ
      (TensorProduct.congr (intertwiningCongr σ e he) (.refl 𝕜 V)).symm.toLinearMap =
        e.symm.toLinearMap ∘ₗ intertwiningEval σ ρ' v ∘ₗ TopVectorBundle.tensorForm ℓ :=
    TensorProduct.ext' fun f w => by
      change intertwiningEval σ ρ v (TopVectorBundle.tensorForm ℓ
        ((intertwiningCongr σ e he).symm f ⊗ₜ w)) =
          e.symm (intertwiningEval σ ρ' v (TopVectorBundle.tensorForm ℓ (f ⊗ₜ w)))
      rw [TopVectorBundle.tensorForm_tmul, TopVectorBundle.tensorForm_tmul, map_smul, map_smul,
        map_smul]
      rfl
  exact LinearMap.congr_fun h t

/-- **The bundle `Hom_G(V, E) ⊗_{D(V)} V` carries the quotient topology**: the projection
`Hom_G(V, E) ⊗ V → Hom_G(V, E) ⊗_{D(V)} V` is surjective, continuous and open. -/
theorem isOpenQuotientMap_balancedProj : IsOpenQuotientMap (E.balancedProj hX σ hσ) := by
  refine ⟨fun e => ?_, E.continuous_balancedProj hX σ hσ, .of_nhds_le fun e₀ => ?_⟩
  · obtain ⟨t, ht⟩ := surjective_balancedMk σ (E.trivialRep hX e.proj) e.2
    exact ⟨⟨e.proj, t⟩, congrArg (TotalSpace.mk e.proj) ht⟩
  obtain ⟨x, t₀⟩ := e₀
  obtain ⟨c, hx, hc⟩ := E.exists_equivariant_localFrame hX x
  let ρ := E.trivialRep hX x
  let κT := fun (y : X) (hy : y ∈ c.base) =>
    TensorProduct.congr (intertwiningCongr σ (c.equivAt hy) (hc y hy)) (.refl 𝕜 V)
  let κB := fun (y : X) (hy : y ∈ c.base) => balancedCongr σ (c.equivAt hy) (hc y hy)
  have hκ : ∀ y hy t, κB y hy (balancedMk σ (E.trivialRep hX y) t) =
      balancedMk σ ρ (κT y hy t) := fun y hy t => by
    have h : (κB y hy).toLinearMap ∘ₗ balancedMk σ (E.trivialRep hX y) =
        balancedMk σ ρ ∘ₗ (κT y hy).toLinearMap := TensorProduct.ext' fun _ _ => rfl
    exact LinearMap.congr_fun h t
  obtain ⟨r, hr⟩ := (balancedMk σ ρ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (surjective_balancedMk σ ρ))
  obtain ⟨l, hl⟩ := (balancedEval σ ρ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (injective_balancedEval ρ hσ))
  have : FiniteDimensional 𝕜 (IntertwiningMap σ ρ) := finiteDimensional_intertwiningMap σ ρ
  -- the local section through the given point
  let Z : Set (E.balancedVectorBundle hX σ hσ).Total := {e | e.proj ∈ c.base}
  let t₁ : IntertwiningMap σ ρ ⊗[𝕜] V := κT x hx t₀
  let L : E.Fiber x →ₗ[𝕜] IntertwiningMap σ ρ ⊗[𝕜] V := r ∘ₗ l
  let a : Z → E.Fiber x := fun z =>
    c.coord z.1.proj (balancedEval σ (E.trivialRep hX z.1.proj) z.1.2)
  have ha : Continuous a := c.continuousOn_coord.comp_continuous
    ((E.continuous_balancedTotalEval hX σ hσ).comp continuous_subtype_val) fun z => z.2
  have hla : ∀ z : Z, l (a z) = κB z.1.proj z.2 z.1.2 := fun z => by
    have h1 : a z = balancedEval σ ρ (κB z.1.proj z.2 z.1.2) :=
      (balancedEval_balancedCongr σ (c.equivAt z.2) (hc _ z.2) z.1.2).symm
    rw [h1]
    exact LinearMap.congr_fun hl _
  let s : Z → IntertwiningMap σ ρ ⊗[𝕜] V := fun z => t₁ + (L (a z) - r (balancedMk σ ρ t₁))
  let S : Z → ((E.homBundle hX σ).tensor V).Total := fun z =>
    ⟨z.1.proj, (κT z.1.proj z.2).symm (s z)⟩
  have hS : Continuous S := by
    have hp : Continuous fun z : Z => z.1.proj :=
      (E.balancedVectorBundle hX σ hσ).continuous_proj.comp continuous_subtype_val
    refine TopVectorBundle.continuous_tensor_iff.2 ⟨hp, fun ℓ =>
      continuous_homBundle_iff.2 ⟨hp, fun v => ?_⟩⟩
    let M : IntertwiningMap σ ρ ⊗[𝕜] V →ₗ[𝕜] E.Fiber x :=
      intertwiningEval σ ρ v ∘ₗ TopVectorBundle.tensorForm ℓ
    have hM : Continuous fun z => M (s z) := by
      have h1 : (fun z => M (s z)) = fun z =>
          M t₁ + ((M ∘ₗ L) (a z) - M (r (balancedMk σ ρ t₁))) := funext fun z => by
        simp [s]
      rw [h1]
      exact continuous_const.add
        (((M ∘ₗ L).continuous_of_finiteDimensional.comp ha).sub continuous_const)
    refine (c.continuousOn_frame.comp_continuous (hp.prodMk hM) fun z =>
      ⟨z.2, mem_univ _⟩).congr fun z => ?_
    refine congrArg (TotalSpace.mk z.1.proj) ?_
    exact (intertwiningEval_tensorForm_congr_symm σ (c.equivAt z.2) (hc _ z.2) ℓ v (s z)).symm
  have hsec : ∀ z, E.balancedProj hX σ hσ (S z) = z := fun z => by
    refine congrArg (TotalSpace.mk z.1.proj) ((κB z.1.proj z.2).injective ?_)
    refine (hκ _ _ _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    have h1 : ∀ b, balancedMk σ ρ (r b) = b := fun b => LinearMap.congr_fun hr b
    change balancedMk σ ρ (t₁ + (r (l (a z)) - r (balancedMk σ ρ t₁))) = _
    rw [map_add, map_sub, h1, h1, hla, add_sub_cancel]
  let z₀ : Z := ⟨E.balancedProj hX σ hσ ⟨x, t₀⟩, hx⟩
  have hz₀ : S z₀ = ⟨x, t₀⟩ := by
    refine congrArg (TotalSpace.mk x) ((LinearEquiv.symm_apply_eq _).2 ?_)
    change t₁ + (r (l (a z₀)) - r (balancedMk σ ρ t₁)) = t₁
    have h1 : l (a z₀) = balancedMk σ ρ t₁ := (hla z₀).trans (hκ x hx t₀)
    rw [h1, sub_self, add_zero]
  have hZ : IsOpen Z :=
    c.isOpen_base.preimage (E.balancedVectorBundle hX σ hσ).continuous_proj
  have h1 : 𝓝 (E.balancedProj hX σ hσ ⟨x, t₀⟩) =
      Filter.map (E.balancedProj hX σ hσ) (Filter.map S (𝓝 z₀)) := by
    rw [Filter.map_map]
    refine (hZ.isOpenEmbedding_subtypeVal.map_nhds_eq z₀).symm.trans ?_
    exact congrArg (Filter.map · _) (funext fun z => (hsec z).symm)
  rw [h1]
  refine Filter.map_mono ?_
  have h2 := hS.tendsto z₀
  rwa [hz₀] at h2

end Balanced

/-! ### The isotypic decomposition -/

section Isotypic

variable {𝕜 : Type} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X) (hX : ∀ (g : G) (x : X), g • x = x)
  {J : Type v'} {models : J → IrrepModel 𝕜 G} (hm : IsIrrepSkeleton models)

include hm in
/-- Locally on `X`, only finitely many of the bundles `Hom_G(V_j, E) ⊗_{D(V_j)} V_j` are
nonzero. -/
theorem isLocallyFinite_balancedPart : IsLocallyFinite fun j =>
    E.balancedPart hX (models j).rep.toRepresentation (models j).isIrreducible := by
  intro x
  obtain ⟨c, hx, hc⟩ := E.exists_equivariant_localFrame hX x
  refine ⟨c.base, c.isOpen_base.mem_nhds hx, (finite_nontrivial_intertwiningMap_rclike hm
    (E.trivialRep hX x)).subset ?_⟩
  rintro j ⟨y, hy, hj⟩
  by_contra h
  have h1 : Subsingleton (IntertwiningMap (models j).rep.toRepresentation (E.trivialRep hX x)) :=
    not_nontrivial_iff_subsingleton.1 h
  have h2 : Subsingleton (IntertwiningMap (models j).rep.toRepresentation (E.trivialRep hX y)) :=
    (intertwiningCongr _ (c.equivAt hy) (hc y hy)).toEquiv.subsingleton
  have h3 : Subsingleton (IntertwiningMap (models j).rep.toRepresentation (E.trivialRep hX y) ⊗[𝕜]
      EuclideanSpace 𝕜 (Fin (models j).dim)) :=
    subsingleton_of_forall_eq 0 fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul f v => rw [Subsingleton.elim f 0, TensorProduct.zero_tmul]
      | add s t hs ht => rw [hs, ht, add_zero]
  have h4 : Subsingleton (BalancedTensor (models j).rep.toRepresentation (E.trivialRep hX y)) :=
    (surjective_balancedMk _ _).subsingleton
  exact not_nontrivial_iff_subsingleton.2 h4 hj

/-- **The isotypic sum** `⨁_j Hom_G(V_j, E) ⊗_{D(V_j)} V_j` of a `G`-vector bundle over a trivial
`G`-space. -/
def balancedBundle : EquivariantVectorBundle.{u, max v v', 0, t} 𝕜 G X :=
  directSum (E.isLocallyFinite_balancedPart hX hm)

variable [DecidableEq J]

/-- The evaluation map `⨁_j Hom_G(V_j, E) ⊗_{D(V_j)} V_j → E`. -/
def balancedTotal (e : (E.balancedBundle hX hm).Total) : E.Total :=
  ⟨e.proj, balancedSum (fun j => (models j).rep.toRepresentation) (E.trivialRep hX e.proj) e.2⟩

theorem balancedTotal_mk (x : X) (a : Π₀ j,
    BalancedTensor (models j).rep.toRepresentation (E.trivialRep hX x)) :
    E.balancedTotal hX hm ⟨x, a⟩ =
      ⟨x, balancedSum (fun j => (models j).rep.toRepresentation) (E.trivialRep hX x) a⟩ :=
  rfl

theorem linearEquivAt_balancedTotal (x : X) :
    LinearEquivAt 𝕜 (E.balancedTotal hX hm) x x :=
  ⟨.ofBijective _ (bijective_balancedSum hm (E.trivialRep hX x) (E.continuous_trivialRep hX x)),
    fun _ => rfl⟩

theorem continuous_balancedTotal : Continuous (E.balancedTotal hX hm) := by
  have hF := E.isLocallyFinite_balancedPart hX hm
  refine continuous_iff_continuousAt.2 fun e₀ => ?_
  obtain ⟨U, hU, hfin⟩ := hF e₀.proj
  let s := hfin.toFinset
  let Z : Set (E.balancedBundle hX hm).Total := {e | e.proj ∈ U}
  have hZ : Z ∈ 𝓝 e₀ := (E.balancedBundle hX hm).continuous_proj.continuousAt hU
  refine ContinuousOn.continuousAt ?_ hZ
  rw [continuousOn_iff_continuous_domRestrict]
  refine (E.toTopVectorBundle.continuous_sum (Z := Z) s (r := fun e => (e : _).1.proj)
    ((E.balancedBundle hX hm).continuous_proj.comp continuous_subtype_val)
    (fun _ _ => (1 : 𝕜)) (fun _ _ => continuous_const)
    (fun j e => balancedEval (models j).rep.toRepresentation (E.trivialRep hX e.1.proj)
      ((show Π₀ j, BalancedTensor (models j).rep.toRepresentation (E.trivialRep hX e.1.proj)
        from e.1.2) j))
    fun j _ => (E.continuous_balancedTotalEval hX _ (models j).isIrreducible).comp
      ((TopVectorBundle.continuous_directSumProj (hF := hF) j).comp
        continuous_subtype_val)).congr fun e => ?_
  refine congrArg (TotalSpace.mk e.1.proj) ?_
  refine Eq.trans (Finset.sum_congr rfl fun j _ => one_smul 𝕜 _)
    (balancedSum_eq_sum (fun j => (models j).rep.toRepresentation) (E.trivialRep hX e.1.proj)
      e.1.2 s fun j hj => ?_).symm
  have h : ¬ Nontrivial ((E.balancedPart hX (models j).rep.toRepresentation
      (models j).isIrreducible).Fiber e.1.proj) := fun h =>
    hj (hfin.mem_toFinset.2 ⟨e.1.proj, e.2, h⟩)
  exact (not_nontrivial_iff_subsingleton.1 h).elim _ _

theorem balancedTotal_smul (g : G) (e : (E.balancedBundle hX hm).Total) :
    E.balancedTotal hX hm (g • e) = g • E.balancedTotal hX hm e := by
  have hF := E.isLocallyFinite_balancedPart hX hm
  obtain ⟨x, a⟩ := e
  let a' : Π₀ j, BalancedTensor (models j).rep.toRepresentation (E.trivialRep hX x) := a
  let b := DFinsupp.mapRange.linearMap
    (fun j => balancedRep (models j).rep.toRepresentation (E.trivialRep hX x) g) a'
  have h1 : (g • ⟨x, a⟩ : (E.balancedBundle hX hm).Total) = ⟨x, b⟩ :=
    TopVectorBundle.directSum_ext (hF := hF) (hX g x) fun j =>
      (directSumProj_smul hF g ⟨x, a⟩ j).trans rfl
  rw [h1, balancedTotal_mk]
  exact (congrArg (TotalSpace.mk x) (balancedSum_mapRange
    (fun j => (models j).rep.toRepresentation) (E.trivialRep hX x) g a')).trans
      (E.mk_trivialRep hX x g _)

/-- **The isotypic decomposition as a morphism**: evaluation is a morphism of `G`-vector
bundles. -/
def balancedHom : Hom (E.balancedBundle hX hm) E :=
  .ofLinearAt (E.balancedTotal hX hm) (E.continuous_balancedTotal hX hm)
    (fun x => (E.linearEquivAt_balancedTotal hX hm x).linearAt) (E.balancedTotal_smul hX hm)

theorem bijective_balancedHom (x : X) : Bijective ((E.balancedHom hX hm).app x) := by
  obtain ⟨L, hL⟩ := E.linearEquivAt_balancedTotal hX hm x
  have h : (E.balancedHom hX hm).app x = L := by
    ext v
    exact TotalSpace.mk_injective (F := Unit) x
      ((Hom.total_ofLinearAt (E.balancedTotal hX hm) _ _ _ ⟨x, v⟩).trans (hL v))
  rw [h]
  exact L.bijective

/-- **The isotypic decomposition** `⨁_j Hom_G(V_j, E) ⊗_{D(V_j)} V_j ≅ E` of a `G`-vector bundle
over a trivial `G`-space with the scalars `ℝ` or `ℂ`, as a homeomorphism of total spaces. It is
given by evaluation, commutes with the action (`balancedTotal_smul`) and is a linear isomorphism on
each fibre (`linearEquivAt_balancedTotal`). -/
def balancedHomeomorph : (E.balancedBundle hX hm).Total ≃ₜ E.Total :=
  (E.balancedHom hX hm).toHom.totalHomeomorph (E.bijective_balancedHom hX hm)

@[simp]
theorem balancedHomeomorph_apply (e : (E.balancedBundle hX hm).Total) :
    E.balancedHomeomorph hX hm e = E.balancedTotal hX hm e :=
  Hom.total_ofLinearAt (E.balancedTotal hX hm) _ _ _ e

end Isotypic

section BalancedIso

variable {𝕜 : Type} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (E : EquivariantVectorBundle.{u, max v v', 0, t} 𝕜 G X) (hX : ∀ (g : G) (x : X), g • x = x)
  {J : Type v'} [DecidableEq J] {models : J → IrrepModel 𝕜 G} (hm : IsIrrepSkeleton models)

/-- **The isotypic decomposition** `⨁_j Hom_G(V_j, E) ⊗_{D(V_j)} V_j ≅ E` as an isomorphism in the
category of `G`-vector bundles over `X`; here the fibres of `E` lie in a universe which contains the
index set. -/
def balancedIso : balancedBundle.{u, max v v', v'} E hX hm ≅ E :=
  isoMk (E.balancedTotal hX hm) (E.continuous_balancedTotal hX hm)
    (E.linearEquivAt_balancedTotal hX hm) (E.balancedTotal_smul hX hm)

end BalancedIso

end EquivariantVectorBundle

end TopComb
