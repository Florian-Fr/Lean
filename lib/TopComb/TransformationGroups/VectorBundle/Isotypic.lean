module

public import TopComb.TransformationGroups.VectorBundle.Averaging
public import TopComb.TransformationGroups.VectorBundle.IsotypicSum
public import TopComb.TransformationGroups.VectorBundle.Probes

/-!
# The isotypic decomposition of equivariant vector bundles

Let the compact group `G` act trivially on `X`, and let `E` be a `G`-vector bundle over `X`. The
fibres of `E` are representations of `G` (`EquivariantVectorBundle.trivialRep`), and `E` is locally
isomorphic to a product `X × E_x` as a `G`-vector bundle
(`EquivariantVectorBundle.exists_equivariant_localFrame`). For a finite-dimensional representation
`V` of `G` this gives

* the vector bundle `Hom_G(V, E)` over `X` with fibres `Hom_G(V, E_x)`
  (`EquivariantVectorBundle.homBundle`);
* the `G`-vector bundle `F ⊗ V`, for a vector bundle `F` over `X`
  (`EquivariantVectorBundle.tensorRep`);
* the direct sum of a locally finite family of `G`-vector bundles
  (`EquivariantVectorBundle.directSum`; here the action on `X` is arbitrary).

If `E` is complex and `V_j` is a skeleton of the irreducible representations of `G`, evaluation is
an isomorphism `⨁_j Hom_G(V_j, E) ⊗ V_j ≅ E` of `G`-vector bundles
(`EquivariantVectorBundle.isotypicHomeomorph`, `EquivariantVectorBundle.isotypicIso`;
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, I.(9.5)).
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function Representation TauCeti
open scoped TensorProduct

namespace TopComb

universe u v v' v'' w t

open LinearBundle

namespace EquivariantVectorBundle

/-! ### Direct sums -/

section DirectSum

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {J : Type v'} (F : J → EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)

/-- A family of equivariant vector bundles is locally finite if each point has a neighbourhood over
which all but finitely many of the bundles are zero. -/
abbrev IsLocallyFinite : Prop :=
  TopVectorBundle.IsLocallyFinite fun j => (F j).toTopVectorBundle

variable {F} (hF : IsLocallyFinite F)

/-- The action on the direct sum: `G` acts on each summand. -/
def directSumSMul (g : G) (e : (TopVectorBundle.directSum hF).Total) :
    (TopVectorBundle.directSum hF).Total :=
  ⟨g • e.proj, DFinsupp.mapRange.linearMap
    (fun j => ((F j).linearAt_smul g e.proj).choose) (e.2 : Π₀ j, (F j).Fiber e.proj)⟩

omit [ContinuousSMul G X] in
theorem directSumProj_smul (g : G) (e : (TopVectorBundle.directSum hF).Total) (j : J) :
    TopVectorBundle.directSumProj hF j (directSumSMul hF g e) =
      (g • TopVectorBundle.directSumProj hF j e : (F j).Total) :=
  (((F j).linearAt_smul g e.proj).choose_spec _).symm

/-- The action of `G` on the direct sum. -/
abbrev directSumAction : MulAction G (TopVectorBundle.directSum hF).Total where
  smul := directSumSMul hF
  one_smul e := TopVectorBundle.directSum_ext (one_smul G e.proj) fun j =>
    (directSumProj_smul hF 1 e j).trans (one_smul G _)
  mul_smul g h e := TopVectorBundle.directSum_ext (mul_smul g h e.proj) fun j => by
    refine (directSumProj_smul hF (g * h) e j).trans ((mul_smul g h _).trans ?_)
    refine Eq.trans ?_ (directSumProj_smul hF g (directSumSMul hF h e) j).symm
    exact congrArg (g • ·) (directSumProj_smul hF h e j).symm

/-- **The direct sum** (Whitney sum) of a locally finite family of equivariant vector bundles. -/
def directSum : EquivariantVectorBundle.{u, max v v', w, t} 𝕜 G X :=
  letI := directSumAction hF
  { TopVectorBundle.directSum hF with
    mulAction := directSumAction hF
    continuousSMul := ⟨by
      refine TopVectorBundle.continuous_directSum_iff.2 ⟨?_, fun j => ?_⟩
      · exact continuous_fst.smul
          ((TopVectorBundle.directSum hF).continuous_proj.comp continuous_snd)
      · exact (continuous_fst.smul ((TopVectorBundle.continuous_directSumProj j).comp
          continuous_snd)).congr fun p => (directSumProj_smul hF p.1 p.2 j).symm⟩
    linearAt_smul := fun g x => ⟨DFinsupp.mapRange.linearMap
      fun j => ((F j).linearAt_smul g x).choose, fun _ => rfl⟩ }

end DirectSum

/-! ### Tensor products with representations -/

section TensorRep

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (hX : ∀ (g : G) (x : X), g • x = x) (F : TopVectorBundle.{u, v, w} 𝕜 X) {V : Type v'}
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] (σ : Representation 𝕜 G V)
  (hσ : ∀ (ℓ : Module.Dual 𝕜 V) (v : V), Continuous fun g => ℓ (σ g v))

omit [CompleteSpace 𝕜] [TopologicalSpace G] [MulAction G X] [FiniteDimensional 𝕜 V] in
theorem tensorForm_lTensor {M K : Type*} [AddCommGroup M] [Module 𝕜 M] [Fintype K]
    [DecidableEq K] (b : Module.Basis K 𝕜 V) (ℓ : Module.Dual 𝕜 V) (g : G) (t : M ⊗[𝕜] V) :
    TopVectorBundle.tensorForm ℓ (LinearMap.lTensor M (σ g) t) =
      ∑ k, ℓ (σ g (b k)) • TopVectorBundle.tensorForm (b.coord k) t := by
  conv_lhs => rw [← TopVectorBundle.sum_tensorForm b t]
  simp

/-- The action of `G` on `F ⊗ V`: `G` acts on the factor `V`. -/
abbrev tensorAction : MulAction G (F.tensor V).Total where
  smul g e := ⟨e.proj, LinearMap.lTensor _ (σ g) e.2⟩
  one_smul e := by
    change (⟨e.proj, LinearMap.lTensor _ (σ 1) e.2⟩ : (F.tensor V).Total) = e
    rw [map_one]
    exact congrArg (TotalSpace.mk e.proj) (LinearMap.congr_fun (LinearMap.lTensor_id _ _) e.2)
  mul_smul g h e := by
    change (⟨e.proj, LinearMap.lTensor _ (σ (g * h)) e.2⟩ : (F.tensor V).Total) = _
    rw [map_mul]
    exact congrArg (TotalSpace.mk e.proj) (LinearMap.lTensor_comp_apply _ _ _ e.2)

include hσ in
omit [MulAction G X] in
theorem continuous_tensorAction : Continuous fun p : G × (F.tensor V).Total =>
    (⟨p.2.proj, LinearMap.lTensor _ (σ p.1) p.2.2⟩ : (F.tensor V).Total) := by
  classical
  have hπ : Continuous fun p : G × (F.tensor V).Total => p.2.proj :=
    (F.tensor V).continuous_proj.comp continuous_snd
  refine TopVectorBundle.continuous_tensor_iff.2 ⟨hπ, fun ℓ => ?_⟩
  let b := Module.finBasis 𝕜 V
  refine (F.continuous_sum (Z := G × (F.tensor V).Total) Finset.univ
    (r := fun p => p.2.proj) hπ
    (fun k p => ℓ (σ p.1 (b k))) (fun k _ => (hσ ℓ (b k)).comp continuous_fst)
    (fun k p => TopVectorBundle.tensorForm (b.coord k) p.2.2) fun k _ =>
      (TopVectorBundle.continuous_tensorProbe (b.coord k)).comp continuous_snd).congr
    fun p => ?_
  exact congrArg (TotalSpace.mk p.2.proj) (tensorForm_lTensor σ b ℓ p.1 p.2.2).symm

/-- **The `G`-vector bundle `F ⊗ V`** over the trivial `G`-space `X`, for a vector bundle `F` over
`X` and a continuous representation `V` of `G`. -/
def tensorRep : EquivariantVectorBundle.{u, max v v', w, t} 𝕜 G X :=
  letI := tensorAction F σ
  { F.tensor V with
    mulAction := tensorAction F σ
    continuousSMul := ⟨continuous_tensorAction F σ hσ⟩
    linearAt_smul := fun g x => by
      rw [hX g x]
      exact ⟨LinearMap.lTensor _ (σ g), fun _ => rfl⟩ }

theorem tensorRep_smul_mk (g : G) (x : X) (a : F.Fiber x ⊗[𝕜] V) :
    (g • ⟨x, a⟩ : (tensorRep hX F σ hσ).Total) = ⟨x, LinearMap.lTensor _ (σ g) a⟩ :=
  rfl

end TensorRep

/-! ### Bundles over trivial `G`-spaces -/

section Trivial

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X]
  (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) (hX : ∀ (g : G) (x : X), g • x = x)

/-- The representation of `G` on the fibre `E_x` for the trivial action on `X`. -/
def trivialRep (x : X) : Representation 𝕜 G (E.Fiber x) :=
  E.fiberRep (.id G) x fun g => hX g x

theorem mk_trivialRep (x : X) (g : G) (v : E.Fiber x) :
    (⟨x, E.trivialRep hX x g v⟩ : E.Total) = g • ⟨x, v⟩ :=
  E.mk_fiberRep _ x _ g v

theorem continuous_trivialRep (x : X) (ℓ : Module.Dual 𝕜 (E.Fiber x)) (v : E.Fiber x) :
    Continuous fun g => ℓ (E.trivialRep hX x g v) :=
  ℓ.continuous_of_finiteDimensional.comp
    ((E.continuous_fiberRep continuous_id x _).comp (continuous_id.prodMk continuous_const))

variable [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X]

/-- Over a trivial `G`-space, `E` is locally isomorphic to `X × E_x` as a `G`-vector bundle. -/
theorem exists_equivariant_localFrame (x : X) :
    ∃ c : LocalFrame 𝕜 E.Fiber (E.Fiber x), x ∈ c.base ∧ ∀ y ∈ c.base, ∀ g v,
      c.coord y (E.trivialRep hX y g v) = E.trivialRep hX x g (c.coord y v) := by
  obtain ⟨V, hV, hxV, -, T, hT, hlin, hTe⟩ :=
    E.exists_equivariant_retraction (.id G) continuous_id x fun g => hX g x
  obtain ⟨c, rfl, hc⟩ := TopVectorBundle.exists_localFrame_of_linearEquivAt hV hT hlin
  refine ⟨c, hxV, fun y hy g v => TotalSpace.mk_injective (F := Unit) x ?_⟩
  rw [← hc y hy, mk_trivialRep, mk_trivialRep, ← hc y hy]
  exact hTe g ⟨y, v⟩ hy

variable {V : Type v'} [AddCommGroup V] [Module 𝕜 V]

/-- Composition with an equivariant isomorphism, `Hom_G(V, W) ≅ Hom_G(V, W')`. -/
def intertwiningCongr (σ : Representation 𝕜 G V) {W W' : Type*} [AddCommGroup W] [Module 𝕜 W]
    [AddCommGroup W'] [Module 𝕜 W'] {ρ : Representation 𝕜 G W} {ρ' : Representation 𝕜 G W'}
    (e : W ≃ₗ[𝕜] W') (he : ∀ g w, e (ρ g w) = ρ' g (e w)) :
    IntertwiningMap σ ρ ≃ₗ[𝕜] IntertwiningMap σ ρ' where
  toFun f := (e.toLinearMap ∘ₗ f.toLinearMap).intertwiningMap_of_isIntertwiningMap σ ρ'
    fun g v => by
      change e (f (σ g v)) = ρ' g (e (f v))
      rw [f.isIntertwining, he]
  invFun f := (e.symm.toLinearMap ∘ₗ f.toLinearMap).intertwiningMap_of_isIntertwiningMap σ ρ
    fun g v => by
      change e.symm (f (σ g v)) = ρ g (e.symm (f v))
      rw [f.isIntertwining, LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  map_add' f f' := IntertwiningMap.ext (LinearMap.ext fun v => map_add e (f v) (f' v))
  map_smul' a f := IntertwiningMap.ext (LinearMap.ext fun v => _root_.map_smul e a (f v))
  left_inv f := IntertwiningMap.ext (LinearMap.ext fun v => e.symm_apply_apply (f v))
  right_inv f := IntertwiningMap.ext (LinearMap.ext fun v => e.apply_symm_apply (f v))

/-- Evaluation at a vector. -/
def intertwiningEval (σ : Representation 𝕜 G V) {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    (ρ : Representation 𝕜 G W) (v : V) : IntertwiningMap σ ρ →ₗ[𝕜] W where
  toFun f := f v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem sum_intertwiningEval {K : Type*} [Fintype K] [DecidableEq K] (σ : Representation 𝕜 G V)
    {W : Type*} [AddCommGroup W] [Module 𝕜 W] (ρ : Representation 𝕜 G W) (b : Module.Basis K 𝕜 V)
    (t : IntertwiningMap σ ρ ⊗[𝕜] V) :
    ∑ k, (1 : 𝕜) • intertwiningEval σ ρ (b k) (TopVectorBundle.tensorForm (b.coord k) t) =
      homEval σ ρ t := by
  conv_rhs => rw [← TopVectorBundle.sum_tensorForm b t, map_sum]
  exact Finset.sum_congr rfl fun k _ => one_smul 𝕜 _

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem finiteDimensional_intertwiningMap [FiniteDimensional 𝕜 V] (σ : Representation 𝕜 G V)
    {W : Type*} [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W]
    (ρ : Representation 𝕜 G W) : FiniteDimensional 𝕜 (IntertwiningMap σ ρ) :=
  .of_injective (⟨⟨fun f => f.toLinearMap, fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    IntertwiningMap σ ρ →ₗ[𝕜] V →ₗ[𝕜] W) (IntertwiningMap.toLinearMap_injective σ ρ)

variable [FiniteDimensional 𝕜 V] (σ : Representation 𝕜 G V)

/-- **The vector bundle `Hom_G(V, E)`** over the trivial `G`-space `X`: its fibre over `x` is
`Hom_G(V, E_x)`, and the topology is the coarsest one for which the projection and the evaluations
`f ↦ f v`, `v ∈ V`, are continuous. -/
def homBundle : TopVectorBundle.{u, max v v', w} 𝕜 X :=
  haveI := fun x => finiteDimensional_intertwiningMap σ (E.trivialRep hX x)
  TopVectorBundle.ofProbes (fun _ : V => E.toTopVectorBundle)
    (A := fun x => IntertwiningMap σ (E.trivialRep hX x))
    (fun v x => intertwiningEval σ (E.trivialRep hX x) v)
    (fun _ _ h => IntertwiningMap.ext (LinearMap.ext h)) fun x => by
      obtain ⟨c, hx, hc⟩ := E.exists_equivariant_localFrame hX x
      exact ⟨c.base, c.isOpen_base, hx, fun _ => c, fun _ => subset_rfl, fun y hy =>
        ⟨intertwiningCongr σ (c.equivAt hy) (hc y hy), fun v f => rfl⟩⟩

/-- Evaluation at `v`, `Hom_G(V, E) → E`. -/
def homBundleEval (v : V) (e : (E.homBundle hX σ).Total) : E.Total :=
  ⟨e.proj, intertwiningEval σ (E.trivialRep hX e.proj) v e.2⟩

theorem homBundleEval_mk (v : V) (x : X) (f : IntertwiningMap σ (E.trivialRep hX x)) :
    E.homBundleEval hX σ v ⟨x, f⟩ = ⟨x, f v⟩ :=
  rfl

variable {E hX σ} in
/-- A map to `Hom_G(V, E)` is continuous if its projection to `X` and its values at the vectors
of `V` are continuous. -/
theorem continuous_homBundle_iff {Z : Type*} [TopologicalSpace Z]
    {T : Z → (E.homBundle hX σ).Total} :
    Continuous T ↔ Continuous (fun z => (T z).proj) ∧
      ∀ v, Continuous fun z => E.homBundleEval hX σ v (T z) :=
  TopVectorBundle.continuous_probeTopology_iff (fun _ : V => E.toTopVectorBundle)
    (A := fun x => IntertwiningMap σ (E.trivialRep hX x))
    fun v x => intertwiningEval σ (E.trivialRep hX x) v

theorem continuous_homBundleEval (v : V) : Continuous (E.homBundleEval hX σ v) :=
  (continuous_homBundle_iff.1 continuous_id).2 v

/-- The evaluation map `Hom_G(V, E) ⊗ V → E`, `f ⊗ v ↦ f v`. -/
def tensorEval (e : ((E.homBundle hX σ).tensor V).Total) : E.Total :=
  ⟨e.proj, homEval σ (E.trivialRep hX e.proj) e.2⟩

theorem tensorEval_mk (x : X) (a : IntertwiningMap σ (E.trivialRep hX x) ⊗[𝕜] V) :
    E.tensorEval hX σ ⟨x, a⟩ = ⟨x, homEval σ (E.trivialRep hX x) a⟩ :=
  rfl

theorem continuous_tensorEval : Continuous (E.tensorEval hX σ) := by
  classical
  let b := Module.finBasis 𝕜 V
  refine (E.toTopVectorBundle.continuous_sum (Z := ((E.homBundle hX σ).tensor V).Total)
    Finset.univ (r := fun e => e.proj) ((E.homBundle hX σ).tensor V).continuous_proj
    (fun _ _ => (1 : 𝕜)) (fun _ _ => continuous_const)
    (fun k e => intertwiningEval σ (E.trivialRep hX e.proj) (b k)
      (TopVectorBundle.tensorForm (b.coord k) e.2))
    fun k _ => (E.continuous_homBundleEval hX σ (b k)).comp
      (TopVectorBundle.continuous_tensorProbe (b.coord k))).congr fun e => ?_
  exact congrArg (TotalSpace.mk e.proj) (sum_intertwiningEval σ (E.trivialRep hX e.proj) b e.2)

end Trivial

/-! ### The isotypic decomposition -/

section Isotypic

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (E : EquivariantVectorBundle.{u, v, 0, t} ℂ G X) (hX : ∀ (g : G) (x : X), g • x = x)

/-- The `G`-vector bundle `Hom_G(V, E) ⊗ V` for an irreducible representation `V`. -/
def isotypicPart (m : IrrepModel ℂ G) : EquivariantVectorBundle.{u, v, 0, t} ℂ G X :=
  tensorRep hX (E.homBundle hX m.rep.toRepresentation) m.rep.toRepresentation fun ℓ v =>
    ℓ.continuous_of_finiteDimensional.comp (continuous_clm_apply.1 m.continuous_rep v)

variable {J : Type v'} {models : J → IrrepModel ℂ G} (hm : IsIrrepSkeleton models)

include hm in
/-- Locally on `X`, only finitely many of the bundles `Hom_G(V_j, E) ⊗ V_j` are nonzero. -/
theorem isLocallyFinite_isotypicPart : IsLocallyFinite fun j => E.isotypicPart hX (models j) := by
  intro x
  obtain ⟨c, hx, hc⟩ := E.exists_equivariant_localFrame hX x
  refine ⟨c.base, c.isOpen_base.mem_nhds hx, (finite_nontrivial_intertwiningMap hm
    (E.trivialRep hX x) (E.continuous_trivialRep hX x)).subset ?_⟩
  rintro j ⟨y, hy, hj⟩
  by_contra h
  have h1 : Subsingleton (IntertwiningMap (models j).rep.toRepresentation (E.trivialRep hX x)) :=
    not_nontrivial_iff_subsingleton.1 h
  have h2 : Subsingleton (IntertwiningMap (models j).rep.toRepresentation (E.trivialRep hX y)) :=
    (intertwiningCongr _ (c.equivAt hy) (hc y hy)).toEquiv.subsingleton
  have h3 : Subsingleton (IntertwiningMap (models j).rep.toRepresentation (E.trivialRep hX y) ⊗[ℂ]
      EuclideanSpace ℂ (Fin (models j).dim)) :=
    subsingleton_of_forall_eq 0 fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul f v => rw [Subsingleton.elim f 0, TensorProduct.zero_tmul]
      | add s t hs ht => rw [hs, ht, add_zero]
  exact not_nontrivial_iff_subsingleton.2 h3 hj

/-- **The isotypic sum** `⨁_j Hom_G(V_j, E) ⊗ V_j` of a complex `G`-vector bundle over a trivial
`G`-space. -/
def isotypicBundle : EquivariantVectorBundle.{u, max v v', 0, t} ℂ G X :=
  directSum (E.isLocallyFinite_isotypicPart hX hm)

variable [DecidableEq J]

/-- The evaluation map `⨁_j Hom_G(V_j, E) ⊗ V_j → E`. -/
def isotypicTotal (e : (E.isotypicBundle hX hm).Total) : E.Total :=
  ⟨e.proj, isotypicSum (fun j => (models j).rep.toRepresentation) (E.trivialRep hX e.proj) e.2⟩

theorem isotypicTotal_mk (x : X) (a : Π₀ j,
    IntertwiningMap (models j).rep.toRepresentation (E.trivialRep hX x) ⊗[ℂ]
      EuclideanSpace ℂ (Fin (models j).dim)) :
    E.isotypicTotal hX hm ⟨x, a⟩ =
      ⟨x, isotypicSum (fun j => (models j).rep.toRepresentation) (E.trivialRep hX x) a⟩ :=
  rfl

theorem linearEquivAt_isotypicTotal (x : X) :
    LinearEquivAt ℂ (E.isotypicTotal hX hm) x x :=
  ⟨.ofBijective _ (bijective_isotypicSum hm (E.trivialRep hX x) (E.continuous_trivialRep hX x)),
    fun _ => rfl⟩

theorem continuous_isotypicTotal : Continuous (E.isotypicTotal hX hm) := by
  have hF := E.isLocallyFinite_isotypicPart hX hm
  refine continuous_iff_continuousAt.2 fun e₀ => ?_
  obtain ⟨U, hU, hfin⟩ := hF e₀.proj
  let s := hfin.toFinset
  let Z : Set (E.isotypicBundle hX hm).Total := {e | e.proj ∈ U}
  have hZ : Z ∈ 𝓝 e₀ := (E.isotypicBundle hX hm).continuous_proj.continuousAt hU
  refine ContinuousOn.continuousAt ?_ hZ
  rw [continuousOn_iff_continuous_domRestrict]
  refine (E.toTopVectorBundle.continuous_sum (Z := Z) s (r := fun e => (e : _).1.proj)
    ((E.isotypicBundle hX hm).continuous_proj.comp continuous_subtype_val)
    (fun _ _ => (1 : ℂ)) (fun _ _ => continuous_const)
    (fun j e => homEval (models j).rep.toRepresentation (E.trivialRep hX e.1.proj)
      ((show Π₀ j, IntertwiningMap (models j).rep.toRepresentation (E.trivialRep hX e.1.proj) ⊗[ℂ]
        EuclideanSpace ℂ (Fin (models j).dim) from e.1.2) j))
    fun j _ => (E.continuous_tensorEval hX _).comp
      ((TopVectorBundle.continuous_directSumProj (hF := hF) j).comp
        continuous_subtype_val)).congr fun e => ?_
  refine congrArg (TotalSpace.mk e.1.proj) ?_
  refine Eq.trans (Finset.sum_congr rfl fun j _ => one_smul ℂ _)
    (isotypicSum_eq_sum (fun j => (models j).rep.toRepresentation) (E.trivialRep hX e.1.proj)
      e.1.2 s fun j hj => ?_).symm
  have h : ¬ Nontrivial ((E.isotypicPart hX (models j)).Fiber e.1.proj) := fun h =>
    hj (hfin.mem_toFinset.2 ⟨e.1.proj, e.2, h⟩)
  exact (not_nontrivial_iff_subsingleton.1 h).elim _ _

theorem isotypicTotal_smul (g : G) (e : (E.isotypicBundle hX hm).Total) :
    E.isotypicTotal hX hm (g • e) = g • E.isotypicTotal hX hm e := by
  have hF := E.isLocallyFinite_isotypicPart hX hm
  obtain ⟨x, a⟩ := e
  let a' : Π₀ j, IntertwiningMap (models j).rep.toRepresentation (E.trivialRep hX x) ⊗[ℂ]
    EuclideanSpace ℂ (Fin (models j).dim) := a
  let b := DFinsupp.mapRange.linearMap
    (fun j => LinearMap.lTensor _
    (((models j).rep.toRepresentation : Representation ℂ G _) g)) a'
  have h1 : (g • ⟨x, a⟩ : (E.isotypicBundle hX hm).Total) = ⟨x, b⟩ :=
    TopVectorBundle.directSum_ext (hF := hF) (hX g x) fun j =>
      (directSumProj_smul hF g ⟨x, a⟩ j).trans rfl
  rw [h1, isotypicTotal_mk]
  exact (congrArg (TotalSpace.mk x) (isotypicSum_mapRange
    (fun j => (models j).rep.toRepresentation) (E.trivialRep hX x) g a')).trans
      (E.mk_trivialRep hX x g _)

/-- **The isotypic decomposition as a morphism**: evaluation is a morphism of `G`-vector
bundles. -/
def isotypicHom : Hom (E.isotypicBundle hX hm) E :=
  .ofLinearAt (E.isotypicTotal hX hm) (E.continuous_isotypicTotal hX hm)
    (fun x => (E.linearEquivAt_isotypicTotal hX hm x).linearAt) (E.isotypicTotal_smul hX hm)

theorem bijective_isotypicHom (x : X) : Bijective ((E.isotypicHom hX hm).app x) := by
  obtain ⟨L, hL⟩ := E.linearEquivAt_isotypicTotal hX hm x
  have h : (E.isotypicHom hX hm).app x = L := by
    ext v
    exact TotalSpace.mk_injective (F := Unit) x
      ((Hom.total_ofLinearAt (E.isotypicTotal hX hm) _ _ _ ⟨x, v⟩).trans (hL v))
  rw [h]
  exact L.bijective

/-- **The isotypic decomposition** `⨁_j Hom_G(V_j, E) ⊗ V_j ≅ E` of a complex `G`-vector bundle
over a trivial `G`-space, as a homeomorphism of total spaces. It is given by evaluation, commutes
with the action (`isotypicTotal_smul`) and is a linear isomorphism on each fibre
(`linearEquivAt_isotypicTotal`). -/
def isotypicHomeomorph : (E.isotypicBundle hX hm).Total ≃ₜ E.Total :=
  (E.isotypicHom hX hm).toHom.totalHomeomorph (E.bijective_isotypicHom hX hm)

@[simp]
theorem isotypicHomeomorph_apply (e : (E.isotypicBundle hX hm).Total) :
    E.isotypicHomeomorph hX hm e = E.isotypicTotal hX hm e :=
  Hom.total_ofLinearAt (E.isotypicTotal hX hm) _ _ _ e

end Isotypic

section IsotypicIso

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (E : EquivariantVectorBundle.{u, max v v', 0, t} ℂ G X) (hX : ∀ (g : G) (x : X), g • x = x)
  {J : Type v'} [DecidableEq J] {models : J → IrrepModel ℂ G} (hm : IsIrrepSkeleton models)

/-- **The isotypic decomposition** `⨁_j Hom_G(V_j, E) ⊗ V_j ≅ E` as an isomorphism in the category
of `G`-vector bundles over `X`; here the fibres of `E` lie in a universe which contains the index
set. -/
def isotypicIso : isotypicBundle.{u, max v v', v'} E hX hm ≅ E :=
  isoMk (E.isotypicTotal hX hm) (E.continuous_isotypicTotal hX hm)
    (E.linearEquivAt_isotypicTotal hX hm) (E.isotypicTotal_smul hX hm)

end IsotypicIso

end EquivariantVectorBundle

end TopComb
