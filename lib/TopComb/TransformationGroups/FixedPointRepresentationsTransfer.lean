module

public import TopComb.TransformationGroups.FixedPointRepresentationsStable

@[expose] public section

/-!
# Equivariant bundles from vector bundles

Let `G` be a finite group, `Y` a compact Hausdorff `G`-space and `η` a vector bundle over `Y`. The
direct sum `⊕_g g*η`, whose fibre over `y` is `⊕_g η_{gy}`, is a `G`-vector bundle: `h ∈ G` maps the
summand `η_{gh y}` of the fibre over `y` identically to the summand `η_{g (h y)}` of the fibre over
`h y`.

* `TopComb.TopVectorBundle.cls_eq_sum`: a vector bundle with maps to finitely many bundles, which
  define an isomorphism of each fibre with the direct sum, has the sum of their classes.
* `TopComb.EquivariantVectorBundle.exists_permutationBundle`: the `G`-vector bundle `⊕_g g*η`, with
  its underlying bundle and its fibres over the fixed points of `Y`.

For a free action the bundle corresponds to the direct image of `η` over the orbit space; it is used
for the last part of the proof of G. E. Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.11.3 (pp. 361–362).
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function
open Algebra (GrothendieckAddGroup)

namespace TopComb

open LinearBundle KTheory

/-! ### Finite direct sums -/

namespace TopVectorBundle

variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [TopologicalSpace X] {ι : Type}

theorem exists_directSum [DecidableEq ι] (E : ι → TopVectorBundle.{0, 0, 0} 𝕜 X) (s : Finset ι) :
    ∃ (F : TopVectorBundle.{0, 0, 0} 𝕜 X) (q : ∀ i, F ⟶ E i), F.cls = ∑ i ∈ s, (E i).cls ∧
      (∀ x (v : F.Fiber x), (∀ i ∈ s, Hom.app (q i) x v = 0) → v = 0) ∧
      ∀ (D : TopVectorBundle.{0, 0, 0} 𝕜 X) (d : ∀ i, D ⟶ E i),
        ∃ e : D ⟶ F, ∀ i ∈ s, ∀ x v, Hom.app (q i) x (Hom.app e x v) = Hom.app (d i) x v := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨product 𝕜 X PUnit, fun i => { app := fun _ => 0, continuous_total := ?_ }, ?_, ?_, ?_⟩
    · exact (E i).continuous_zero.comp (product 𝕜 X PUnit).continuous_proj
    · exact cls_eq_zero _ fun _ => inferInstanceAs (Subsingleton PUnit)
    · exact fun x v _ => Subsingleton.elim (α := PUnit) _ _
    · exact fun D d => ⟨{ app := fun _ => 0, continuous_total := (product 𝕜 X
        PUnit).continuous_zero.comp D.continuous_proj },
    fun i hi => (Finset.notMem_empty i hi).elim⟩
  | insert a s ha ih =>
    obtain ⟨F, q, h1, h2, h3⟩ := ih
    let fst : (E a).whitneySum F ⟶ E a :=
      { app := fun x => LinearMap.fst 𝕜 ((E a).Fiber x) (F.Fiber x)
        continuous_total := (E a).continuous_whitneyFst F }
    let snd : (E a).whitneySum F ⟶ F :=
      { app := fun x => LinearMap.snd 𝕜 ((E a).Fiber x) (F.Fiber x)
        continuous_total := (E a).continuous_whitneySnd F }
    let q' : ∀ i, (E a).whitneySum F ⟶ E i := fun i =>
      if h : a = i then fst ≫ eqToHom (congrArg E h) else snd ≫ q i
    have hqa : q' a = fst := by simp [q']
    have hqi : ∀ i ∈ s, q' i = snd ≫ q i := fun i hi =>
      dite_eq_right fun h : a = i => ha (h ▸ hi)
    refine ⟨(E a).whitneySum F, q', ?_, fun x v hv => ?_, fun D d => ?_⟩
    · rw [cls_whitneySum, Finset.sum_insert ha, h1]
    · have h4 := hv a (Finset.mem_insert_self a s)
      rw [hqa] at h4
      refine Prod.ext h4 (h2 x _ fun i hi => ?_)
      have h5 := hv i (Finset.mem_insert_of_mem hi)
      rw [hqi i hi] at h5
      exact h5
    · obtain ⟨e, he⟩ := h3 D d
      refine ⟨{ app := fun x => (Hom.app (d a) x).prod (Hom.app e x), continuous_total :=
        continuous_whitneySum_mk D.continuous_proj (Hom.continuous (d a)) (Hom.continuous e) },
        fun i hi x v => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hqa]
        rfl
      · rw [hqi i hi]
        exact he i hi x v

/-- **The class of a direct sum**: if the maps `D → E_i` of vector bundles over `X`, `i` in a finite
set, define an isomorphism of `D_x` with the direct sum of the spaces `(E_i)_x` for all `x`, then
`[D] = Σ [E_i]`. -/
theorem cls_eq_sum [Fintype ι] (E : ι → TopVectorBundle.{0, 0, 0} 𝕜 X)
    (D : TopVectorBundle.{0, 0, 0} 𝕜 X) (d : ∀ i, D ⟶ E i)
    (hd : ∀ x, Bijective fun (v : D.Fiber x) i => Hom.app (d i) x v) :
    D.cls = ∑ i, (E i).cls := by
  classical
  obtain ⟨F, q, h1, h2, h3⟩ := exists_directSum E Finset.univ
  obtain ⟨e, he⟩ := h3 D d
  rw [← h1]
  refine cls_eq_cls_iff.2 ⟨isoOfBijective e fun x => ⟨?_, fun w => ?_⟩⟩
  · refine (injective_iff_map_eq_zero (Hom.app e x)).2 fun v hv => ?_
    refine (hd x).1 (funext fun i => ?_)
    change Hom.app (d i) x v = Hom.app (d i) x 0
    rw [← he i (Finset.mem_univ i), hv, map_zero, map_zero]
  · obtain ⟨v, hv⟩ := (hd x).2 fun i => Hom.app (q i) x w
    refine ⟨v, sub_eq_zero.1 (h2 x _ fun i hi => ?_)⟩
    rw [map_sub, he i hi]
    exact sub_eq_zero.2 (congrFun hv i)

end TopVectorBundle

/-! ### The permutation bundle -/

/-- The space of functions `G → V` with the action `(h w)(g) = w(g h)`. -/
def PermutationSpace (G V : Type) : Type := G → V

namespace PermutationSpace

variable {G V : Type}

section

variable [AddCommGroup V] [TopologicalSpace V]

instance : AddCommGroup (PermutationSpace G V) := inferInstanceAs (AddCommGroup (G → V))
instance : TopologicalSpace (PermutationSpace G V) := inferInstanceAs (TopologicalSpace (G → V))
instance [IsTopologicalAddGroup V] : IsTopologicalAddGroup (PermutationSpace G V) :=
  inferInstanceAs (IsTopologicalAddGroup (G → V))
instance [T2Space V] : T2Space (PermutationSpace G V) := inferInstanceAs (T2Space (G → V))

variable {𝕜 : Type} [RCLike 𝕜] [Module 𝕜 V]

instance : Module 𝕜 (PermutationSpace G V) := inferInstanceAs (Module 𝕜 (G → V))
instance [ContinuousSMul 𝕜 V] : ContinuousSMul 𝕜 (PermutationSpace G V) :=
  inferInstanceAs (ContinuousSMul 𝕜 (G → V))
instance [Finite G] [FiniteDimensional 𝕜 V] : FiniteDimensional 𝕜 (PermutationSpace G V) :=
  inferInstanceAs (FiniteDimensional 𝕜 (G → V))

variable [Group G]

instance : DistribMulAction G (PermutationSpace G V) where
  smul h w := fun g => w (g * h)
  one_smul w := funext fun g => congrArg w (mul_one g)
  mul_smul h k w := funext fun g => congrArg w (mul_assoc g h k).symm
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

omit [TopologicalSpace V] in
theorem smul_apply (h : G) (w : PermutationSpace G V) (g : G) : (h • w) g = w (g * h) := rfl

instance : SMulCommClass G 𝕜 (PermutationSpace G V) := ⟨fun _ _ _ => rfl⟩

instance [TopologicalSpace G] [DiscreteTopology G] : ContinuousSMul G (PermutationSpace G V) :=
  ⟨continuous_pi fun g => by
    refine continuous_prod_of_discrete_left.2 fun h => ?_
    exact continuous_apply (A := fun _ : G => V) (g * h)⟩

end

end PermutationSpace

namespace EquivariantVectorBundle

variable {𝕜 : Type} [RCLike 𝕜] {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [Fintype G] {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- Translation by an element of the group, as a continuous map. -/
def translation (g : G) : C(Y, Y) := ⟨fun y => g • y, continuous_const_smul g⟩

section Retract

variable {W : Type} [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul 𝕜 W] [T2Space W] [FiniteDimensional 𝕜 W] {η : TopVectorBundle.{0, 0, 0} 𝕜 Y}
  (i : η ⟶ TopVectorBundle.product 𝕜 Y W) (r : TopVectorBundle.product 𝕜 Y W ⟶ η)

/-- The inclusion `η_y → W`. -/
def retractIncl (y : Y) : η.Fiber y →ₗ[𝕜] W := TopVectorBundle.Hom.app i y

/-- The projection `W → η_y`. -/
def retractProj (y : Y) : W →ₗ[𝕜] η.Fiber y := TopVectorBundle.Hom.app r y

theorem continuous_retractProj : Continuous fun q : Y × W => (⟨q.1, retractProj r q.1 q.2⟩ :
    η.Total) :=
  (TopVectorBundle.Hom.continuous r).comp (TopVectorBundle.productHomeomorph 𝕜 Y W).symm.continuous

theorem continuous_retractIncl : Continuous fun e : η.Total => retractIncl i e.proj e.2 :=
  continuous_snd.comp ((TopVectorBundle.productHomeomorph 𝕜 Y W).continuous.comp
    (TopVectorBundle.Hom.continuous i))

/-- The idempotent `w ↦ (g ↦ i_{gy} r_{gy} (w g))` of `Y × (G → W)`. -/
def permutationIdempotent : trivial 𝕜 G Y (PermutationSpace G W) ⟶
    trivial 𝕜 G Y (PermutationSpace G W) :=
  homMk (fun e => (trivialHomeomorph 𝕜 Y (PermutationSpace G W)).symm (e.proj, fun g =>
      retractIncl i (g • e.proj) (retractProj r (g • e.proj)
        ((trivialHomeomorph 𝕜 Y (PermutationSpace G W) e).2 g))))
    ((trivialHomeomorph 𝕜 Y (PermutationSpace G W)).symm.continuous.comp
      ((trivial 𝕜 G Y (PermutationSpace G W)).continuous_proj.prodMk (continuous_pi fun g => by
        have h1 : Continuous fun e : (trivial 𝕜 G Y (PermutationSpace G W)).Total =>
            (trivialHomeomorph 𝕜 Y (PermutationSpace G W) e).2 g :=
          (continuous_apply (A := fun _ : G => W) g).comp
            (continuous_snd.comp (trivialHomeomorph 𝕜 Y (PermutationSpace G W)).continuous)
        exact (continuous_retractIncl i).comp ((continuous_retractProj r).comp
          (((continuous_const_smul g).comp
            (trivial 𝕜 G Y (PermutationSpace G W)).continuous_proj).prodMk h1)))))
    (fun y => ⟨LinearMap.pi fun g => retractIncl i (g • y) ∘ₗ retractProj r (g • y) ∘ₗ
      LinearMap.proj g, fun _ => rfl⟩)
    fun h e => (trivialHomeomorph 𝕜 Y (PermutationSpace G W)).injective (Prod.ext rfl
      (funext fun g => by
        change retractIncl i (g • h • e.proj) (retractProj r (g • h • e.proj)
          ((trivialHomeomorph 𝕜 Y (PermutationSpace G W) e).2 (g * h))) =
            retractIncl i ((g * h) • e.proj) (retractProj r ((g * h) • e.proj)
              ((trivialHomeomorph 𝕜 Y (PermutationSpace G W) e).2 (g * h)))
        rw [mul_smul]))

theorem fiberMap_permutationIdempotent (y : Y) (w : PermutationSpace G W) :
    fiberMap (permutationIdempotent i r) y w = (show PermutationSpace G W from fun g =>
      retractIncl i (g • y) (retractProj r (g • y) (w g))) :=
  TotalSpace.mk_injective (F := Unit) (E := (trivial 𝕜 G Y (PermutationSpace G W)).Fiber) y
    (total_homMk (E := trivial 𝕜 G Y (PermutationSpace G W))
      (F := trivial 𝕜 G Y (PermutationSpace G W)) _ _ _ _ ⟨y, w⟩)

variable {i r}

theorem retractProj_retractIncl (h : i ≫ r = 𝟙 η) (y : Y) (v : η.Fiber y) :
    retractProj r y (retractIncl i y v) = v :=
  LinearMap.congr_fun (congrArg (fun f : η ⟶ η => TopVectorBundle.Hom.app f y) h) v

theorem permutationIdempotent_comp_self (h : i ≫ r = 𝟙 η) :
    permutationIdempotent (G := G) i r ≫ permutationIdempotent i r = permutationIdempotent i r :=
  hom_ext_fiberMap fun y w => by
    rw [fiberMap_comp]
    refine (congrArg (fiberMap (permutationIdempotent i r) y)
      (fiberMap_permutationIdempotent i r y w)).trans ?_
    refine (fiberMap_permutationIdempotent i r y _).trans ?_
    refine Eq.trans ?_ (fiberMap_permutationIdempotent i r y w).symm
    refine funext fun g => ?_
    exact congrArg (retractIncl i (g • y)) (retractProj_retractIncl h _ _)

end Retract

/-- **The permutation bundle** `⊕_g g*η` of a vector bundle `η` over a compact Hausdorff `G`-space,
`G` a finite group: a `G`-vector bundle whose underlying bundle has the class `Σ_g [g*η]`, and whose
fibre over a fixed point `y` is the representation of `G` on the space of functions `G → η_y`. -/
theorem exists_permutationBundle [CompactSpace Y] [T2Space Y]
    (η : TopVectorBundle.{0, 0, 0} 𝕜 Y) :
    ∃ τ : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G Y,
      τ.toTopVectorBundle.cls = ∑ g : G, (η.pullback (translation g)).cls ∧
      ∀ (y : Y) (hy : ∀ g : G, g • y = y),
        ∃ L : (τ.fixedFiber y hy).PointFiber ≃ₗ[𝕜] PermutationSpace G (η.Fiber y),
          ∀ (h : G) v, L (h • v) = h • L v := by
  obtain ⟨n, i, r, h⟩ := η.exists_retraction
  let W : Type := Fin n → 𝕜
  let p : trivial 𝕜 G Y (PermutationSpace G W) ⟶ trivial 𝕜 G Y (PermutationSpace G W) :=
    permutationIdempotent i r
  have hp : p ≫ p = p := permutationIdempotent_comp_self h
  let τ := rangeBundle p hp
  let a : ∀ y, τ.Fiber y →ₗ[𝕜] PermutationSpace G W := fun y => fiberMap (rangeBundleIncl p hp) y
  let b : ∀ y, PermutationSpace G W →ₗ[𝕜] τ.Fiber y := fun y =>
    fiberMap (rangeBundleRestrict p hp) y
  have hba : ∀ y v, b y (a y v) = v := fun y v =>
    LinearMap.congr_fun (congrArg (fun f => fiberMap f y) (rangeBundleIncl_comp_restrict p hp)) v
  have hab : ∀ y w g, a y (b y w) g = retractIncl i (g • y) (retractProj r (g • y) (w g)) :=
    fun y w g => congrFun ((LinearMap.congr_fun (congrArg (fun f => fiberMap f y)
      (rangeBundleRestrict_comp_incl p hp)) w).trans (fiberMap_permutationIdempotent i r y w)) g
  have ha : ∀ y v g, retractIncl i (g • y) (retractProj r (g • y) (a y v g)) = a y v g :=
    fun y v g => by rw [← hab, hba]
  have hca : Continuous fun e : τ.Total => a e.proj e.2 :=
    continuous_snd.comp ((trivialHomeomorph 𝕜 Y (PermutationSpace G W)).continuous.comp
      (continuous_total (rangeBundleIncl p hp)))
  let ε : G → PermutationSpace G W →ₗ[𝕜] W := fun g => LinearMap.proj g
  refine ⟨τ, ?_, fun y hy => ?_⟩
  · let d : ∀ g : G, τ.toTopVectorBundle ⟶ η.pullback (translation g) := fun g =>
      { app := fun y => retractProj r (g • y) ∘ₗ ε g ∘ₗ a y
        continuous_total := TopVectorBundle.continuous_pullback_iff.2 ⟨τ.continuous_proj,
          (continuous_retractProj r).comp (((continuous_const_smul g).comp τ.continuous_proj).prodMk
            ((continuous_apply (A := fun _ : G => W) g).comp hca))⟩ }
    refine TopVectorBundle.cls_eq_sum _ _ d fun y => ⟨fun v w hvw => ?_, fun u => ?_⟩
    · have h1 : a y v = a y w := funext fun g => by
        rw [← ha y v g, ← ha y w g]
        exact congrArg (retractIncl i (g • y)) (congrFun hvw g)
      rw [← hba y v, h1, hba]
    · refine ⟨b y fun g => retractIncl i (g • y) (u g), funext fun g => ?_⟩
      exact (congrArg (retractProj r (g • y)) (hab y _ g)).trans
        ((retractProj_retractIncl h _ _).trans (retractProj_retractIncl h _ _))
  · have hP : ∀ (g : G) w, retractIncl i (g • y) (retractProj r (g • y) w) =
        retractIncl i y (retractProj r y w) := fun g w => by rw [hy g]
    let L : (τ.fixedFiber y hy).PointFiber ≃ₗ[𝕜] PermutationSpace G (η.Fiber y) :=
      .ofLinearMap (LinearMap.pi fun g => retractProj r y ∘ₗ ε g ∘ₗ a y)
        (b y ∘ₗ LinearMap.pi fun g => retractIncl i y ∘ₗ LinearMap.proj g)
        (LinearMap.ext fun u => funext fun g => by
          exact (congrArg (retractProj r y) ((hab y _ g).trans (hP g _))).trans
            ((retractProj_retractIncl h _ _).trans (retractProj_retractIncl h _ _)))
        (LinearMap.ext fun v => by
          have h1 : (fun g => retractIncl i y (retractProj r y (a y v g))) = a y v :=
            funext fun g => (hP g _).symm.trans (ha y v g)
          exact (congrArg (b y) h1).trans (hba y v))
    refine ⟨L, fun k v => funext fun g => ?_⟩
    have h1 := congrArg (fun e => (trivialHomeomorph 𝕜 Y (PermutationSpace G W)
      (total (rangeBundleIncl p hp) e)).2) (τ.fixedFiber_smul y hy k v)
    have h2 : a y (k • v) = k • a y v := h1.trans (congrArg (fun e =>
      (trivialHomeomorph 𝕜 Y (PermutationSpace G W) e).2) (total_smul (rangeBundleIncl p hp) k _))
    exact congrArg (retractProj r y) (congrFun h2 g)

/-! ### Bundles over a suspension -/

section Suspension

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
  [ContinuousSMul G X]

/-- **Multiples of the order of the group.** Let `G` be a finite group and `X` a nonempty compact
Hausdorff `G`-space such that the translations of the suspension `SX` are homotopic to the identity.
For `a ∈ K(SX)` there is an element `b ∈ K_G(SX)` with the image `|G| a` in `K(SX)` and with
`β(b) = 0` (compare G. E. Bredon, *Introduction to Compact Transformation Groups*, proof of Theorem
VI.11.3 (pp. 361–362)). -/
theorem exists_forgetGroup_eq_card_smul [Nonempty X]
    (hX : ∀ g : G, (translation g : C(Suspension X, Suspension X)).Homotopic (.id _))
    (a : TopVectorBundle.KGroup.{0, 0, 0} 𝕜 (Suspension X)) :
    ∃ b : KGroup.{0, 0, 0, 0} 𝕜 G (Suspension X),
      forgetGroup 𝕜 G _ b = Nat.card G • a ∧ suspensionBeta 𝕜 G X b = 0 := by
  have key : ∀ η : TopVectorBundle.{0, 0, 0} 𝕜 (Suspension X),
      ∃ b : KGroup.{0, 0, 0, 0} 𝕜 G (Suspension X),
        forgetGroup 𝕜 G _ b = Nat.card G • GrothendieckAddGroup.of η.cls ∧
          suspensionBeta 𝕜 G X b = 0 := fun η => by
    obtain ⟨τ, h1, h2⟩ := exists_permutationBundle (G := G) η
    refine ⟨GrothendieckAddGroup.of τ.cls, ?_, ?_⟩
    · rw [forgetGroup_of, h1, Finset.sum_congr rfl fun g _ => TopVectorBundle.cls_eq_cls_iff.2
        ((η.nonempty_pullback_iso_of_homotopic (hX g)).map (· ≪≫ η.pullbackIdIso)),
        Finset.sum_const, Finset.card_univ, map_nsmul, Nat.card_eq_fintype_card]
    · obtain ⟨L₀, hL₀⟩ := h2 .bot Suspension.smul_bot
      obtain ⟨L₁, hL₁⟩ := h2 .top Suspension.smul_top
      obtain ⟨x⟩ := ‹Nonempty X›
      have h3 : (ContinuousMap.const PUnit.{1} (Suspension.bot : Suspension X)).Homotopic
          (.const PUnit.{1} .top) :=
        ⟨{ toFun := fun p => .mk x p.1
           continuous_toFun := Suspension.continuous_mk.comp (continuous_const.prodMk
            continuous_fst)
           map_zero_left := fun _ => Suspension.mk_zero x
           map_one_left := fun _ => Suspension.mk_one x }⟩
      obtain ⟨φ⟩ := η.nonempty_pullback_iso_of_homotopic h3
      let e : η.Fiber .bot ≃ₗ[𝕜] η.Fiber .top := .ofBijective
        (TopVectorBundle.Hom.app φ.hom PUnit.unit)
        (TopVectorBundle.bijective_app_of_isIso φ.hom PUnit.unit)
      let P : PermutationSpace G (η.Fiber .bot) ≃ₗ[𝕜] PermutationSpace G (η.Fiber .top) :=
        LinearEquiv.piCongrRight fun _ => e
      have hP : ∀ (g : G) w, P (g • w) = g • P w := fun _ _ => rfl
      rw [suspensionBeta_apply, sub_eq_zero, fixedPointPullback_of, fixedPointPullback_of]
      refine congrArg _ (cls_eq_of_pointEquiv (L₀.trans (P.trans L₁.symm)) fun g v => ?_).symm
      change L₁.symm (P (L₀ (g • v))) = g • L₁.symm (P (L₀ v))
      rw [LinearEquiv.symm_apply_eq, hL₁, LinearEquiv.apply_symm_apply, hL₀, hP]
  obtain ⟨b, c, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of a
  obtain ⟨η, rfl⟩ := TopVectorBundle.cls_surjective b
  obtain ⟨η', rfl⟩ := TopVectorBundle.cls_surjective c
  obtain ⟨b, h1, h2⟩ := key η
  obtain ⟨b', h1', h2'⟩ := key η'
  exact ⟨b - b', by rw [map_sub, h1, h1', smul_sub], by rw [map_sub, h2, h2', sub_self]⟩

end Suspension

end EquivariantVectorBundle

end TopComb
