module

public import TopComb.TransformationGroups.BundleExercises.TwistedFamilies

/-!
# Universal twisted bundles

A numerable `(Γ, α, G)`-bundle `p : X → B` is universal (T. tom Dieck, *Transformation Groups*
(de Gruyter, 1987), p. 60) if each numerable `(Γ, α, G)`-bundle has a bundle map to `p` which is
unique up to a homotopy of bundle maps.

* `IsTwistedBundle.IsUniversal`: the definition, with test bundles in one fixed universe;
* `IsTwistedBundle.isUniversal_iff`: **characterization of universal bundles.** A twisted bundle is
  universal if and only if it is numerable and its total space is contractible with respect to every
  graph subgroup of `G ⋊[α] Γ`; in particular the choice of the universe plays no role
  (`IsTwistedBundle.IsUniversal.nonempty_bundleMap`, `IsTwistedBundle.IsUniversal.homotopic`);
* `TwistedBundle.isUniversal_joinProj`: the bundle `E(Γ, α, G) → B(Γ, α, G)` is universal;
* `IsTwistedBundle.IsUniversal.exists_inverse`,
  `IsTwistedBundle.IsUniversal.nonempty_base_equiv`: two universal bundles are homotopy equivalent
  through bundle maps, and their bases are `Γ`-homotopy equivalent.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function
open scoped unitInterval

namespace TopComb

universe uΓ uG u v w

open TwistedBundle

variable {Γ : Type uΓ} {G : Type uG} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {α : Γ →* MulAut G}

/-! ### Restricting an action of the semidirect product to its factors -/

namespace TwistedBundle

omit [TopologicalSpace Γ] [TopologicalSpace G] in
/-- An action of the semidirect product is determined by its restrictions to the factors. -/
theorem semidirectAction_left_right {T : Type*} [i : MulAction (G ⋊[α] Γ) T] :
    letI := leftAction α T
    letI := rightAction α T
    semidirectAction (α := α) (smul_twist (α := α) (X := T)) = i := by
  let := leftAction α T
  let := rightAction α T
  refine MulAction.ext (funext fun a => funext fun x => ?_)
  change (inl a.left : G ⋊[α] Γ) • ((inr a.right : G ⋊[α] Γ) • x) = a • x
  rw [← mul_smul, inl_left_mul_inr_right]

theorem continuousSMul_leftAction {T : Type*} [TopologicalSpace T] [MulAction (G ⋊[α] Γ) T]
    [ContinuousSMul (G ⋊[α] Γ) T] : letI := leftAction α T; ContinuousSMul G T := by
  let := leftAction α T
  exact ⟨((continuous_mk continuous_id continuous_const).comp continuous_fst).smul continuous_snd⟩

theorem continuousSMul_rightAction {T : Type*} [TopologicalSpace T] [MulAction (G ⋊[α] Γ) T]
    [ContinuousSMul (G ⋊[α] Γ) T] : letI := rightAction α T; ContinuousSMul Γ T := by
  let := rightAction α T
  exact ⟨((continuous_mk continuous_const continuous_id).comp continuous_fst).smul continuous_snd⟩

end TwistedBundle

namespace IsTwistedBundle

variable {X : Type u} {B : Type v} [TopologicalSpace X] [TopologicalSpace B]
  [MulAction G X] [MulAction Γ X] [MulAction Γ B] {p : X → B}

/-- **Universal bundles** (tom Dieck, *Transformation Groups*, p. 60). The bundle `p` is numerable,
and each numerable `(Γ, α, G)`-bundle has a bundle map to `p`, unique up to homotopy of bundle maps.
The test bundles are taken in the universe of `Γ`, `G` and `X`; by
`IsTwistedBundle.isUniversal_iff` this gives the property for test bundles in every universe. -/
def IsUniversal (h : IsTwistedBundle α p) : Prop :=
  h.IsNumerable ∧ ∀ (Y C : Type (max uΓ uG u)) [TopologicalSpace Y] [TopologicalSpace C]
    [MulAction G Y] [MulAction Γ Y] [MulAction Γ C] (q : Y → C) (hq : IsTwistedBundle α q),
    hq.IsNumerable → Nonempty (TwistedBundleMap Γ G q p) ∧
      ∀ φ ψ : TwistedBundleMap Γ G q p, φ.Homotopic ψ

variable {h : IsTwistedBundle α p}

theorem IsUniversal.isNumerable (hu : h.IsUniversal) : h.IsNumerable := hu.1

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G]

/-- The universal property in terms of spaces with an action of the semidirect product. -/
theorem IsUniversal.nonempty_map_and_homotopic (hu : h.IsUniversal) {T : Type (max uΓ uG u)}
    [TopologicalSpace T] [MulAction (G ⋊[α] Γ) T] [ContinuousSMul (G ⋊[α] Γ) T]
    (hT : IsFamilyNumerable (graphFamily α) T) :
    letI := h.action
    Nonempty (EquivariantMap (G ⋊[α] Γ) T X) ∧
      ∀ f g : EquivariantMap (G ⋊[α] Γ) T X, EquivariantHomotopic f g := by
  let := h.action
  let := leftAction α T
  let := rightAction α T
  have := continuousSMul_leftAction (α := α) (T := T)
  have := continuousSMul_rightAction (α := α) (T := T)
  let ht := smul_twist (α := α) (X := T)
  have hT' : letI := semidirectAction ht; IsFamilyNumerable (graphFamily α) T := by
    rw [semidirectAction_left_right]
    exact hT
  let := orbitBaseAction ht
  have hq := isTwistedBundle_orbitProj ht h.continuous_aut hT'
  obtain ⟨⟨φ⟩, hh⟩ := hu.2 _ _ _ hq (hq.isNumerable_iff_isFamilyNumerable.2 hT')
  have hmul (a : G ⋊[α] Γ) (x : T) : a • x = a.left • (a.right • x) := by
    change _ = (inl a.left : G ⋊[α] Γ) • ((inr a.right : G ⋊[α] Γ) • x)
    rw [← mul_smul, inl_left_mul_inr_right]
  refine ⟨⟨⟨φ.total, fun a x => ?_⟩⟩, fun f g => ?_⟩
  · rw [hmul, φ.map_left, φ.map_right]
    rfl
  · have hG (f : EquivariantMap (G ⋊[α] Γ) T X) (g : G) x : f (g • x) = g • f x :=
      (f.map_smul (inl g) x).trans (h.action_inl _ _)
    have hΓ (f : EquivariantMap (G ⋊[α] Γ) T X) (γ : Γ) x : f (γ • x) = γ • f x :=
      (f.map_smul (inr γ) x).trans (h.action_inr _ _)
    obtain ⟨φ, hφ⟩ := hq.exists_bundleMap h f.toContinuousMap (hG f) (hΓ f)
    obtain ⟨ψ, hψ⟩ := hq.exists_bundleMap h g.toContinuousMap (hG g) (hΓ g)
    obtain ⟨H, k, hk⟩ := hh φ ψ
    refine .of_continuousMap H.toContinuousMap (fun a t x => ?_) (fun x => ?_) fun x => ?_
    · change H (t, a • x) = a.left • (a.right • H (t, x))
      rw [hmul, (hk t).1, (hk t).2.1]
    · exact (H.apply_zero x).trans (DFunLike.congr_fun hφ x)
    · exact (H.apply_one x).trans (DFunLike.congr_fun hψ x)

/-- If the total space is contractible with respect to every graph subgroup, then there is a bundle
map from every numerable bundle, and it is unique up to homotopy. -/
theorem nonempty_bundleMap_and_homotopic (h : IsTwistedBundle α p)
    (hc : letI := h.action; ∀ H ∈ graphFamily α, SubgroupContractible H X)
    {Y : Type w} {C : Type*} [TopologicalSpace Y] [TopologicalSpace C]
    [MulAction G Y] [MulAction Γ Y] [MulAction Γ C] {q : Y → C} (hq : IsTwistedBundle α q)
    (hn : hq.IsNumerable) : Nonempty (TwistedBundleMap Γ G q p) ∧
      ∀ φ ψ : TwistedBundleMap Γ G q p, φ.Homotopic ψ := by
  let := h.action
  let := hq.action
  have := isTopologicalGroup h.continuous_aut
  have := h.continuousSMul_action
  have hY := hq.isNumerable_iff_isFamilyNumerable.1 hn
  obtain ⟨Φ⟩ := exists_parametricContraction hc hY
  refine ⟨?_, fun φ ψ => (hq.homotopic_iff h).2 (Φ.homotopic (EquivariantMap.id _ Y) _ _)⟩
  rcases isEmpty_or_nonempty Y with hE | ⟨⟨y⟩⟩
  · obtain ⟨φ, -⟩ := hq.exists_bundleMap_of_equivariantMap h (EquivariantMap.ofIsEmpty _ Y X)
    exact ⟨φ⟩
  · obtain ⟨H, hH, -⟩ := hY.exists_stabilizer_le y
    obtain ⟨x₀, -⟩ := hc H hH
    obtain ⟨φ, -⟩ := hq.exists_bundleMap_of_equivariantMap h
      ⟨⟨fun y => Φ.toMap (1, y, x₀), by fun_prop⟩, fun a y => by
        change Φ.toMap (1, a • y, x₀) = a • Φ.toMap (1, y, x₀)
        rw [← Φ.map_smul]
        exact Φ.one _ _ _⟩
    exact ⟨φ⟩

/-- **Characterization of universal bundles.** A `(Γ, α, G)`-bundle is universal if and only if it
is numerable and its total space is contractible with respect to every graph subgroup of the
semidirect product. -/
theorem isUniversal_iff (h : IsTwistedBundle α p) : h.IsUniversal ↔ h.IsNumerable ∧
    letI := h.action; ∀ H ∈ graphFamily α, SubgroupContractible H X := by
  let := h.action
  have := isTopologicalGroup h.continuous_aut
  have := h.continuousSMul_action
  refine ⟨fun hu => ⟨hu.1, fun H hH => ?_⟩, fun ⟨hn, hc⟩ => ⟨hn, fun Y C _ _ _ _ _ q hq hqn =>
    h.nonempty_bundleMap_and_homotopic hc hq hqn⟩⟩
  have hL := isFamilyNumerable_quotient hH
  let c : EquivariantMap (G ⋊[α] Γ) (ULift.{u} ((G ⋊[α] Γ) ⧸ H)) ((G ⋊[α] Γ) ⧸ H) :=
    ⟨⟨ULift.down, continuous_uliftDown⟩, fun _ _ => rfl⟩
  have : ContinuousSMul (G ⋊[α] Γ) (ULift.{u} ((G ⋊[α] Γ) ⧸ H)) :=
    ⟨continuous_uliftUp.comp (continuous_fst.smul (continuous_uliftDown.comp continuous_snd))⟩
  obtain ⟨⟨i⟩, -⟩ := hu.nonempty_map_and_homotopic (hL.comap c)
  have hP : IsFamilyNumerable (graphFamily α) (((G ⋊[α] Γ) ⧸ H) × X) :=
    hL.comap ⟨⟨Prod.fst, continuous_fst⟩, fun _ _ => rfl⟩
  exact subgroupContractible_of_homotopic
    ⟨⟨fun x => i ⟨x⟩, i.continuous.comp continuous_uliftUp⟩, fun a x => i.map_smul a ⟨x⟩⟩
    (hu.nonempty_map_and_homotopic hP).2

/-- The total space of a universal bundle is contractible with respect to every graph subgroup. -/
theorem IsUniversal.subgroupContractible (hu : h.IsUniversal) {H : Subgroup (G ⋊[α] Γ)}
    (hH : H ∈ graphFamily α) : letI := h.action; SubgroupContractible H X :=
  (h.isUniversal_iff.1 hu).2 H hH

/-- Each numerable bundle, in any universe, has a bundle map to a universal bundle. -/
theorem IsUniversal.nonempty_bundleMap (hu : h.IsUniversal) {Y C : Type*} [TopologicalSpace Y]
    [TopologicalSpace C] [MulAction G Y] [MulAction Γ Y] [MulAction Γ C] {q : Y → C}
    (hq : IsTwistedBundle α q) (hn : hq.IsNumerable) : Nonempty (TwistedBundleMap Γ G q p) :=
  (h.nonempty_bundleMap_and_homotopic (h.isUniversal_iff.1 hu).2 hq hn).1

/-- Two bundle maps from a bundle, in any universe, to a universal bundle are homotopic. The source
is numerable because it has a bundle map to a numerable bundle. -/
theorem IsUniversal.homotopic (hu : h.IsUniversal) {Y C : Type*} [TopologicalSpace Y]
    [TopologicalSpace C] [MulAction G Y] [MulAction Γ Y] [MulAction Γ C] {q : Y → C}
    (hq : IsTwistedBundle α q) (φ ψ : TwistedBundleMap Γ G q p) : φ.Homotopic ψ :=
  (h.nonempty_bundleMap_and_homotopic (h.isUniversal_iff.1 hu).2 hq
    (hq.isNumerable_of_bundleMap hu.1 φ)).2 φ ψ

/-- **Uniqueness of universal bundles.** Two universal bundles are homotopy equivalent through
bundle maps. -/
theorem IsUniversal.exists_inverse (hu : h.IsUniversal) {X' B' : Type*} [TopologicalSpace X']
    [TopologicalSpace B'] [MulAction G X'] [MulAction Γ X'] [MulAction Γ B'] {p' : X' → B'}
    {h' : IsTwistedBundle α p'} (hu' : h'.IsUniversal) :
    ∃ (φ : TwistedBundleMap Γ G p p') (ψ : TwistedBundleMap Γ G p' p),
      (ψ.comp φ).Homotopic (.id p) ∧ (φ.comp ψ).Homotopic (.id p') :=
  let ⟨φ⟩ := hu'.nonempty_bundleMap h hu.1
  let ⟨ψ⟩ := hu.nonempty_bundleMap h' hu'.1
  ⟨φ, ψ, hu.homotopic h _ _, hu'.homotopic h' _ _⟩

/-- **Uniqueness of the classifying space.** The bases of two universal bundles are `Γ`-homotopy
equivalent. -/
theorem IsUniversal.nonempty_base_equiv (hu : h.IsUniversal) {X' B' : Type*} [TopologicalSpace X']
    [TopologicalSpace B'] [MulAction G X'] [MulAction Γ X'] [MulAction Γ B'] {p' : X' → B'}
    {h' : IsTwistedBundle α p'} (hu' : h'.IsUniversal) :
    Nonempty (EquivariantHomotopyEquiv Γ B B') := by
  obtain ⟨φ, ψ, h₁, h₂⟩ := hu.exists_inverse hu'
  exact ⟨⟨⟨φ.base, φ.map_base⟩, ⟨ψ.base, ψ.map_base⟩, h₁.base, h₂.base⟩⟩

end IsTwistedBundle

namespace TwistedBundle

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G]

omit [IsTopologicalGroup Γ] [IsTopologicalGroup G] in
/-- The total space `E(Γ, α, G)` is contractible with respect to every graph subgroup. -/
theorem subgroupContractible_joinTotal {H : Subgroup (G ⋊[α] Γ)} (hH : H ∈ graphFamily α) :
    SubgroupContractible H (JoinTotal α) :=
  let ⟨i⟩ := isFamilyNumerable_iff_nonempty_joinMap.1 (isFamilyNumerable_quotient hH)
  subgroupContractible_milnorJoin i

/-- **The bundle `E(Γ, α, G) → B(Γ, α, G)` is universal** (tom Dieck, *Transformation Groups*,
(8.12)). -/
theorem isUniversal_joinProj (hα : Continuous fun z : Γ × G => α z.1 z.2) :
    letI := leftAction α (JoinTotal α)
    letI := rightAction α (JoinTotal α)
    letI := joinBaseAction α
    (joinTwisted hα).IsUniversal := by
  let := leftAction α (JoinTotal α)
  let := rightAction α (JoinTotal α)
  let := joinBaseAction α
  refine (joinTwisted hα).isUniversal_iff.2 ⟨joinNumerable hα, ?_⟩
  intro H hH
  obtain ⟨y₀, k, hk, hk0, hk1⟩ := subgroupContractible_joinTotal hH
  have ha (a : G ⋊[α] Γ) (y : JoinTotal α) : a.left • (a.right • y) = a • y := by
    change (inl a.left : G ⋊[α] Γ) • ((inr a.right : G ⋊[α] Γ) • y) = _
    rw [← mul_smul, inl_left_mul_inr_right]
  refine ⟨y₀, k, fun t a haH y => ?_, hk0, hk1⟩
  change k (t, a.left • (a.right • y)) = a.left • (a.right • k (t, y))
  rw [ha, ha, hk t a haH]

end TwistedBundle

end TopComb
