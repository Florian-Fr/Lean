module

public import TopComb.TransformationGroups.TwistedClassification
public import TopComb.EquivariantHomotopy.FamilyHomology.JoinModels

/-!
# Twisted bundles and the family of graph subgroups

Let `α : Γ → Aut(G)` be a continuous action by automorphisms and `L = G ⋊[α] Γ`. A
`(Γ, α, G)`-bundle `p : X → B` (T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), I.(8.7))
makes `X` a space with an action of `L`. The local objects are the homogeneous spaces of the graphs
of crossed maps; these subgroups form the family `TwistedBundle.graphFamily α`. This module
translates numerability and universality of twisted bundles into statements on `L`-spaces.

* `IsTwistedBundle.isNumerable_iff_isFamilyNumerable`: `p` is numerable if and only if the `L`-space
  `X` is numerable for the family of graph subgroups;
* `TwistedBundle.isTwistedBundle_of_isFamilyNumerable`: conversely, a `graphFamily α`-numerable
  `L`-space `X` with an open quotient map `p : X → B` whose fibres are the `G`-orbits is a
  `(Γ, α, G)`-bundle;
* `TwistedBundleMap`, `TwistedBundleMap.Homotopic`: bundle maps with the maps of the bases, and
  homotopies through bundle maps; by `IsTwistedBundle.exists_bundleMap` and
  `IsTwistedBundle.homotopic_of`, both are determined by the maps of the total spaces.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function
open scoped unitInterval

namespace TopComb

universe uΓ uG u v w

/-! ### Principal bundles over homeomorphic bases -/

section Homeomorph

variable {K E B C : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace C] [MulAction K E]

/-- A chart of `p` gives a chart of `q = e ∘ p` for a homeomorphism `e` of the base. -/
def BundleChart.congrBase {p : E → B} (φ : BundleChart K p) (e : B ≃ₜ C) {q : E → C}
    (hq : ∀ x, q x = e (p x)) : BundleChart K q where
  base := e.symm ⁻¹' φ.base
  isOpen_base := φ.isOpen_base.preimage e.symm.continuous
  toHomeomorph := ((Homeomorph.refl K).prodCongr
      (e.symm.subtype (p := (· ∈ e.symm ⁻¹' φ.base)) (q := (· ∈ φ.base)) fun _ => Iff.rfl)).trans
    (φ.toHomeomorph.trans (Homeomorph.setCongr (by
      ext x
      rw [mem_preimage, mem_preimage, mem_preimage, hq, e.symm_apply_apply])))
  proj_toHomeomorph z := (hq _).trans ((congrArg e (φ.proj_toHomeomorph _)).trans
    (e.apply_symm_apply _))

/-- A principal bundle stays a principal bundle after a homeomorphism of its base. -/
theorem HasEquivariantCharts.congrBase {p : E → B} (h : HasEquivariantCharts K p) (e : B ≃ₜ C)
    {q : E → C} (hq : ∀ x, q x = e (p x)) : HasEquivariantCharts K q where
  continuous_proj := (e.continuous.comp h.continuous_proj).congr fun x => (hq x).symm
  exists_chart c := by
    obtain ⟨φ, hφ, hc⟩ := h.exists_chart (e.symm c)
    exact ⟨φ.congrBase e hq, fun g k u => hφ g k _, hc⟩

end Homeomorph

namespace TwistedBundle

variable {Γ : Type uΓ} {G : Type uG} [Group Γ] [Group G] {α : Γ →* MulAut G}

/-! ### Actions of the semidirect product -/

section Actions

variable {X : Type*} [MulAction G X] [MulAction Γ X]

/-- Actions of `G` and `Γ` on `X` with `γ (g x) = α_γ(g) (γ x)` give the action
`(g, γ) x = g (γ x)` of the semidirect product `G ⋊[α] Γ`. -/
abbrev semidirectAction (ht : ∀ (γ : Γ) (g : G) (x : X), γ • (g • x) = α γ g • (γ • x)) :
    MulAction (G ⋊[α] Γ) X where
  smul a x := a.left • (a.right • x)
  one_smul x := by
    change (1 : G) • ((1 : Γ) • x) = x
    rw [one_smul, one_smul]
  mul_smul a b x := by
    change (a.left * α a.right b.left) • ((a.right * b.right) • x) =
      a.left • (a.right • (b.left • (b.right • x)))
    rw [mul_smul, mul_smul, ht]

variable (ht : ∀ (γ : Γ) (g : G) (x : X), γ • (g • x) = α γ g • (γ • x))

theorem semidirectAction_apply (a : G ⋊[α] Γ) (x : X) :
    letI := semidirectAction ht
    a • x = a.left • (a.right • x) := rfl

theorem semidirectAction_inl (g : G) (x : X) :
    letI := semidirectAction ht
    (inl g : G ⋊[α] Γ) • x = g • x := by
  let := semidirectAction ht
  change g • ((1 : Γ) • x) = _
  rw [one_smul]

theorem semidirectAction_inr (γ : Γ) (x : X) :
    letI := semidirectAction ht
    (inr γ : G ⋊[α] Γ) • x = γ • x := by
  let := semidirectAction ht
  change (1 : G) • (γ • x) = _
  rw [one_smul]

/-- The action of `Γ` on the orbit space of the structure group. -/
abbrev orbitBaseAction (ht : ∀ (γ : Γ) (g : G) (x : X), γ • (g • x) = α γ g • (γ • x)) :
    MulAction Γ (orbitRel.Quotient G X) where
  smul γ := Quotient.map (fun x => γ • x) (by
    rintro x y ⟨g, rfl⟩
    exact ⟨α γ g, (ht γ g y).symm⟩)
  one_smul := by
    rintro ⟨x⟩
    exact congrArg (Quotient.mk (orbitRel G X)) (one_smul Γ x)
  mul_smul := by
    rintro γ δ ⟨x⟩
    exact congrArg (Quotient.mk (orbitRel G X)) (mul_smul γ δ x)

variable [TopologicalSpace X] [TopologicalSpace Γ] [TopologicalSpace G]

/-- If the actions of `G` and `Γ` are continuous, so is the action of the semidirect product. -/
theorem continuousSMul_semidirectAction [ContinuousSMul G X] [ContinuousSMul Γ X] :
    letI := semidirectAction ht
    ContinuousSMul (G ⋊[α] Γ) X := by
  let := semidirectAction ht
  exact ⟨(continuous_left.comp continuous_fst).smul
    ((continuous_right.comp continuous_fst).smul continuous_snd)⟩

end Actions

variable [TopologicalSpace Γ] [TopologicalSpace G]

/-- The family of the graph subgroups of the local objects of `(Γ, α, G)`-bundles. -/
def graphFamily (α : Γ →* MulAut G) : Set (Subgroup (G ⋊[α] Γ)) :=
  range fun i : LocalIndex α => i.t.graph

theorem graph_mem_graphFamily (i : LocalIndex α) : i.t.graph ∈ graphFamily α := ⟨i, rfl⟩

/-- The universal total space is numerable for the family of graph subgroups. -/
theorem isFamilyNumerable_joinTotal : IsFamilyNumerable (graphFamily α) (JoinTotal α) :=
  isFamilyNumerable_orbitJoin (H := fun i : LocalIndex α => i.t.graph) graph_mem_graphFamily

theorem isFamilyNumerable_iff_nonempty_joinMap {X : Type u} [TopologicalSpace X]
    [MulAction (G ⋊[α] Γ) X] : IsFamilyNumerable (graphFamily α) X ↔
      Nonempty (EquivariantMap (G ⋊[α] Γ) X (JoinTotal α)) := by
  refine ⟨fun h => h.nonempty_map_orbitJoin (H := fun i : LocalIndex α => i.t.graph) ?_,
    fun ⟨f⟩ => isFamilyNumerable_joinTotal.comap f⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨i, ⟨EquivariantMap.id _ _⟩⟩

end TwistedBundle

/-! ### Bundle maps -/

section BundleMaps

variable (Γ : Type uΓ) (G : Type uG) [Group Γ] [Group G]
  {X X' X'' B B' B'' : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace X']
  [TopologicalSpace B'] [TopologicalSpace X''] [TopologicalSpace B'']
  [MulAction G X] [MulAction Γ X] [MulAction Γ B] [MulAction G X'] [MulAction Γ X'] [MulAction Γ B']
  [MulAction G X''] [MulAction Γ X''] [MulAction Γ B'']

/-- A bundle map between `(Γ, α, G)`-bundles `p : X → B` and `p' : X' → B'` (tom Dieck,
*Transformation Groups*, p. 56): a map of the total spaces which commutes with `G` and `Γ`, over
a `Γ`-map of the bases. -/
@[ext]
structure TwistedBundleMap (p : X → B) (p' : X' → B') where
  /-- The map of the total spaces. -/
  total : C(X, X')
  /-- The map of the bases. -/
  base : C(B, B')
  map_left : ∀ (g : G) x, total (g • x) = g • total x
  map_right : ∀ (γ : Γ) x, total (γ • x) = γ • total x
  map_base : ∀ (γ : Γ) b, base (γ • b) = γ • base b
  proj : ∀ x, p' (total x) = base (p x)

namespace TwistedBundleMap

variable {Γ G} {p : X → B} {p' : X' → B'} {p'' : X'' → B''}

/-- The identity bundle map. -/
@[simps]
protected def id (p : X → B) : TwistedBundleMap Γ G p p :=
  ⟨.id X, .id B, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The composition of two bundle maps. -/
@[simps]
def comp (ψ : TwistedBundleMap Γ G p' p'') (φ : TwistedBundleMap Γ G p p') :
    TwistedBundleMap Γ G p p'' where
  total := ψ.total.comp φ.total
  base := ψ.base.comp φ.base
  map_left g x := by simp [φ.map_left, ψ.map_left]
  map_right γ x := by simp [φ.map_right, ψ.map_right]
  map_base γ b := by simp [φ.map_base, ψ.map_base]
  proj x := by simp [φ.proj, ψ.proj]

/-- Two bundle maps are homotopic as bundle maps if they are joined by a homotopy of pairs of maps
each of which is a bundle map. -/
def Homotopic (φ ψ : TwistedBundleMap Γ G p p') : Prop :=
  ∃ (H : φ.total.Homotopy ψ.total) (k : φ.base.Homotopy ψ.base), ∀ t,
    (∀ (g : G) x, H (t, g • x) = g • H (t, x)) ∧ (∀ (γ : Γ) x, H (t, γ • x) = γ • H (t, x)) ∧
      (∀ (γ : Γ) b, k (t, γ • b) = γ • k (t, b)) ∧ ∀ x, p' (H (t, x)) = k (t, p x)

/-- Homotopic bundle maps cover `Γ`-homotopic maps of the bases. -/
theorem Homotopic.base {φ ψ : TwistedBundleMap Γ G p p'} (h : φ.Homotopic ψ) :
    EquivariantHomotopic (⟨φ.base, φ.map_base⟩ : EquivariantMap Γ B B') ⟨ψ.base, ψ.map_base⟩ :=
  let ⟨_, k, hk⟩ := h
  ⟨⟨k, fun t γ b => (hk t).2.2.1 γ b⟩⟩

end TwistedBundleMap

end BundleMaps

open TwistedBundle

namespace IsTwistedBundle

variable {Γ : Type uΓ} {G : Type uG} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {α : Γ →* MulAut G} {X : Type u} {B : Type v} [TopologicalSpace X] [TopologicalSpace B]
  [MulAction G X] [MulAction Γ X] [MulAction Γ B] {p : X → B} (h : IsTwistedBundle α p)

include h

/-- A family of maps of total spaces commuting with `G` and `Γ` descends to the bases. -/
theorem exists_baseFamily {X' B' : Type*} [TopologicalSpace X'] [TopologicalSpace B']
    [MulAction G X'] [MulAction Γ X'] [MulAction Γ B'] {p' : X' → B'} (h' : IsTwistedBundle α p')
    {T : Type*} [TopologicalSpace T] (F : C(T × X, X'))
    (hG : ∀ t (g : G) x, F (t, g • x) = g • F (t, x))
    (hΓ : ∀ t (γ : Γ) x, F (t, γ • x) = γ • F (t, x)) :
    ∃ f : C(T × B, B'), (∀ t (γ : Γ) b, f (t, γ • b) = γ • f (t, b)) ∧
      ∀ t x, p' (F (t, x)) = f (t, p x) := by
  let q : C(T × X, T × B) := ⟨Prod.map id p, continuous_id.prodMap h.principal.continuous_proj⟩
  have hq : IsQuotientMap q :=
    (IsOpenQuotientMap.id.prodMap h.principal.isOpenQuotientMap).isQuotientMap
  let u : C(T × X, B') := ⟨p' ∘ F, h'.principal.continuous_proj.comp F.continuous⟩
  have hu : Function.FactorsThrough u q := by
    rintro ⟨t, x⟩ ⟨t', y⟩ hxy
    obtain ⟨rfl, hp⟩ := (Prod.mk.inj (show (t, p x) = (t', p y) from hxy))
    obtain ⟨g, rfl⟩ := h.principal.exists_smul_eq hp
    change p' (F (t, x)) = p' (F (t, g • x))
    rw [hG, h'.principal.proj_smul]
  let f := hq.lift u hu
  have hf (t x) : p' (F (t, x)) = f (t, p x) :=
    (ContinuousMap.congr_fun (hq.lift_comp u hu) (t, x)).symm
  refine ⟨f, fun t γ b => ?_, hf⟩
  obtain ⟨x, rfl⟩ := h.principal.surjective b
  rw [← h.proj_smul, ← hf, ← hf, hΓ, h'.proj_smul]

/-- A map of total spaces which commutes with `G` and `Γ` is part of a bundle map. -/
theorem exists_bundleMap {X' B' : Type*} [TopologicalSpace X'] [TopologicalSpace B']
    [MulAction G X'] [MulAction Γ X'] [MulAction Γ B'] {p' : X' → B'} (h' : IsTwistedBundle α p')
    (F : C(X, X')) (hG : ∀ (g : G) x, F (g • x) = g • F x)
    (hΓ : ∀ (γ : Γ) x, F (γ • x) = γ • F x) :
    ∃ φ : TwistedBundleMap Γ G p p', φ.total = F := by
  obtain ⟨f, hf, hc⟩ := h.exists_baseFamily h' (T := Unit) ⟨fun z => F z.2, by fun_prop⟩
    (fun _ => hG) (fun _ => hΓ)
  exact ⟨⟨F, ⟨fun b => f ((), b), by fun_prop⟩, hG, hΓ, hf (), hc ()⟩, rfl⟩

/-- Two bundle maps are homotopic as bundle maps if the maps of the total spaces are homotopic
through maps which commute with `G` and `Γ`. -/
theorem homotopic_of {X' B' : Type*} [TopologicalSpace X'] [TopologicalSpace B']
    [MulAction G X'] [MulAction Γ X'] [MulAction Γ B'] {p' : X' → B'} (h' : IsTwistedBundle α p')
    {φ ψ : TwistedBundleMap Γ G p p'} (H : φ.total.Homotopy ψ.total)
    (hG : ∀ t (g : G) x, H (t, g • x) = g • H (t, x))
    (hΓ : ∀ t (γ : Γ) x, H (t, γ • x) = γ • H (t, x)) : φ.Homotopic ψ := by
  obtain ⟨k, hk, hc⟩ := h.exists_baseFamily h' H.toContinuousMap hG hΓ
  refine ⟨H, ⟨k, fun b => ?_, fun b => ?_⟩, fun t => ⟨hG t, hΓ t, hk t, hc t⟩⟩
  · obtain ⟨x, rfl⟩ := h.principal.surjective b
    refine (hc 0 x).symm.trans ((congrArg p' (H.apply_zero x)).trans (φ.proj x))
  · obtain ⟨x, rfl⟩ := h.principal.surjective b
    refine (hc 1 x).symm.trans ((congrArg p' (H.apply_one x)).trans (ψ.proj x))

theorem action_inl (g : G) (x : X) : letI := h.action; (inl g : G ⋊[α] Γ) • x = g • x :=
  semidirectAction_inl h.twist g x

theorem action_inr (γ : Γ) (x : X) : letI := h.action; (inr γ : G ⋊[α] Γ) • x = γ • x :=
  semidirectAction_inr h.twist γ x

/-- A bundle map as an equivariant map for the semidirect product. -/
def equivariantMap {X' B' : Type*} [TopologicalSpace X'] [TopologicalSpace B']
    [MulAction G X'] [MulAction Γ X'] [MulAction Γ B'] {p' : X' → B'} (h' : IsTwistedBundle α p')
    (φ : TwistedBundleMap Γ G p p') :
    letI := h.action
    letI := h'.action
    EquivariantMap (G ⋊[α] Γ) X X' :=
  letI := h.action
  letI := h'.action
  ⟨φ.total, fun a x => by
    change φ.total (a.left • (a.right • x)) = a.left • (a.right • φ.total x)
    rw [φ.map_left, φ.map_right]⟩

/-- An equivariant map for the semidirect product is part of a bundle map. -/
theorem exists_bundleMap_of_equivariantMap {X' B' : Type*} [TopologicalSpace X']
    [TopologicalSpace B'] [MulAction G X'] [MulAction Γ X'] [MulAction Γ B'] {p' : X' → B'}
    (h' : IsTwistedBundle α p') :
    letI := h.action
    letI := h'.action
    ∀ F : EquivariantMap (G ⋊[α] Γ) X X', ∃ φ : TwistedBundleMap Γ G p p',
      φ.total = F.toContinuousMap := by
  let := h.action
  let := h'.action
  intro F
  refine h.exists_bundleMap h' F.toContinuousMap (fun g x => ?_) fun γ x => ?_
  · have := F.map_smul (inl g) x
    rwa [h.action_inl, h'.action_inl] at this
  · have := F.map_smul (inr γ) x
    rwa [h.action_inr, h'.action_inr] at this

/-- Two bundle maps are homotopic as bundle maps if and only if they are homotopic as equivariant
maps for the semidirect product. -/
theorem homotopic_iff {X' B' : Type*} [TopologicalSpace X'] [TopologicalSpace B']
    [MulAction G X'] [MulAction Γ X'] [MulAction Γ B'] {p' : X' → B'} (h' : IsTwistedBundle α p')
    {φ ψ : TwistedBundleMap Γ G p p'} :
    letI := h.action
    letI := h'.action
    φ.Homotopic ψ ↔ EquivariantHomotopic (h.equivariantMap h' φ) (h.equivariantMap h' ψ) := by
  let := h.action
  let := h'.action
  constructor
  · rintro ⟨H, k, hk⟩
    exact ⟨⟨H, fun t a x => by
      change H (t, a.left • (a.right • x)) = a.left • (a.right • H (t, x))
      rw [(hk t).1, (hk t).2.1]⟩⟩
  · rintro ⟨H⟩
    refine h.homotopic_of h' H.toHomotopy (fun t g x => ?_) fun t γ x => ?_
    · have := H.prop' t (inl g) x
      rwa [h.action_inl, h'.action_inl] at this
    · have := H.prop' t (inr γ) x
      rwa [h.action_inr, h'.action_inr] at this

/-- A twisted bundle with a bundle map to a numerable twisted bundle is numerable. -/
theorem isNumerable_of_bundleMap {X' B' : Type*} [TopologicalSpace X'] [TopologicalSpace B']
    [MulAction G X'] [MulAction Γ X'] [MulAction Γ B'] {p' : X' → B'} {h' : IsTwistedBundle α p'}
    (hn : h'.IsNumerable) (φ : TwistedBundleMap Γ G p p') : h.IsNumerable := by
  let := h.action
  let := h'.action
  obtain ⟨π, hi, hF⟩ := hn
  let ρ : PartitionOfUnity ℕ B := {
    toFun := fun i => (π i).comp φ.base
    locallyFinite' := π.locallyFinite.preimage_continuous φ.base.continuous
    nonneg' := fun i x => π.nonneg i (φ.base x)
    sum_eq_one' := fun x _ => π.sum_eq_one' (φ.base x) (Set.mem_univ _)
    sum_le_one' := fun x => π.sum_le_one' (φ.base x) }
  refine ⟨ρ, fun n γ b => ?_, fun n => ?_⟩
  · change π n (φ.base (γ • b)) = π n (φ.base b)
    rw [φ.map_base, hi]
  · obtain ⟨F, he⟩ := hF n
    have hz (z : {x : X // 0 < ρ n (p x)}) : 0 < π n (p' (φ.total z.val)) := by
      rw [φ.proj]
      exact z.property
    let L : C({x : X // 0 < ρ n (p x)}, {x : X' // 0 < π n (p' x)}) :=
      ⟨fun z => ⟨φ.total z.val, hz z⟩,
        (φ.total.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨F.comp L, fun a z hpos => ?_⟩
    refine Eq.trans (congrArg F (Subtype.ext ?_)) (he a (L z) ?_)
    · exact (h.equivariantMap h' φ).map_smul a z.val
    · have := hz ⟨a • z.val, hpos⟩
      rwa [show φ.total (a • z.val) = a • φ.total z.val from
        (h.equivariantMap h' φ).map_smul a z.val] at this

/-- **Numerable twisted bundles as numerable `L`-spaces**, `L = G ⋊[α] Γ`: a twisted bundle is
numerable if and only if its total space is numerable for the family of graph subgroups. -/
theorem isNumerable_iff_isFamilyNumerable [IsTopologicalGroup Γ] [IsTopologicalGroup G] :
    letI := h.action
    h.IsNumerable ↔ IsFamilyNumerable (graphFamily α) X := by
  let := h.action
  constructor
  · intro hn
    obtain ⟨f, hf⟩ := exists_join_map h hn
    exact isFamilyNumerable_joinTotal.comap ⟨f, hf⟩
  · intro hn
    obtain ⟨F⟩ := isFamilyNumerable_iff_nonempty_joinMap.1 hn
    have hG (g : G) x : F (g • x) = (inl g : G ⋊[α] Γ) • F x := by
      rw [← F.map_smul, h.action_inl]
    have hΓ (γ : Γ) x : F (γ • x) = (inr γ : G ⋊[α] Γ) • F x := by
      rw [← F.map_smul, h.action_inr]
    let := leftAction α (JoinTotal α)
    let := rightAction α (JoinTotal α)
    let := joinBaseAction α
    obtain ⟨φ, -⟩ := h.exists_bundleMap (joinTwisted h.continuous_aut) F.toContinuousMap hG hΓ
    exact h.isNumerable_of_bundleMap (joinNumerable h.continuous_aut) φ

end IsTwistedBundle

/-! ### Twisted bundles from numerable spaces -/

namespace TwistedBundle

variable {Γ : Type uΓ} {G : Type uG} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {α : Γ →* MulAut G} [IsTopologicalGroup Γ] [IsTopologicalGroup G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [MulAction Γ X] [ContinuousSMul G X]
  [ContinuousSMul Γ X] (ht : ∀ (γ : Γ) (g : G) (x : X), γ • (g • x) = α γ g • (γ • x))
  (hα : Continuous fun z : Γ × G => α z.1 z.2)

include hα

omit [ContinuousSMul Γ X] in
/-- The orbit projection of the structure group is a principal bundle if the total space is
numerable for the family of graph subgroups. -/
theorem hasEquivariantCharts_of_isFamilyNumerable
    (hX : letI := semidirectAction ht; IsFamilyNumerable (graphFamily α) X) :
    HasEquivariantCharts G (Quotient.mk (orbitRel G X)) := by
  let := semidirectAction ht
  obtain ⟨F⟩ := isFamilyNumerable_iff_nonempty_joinMap.1 hX
  let := leftAction α (JoinTotal α)
  have hG (g : G) x : F (g • x) = g • F x := by
    rw [← semidirectAction_inl ht, F.map_smul]
    rfl
  have hJ := joinPrincipal hα
  refine hasEquivariantCharts_of_local_maps G fun x => ?_
  obtain ⟨φ, hφ, hx⟩ := hJ.exists_chart (joinProj α (F x))
  refine ⟨(fun y => joinProj α (F y)) ⁻¹' φ.base,
    φ.isOpen_base.preimage ((continuous_joinProj α).comp F.continuous), hx, fun g y hy => ?_,
    ⟨fun y => (φ.inv (F y) y.2).1, continuous_fst.comp (φ.continuous_inv.comp
      ((F.continuous.comp continuous_subtype_val).subtype_mk fun y => y.2))⟩, fun g y hy => ?_⟩
  · change joinProj α (F (g • y)) ∈ φ.base
    rw [hG, hJ.proj_smul]
    exact hy
  · change (φ.inv (F (g • y.1)) hy).1 = g * (φ.inv (F y) y.2).1
    have : φ.inv (F (g • y.1)) hy = (g * (φ.inv (F y) y.2).1, (φ.inv (F y) y.2).2) := by
      rw [φ.inv_eq_iff, hφ, Prod.mk.eta, φ.apply_inv, hG]
    rw [this]

/-- **Twisted bundles from numerable `L`-spaces**, `L = G ⋊[α] Γ`. Let the total space be numerable
for the family of graph subgroups, and let `p` be an open quotient map whose fibres are the orbits
of the structure group and which commutes with `Γ`. Then `p` is a `(Γ, α, G)`-bundle. -/
theorem isTwistedBundle_of_isFamilyNumerable {B : Type v} [TopologicalSpace B] [MulAction Γ B]
    {p : X → B} (hp : IsOpenQuotientMap p) (hinv : ∀ (g : G) x, p (g • x) = p x)
    (hfib : ∀ x y, p x = p y → ∃ g : G, g • x = y) (hΓ : ∀ (γ : Γ) x, p (γ • x) = γ • p x)
    (hX : letI := semidirectAction ht; IsFamilyNumerable (graphFamily α) X) :
    IsTwistedBundle α p where
  continuous_aut := hα
  principal := (hasEquivariantCharts_of_isFamilyNumerable ht hα hX).congrBase
    (orbitHomeomorphOfIsQuotientMap hp.isQuotientMap hinv hfib) fun _ => rfl
  continuous_fiber := inferInstance
  continuous_total := inferInstance
  continuous_base := by
    refine ⟨((IsOpenQuotientMap.id (X := Γ)).prodMap hp).isQuotientMap.continuous_iff.2 ?_⟩
    refine (hp.continuous.comp (continuous_smul (M := Γ) (X := X))).congr fun z => ?_
    exact hΓ z.1 z.2
  proj_smul := hΓ
  twist := ht

/-- The orbit projection `X → X / G` of a numerable `L`-space is a `(Γ, α, G)`-bundle. -/
theorem isTwistedBundle_orbitProj
    (hX : letI := semidirectAction ht; IsFamilyNumerable (graphFamily α) X) :
    letI := orbitBaseAction ht
    IsTwistedBundle α (Quotient.mk (orbitRel G X)) := by
  let := orbitBaseAction ht
  exact isTwistedBundle_of_isFamilyNumerable ht hα isOpenQuotientMap_quotientMk
    (fun g x => Quotient.sound (mem_orbit x g)) (fun x y hxy => by
      obtain ⟨g, hg⟩ := Quotient.exact hxy
      exact ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩) (fun _ _ => rfl) hX

end TwistedBundle

end TopComb
