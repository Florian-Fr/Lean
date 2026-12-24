module

public import TopComb.EquivariantHomotopy.StableSplitting.FixedPointInjective

/-!
# Half smash products and their fixed points

For a `G`-space `E` and a pointed `G`-space `X` this file considers the pointed `G`-spaces
`E⁺ ∧ X` (`TopComb.HalfSmash`) and `Sᵇ ∧ (E⁺ ∧ X)` (`TopComb.SphereHalfSmash`), where `Sᵇ` is the
sphere with trivial action. The spheres `Sᵇ` serve for the treatment of the homotopy groups in
negative degrees.

* `TopComb.SphereHalfSmash.funMap`: the maps `Sᵇ ∧ (E⁺ ∧ X) → Sᵇ ∧ (E'⁺ ∧ X')` given by maps
  `E → E'` and `X → X'` between spaces with an action of different groups;
* `TopComb.SphereHalfSmash.map`: the functor in the `G`-space `E`;
* `TopComb.FixedModel.sphereHalfSmash`: if `E₀` is a model of the fixed point set `E^H`, then
  `Sᵇ ∧ (E₀⁺ ∧ X^H)` is a model of the fixed point space of `Sᵇ ∧ (E⁺ ∧ X)`;
* `TopComb.SphereHalfSmash.weylMap`: the pointed `N`-map `Sᵇ ∧ (Q⁺ ∧ X^H) → Sᵇ ∧ (E⁺ ∧ X)`,
  `N = NH`, of a `W`-space `Q` and an `N`-map `Q → E`.

They are used for the splitting theorem of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
Section II.7.
-/

@[expose] public section

noncomputable section

open Set Topology Function unitInterval OnePoint

namespace TopComb

/-! ### Definitions and maps -/

section Basic

variable {G : Type*} [Group G] (E : Type*) [TopologicalSpace E] [MulAction G E] {X : Type*}
  [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- The pointed `G`-space `E⁺ ∧ X`. -/
abbrev HalfSmash : Type _ :=
  Smash (AddBasepoint.smul_base : ∀ g : G, g • (Sum.inr () : AddBasepoint E) = Sum.inr ()) hx₀

omit [TopologicalSpace E] [TopologicalSpace X] in
/-- The base point of `E⁺ ∧ X` is fixed. -/
theorem HalfSmash.fix (g : G) : g • (Smash.base : HalfSmash E hx₀) = Smash.base := Smash.smul_base g

/-- The pointed `G`-space `Sᵇ ∧ (E⁺ ∧ X)`. -/
abbrev SphereHalfSmash (b : ℕ) : Type _ := RepSuspension G (TrivialRep G b) (HalfSmash.fix E hx₀)

namespace SphereHalfSmash

variable {E hx₀} {b : ℕ}

omit [TopologicalSpace E] [TopologicalSpace X] in
/-- The base point of `Sᵇ ∧ (E⁺ ∧ X)` is fixed. -/
theorem fix (g : G) : g • (Smash.base : SphereHalfSmash E hx₀ b) = Smash.base := Smash.smul_base g

variable (hx₀) in
/-- The point `s ∧ (e ∧ x)`. -/
def mk (s : OnePoint (TrivialRep G b)) (e : E) (x : X) : SphereHalfSmash E hx₀ b :=
  Smash.mk s (Smash.mk (Sum.inl e) x)

omit [TopologicalSpace E] [TopologicalSpace X] in
@[elab_as_elim]
theorem induction {p : SphereHalfSmash E hx₀ b → Prop} (hbase : p Smash.base)
    (hmk : ∀ s e x, p (mk hx₀ s e x)) (z) : p z := by
  induction z using Smash.mk_induction with
  | h s z =>
    induction z using Smash.mk_induction with
    | h e x =>
      rcases e with e | ⟨⟩
      · exact hmk s e x
      · rw [Smash.mk_left, Smash.mk_right]
        exact hbase

omit [TopologicalSpace E] [TopologicalSpace X] in
/-- The action of `G` on `Sᵇ ∧ (E⁺ ∧ X)`. -/
theorem smul_mk (g : G) (s : OnePoint (TrivialRep G b)) (e : E) (x : X) :
    g • mk hx₀ s e x = mk hx₀ s (g • e) (g • x) := by
  cases s <;> rfl

omit [TopologicalSpace E] [TopologicalSpace X] in
theorem mk_pt (s : OnePoint (TrivialRep G b)) (e : E) : mk hx₀ s e x₀ = Smash.base :=
  (congrArg (Smash.mk s) (Smash.mk_right _)).trans (Smash.mk_right s)

omit [TopologicalSpace E] [TopologicalSpace X] in
theorem eq_base_of_isEmpty [IsEmpty E] (z : SphereHalfSmash E hx₀ b) : z = Smash.base := by
  induction z using induction with
  | hbase => rfl
  | hmk s e x => exact isEmptyElim e

omit [TopologicalSpace E] [TopologicalSpace X] in
/-- The points of `Sᵇ ∧ (E⁺ ∧ X)` outside the base point are given by unique data. -/
theorem mk_eq_mk {s s' : OnePoint (TrivialRep G b)} {e e' : E} {x x' : X}
    (h : mk hx₀ s e x = mk hx₀ s' e' x') :
    mk hx₀ s e x = Smash.base ∨ s = s' ∧ e = e' ∧ x = x' := by
  by_cases h1 : (s, (Smash.mk (Sum.inl e) x : HalfSmash E hx₀)) ∈
      wedgeSubMulAction onePoint_smul_infty (HalfSmash.fix E hx₀)
  · exact .inl (Collapse.mk_of_mem h1)
  · have h2 := (Collapse.mk_eq_mk_iff h1).1 h
    have h3 : (Smash.mk (Sum.inl e) x : HalfSmash E hx₀) = Smash.mk (Sum.inl e') x' :=
      congrArg Prod.snd h2
    by_cases h4 : ((Sum.inl e : AddBasepoint E), x) ∈ wedgeSubMulAction AddBasepoint.smul_base hx₀
    · exact absurd (.inr (Collapse.mk_of_mem h4)) h1
    · have h5 := (Collapse.mk_eq_mk_iff h4).1 h3
      exact .inr ⟨congrArg Prod.fst h2, Sum.inl_injective (congrArg Prod.fst h5),
        congrArg Prod.snd h5⟩

omit [TopologicalSpace E] [TopologicalSpace X] in
/-- Only the base point of `Sᵇ ∧ (E⁺ ∧ X)` is fixed by a subgroup `J` without fixed points
in `E`. -/
theorem eq_base_of_fixed {J : Subgroup G} (hJ : ∀ e : E, ¬ ∀ k ∈ J, k • e = e)
    {z : SphereHalfSmash E hx₀ b} (hz : ∀ k ∈ J, k • z = z) : z = Smash.base := by
  induction z using induction with
  | hbase => rfl
  | hmk s e x =>
    by_contra h
    refine hJ e fun k hk ↦ ?_
    have h1 := (hz k hk).symm
    rw [smul_mk] at h1
    exact ((mk_eq_mk h1).resolve_left h).2.1.symm

theorem t2Space [T2Space E] [T2Space X] : T2Space (SphereHalfSmash E hx₀ b) :=
  have : T2Space (HalfSmash E hx₀) := Smash.t2Space _ _
  Smash.t2Space _ _

theorem continuousConstSMul [ContinuousConstSMul G E] [ContinuousConstSMul G X] :
    ContinuousConstSMul G (SphereHalfSmash E hx₀ b) :=
  ⟨fun g ↦ by
    have h : Continuous fun e : AddBasepoint E ↦ g • e :=
      continuous_sum_dom.2 ⟨continuous_inl.comp (continuous_const_smul g),
        (continuous_const : Continuous fun _ : Unit ↦ (Sum.inr () : AddBasepoint E))⟩
    exact (smashFun (HalfSmash.fix E hx₀) (HalfSmash.fix E hx₀) (.id _)
      (smashFun (hs₀ := AddBasepoint.smul_base) (hs₀' := AddBasepoint.smul_base) hx₀ hx₀ ⟨_, h⟩
        ⟨_, continuous_const_smul g⟩ rfl (hx₀ g)) rfl rfl).continuous.congr fun z ↦ by
          induction z using induction with
          | hbase => rfl
          | hmk s e x => exact (smul_mk g s e x).symm⟩

end SphereHalfSmash

end Basic

namespace SphereHalfSmash

/-! ### Maps between spaces with an action of different groups -/

section Maps

variable {W K : Type*} [Group W] [Group K] {E₀ E X₀ X : Type*} [TopologicalSpace E₀]
  [MulAction W E₀] [TopologicalSpace E] [MulAction K E] [TopologicalSpace X₀] [MulAction W X₀]
  [TopologicalSpace X] [MulAction K X] {x₀' : X₀} {x₀ : X} (hx₀' : ∀ w : W, w • x₀' = x₀')
  (hx₀ : ∀ k : K, k • x₀ = x₀) (b : ℕ)

/-- The map `Sᵇ ∧ (E₀⁺ ∧ X₀) → Sᵇ ∧ (E⁺ ∧ X)` given by maps `E₀ → E` and `X₀ → X`. -/
def funMap (a : C(E₀, E)) (c : C(X₀, X)) (hc : c x₀' = x₀) :
    C(SphereHalfSmash E₀ hx₀' b, SphereHalfSmash E hx₀ b) :=
  smashFun (HalfSmash.fix E₀ hx₀') (HalfSmash.fix E hx₀)
    (ContinuousMap.id (OnePoint (Fin b → ℝ)) : C(OnePoint (TrivialRep W b),
      OnePoint (TrivialRep K b)))
    (smashFun hx₀' hx₀ ⟨Sum.map a id, a.continuous.sumMap continuous_id⟩ c rfl hc) rfl rfl

theorem funMap_mk (a : C(E₀, E)) (c : C(X₀, X)) (hc : c x₀' = x₀)
    (s : OnePoint (TrivialRep W b)) (e : E₀) (x : X₀) :
    funMap hx₀' hx₀ b a c hc (mk hx₀' s e x) =
      mk hx₀ (show OnePoint (TrivialRep K b) from s) (a e) (c x) := rfl

theorem funMap_base (a : C(E₀, E)) (c : C(X₀, X)) (hc : c x₀' = x₀) :
    funMap hx₀' hx₀ b a c hc Smash.base = Smash.base := rfl

end Maps

/-! ### Functoriality in the `G`-space -/

section Functor

variable {G : Type*} [Group G] {E E' E'' : Type*} [TopologicalSpace E] [MulAction G E]
  [TopologicalSpace E'] [MulAction G E'] [TopologicalSpace E''] [MulAction G E''] {X : Type*}
  [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ)

/-- The pointed `G`-map `E⁺ ∧ X → E'⁺ ∧ X` of a `G`-map `E → E'`. -/
def _root_.TopComb.HalfSmash.map (φ : EquivariantMap G E E') :
    PointedEquivariantMap G (HalfSmash E hx₀) (HalfSmash E' hx₀) Smash.base Smash.base :=
  ⟨⟨smashFun hx₀ hx₀ ⟨Sum.map φ id, φ.continuous.sumMap continuous_id⟩ (.id X) rfl rfl,
    fun g z ↦ by
      induction z using Smash.mk_induction with
      | h e x =>
        rcases e with e | ⟨⟩
        · exact congrArg (fun e ↦ Smash.mk (Sum.inl e : AddBasepoint E') (g • x)) (φ.map_smul g e)
        · rfl⟩, rfl⟩

/-- The pointed `G`-map `Sᵇ ∧ (E⁺ ∧ X) → Sᵇ ∧ (E'⁺ ∧ X)` of a `G`-map `E → E'`. -/
def map (φ : EquivariantMap G E E') :
    PointedEquivariantMap G (SphereHalfSmash E hx₀ b) (SphereHalfSmash E' hx₀ b) Smash.base
      Smash.base :=
  repSmashMap (HalfSmash.fix E hx₀) (HalfSmash.fix E' hx₀) (TrivialRep G b) (HalfSmash.map hx₀ φ)

theorem map_mk (φ : EquivariantMap G E E') (s : OnePoint (TrivialRep G b)) (e : E) (x : X) :
    (map hx₀ b φ).1 (mk hx₀ s e x) = mk hx₀ s (φ e) x := rfl

theorem map_id : map hx₀ b (.id G E) = .id G Smash.base :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    induction z using induction with
    | hbase => rfl
    | hmk s e x => rfl)

theorem map_comp (ψ : EquivariantMap G E' E'') (φ : EquivariantMap G E E') :
    map hx₀ b (ψ.comp φ) = (map hx₀ b ψ).comp (map hx₀ b φ) :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    induction z using induction with
    | hbase => rfl
    | hmk s e x => rfl)

/-- A homotopy `I × E → E'` gives a homotopy `I × (Sᵇ ∧ (E⁺ ∧ X)) → Sᵇ ∧ (E'⁺ ∧ X)`. -/
def family (a : C(I × E, E')) :
    C(I × SphereHalfSmash E hx₀ b, SphereHalfSmash E' hx₀ b) :=
  smashFamily (HalfSmash.fix E hx₀) (HalfSmash.fix E' hx₀) .snd
    (smashFamily hx₀ hx₀ ⟨fun p : I × AddBasepoint E ↦
        (p.2.elim (fun e ↦ Sum.inl (a (p.1, e))) Sum.inr : AddBasepoint E'),
      (Homeomorph.prodSumDistrib (X := I) (Y := E) (Z := Unit)).symm.isQuotientMap
        |>.continuous_iff.2 (continuous_sum_dom.2 ⟨continuous_inl.comp a.continuous,
          (continuous_const : Continuous fun _ : I × Unit ↦ (Sum.inr () : AddBasepoint E'))⟩)⟩
      .snd (fun _ ↦ rfl) fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

theorem family_mk (a : C(I × E, E')) (t : I) (s : OnePoint (TrivialRep G b)) (e : E) (x : X) :
    family hx₀ b a (t, mk hx₀ s e x) = mk hx₀ s (a (t, e)) x := rfl

theorem family_base (a : C(I × E, E')) (t : I) :
    family hx₀ b a (t, Smash.base) = Smash.base := rfl

/-- `G`-homotopic maps `E → E'` give homotopic pointed `G`-maps. -/
theorem map_homotopic {φ ψ : EquivariantMap G E E'} (h : EquivariantHomotopic φ ψ) :
    PointedEquivariantHomotopic (map hx₀ b φ) (map hx₀ b ψ) := by
  obtain ⟨h⟩ := h
  refine ⟨{
    toContinuousMap := family hx₀ b h.toContinuousMap
    map_zero_left := fun z ↦ ?_
    map_one_left := fun z ↦ ?_
    prop' := fun t g z ↦ ?_ }, fun _ ↦ rfl⟩
  · induction z using induction with
    | hbase => rfl
    | hmk s e x => exact congrArg (fun e ↦ mk hx₀ s e x) (h.apply_zero e)
  · induction z using induction with
    | hbase => rfl
    | hmk s e x => exact congrArg (fun e ↦ mk hx₀ s e x) (h.apply_one e)
  · induction z using induction with
    | hbase => rfl
    | hmk s e x =>
      refine (congrArg (fun z ↦ family hx₀ b h.toContinuousMap (t, z))
        (smul_mk g s e x)).trans ?_
      refine Eq.trans ?_ (smul_mk g s (h (t, e)) x).symm
      exact congrArg (fun e ↦ mk hx₀ s e (g • x)) (h.map_smul t g e)

end Functor

end SphereHalfSmash

/-! ### Models of the fixed point spaces -/

section Restrict

variable {G : Type*} [Group G] (N : Subgroup G) {S X : Type*} [TopologicalSpace S] [MulAction G S]
  {s₀ : S} (hs₀ : ∀ g : G, g • s₀ = s₀) [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- The smash product of the restrictions to `N` is the restriction of the smash product. -/
def Smash.resHomeomorph : Smash (resFix N hs₀) (resFix N hx₀) ≃ₜ Smash hs₀ hx₀ where
  toFun := smashFun (resFix N hx₀) hx₀ (.id S) (.id X) rfl rfl
  invFun := smashFun hx₀ (resFix N hx₀) (.id S) (.id X) rfl rfl
  left_inv z := by
    induction z using Smash.mk_induction with
    | h s x => rfl
  right_inv z := by
    induction z using Smash.mk_induction with
    | h s x => rfl
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

theorem Smash.resHomeomorph_mk (s : S) (x : X) :
    Smash.resHomeomorph N hs₀ hx₀ (Smash.mk s x) = Smash.mk s x := rfl

theorem Smash.resHomeomorph_smul (k : N) (z : Smash (resFix N hs₀) (resFix N hx₀)) :
    Smash.resHomeomorph N hs₀ hx₀ (k • z) = k • Smash.resHomeomorph N hs₀ hx₀ z := by
  induction z using Smash.mk_induction with
  | h s x => rfl

end Restrict

namespace FixedModel

variable {G W : Type*} [Group G] [Group W] {N : Subgroup G} {φ : N →* W} {S₀ S X₀ X E₀ E : Type*}
  [TopologicalSpace S₀] [MulAction W S₀] [TopologicalSpace S] [MulAction G S] {s₀' : S₀} {s₀ : S}
  [TopologicalSpace X₀] [MulAction W X₀] [TopologicalSpace X] [MulAction G X] {x₀' : X₀} {x₀ : X}
  [TopologicalSpace E₀] [MulAction W E₀] [TopologicalSpace E] [MulAction G E]

/-- **The smash product of two models**, for the restrictions of `G`-spaces to `N`. -/
def smashRes (j : FixedModel φ s₀' s₀) (i : FixedModel φ x₀' x₀) (hs₀' : ∀ w : W, w • s₀' = s₀')
    (hs₀ : ∀ g : G, g • s₀ = s₀) (hx₀' : ∀ w : W, w • x₀' = x₀') (hx₀ : ∀ g : G, g • x₀ = x₀) :
    FixedModel φ (Smash.base : Smash hs₀' hx₀') (Smash.base : Smash hs₀ hx₀) :=
  (j.smash (hs₀' := hs₀') (hs₀ := resFix N hs₀) i hx₀' (resFix N hx₀)).transHomeomorph
    (Smash.resHomeomorph N hs₀ hx₀) (Smash.resHomeomorph_smul N hs₀ hx₀) rfl

theorem smashRes_mk (j : FixedModel φ s₀' s₀) (i : FixedModel φ x₀' x₀)
    (hs₀' : ∀ w : W, w • s₀' = s₀') (hs₀ : ∀ g : G, g • s₀ = s₀) (hx₀' : ∀ w : W, w • x₀' = x₀')
    (hx₀ : ∀ g : G, g • x₀ = x₀) (s : S₀) (x : X₀) :
    (j.smashRes i hs₀' hs₀ hx₀' hx₀).toMap (Smash.mk s x) = Smash.mk (j.toMap s) (i.toMap x) :=
  rfl

/-- The spheres with trivial action correspond to each other. -/
def sphere (φ : N →* W) (b : ℕ) :
    FixedModel φ (∞ : OnePoint (TrivialRep W b)) (∞ : OnePoint (TrivialRep G b)) where
  toMap := (ContinuousMap.id (OnePoint (Fin b → ℝ)))
  map_base := rfl
  isClosedEmbedding := .id
  map_smul k s := by cases s <;> rfl
  exists_eq s _ := ⟨s, rfl⟩
  isClosed_base := OnePoint.isClosed_infty

/-- A closed embedding `a : E₀ → E` onto the fixed points of the kernel of `φ` gives a model of the
fixed points of `E⁺`. -/
def addBasepoint (a : C(E₀, E)) (ha : IsClosedEmbedding a)
    (haG : ∀ (k : N) e, a (φ k • e) = k • a e)
    (hae : ∀ e, (∀ k : N, φ k = 1 → k • e = e) → ∃ e', a e' = e) :
    FixedModel φ (Sum.inr () : AddBasepoint E₀) (Sum.inr () : AddBasepoint E) where
  toMap := ⟨Sum.map a id, a.continuous.sumMap continuous_id⟩
  map_base := rfl
  isClosedEmbedding := .of_continuous_injective_isClosedMap
    (a.continuous.sumMap continuous_id) (ha.injective.sumMap injective_id)
    (ha.isClosedMap.sumMap .id)
  map_smul k e := by
    rcases e with e | ⟨⟩
    · exact congrArg Sum.inl (haG k e)
    · rfl
  exists_eq e he := by
    rcases e with e | ⟨⟩
    · obtain ⟨e', h⟩ := hae e fun k hk ↦ Sum.inl_injective (he k hk)
      exact ⟨Sum.inl e', congrArg Sum.inl h⟩
    · exact ⟨Sum.inr (), rfl⟩
  isClosed_base := by
    have h := isClosedMap_inr (X := E) (Y := Unit) _ isClosed_univ
    rwa [image_univ, range_unique] at h

/-- **The fixed points of `Sᵇ ∧ (E⁺ ∧ X)`.** -/
def sphereHalfSmash (i : FixedModel φ x₀' x₀) (b : ℕ) (hx₀' : ∀ w : W, w • x₀' = x₀')
    (hx₀ : ∀ g : G, g • x₀ = x₀) (a : C(E₀, E)) (ha : IsClosedEmbedding a)
    (haG : ∀ (k : N) e, a (φ k • e) = k • a e)
    (hae : ∀ e, (∀ k : N, φ k = 1 → k • e = e) → ∃ e', a e' = e) :
    FixedModel φ (Smash.base : SphereHalfSmash E₀ hx₀' b)
      (Smash.base : SphereHalfSmash E hx₀ b) :=
  (sphere φ b).smashRes ((addBasepoint a ha haG hae).smashRes i AddBasepoint.smul_base
    AddBasepoint.smul_base hx₀' hx₀) onePoint_smul_infty onePoint_smul_infty
      (HalfSmash.fix E₀ hx₀') (HalfSmash.fix E hx₀)

theorem sphereHalfSmash_mk (i : FixedModel φ x₀' x₀) (b : ℕ) (hx₀' : ∀ w : W, w • x₀' = x₀')
    (hx₀ : ∀ g : G, g • x₀ = x₀) (a : C(E₀, E)) (ha : IsClosedEmbedding a)
    (haG : ∀ (k : N) e, a (φ k • e) = k • a e)
    (hae : ∀ e, (∀ k : N, φ k = 1 → k • e = e) → ∃ e', a e' = e)
    (s : OnePoint (TrivialRep W b)) (e : E₀) (x : X₀) :
    (i.sphereHalfSmash b hx₀' hx₀ a ha haG hae).toMap (SphereHalfSmash.mk hx₀' s e x) =
      SphereHalfSmash.mk hx₀ (show OnePoint (TrivialRep G b) from s) (a e) (i.toMap x) := rfl

end FixedModel

namespace SphereHalfSmash

variable {G W : Type*} [Group G] [Group W] {N : Subgroup G} {φ : N →* W} {X₀ X Q E : Type*}
  [TopologicalSpace X₀] [MulAction W X₀] [TopologicalSpace X] [MulAction G X] {x₀' : X₀} {x₀ : X}
  [TopologicalSpace Q] [MulAction W Q] [TopologicalSpace E] [MulAction G E]
  (hx₀' : ∀ w : W, w • x₀' = x₀') (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ)

/-- **The pointed `N`-map** `Sᵇ ∧ (Q⁺ ∧ X₀) → Sᵇ ∧ (E⁺ ∧ X)`, `s ∧ q ∧ x ↦ s ∧ a(q) ∧ i(x)`, for a
`W`-space `Q`, on which `N` acts through `φ : N → W`, an `N`-map `a : Q → E` and a model
`i : X₀ → X` of the fixed points of the kernel of `φ`. -/
def weylMap (i : FixedModel φ x₀' x₀) (a : C(Q, E)) (ha : ∀ (k : N) q, a (φ k • q) = k • a q) :
    PointedEquivariantMap N (Inflated φ (SphereHalfSmash Q hx₀' b)) (SphereHalfSmash E hx₀ b)
      (Inflated.of φ Smash.base) Smash.base :=
  ⟨⟨(funMap hx₀' hx₀ b a i.toMap i.map_base :
      C(SphereHalfSmash Q hx₀' b, SphereHalfSmash E hx₀ b)), fun k z ↦ by
    obtain ⟨z, rfl⟩ : ∃ z', Inflated.of φ z' = z := ⟨z, rfl⟩
    refine (?_ : funMap hx₀' hx₀ b a i.toMap i.map_base (φ k • z) =
      k • funMap hx₀' hx₀ b a i.toMap i.map_base z)
    induction z using induction with
    | hbase => rfl
    | hmk s q x =>
      rw [smul_mk, funMap_mk, ha, i.map_smul]
      exact (smul_mk (k : G) _ (a q) (i.toMap x)).symm⟩, rfl⟩

theorem weylMap_mk (i : FixedModel φ x₀' x₀) (a : C(Q, E))
    (ha : ∀ (k : N) q, a (φ k • q) = k • a q) (s : OnePoint (TrivialRep W b)) (q : Q) (x : X₀) :
    (weylMap hx₀' hx₀ b i a ha).1 (Inflated.of φ (mk hx₀' s q x)) =
      mk hx₀ (show OnePoint (TrivialRep G b) from s) (a q) (i.toMap x) := rfl

/-- Two maps on `Sᵇ ∧ (Q⁺ ∧ X₀)`, seen as an `N`-space, agree if they agree on the points
`s ∧ q ∧ x`. -/
theorem weylMap_ext {Z : Type*} [TopologicalSpace Z] [MulAction N Z] {z₀ : Z}
    {f f' : PointedEquivariantMap N (Inflated φ (SphereHalfSmash Q hx₀' b)) Z
      (Inflated.of φ Smash.base) z₀} (h : ∀ s q x, f.1 (Inflated.of φ (mk hx₀' s q x)) =
        f'.1 (Inflated.of φ (mk hx₀' s q x))) : f = f' :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    obtain ⟨z, rfl⟩ : ∃ z', Inflated.of φ z' = z := ⟨z, rfl⟩
    induction z using induction with
    | hbase => exact f.2.trans f'.2.symm
    | hmk s q x => exact h s q x)

end SphereHalfSmash

end TopComb
