module

public import TopComb.TransformationGroups.CoveringAction
public import TauCeti.AlgebraicTopology.FundamentalGroup.FreeLoop
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Regular
public import TauCeti.Topology.Homotopy.Monodromy.Basic
public import Mathlib.Topology.Algebra.FilterBasis

/-!
# The group of all lifts of an action to a regular covering

Theorem I.9.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), for a topological group `G` (not necessarily connected) that is locally path connected and
semilocally simply connected, acting effectively on a path connected, locally path connected space
`X`, and a regular covering `p : X' → X` with path connected total space.

* `PreservesCoveringLoops hp f`: the map `f : X → X` preserves the image of `[S¹, X'] → [S¹, X]`
  (free loops, up to free homotopy).
* `exists_lift_of_preservesLoops`: for a regular covering such a map lifts through `p`, with a
  prescribed value at one point.
* `coveringLifts G p`: the group of homeomorphisms of `X'` covering elements of `G`;
  `CoveringLiftGroup G hp` is this group with the topology in which the image of the universal
  covering group `G*` (acting by Theorem I.9.1, `CoveringLiftGroup.ofUniversalCover`) is open and
  carries the topology of `G*` near `1` (`CoveringLiftGroup.nhds_one`). It is a topological group
  acting continuously and effectively on `X'`; the projection `CoveringLiftGroup.proj` to `G` is
  continuous and open, onto when every element of `G` preserves the image of `[S¹, X']`
  (`CoveringLiftGroup.surjective_proj`), and then a covering map
  (`CoveringLiftGroup.isCoveringMap_proj`), with kernel the deck transformations
  (`CoveringLiftGroup.bijective_kerToDeck_proj`).
* `preservesCoveringLoops_of_surjective`: conversely, a covering action of a group mapping onto
  `G` forces the condition.
-/
@[expose] public section

noncomputable section

open Set Topology Function Pointwise

namespace TopComb

open TauCeti

section FreeLoops

variable {X : Type*} [TopologicalSpace X] {X' : Type*} [TopologicalSpace X'] {p : X' → X}

/-- A loop read as a map of the circle is natural in the space. -/
theorem Path.toCircle_map {Y : Type*} [TopologicalSpace Y] {x : X} (γ : Path x x) (f : C(X, Y)) :
    (γ.map f.continuous).toCircle = f.comp γ.toCircle := by
  ext z
  obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
  simp [Path.toCircle_unitToCircle]

/-- **The condition of Theorem I.9.3 for one map** (Bredon, *Introduction to Compact
Transformation Groups*, p. 66). The map `f : X → X` preserves the image of `[S¹, X'] → [S¹, X]`:
for every free loop `γ'` of `X'`, the free loop `f ∘ p ∘ γ'` is freely homotopic (joined in the
free loop space `C(S¹, X)`) to `p ∘ δ'` for a free loop `δ'` of `X'`. -/
def PreservesCoveringLoops (hp : IsCoveringMap p) (f : C(X, X)) : Prop :=
  ∀ γ' : C(Circle, X'), ∃ δ' : C(Circle, X'),
    Joined (f.comp ((⟨p, hp.continuous⟩ : C(X', X)).comp γ'))
      ((⟨p, hp.continuous⟩ : C(X', X)).comp δ')

/-- For a regular covering, the loop `χ (p ∘ δ') χ⁻¹` at `p e` obtained from a free loop `δ'` of
`X'` and a path `χ` lies in `p_* π₁(X', e)`. -/
theorem mem_range_of_regular (hp : IsCoveringMap p) (hreg : Deck.IsRegular p) {x : X} {e : X'}
    (he : p e = x) (δ' : C(Circle, X'))
    (χ : Path x (((⟨p, hp.continuous⟩ : C(X', X)).comp δ') 1)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((χ.trans ((⟨p, hp.continuous⟩ : C(X', X)).comp δ').toBasedLoop).trans χ.symm)) ∈
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he).range := by
  let e' : p ⁻¹' {x} := ⟨e, he⟩
  rw [← IsCoveringMap.monodromy_eq_self_iff_mem_range hp e']
  change hp.monodromy (Path.Homotopic.Quotient.mk ((χ.trans
    ((⟨p, hp.continuous⟩ : C(X', X)).comp δ').toBasedLoop).trans χ.symm)) e' = e'
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    hp.monodromy_trans_apply, hp.monodromy_trans_apply]
  set y := hp.monodromy (Path.Homotopic.Quotient.mk χ) e'
  have hy : hp.monodromy (Path.Homotopic.Quotient.mk
      ((⟨p, hp.continuous⟩ : C(X', X)).comp δ').toBasedLoop) y = y := by
    obtain ⟨T, hT⟩ := hreg.exists_apply_eq (e := δ' 1) (e' := y.1) y.2.symm
    let D : Path y.1 y.1 :=
      { toFun := fun t ↦ (T : X' ≃ₜ X') (δ' (TauCeti.unitToCircle t))
        continuous_toFun := by fun_prop
        source' := by simpa using hT
        target' := by simpa using hT }
    rw [IsCoveringMap.monodromy_eq_self_iff_mem_range hp y]
    have hy2 : p y.1 = ((⟨p, hp.continuous⟩ : C(X', X)).comp δ') 1 := y.2
    change _ ∈ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hy2).range
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk D), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    refine CategoryTheory.End.ext ?_
    change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk D)
        ⟨p, hp.continuous⟩).cast _ _ =
      Path.Homotopic.Quotient.mk ((⟨p, hp.continuous⟩ : C(X', X)).comp δ').toBasedLoop
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    ext t
    rw [Path.cast_coe, ContinuousMap.toBasedLoop_apply]
    exact congrFun (deck.comp_eq T) _
  rw [hy, ← hp.monodromy_trans_apply, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, hp.monodromy_refl, id]

variable [PathConnectedSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **Lifting a map preserving the loops of a regular covering** (Bredon, *Introduction to
Compact Transformation Groups*, p. 66). Let `p : X' → X` be a regular covering. If
`f : X → X` preserves the image of `[S¹, X'] → [S¹, X]`, then `f ∘ p` lifts to a map
`X' → X'` taking `x₀'` to any prescribed point `x₁'` over `f (p x₀')`. -/
theorem exists_lift_of_preservesLoops (hp : IsCoveringMap p) (hreg : Deck.IsRegular p)
    {f : C(X, X)} (hf : PreservesCoveringLoops hp f) {x₀' x₁' : X'} (h : p x₁' = f (p x₀')) :
    ∃ F : C(X', X'), F x₀' = x₁' ∧ p ∘ F = f ∘ p := by
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  let P : C(X', X) := ⟨p, hp.continuous⟩
  suffices hle : (FundamentalGroup.map (f.comp P) x₀').range ≤
      (FundamentalGroup.mapOfEq P h).range by
    obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le
      (f := f.comp P) (a₀ := x₀') (e₀ := x₁') h hle
    exact ⟨F, hF₀, hF⟩
  rintro _ ⟨γ, rfl⟩
  have hN := (IsCoveringMap.isRegular_iff_normal_range hp (⟨x₁', h⟩ : p ⁻¹' {f (p x₀')})).1 hreg
  rw [← FundamentalGroup.fromPath_mk_out γ, TauCeti.FundamentalGroup.map_fromPath]
  set c := Quotient.out (FundamentalGroup.toPath γ)
  let ℓ := c.map (f.comp P).continuous
  obtain ⟨δ', hJ⟩ := hf c.toCircle
  let χ : Path (f (p x₀')) ((P.comp δ') 1) := PathConnectedSpace.somePath _ _
  have hJ₂ := ContinuousMap.joined_toCircle_trans_trans_symm_toBasedLoop (P.comp δ') χ
  have hℓ : ℓ.toCircle = f.comp (P.comp c.toCircle) := by
    rw [Path.toCircle_map]
    rfl
  have hconj := Path.joined_toCircle_iff_isConj.1 ((hℓ ▸ hJ).trans hJ₂.symm)
  have hmem := mem_range_of_regular hp hreg h δ' χ
  obtain ⟨d, hd⟩ := isConj_iff.1 hconj
  have := hN.conj_mem _ hmem d⁻¹
  rw [← hd] at this
  simpa [mul_assoc] using this

end FreeLoops

section Lifts

variable (G : Type*) [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {X' : Type*} [TopologicalSpace X'] (p : X' → X)

/-- **The group of all lifts** (Bredon, *Introduction to Compact Transformation Groups*, p. 65):
the homeomorphisms of `X'` covering the action of an element of `G` on `X`. -/
def coveringLifts : Subgroup (X' ≃ₜ X') where
  carrier := {h | ∃ g : G, ∀ x', p (h x') = g • p x'}
  one_mem' := ⟨1, fun x' ↦ by simp⟩
  mul_mem' := by
    rintro a b ⟨g, hg⟩ ⟨k, hk⟩
    exact ⟨g * k, fun x' ↦ by rw [Homeomorph.mul_apply, hg, hk, mul_smul]⟩
  inv_mem' := by
    rintro a ⟨g, hg⟩
    refine ⟨g⁻¹, fun x' ↦ ?_⟩
    rw [eq_inv_smul_iff, ← hg, Homeomorph.inv_apply, Homeomorph.apply_symm_apply]

variable {G p}

omit [TopologicalSpace X] in
theorem mem_coveringLifts {h : X' ≃ₜ X'} :
    h ∈ coveringLifts G p ↔ ∃ g : G, ∀ x', p (h x') = g • p x' :=
  Iff.rfl

omit [TopologicalSpace X] in
/-- Deck transformations are lifts (of the identity). -/
theorem deck_le_coveringLifts : deck p ≤ coveringLifts G p := fun h hh ↦
  ⟨1, fun x' ↦ by rw [one_smul]; exact congrFun hh x'⟩

variable (G) in
/-- **The covering group of Theorem I.9.3** as a type: the group `coveringLifts G p` of all lifts,
to be given the topology in which the lifted action of `G*` is a local homeomorphism near `1`. -/
def CoveringLiftGroup (_hp : IsCoveringMap p) : Type _ :=
  coveringLifts G p

namespace CoveringLiftGroup

variable (hp : IsCoveringMap p)

instance instGroup : Group (CoveringLiftGroup G hp) :=
  inferInstanceAs (Group (coveringLifts G p))

/-- An element of the covering group as a homeomorphism of `X'`. -/
def toHomeomorph (h : CoveringLiftGroup G hp) : X' ≃ₜ X' :=
  (h : coveringLifts G p).1

theorem toHomeomorph_mem (h : CoveringLiftGroup G hp) : toHomeomorph hp h ∈ coveringLifts G p :=
  (h : coveringLifts G p).2

instance instMulAction : MulAction (CoveringLiftGroup G hp) X' where
  smul h x' := toHomeomorph hp h x'
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- An element of `coveringLifts G p` as an element of the covering group. -/
def mk (h : X' ≃ₜ X') (hh : h ∈ coveringLifts G p) : CoveringLiftGroup G hp :=
  (⟨h, hh⟩ : coveringLifts G p)

@[simp]
theorem mk_smul (h : X' ≃ₜ X') (hh : h ∈ coveringLifts G p) (x' : X') :
    mk hp h hh • x' = h x' :=
  rfl

instance instFaithfulSMul : FaithfulSMul (CoveringLiftGroup G hp) X' where
  eq_of_smul_eq_smul {h₁ h₂} h :=
    (Subtype.ext (Homeomorph.ext h : toHomeomorph hp h₁ = toHomeomorph hp h₂) :
      (h₁ : coveringLifts G p) = h₂)

theorem continuous_const_smul' (h : CoveringLiftGroup G hp) :
    Continuous fun x' : X' ↦ h • x' :=
  (toHomeomorph hp h).continuous

theorem exists_smul (h : CoveringLiftGroup G hp) : ∃ g : G, ∀ x', p (h • x') = g • p x' :=
  toHomeomorph_mem hp h

/-- The elements of the covering group covering `1` are the deck transformations. -/
theorem exists_mk_eq_of_deck (T : deck p) :
    ∃ h : CoveringLiftGroup G hp, ∀ x', h • x' = (T : X' ≃ₜ X') x' :=
  ⟨mk hp T (deck_le_coveringLifts T.2), fun _ ↦ rfl⟩

variable [FaithfulSMul G X]

omit [TopologicalSpace X] [TopologicalSpace X'] in
theorem eq_of_forall_proj_eq (hsurj : Surjective p) {h : X' → X'} {g k : G}
    (hg : ∀ x', p (h x') = g • p x') (hk : ∀ x', p (h x') = k • p x') : g = k :=
  eq_of_smul_eq_smul fun x : X ↦ by
    obtain ⟨x', rfl⟩ := hsurj x
    rw [← hg, hk]

variable [PreconnectedSpace X] [Nonempty X']

variable (G) in
/-- **The projection** `G' → G` of Theorem I.9.3, sending a lift to the element it covers. -/
def proj : CoveringLiftGroup G hp →* G where
  toFun h := Classical.choose (exists_smul hp h)
  map_one' := eq_of_forall_proj_eq hp.surjective (Classical.choose_spec (exists_smul hp 1))
    fun x' ↦ by rw [one_smul, one_smul]
  map_mul' a b := eq_of_forall_proj_eq hp.surjective
    (Classical.choose_spec (exists_smul hp (a * b))) fun x' ↦ by
      rw [mul_smul, Classical.choose_spec (exists_smul hp a),
        Classical.choose_spec (exists_smul hp b), mul_smul]

theorem proj_smul (h : CoveringLiftGroup G hp) (x' : X') : p (h • x') = proj G hp h • p x' :=
  Classical.choose_spec (exists_smul hp h) x'

theorem proj_eq {h : CoveringLiftGroup G hp} {g : G} (hg : ∀ x', p (h • x') = g • p x') :
    proj G hp h = g :=
  eq_of_forall_proj_eq hp.surjective (proj_smul hp h) hg

/-- **The kernel of the projection** consists of the deck transformations. -/
theorem proj_eq_one_iff {h : CoveringLiftGroup G hp} :
    proj G hp h = 1 ↔ p ∘ (h • ·) = p := by
  constructor
  · intro h1
    funext x'
    simp [proj_smul, h1]
  · intro hd
    exact proj_eq hp fun x' ↦ by rw [one_smul]; exact congrFun hd x'

section Surjective

variable [ContinuousConstSMul G X] [PathConnectedSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X]

omit [FaithfulSMul G X] [PreconnectedSpace X] [Nonempty X'] in
/-- **Lifting one element** (Bredon, p. 66): for a regular covering, if `g` and `g⁻¹` preserve the
image of `[S¹, X'] → [S¹, X]`, then `g` is covered by a homeomorphism of `X'` taking `x₀'` to any
prescribed point over `g • p x₀'`. -/
theorem exists_homeomorph_lift (hreg : Deck.IsRegular p) {g : G}
    (hg : PreservesCoveringLoops hp ⟨(g • ·), continuous_const_smul g⟩)
    (hg' : PreservesCoveringLoops hp ⟨(g⁻¹ • ·), continuous_const_smul g⁻¹⟩)
    {x₀' x₁' : X'} (h : p x₁' = g • p x₀') :
    ∃ T : X' ≃ₜ X', T x₀' = x₁' ∧ ∀ x', p (T x') = g • p x' := by
  obtain ⟨F, hF₀, hF⟩ := exists_lift_of_preservesLoops hp hreg hg h
  obtain ⟨F', hF'₀, hF'⟩ := exists_lift_of_preservesLoops hp hreg hg' (x₀' := x₁') (x₁' := x₀')
    (by rw [h]; exact (inv_smul_smul g _).symm)
  have hFx (x' : X') : p (F x') = g • p x' := congrFun hF x'
  have hF'x (x' : X') : p (F' x') = g⁻¹ • p x' := congrFun hF' x'
  have h₁ : ⇑F' ∘ ⇑F = id := hp.eq_of_comp_eq (by fun_prop) continuous_id
    (funext fun x' ↦ by simp [hFx, hF'x]) x₀' (by simp [hF₀, hF'₀])
  have h₂ : ⇑F ∘ ⇑F' = id := hp.eq_of_comp_eq (by fun_prop) continuous_id
    (funext fun x' ↦ by simp [hFx, hF'x]) x₁' (by simp [hF₀, hF'₀])
  exact ⟨{ toFun := F
           invFun := F'
           left_inv := congrFun h₁
           right_inv := congrFun h₂
           continuous_toFun := F.continuous
           continuous_invFun := F'.continuous }, hF₀, hFx⟩

/-- **The projection is onto** when every element of `G` preserves the image of
`[S¹, X'] → [S¹, X]` and the covering is regular (Bredon, p. 66). -/
theorem surjective_proj (hreg : Deck.IsRegular p)
    (hG : ∀ g : G, PreservesCoveringLoops hp ⟨(g • ·), continuous_const_smul g⟩) :
    Surjective (proj G hp) := by
  intro g
  obtain ⟨x₀'⟩ := (inferInstance : Nonempty X')
  obtain ⟨x₁', hx⟩ := hp.surjective (g • p x₀')
  obtain ⟨T, -, hT⟩ := exists_homeomorph_lift hp hreg (hG g) (hG g⁻¹) hx
  exact ⟨mk hp T ⟨g, hT⟩, proj_eq hp hT⟩

end Surjective

end CoveringLiftGroup

end Lifts

section Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyPathConnectedSpace G] [SemilocallySimplyConnectedSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [LocallyPathConnectedSpace X]
  {X' : Type*} [TopologicalSpace X'] [PathConnectedSpace X'] {p : X' → X}

namespace CoveringLiftGroup

variable (hp : IsCoveringMap p)

variable (G) in
/-- The lifted action of `G*` (Theorem I.9.1) as a homomorphism into the group of all lifts. -/
def ofUniversalCover : UniversalCover (1 : G) →* CoveringLiftGroup G hp where
  toFun g := mk hp
      { toEquiv := coveringLiftPerm G hp g
        continuous_toFun := by
          change Continuous fun x' ↦ coveringLift G hp (g, x')
          fun_prop
        continuous_invFun := by
          change Continuous fun x' ↦ coveringLift G hp (g⁻¹, x')
          fun_prop }
      ⟨g.proj, fun x' ↦ coveringLift_proj hp g x'⟩
  map_one' := eq_of_smul_eq_smul fun x' : X' ↦ coveringLift_one hp x'
  map_mul' g h := eq_of_smul_eq_smul fun x' : X' ↦ coveringLift_mul hp g h x'

theorem ofUniversalCover_smul (g : UniversalCover (1 : G)) (x' : X') :
    ofUniversalCover G hp g • x' = coveringLift G hp (g, x') :=
  rfl

/-- **Normality of `G₀'`** (Bredon, p. 65): conjugation by a lift preserves the image of `G*`,
through a continuous self-map of `G*` fixing `1`. -/
theorem exists_conj (x : CoveringLiftGroup G hp) :
    ∃ c : C(UniversalCover (1 : G), UniversalCover (1 : G)), c 1 = 1 ∧
      ∀ g, x * ofUniversalCover G hp g * x⁻¹ = ofUniversalCover G hp (c g) := by
  obtain ⟨g₀, hg₀⟩ := exists_smul hp x
  obtain ⟨c, ⟨hc1, hc⟩, -⟩ :=
    (UniversalCover.isCoveringMap (1 : G)).existsUnique_continuousMap_lifts
      ⟨fun g : UniversalCover (1 : G) ↦ g₀ * g.proj * g₀⁻¹, by fun_prop⟩ 1 1 (by simp)
  have hcg (g : UniversalCover (1 : G)) : (c g).proj = g₀ * g.proj * g₀⁻¹ := congrFun hc g
  have hinv (y : X') : p (x⁻¹ • y) = g₀⁻¹ • p y := by
    rw [eq_inv_smul_iff, ← hg₀, smul_inv_smul]
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X')
  have hx := continuous_const_smul' hp x
  have hx' := continuous_const_smul' hp x⁻¹
  have key : (fun q : UniversalCover (1 : G) × X' ↦ x • coveringLift G hp (q.1, x⁻¹ • q.2)) =
      fun q ↦ coveringLift G hp (c q.1, q.2) := by
    refine hp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ (1, x₀) ?_
    · funext q
      simp only [comp_apply, hg₀, coveringLift_proj hp, hinv, hcg, mul_smul]
    · simp [hc1, coveringLift_one]
  refine ⟨c, hc1, fun g ↦ eq_of_smul_eq_smul fun x' : X' ↦ ?_⟩
  rw [mul_smul, mul_smul]
  exact congrFun key (g, x')

variable (G) in
/-- The neighbourhood basis of `1` in the covering group: the images of the neighbourhoods of `1`
in `G*`. -/
@[instance_reducible]
def filterBasis : GroupFilterBasis (CoveringLiftGroup G hp) where
  sets := {U | ∃ W ∈ 𝓝 (1 : UniversalCover (1 : G)), ofUniversalCover G hp '' W = U}
  nonempty := ⟨_, univ, Filter.univ_mem, rfl⟩
  inter_sets := by
    rintro _ _ ⟨W₁, h₁, rfl⟩ ⟨W₂, h₂, rfl⟩
    exact ⟨_, ⟨W₁ ∩ W₂, Filter.inter_mem h₁ h₂, rfl⟩, image_inter_subset _ _ _⟩
  one' := by
    rintro _ ⟨W, hW, rfl⟩
    exact ⟨1, mem_of_mem_nhds hW, map_one _⟩
  mul' := by
    rintro _ ⟨W, hW, rfl⟩
    obtain ⟨V, hV, hVW⟩ := exists_nhds_one_split hW
    refine ⟨_, ⟨V, hV, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, hVW a ha b hb, map_mul _ a b⟩
  inv' := by
    rintro _ ⟨W, hW, rfl⟩
    refine ⟨_, ⟨W⁻¹, inv_mem_nhds_one _ hW, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, ha, map_inv _ a⟩
  conj' x := by
    rintro _ ⟨W, hW, rfl⟩
    obtain ⟨c, hc1, hc⟩ := exists_conj hp x
    refine ⟨_, ⟨c ⁻¹' W, c.continuous.continuousAt.preimage_mem_nhds (by rwa [hc1]), rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨c a, ha, (hc a).symm⟩

/-- **The topology of the covering group** (Bredon, p. 65): the image of `G*` is open and carries
the topology of the lifted action of `G*`. -/
instance instTopologicalSpace : TopologicalSpace (CoveringLiftGroup G hp) :=
  (filterBasis G hp).topology

instance instIsTopologicalGroup : IsTopologicalGroup (CoveringLiftGroup G hp) :=
  (filterBasis G hp).isTopologicalGroup

theorem nhds_one :
    𝓝 (1 : CoveringLiftGroup G hp) = Filter.map (ofUniversalCover G hp) (𝓝 1) := by
  rw [(filterBasis G hp).nhds_one_eq]
  ext s
  rw [FilterBasis.mem_filter_iff, Filter.mem_map]
  constructor
  · rintro ⟨_, ⟨W, hW, rfl⟩, hs⟩
    exact Filter.mem_of_superset hW (image_subset_iff.1 hs)
  · intro hs
    exact ⟨_, ⟨_, hs, rfl⟩, image_preimage_subset _ _⟩

theorem nhds_eq (h : CoveringLiftGroup G hp) :
    𝓝 h = Filter.map (fun g ↦ h * ofUniversalCover G hp g) (𝓝 1) := by
  rw [← map_mul_left_nhds_one h, nhds_one, Filter.map_map]
  rfl

instance instContinuousSMul : ContinuousSMul (CoveringLiftGroup G hp) X' := by
  refine ⟨continuous_iff_continuousAt.2 fun q ↦ ?_⟩
  obtain ⟨h, x'⟩ := q
  have hc : Continuous fun q : UniversalCover (1 : G) × X' ↦ h • coveringLift G hp q :=
    (continuous_const_smul' hp h).comp (coveringLift G hp).continuous
  have ht := hc.tendsto (1, x')
  simp only [coveringLift_one] at ht
  have hf : ((fun q : CoveringLiftGroup G hp × X' ↦ q.1 • q.2) ∘
      Prod.map (fun g ↦ h * ofUniversalCover G hp g) id) = fun q ↦ h • coveringLift G hp q :=
    rfl
  rw [ContinuousAt, nhds_prod_eq, nhds_eq hp h, Filter.prod_map_left, Filter.tendsto_map'_iff, hf,
    ← nhds_prod_eq]
  exact ht

variable [FaithfulSMul G X] [PreconnectedSpace X]

theorem proj_ofUniversalCover (g : UniversalCover (1 : G)) :
    proj G hp (ofUniversalCover G hp g) = g.proj :=
  proj_eq hp fun x' ↦ coveringLift_proj hp g x'

theorem proj_comp_mul (h : CoveringLiftGroup G hp) :
    (proj G hp ∘ fun g ↦ h * ofUniversalCover G hp g) = fun g ↦ proj G hp h * g.proj :=
  funext fun g ↦ by simp [proj_ofUniversalCover]

theorem continuous_proj : Continuous (proj G hp) := by
  refine continuous_iff_continuousAt.2 fun h ↦ ?_
  rw [ContinuousAt, nhds_eq hp h, Filter.tendsto_map'_iff, proj_comp_mul]
  have : Continuous fun g : UniversalCover (1 : G) ↦ proj G hp h * g.proj := by fun_prop
  simpa [UniversalCover.proj_one] using this.tendsto 1

theorem isOpenMap_proj : IsOpenMap (proj G hp) := by
  refine IsOpenMap.of_nhds_le fun h ↦ ?_
  rw [nhds_eq hp h, Filter.map_map, proj_comp_mul, ← map_mul_left_nhds_one]
  have hle := (UniversalCover.isOpenMap_proj (1 : G)).nhds_le 1
  rw [UniversalCover.proj_one] at hle
  calc Filter.map (proj G hp h * ·) (𝓝 1)
      ≤ Filter.map (proj G hp h * ·) (Filter.map UniversalCover.proj (𝓝 1)) :=
        Filter.map_mono hle
    _ = Filter.map (fun g : UniversalCover (1 : G) ↦ proj G hp h * g.proj) (𝓝 1) :=
        Filter.map_map

/-- **The covering group covers `G`** (Bredon, p. 65): under the condition of Theorem I.9.3, the
projection `G' → G` is a surjective covering homomorphism with discrete kernel. -/
theorem isCoveringMap_proj [PathConnectedSpace X] (hreg : Deck.IsRegular p)
    (hG : ∀ g : G, PreservesCoveringLoops hp ⟨(g • ·), continuous_const_smul g⟩) :
    IsCoveringMap (proj G hp) := by
  have hq : IsQuotientMap (proj G hp) :=
    (isOpenMap_proj hp).isQuotientMap (continuous_proj hp) (surjective_proj hp hreg hG)
  refine (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom ?_).isCoveringMap
  rw [SetLike.isDiscrete_iff_discreteTopology]
  refine discreteTopology_of_isOpen_singleton_one ?_
  let K := (UniversalCover.projHom (G := G) : UniversalCover (1 : G) →* G).ker
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set K))
  have h1V : (1 : UniversalCover (1 : G)) ∈ V := by
    have : (1 : K) ∈ Subtype.val ⁻¹' V := by
      rw [hVeq]
      rfl
    exact this
  have hρV : ofUniversalCover G hp '' V ∈ 𝓝 (1 : CoveringLiftGroup G hp) := by
    rw [nhds_one]
    exact Filter.image_mem_map (hV.mem_nhds h1V)
  refine isOpen_induced_iff.2 ⟨interior (ofUniversalCover G hp '' V), isOpen_interior, ?_⟩
  ext ⟨k, hk⟩
  simp only [mem_preimage, mem_singleton_iff]
  constructor
  · intro hki
    obtain ⟨v, hvV, hvk⟩ := interior_subset hki
    have hv : v ∈ K := by
      rw [UniversalCover.mem_ker_projHom, ← proj_ofUniversalCover hp, hvk]
      exact hk
    have : (⟨v, hv⟩ : K) ∈ Subtype.val ⁻¹' V := hvV
    rw [hVeq, mem_singleton_iff] at this
    have hv1 : v = 1 := congrArg Subtype.val this
    subst hv1
    exact Subtype.ext (hvk.symm.trans (map_one _))
  · intro h
    have hk1 : k = 1 := congrArg Subtype.val h
    subst hk1
    exact mem_interior_iff_mem_nhds.2 hρV

/-- **The exact sequence `1 → Δ' → G' → G → 1`** (Theorem I.9.3, p. 66): the kernel of the
projection is the group of deck transformations of `p`. -/
theorem bijective_kerToDeck_proj :
    Bijective (kerToDeck (π := proj G hp) (proj_smul hp)) := by
  refine ⟨injective_kerToDeck (proj_smul hp), fun T ↦ ?_⟩
  obtain ⟨h, hh⟩ := exists_mk_eq_of_deck (G := G) hp T
  have hker : h ∈ (proj G hp).ker :=
    (proj_eq_one_iff hp).2 (funext fun x' ↦ by rw [comp_apply, hh]; exact congrFun T.2 x')
  exact ⟨⟨h, hker⟩, Subtype.ext (Homeomorph.ext fun x' ↦ by rw [kerToDeck_apply, hh])⟩

end CoveringLiftGroup

end Topology

section Necessity

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {X' : Type*} [TopologicalSpace X'] {p : X' → X}

/-- **Necessity in Theorem I.9.3** (Bredon, *Introduction to Compact Transformation Groups*,
p. 66): if a group `G'` acts on `X'` by homeomorphisms, covering the action of `G` through a
surjective homomorphism `π : G' → G`, then every element of `G` preserves the image of
`[S¹, X'] → [S¹, X]`. -/
theorem preservesCoveringLoops_of_surjective (hp : IsCoveringMap p) {G' : Type*} [Group G']
    [MulAction G' X'] [ContinuousConstSMul G' X'] {π : G' →* G} (hπ : Surjective π)
    (hcov : ∀ (g' : G') (x' : X'), p (g' • x') = π g' • p x') (g : G) :
    PreservesCoveringLoops hp ⟨(g • ·), continuous_const_smul g⟩ := by
  obtain ⟨g', rfl⟩ := hπ g
  intro γ'
  refine ⟨⟨fun z ↦ g' • γ' z, by fun_prop⟩, ?_⟩
  have : (⟨(π g' • ·), continuous_const_smul _⟩ : C(X, X)).comp
      ((⟨p, hp.continuous⟩ : C(X', X)).comp γ') =
      (⟨p, hp.continuous⟩ : C(X', X)).comp ⟨fun z ↦ g' • γ' z, by fun_prop⟩ := by
    ext z
    simp [hcov]
  rw [this]

end Necessity

end TopComb
