module

public import TauCeti.AlgebraicTopology.UniversalCover.Group
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed
public import TauCeti.Topology.IsLocalHomeomorph
public import TauCeti.Topology.Covering.Clopen
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Lifting group actions to covering spaces

Section I.9 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), for a topological group `G` that is locally path connected and semilocally simply
connected, so that its universal covering group `G* = TauCeti.UniversalCover (1 : G)` is a
topological group covering the identity path component (`TauCeti.UniversalCover.projHom`). This is
what the book uses of a Lie group (p. 62). `G` acts on a locally path connected space `X`, and
`p : X' → X` is a covering map with path connected total space `X'`.

* `existsUnique_lift_prod`: a map `S × A → X` with `S` simply connected whose restriction to
  `{s₀} × A` lifts through `p` lifts uniquely.
* `coveringLift G hp : C(G* × X', X')`: the unique map covering `(g*, x') ↦ π(g*) • p x'` that
  is the identity on `{1} × X'` (`coveringLift_one`). It is an action (`coveringLift_mul`),
  characterized by covering the action and fixing one point of `{1} × X'`
  (`coveringLift_eq_of_lifts`), and it commutes with deck transformations (`coveringLift_deck`).
* For a group `K` acting on `X'` and covering the action of `G` through `π : K →* G`: the kernel
  of `π` acts by deck transformations (`kerToDeck`, injective for an effective action,
  `injective_kerToDeck`), so it is finite, and so are the fibres of `π`, when a fibre of `p` is
  (`finite_ker_of_finite_fiber`, `finite_preimage_singleton_of_finite_fiber`); for connected `K`
  and a stationary point, `π` is injective (`injective_of_mem_fixedPoints`), an isomorphism of
  topological groups when it is a covering map onto `G`
  (`exists_continuousMulEquiv_of_mem_fixedPoints`), and `F(K, X') = p⁻¹ F(G, X)`
  (`fixedPoints_eq_preimage`).
* `CoveringGroup G hp`: the covering group `G' = G*/N` of Theorem I.9.1, `N` the kernel of the
  lifted action, with its continuous effective action on `X'`. If `G` acts effectively on the
  connected space `X`: the projection `coveringGroupProj G hp : G' →* G` is continuous and covers
  the action (`coveringGroupProj_smul`); for connected `G` it is a covering map
  (`isCoveringMap_coveringGroupProj`), and `G'` is unique up to isomorphism over `G`
  (`exists_continuousMulEquiv_coveringGroup`).
* Theorem I.9.2: `exists_lift_fixing_iff` (a map fixing `p x₀'` lifts to one fixing `x₀'` iff it
  preserves `p_* π₁(X', x₀')`), `exists_mulAction_lift_fixing_iff` (an action of `G`, not
  necessarily connected, fixing `x₀'` and covering the action exists iff `p_* π₁(X', x₀')` is
  invariant, `IsLiftInvariant`), `eq_of_lifts_fixing` (uniqueness), with continuity from the
  lifted action of `G*` on the identity path component (`continuous_stationaryLift`).

The covering space `X'` is assumed path connected (for the locally path connected spaces of the
section, the same as connected).
-/

@[expose] public section

noncomputable section

open Set Topology Function

namespace TopComb

open TauCeti

section LiftProd

variable {S A E X : Type*} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace E]
  [TopologicalSpace X] {p : E → X}

/-- **Lifting maps on a product with a simply connected factor.** Let `p : E → X` be a covering
map, `S` simply connected and locally path connected, and `A` path connected and locally path
connected. If a map `f : S × A → X` restricted to `{s₀} × A` lifts through `p` to `φ`, then `f`
has a unique lift taking `(s₀, a₀)` to `φ a₀`. -/
theorem existsUnique_lift_prod (hp : IsCoveringMap p) [SimplyConnectedSpace S]
    [LocallyPathConnectedSpace S] [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    (f : C(S × A, X)) (s₀ : S) (φ : C(A, E)) (hφ : ∀ a, p (φ a) = f (s₀, a)) (a₀ : A) :
    ∃! F : C(S × A, E), F (s₀, a₀) = φ a₀ ∧ p ∘ F = f := by
  refine hp.existsUnique_continuousMap_lifts_of_range_le (hφ a₀) ?_
  rintro _ ⟨γ, rfl⟩
  let ι : C(A, S × A) := ⟨fun a ↦ (s₀, a), by fun_prop⟩
  let δ : FundamentalGroup A a₀ :=
    FundamentalGroup.map (ContinuousMap.snd : C(S × A, A)) (s₀, a₀) γ
  have hsnd : (ContinuousMap.snd : C(S × A, A)).comp ι = ContinuousMap.id A := rfl
  have h₁ : FundamentalGroup.map ContinuousMap.snd (ι a₀) (FundamentalGroup.map ι a₀ δ) = δ := by
    rw [← MonoidHom.comp_apply, ← FundamentalGroup.map_comp, ← FundamentalGroup.mapOfEq_rfl]
    exact (FundamentalGroup.mapOfEq_congr hsnd _ rfl δ).trans (FundamentalGroup.mapOfEq_id _ δ)
  have hγ : FundamentalGroup.map ι a₀ δ = γ := by
    apply (FundamentalGroup.prodMulEquiv s₀ a₀).injective
    rw [FundamentalGroup.prodMulEquiv_apply, FundamentalGroup.prodMulEquiv_apply]
    exact Prod.ext (Subsingleton.elim _ _) h₁
  have hfι : (⟨p, hp.continuous⟩ : C(E, X)).comp φ = f.comp ι := ContinuousMap.ext hφ
  have h₂ : FundamentalGroup.map f (ι a₀) (FundamentalGroup.map ι a₀ δ) =
      FundamentalGroup.map (f.comp ι) a₀ δ := by
    rw [FundamentalGroup.map_comp]
    rfl
  refine ⟨FundamentalGroup.map φ a₀ δ, ?_⟩
  rw [← hγ]
  refine Eq.trans ?_ h₂.symm
  rw [← FundamentalGroup.mapOfEq_rfl φ, FundamentalGroup.mapOfEq_comp,
    ← FundamentalGroup.mapOfEq_rfl (f.comp ι)]
  exact FundamentalGroup.mapOfEq_congr hfι _ _ δ

end LiftProd

section CoveringLift

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyPathConnectedSpace G] [SemilocallySimplyConnectedSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [LocallyPathConnectedSpace X]
  {X' : Type*} [TopologicalSpace X'] [PathConnectedSpace X'] {p : X' → X}

omit [IsTopologicalGroup G] [LocallyPathConnectedSpace G] [SemilocallySimplyConnectedSpace G]
  [LocallyPathConnectedSpace X] [PathConnectedSpace X'] in
variable (G) in
/-- **The map to be lifted.** The map `(g*, x') ↦ π(g*) • p x'` of `G* × X'` to `X`, where `π` is
the projection of the universal covering group `G*` of `G`. -/
def coveringLiftBase (hp : IsCoveringMap p) : C(UniversalCover (1 : G) × X', X) :=
  ⟨fun q ↦ q.1.proj • p q.2,
    ((UniversalCover.continuous_proj 1).comp continuous_fst).smul
      (hp.continuous.comp continuous_snd)⟩

omit [IsTopologicalGroup G] [LocallyPathConnectedSpace G] [SemilocallySimplyConnectedSpace G]
  [LocallyPathConnectedSpace X] [PathConnectedSpace X'] in
@[simp]
theorem coveringLiftBase_apply (hp : IsCoveringMap p) (q : UniversalCover (1 : G) × X') :
    coveringLiftBase G hp q = q.1.proj • p q.2 :=
  rfl

omit [IsTopologicalGroup G] in
variable (G) in
theorem exists_coveringLift (hp : IsCoveringMap p) :
    ∃ F : C(UniversalCover (1 : G) × X', X'),
      p ∘ F = coveringLiftBase G hp ∧ ∀ x', F (1, x') = x' := by
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X')
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := existsUnique_lift_prod hp (coveringLiftBase G hp) 1
    (ContinuousMap.id X') (fun x' ↦ by simp) x₀
  refine ⟨F, hF, fun x' ↦ ?_⟩
  have hc : p ∘ (fun x' ↦ F (1, x')) = p ∘ id := by
    funext x'
    simpa using congrFun hF (1, x')
  exact congrFun (hp.eq_of_comp_eq (g₁ := fun x' ↦ F (1, x')) (by fun_prop) continuous_id hc x₀
    hF₀) x'

omit [IsTopologicalGroup G] in
variable (G) in
/-- **The lifted action** `Φ* : G* × X' → X'` (Bredon, *Introduction to Compact Transformation
Groups*, Section I.9, p. 63): the unique map covering `(g*, x') ↦ π(g*) • p x'` that is the
identity on `{1} × X'`. -/
def coveringLift (hp : IsCoveringMap p) : C(UniversalCover (1 : G) × X', X') :=
  (exists_coveringLift G hp).choose

omit [IsTopologicalGroup G] in
/-- The lifted action covers the action of `G`. -/
theorem coveringLift_proj (hp : IsCoveringMap p) (g : UniversalCover (1 : G)) (x' : X') :
    p (coveringLift G hp (g, x')) = g.proj • p x' :=
  congrFun (exists_coveringLift G hp).choose_spec.1 (g, x')

omit [IsTopologicalGroup G] in
/-- The identity of `G*` acts as the identity. -/
@[simp]
theorem coveringLift_one (hp : IsCoveringMap p) (x' : X') : coveringLift G hp (1, x') = x' :=
  (exists_coveringLift G hp).choose_spec.2 x'

omit [IsTopologicalGroup G] in
/-- **Uniqueness of the lifted action.** A map `G* × X' → X'` covering `(g*, x') ↦ π(g*) • p x'`
and fixing `(1, x₁')` for one point `x₁'` is the lifted action; in particular the lifted action
does not depend on a base point. -/
theorem coveringLift_eq_of_lifts (hp : IsCoveringMap p)
    {F : UniversalCover (1 : G) × X' → X'} (hF : Continuous F)
    (hpF : ∀ g x', p (F (g, x')) = g.proj • p x') {x₁ : X'} (h₁ : F (1, x₁) = x₁)
    (g : UniversalCover (1 : G)) (x' : X') : F (g, x') = coveringLift G hp (g, x') := by
  have hc : p ∘ F = p ∘ coveringLift G hp := by
    funext q
    simp [hpF, coveringLift_proj]
  exact congrFun (hp.eq_of_comp_eq hF (coveringLift G hp).continuous hc (1, x₁)
    (by rw [h₁, coveringLift_one])) (g, x')

/-- **The lifted map is an action:** `Φ*(g* h*, x') = Φ*(g*, Φ*(h*, x'))`. -/
theorem coveringLift_mul (hp : IsCoveringMap p) (g h : UniversalCover (1 : G)) (x' : X') :
    coveringLift G hp (g * h, x') = coveringLift G hp (g, coveringLift G hp (h, x')) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X')
  have hc : p ∘ (fun q : UniversalCover (1 : G) × UniversalCover (1 : G) × X' ↦
        coveringLift G hp (q.1 * q.2.1, q.2.2)) =
      p ∘ (fun q ↦ coveringLift G hp (q.1, coveringLift G hp (q.2.1, q.2.2))) := by
    funext q
    simp [mul_smul, coveringLift_proj]
  have := hp.eq_of_comp_eq (by fun_prop) (by fun_prop) hc (1, 1, x₀) (by simp)
  exact congrFun this (g, h, x')

omit [IsTopologicalGroup G] in
/-- **The lifted action commutes with deck transformations** (p. 63). -/
theorem coveringLift_deck (hp : IsCoveringMap p) (T : deck p) (g : UniversalCover (1 : G))
    (x' : X') :
    coveringLift G hp (g, (T : X' ≃ₜ X') x') = (T : X' ≃ₜ X') (coveringLift G hp (g, x')) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X')
  have hT (y : X') : p ((T : X' ≃ₜ X') y) = p y := deck.proj_smul T y
  have hTs (y : X') : p ((T : X' ≃ₜ X').symm y) = p y := by
    rw [← hT, Homeomorph.apply_symm_apply]
  have := coveringLift_eq_of_lifts hp
    (F := fun q ↦ (T : X' ≃ₜ X').symm (coveringLift G hp (q.1, (T : X' ≃ₜ X') q.2)))
    (by fun_prop) (fun g x' ↦ by simp [hTs, hT, coveringLift_proj]) (x₁ := x₀) (by simp) g x'
  rw [← this, Homeomorph.apply_symm_apply]

variable (G) in
/-- The lifted action of `G*` on `X'` as a homomorphism to the permutations of `X'`. -/
def coveringLiftPerm (hp : IsCoveringMap p) : UniversalCover (1 : G) →* Equiv.Perm X' where
  toFun g :=
    { toFun := fun x' ↦ coveringLift G hp (g, x')
      invFun := fun x' ↦ coveringLift G hp (g⁻¹, x')
      left_inv := fun x' ↦ by
        simp only
        rw [← coveringLift_mul, inv_mul_cancel, coveringLift_one]
      right_inv := fun x' ↦ by
        simp only
        rw [← coveringLift_mul, mul_inv_cancel, coveringLift_one] }
  map_one' := Equiv.ext fun x' ↦ coveringLift_one hp x'
  map_mul' g h := Equiv.ext fun x' ↦ coveringLift_mul hp g h x'

@[simp]
theorem coveringLiftPerm_apply (hp : IsCoveringMap p) (g : UniversalCover (1 : G)) (x' : X') :
    coveringLiftPerm G hp g x' = coveringLift G hp (g, x') :=
  rfl

end CoveringLift

section CoveringGroupAction

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {X' : Type*} [TopologicalSpace X'] [PathConnectedSpace X'] {p : X' → X}
  {K : Type*} [Group K] [TopologicalSpace K] [MulAction K X'] [ContinuousSMul K X'] {π : K →* G}

/-- **The kernel acts by deck transformations.** If `K` acts on `X'` covering the action of `G`
through `π : K →* G`, an element of the kernel of `π` acts as a deck transformation of `p`. -/
def kerToDeck (hπ : ∀ (k : K) (x' : X'), p (k • x') = π k • p x') : π.ker →* deck p where
  toFun k := ⟨Homeomorph.smul (k : K), by
    funext x'
    have hk : π (k : K) = 1 := k.2
    simp [Homeomorph.smul, hπ, hk]⟩
  map_one' := Subtype.ext <| Homeomorph.ext fun x' ↦ one_smul K x'
  map_mul' k l := Subtype.ext <| Homeomorph.ext fun x' ↦ mul_smul (k : K) l x'

omit [TopologicalSpace X] [PathConnectedSpace X'] in
theorem kerToDeck_apply (hπ : ∀ (k : K) (x' : X'), p (k • x') = π k • p x') (k : π.ker)
    (x' : X') : ((kerToDeck hπ k : deck p) : X' ≃ₜ X') x' = (k : K) • x' :=
  Homeomorph.smul_apply _ _

omit [TopologicalSpace X] [PathConnectedSpace X'] in
/-- **The kernel of `G' → G` is a group of deck transformations** (Theorem I.9.1): for an
effective action the map of the kernel to the deck transformations is injective. -/
theorem injective_kerToDeck [FaithfulSMul K X']
    (hπ : ∀ (k : K) (x' : X'), p (k • x') = π k • p x') : Injective (kerToDeck hπ) :=
  fun k l h ↦ by
    refine Subtype.ext (eq_of_smul_eq_smul fun x' : X' ↦ ?_)
    rw [← kerToDeck_apply hπ, ← kerToDeck_apply hπ, h]

omit [MulAction G X] in
/-- A deck transformation of a covering with path connected total space is determined by the
image of one point, so it injects into a fibre. -/
theorem finite_deck_of_finite_fiber [PreconnectedSpace X] (hp : IsCoveringMap p) {x : X}
    (hx : (p ⁻¹' {x}).Finite) : Finite (deck p) := by
  obtain ⟨x₁, hx₁⟩ := hp.surjective x
  have := hx.to_subtype
  refine Finite.of_injective (β := p ⁻¹' {x})
    (fun T ↦ ⟨(T : X' ≃ₜ X') x₁, (congrFun (deck.comp_eq T) x₁).trans hx₁⟩) fun T U hTU ↦ ?_
  have h₁ : (T : X' ≃ₜ X') x₁ = (U : X' ≃ₜ X') x₁ := congrArg Subtype.val hTU
  have := hp.eq_of_comp_eq (T : X' ≃ₜ X').continuous (U : X' ≃ₜ X').continuous
    (by rw [deck.comp_eq, deck.comp_eq]) x₁ h₁
  exact Subtype.ext (Homeomorph.ext (congrFun this))

/-- **A covering with finitely many sheets gives a finite kernel** (Theorem I.9.1). -/
theorem finite_ker_of_finite_fiber [FaithfulSMul K X'] [PreconnectedSpace X]
    (hp : IsCoveringMap p) (hπ : ∀ (k : K) (x' : X'), p (k • x') = π k • p x') {x : X}
    (hx : (p ⁻¹' {x}).Finite) : Finite π.ker :=
  have := finite_deck_of_finite_fiber hp hx
  Finite.of_injective _ (injective_kerToDeck hπ)

/-- The fibres of a homomorphism with finite kernel are finite. -/
theorem finite_preimage_singleton_of_finite_ker {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Finite f.ker) (b : B) : (f ⁻¹' {b}).Finite := by
  rcases (f ⁻¹' {b}).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h]
    exact finite_empty
  refine ((Set.finite_coe_iff.1 hf).image (a * ·)).subset fun c hc ↦ ?_
  refine ⟨a⁻¹ * c, ?_, by simp⟩
  have ha' : f a = b := ha
  have hc' : f c = b := hc
  change f (a⁻¹ * c) = 1
  rw [map_mul, map_inv, ha', hc', inv_mul_cancel]

/-- **With finitely many sheets, `G' → G` has finitely many sheets** (Theorem I.9.1). -/
theorem finite_preimage_singleton_of_finite_fiber [FaithfulSMul K X'] [PreconnectedSpace X]
    (hp : IsCoveringMap p) (hπ : ∀ (k : K) (x' : X'), p (k • x') = π k • p x') {x : X}
    (hx : (p ⁻¹' {x}).Finite) (g : G) : (π ⁻¹' {g}).Finite :=
  finite_preimage_singleton_of_finite_ker π (finite_ker_of_finite_fiber hp hπ hx) g

omit [PathConnectedSpace X'] in
/-- A connected group acting on `X'` and covering an action with a stationary point `x` fixes
the fibre over `x` pointwise: the fibre is discrete. -/
theorem smul_eq_self_of_mem_fixedPoints [PreconnectedSpace K] (hp : IsCoveringMap p)
    (hπ : ∀ (k : K) (x' : X'), p (k • x') = π k • p x') {x : X}
    (hx : x ∈ MulAction.fixedPoints G X) {x' : X'} (hx' : p x' = x) (k : K) : k • x' = x' := by
  have := hp.const_of_comp (g := fun k : K ↦ k • x') (continuous_id.smul continuous_const)
    (fun a b ↦ by simp only [hπ, hx', hx _]) k 1
  rwa [one_smul] at this

/-- With a stationary point, the projection of a connected group acting effectively and covering
the action is injective (Theorem I.9.1). -/
theorem injective_of_mem_fixedPoints [PreconnectedSpace K] [FaithfulSMul K X']
    [PreconnectedSpace X] (hp : IsCoveringMap p)
    (hπ : ∀ (k : K) (x' : X'), p (k • x') = π k • p x') {x : X}
    (hx : x ∈ MulAction.fixedPoints G X) : Injective π := by
  rw [injective_iff_map_eq_one]
  intro k hk
  obtain ⟨x₁, hx₁⟩ := hp.surjective x
  refine eq_of_smul_eq_smul fun x' : X' ↦ ?_
  have h := hp.eq_of_comp_eq (g₁ := fun y ↦ k • y) (g₂ := id) (continuous_const_smul k)
    continuous_id (by funext y; simp [hπ, hk]) x₁ (smul_eq_self_of_mem_fixedPoints hp hπ hx hx₁ k)
  rw [one_smul]
  exact congrFun h x'

omit [PathConnectedSpace X'] in
/-- **The fixed points upstairs are the inverse image of the fixed points:**
`F(G', X') = p⁻¹ F(G, X)` (Theorem I.9.1). -/
theorem fixedPoints_eq_preimage [PreconnectedSpace K] (hp : IsCoveringMap p)
    (hπ : ∀ (k : K) (x' : X'), p (k • x') = π k • p x') (hsurj : Surjective π) :
    MulAction.fixedPoints K X' = p ⁻¹' MulAction.fixedPoints G X := by
  ext x'
  refine ⟨fun h g ↦ ?_, fun h k ↦ smul_eq_self_of_mem_fixedPoints hp hπ h rfl k⟩
  obtain ⟨k, rfl⟩ := hsurj g
  rw [← hπ, h k]

/-- **A stationary point makes `G' → G` an isomorphism of topological groups** (Theorem I.9.1:
`G' = G`). -/
theorem exists_continuousMulEquiv_of_mem_fixedPoints [TopologicalSpace G] [PreconnectedSpace K]
    [FaithfulSMul K X'] [PreconnectedSpace X] (hp : IsCoveringMap p)
    (hπ : ∀ (k : K) (x' : X'), p (k • x') = π k • p x') (hπc : IsCoveringMap π)
    (hsurj : Surjective π) {x : X} (hx : x ∈ MulAction.fixedPoints G X) :
    ∃ e : K ≃ₜ* G, ⇑e = π := by
  let e := MulEquiv.ofBijective π ⟨injective_of_mem_fixedPoints hp hπ hx, hsurj⟩
  let h := e.toEquiv.toHomeomorphOfContinuousOpen hπc.continuous hπc.isOpenMap
  let e' : K ≃ₜ* G :=
    { toMulEquiv := e
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }
  exact ⟨e', rfl⟩

end CoveringGroupAction

section CoveringGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyPathConnectedSpace G] [SemilocallySimplyConnectedSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [LocallyPathConnectedSpace X]
  {X' : Type*} [TopologicalSpace X'] [PathConnectedSpace X'] {p : X' → X}

variable (G) in
/-- **The covering group `G'`** of Theorem I.9.1 (Bredon, *Introduction to Compact Transformation
Groups*, p. 63): the quotient of the universal covering group `G*` by the kernel `N` of its lifted
action on `X'`, the effective factor group of `G*` for that action. -/
abbrev CoveringGroup (hp : IsCoveringMap p) : Type _ :=
  UniversalCover (1 : G) ⧸ (coveringLiftPerm G hp).ker

/-- The action of `G'` on `X'`, induced by the lifted action of `G*`. -/
instance CoveringGroup.instMulAction (hp : IsCoveringMap p) : MulAction (CoveringGroup G hp) X' :=
  MulAction.compHom X' (QuotientGroup.kerLift (coveringLiftPerm G hp))

theorem coveringGroup_mk_smul (hp : IsCoveringMap p) (g : UniversalCover (1 : G)) (x' : X') :
    ((g : CoveringGroup G hp) • x') = coveringLift G hp (g, x') :=
  rfl

/-- The action of `G'` on `X'` is continuous. -/
instance CoveringGroup.instContinuousSMul (hp : IsCoveringMap p) :
    ContinuousSMul (CoveringGroup G hp) X' := by
  refine ⟨?_⟩
  have hq : IsQuotientMap (Prod.map (QuotientGroup.mk : UniversalCover (1 : G) → CoveringGroup G hp)
      (id : X' → X')) :=
    (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
  rw [hq.continuous_iff]
  exact (coveringLift G hp).continuous.congr fun q ↦ rfl

/-- The action of `G'` on `X'` is effective. -/
instance CoveringGroup.instFaithfulSMul (hp : IsCoveringMap p) :
    FaithfulSMul (CoveringGroup G hp) X' where
  eq_of_smul_eq_smul h := QuotientGroup.kerLift_injective _ (Equiv.ext h)

/-- `G'` is connected. -/
instance CoveringGroup.instConnectedSpace (hp : IsCoveringMap p) :
    ConnectedSpace (CoveringGroup G hp) :=
  QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk

variable [FaithfulSMul G X] [PreconnectedSpace X]

/-- If `G` acts effectively on the connected space `X`, the kernel of the lifted action of `G*`
lies in the kernel of the projection `G* → G`. -/
theorem ker_coveringLiftPerm_le (hp : IsCoveringMap p) :
    (coveringLiftPerm G hp).ker ≤
      (UniversalCover.projHom (G := G) : UniversalCover (1 : G) →* G).ker := by
  intro g hg
  rw [UniversalCover.mem_ker_projHom]
  refine FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x ↦ ?_
  obtain ⟨x', rfl⟩ := hp.surjective x
  have h : coveringLift G hp (g, x') = x' := congrFun (congrArg DFunLike.coe hg) x'
  rw [one_smul, ← coveringLift_proj hp, h]

variable (G) in
/-- **The projection `π' : G' → G`.** -/
def coveringGroupProj (hp : IsCoveringMap p) : CoveringGroup G hp →* G :=
  QuotientGroup.lift _ (UniversalCover.projHom (G := G) : UniversalCover (1 : G) →* G)
    (ker_coveringLiftPerm_le hp)

@[simp]
theorem coveringGroupProj_mk (hp : IsCoveringMap p) (g : UniversalCover (1 : G)) :
    coveringGroupProj G hp (g : CoveringGroup G hp) = g.proj := by
  rw [coveringGroupProj, QuotientGroup.lift_mk]
  simp

/-- **`G'` acts covering the action of `G`:** `p (g' • x') = π'(g') • p x'`. -/
theorem coveringGroupProj_smul (hp : IsCoveringMap p) (g : CoveringGroup G hp) (x' : X') :
    p (g • x') = coveringGroupProj G hp g • p x' := by
  induction g using QuotientGroup.induction_on with
  | H g => rw [coveringGroup_mk_smul, coveringLift_proj hp, coveringGroupProj_mk]

theorem continuous_coveringGroupProj (hp : IsCoveringMap p) :
    Continuous (coveringGroupProj G hp) :=
  QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 <|
    (UniversalCover.continuous_proj 1).congr fun g ↦ (coveringGroupProj_mk hp g).symm

section Connected

variable [ConnectedSpace G]

omit [IsTopologicalGroup G] [SemilocallySimplyConnectedSpace G] in
/-- For a connected, locally path connected group, `G* → G` is onto. -/
theorem surjective_universalCover_proj :
    Surjective (UniversalCover.proj : UniversalCover (1 : G) → G) := by
  have : PathConnectedSpace G := PathConnectedSpace.of_locallyPathConnectedSpace
  intro g
  have hg : g ∈ range (UniversalCover.proj : UniversalCover (1 : G) → G) := by
    rw [UniversalCover.range_proj]
    exact PathConnectedSpace.joined 1 g
  exact hg

/-- `π' : G' → G` is onto. -/
theorem surjective_coveringGroupProj (hp : IsCoveringMap p) :
    Surjective (coveringGroupProj G hp) := fun g ↦ by
  obtain ⟨g', rfl⟩ := surjective_universalCover_proj g
  exact ⟨g', coveringGroupProj_mk hp g'⟩

/-- **`G'` is a covering group of `G`:** `π' : G' → G` is a covering map (Theorem I.9.1). -/
theorem isCoveringMap_coveringGroupProj (hp : IsCoveringMap p) :
    IsCoveringMap (coveringGroupProj G hp) := by
  have hcomp : (coveringGroupProj G hp ∘ QuotientGroup.mk) = UniversalCover.proj :=
    funext (coveringGroupProj_mk hp)
  have hq : IsQuotientMap (coveringGroupProj G hp) := by
    refine IsQuotientMap.of_comp (f := (QuotientGroup.mk : UniversalCover (1 : G) → _))
      QuotientGroup.continuous_mk (continuous_coveringGroupProj hp) ?_
    rw [hcomp]
    exact (UniversalCover.isCoveringMap (1 : G)).isQuotientMap surjective_universalCover_proj
  refine (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom ?_).isCoveringMap
  rw [SetLike.isDiscrete_iff_discreteTopology]
  refine discreteTopology_of_isOpen_singleton_one ?_
  let K := (UniversalCover.projHom (G := G) : UniversalCover (1 : G) →* G).ker
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set K))
  refine isOpen_induced_iff.2 ⟨QuotientGroup.mk '' V, QuotientGroup.isOpenMap_coe V hV, ?_⟩
  have h1V : (1 : UniversalCover (1 : G)) ∈ V := by
    have : (1 : (UniversalCover.projHom (G := G) : UniversalCover (1 : G) →* G).ker) ∈
        Subtype.val ⁻¹' V := by
      rw [hVeq]
      rfl
    exact this
  ext ⟨k, hk⟩
  simp only [mem_preimage, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨v, hvV, rfl⟩
    have hv : v ∈ (UniversalCover.projHom (G := G) : UniversalCover (1 : G) →* G).ker := by
      rw [UniversalCover.mem_ker_projHom, ← coveringGroupProj_mk hp]
      exact hk
    have : (⟨v, hv⟩ : (UniversalCover.projHom (G := G) : UniversalCover (1 : G) →* G).ker) ∈
        Subtype.val ⁻¹' V := hvV
    rw [hVeq, mem_singleton_iff] at this
    have hv1 : v = 1 := congrArg Subtype.val this
    subst hv1
    rfl
  · intro h
    have hk1 : k = 1 := congrArg Subtype.val h
    subst hk1
    exact ⟨1, h1V, rfl⟩

omit [FaithfulSMul G X] [PreconnectedSpace X] [ConnectedSpace G] in
/-- A continuous homomorphism lifting `G* → G` through a covering homomorphism `σ : H → G`. -/
theorem exists_monoidHom_lift_universalCover {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (σ : H →* G) (hσ : IsCoveringMap σ) :
    ∃ ψ : UniversalCover (1 : G) →* H, Continuous ψ ∧ ∀ g, σ (ψ g) = g.proj := by
  obtain ⟨ψ, ⟨hψ1, hψ⟩, -⟩ := hσ.existsUnique_continuousMap_lifts
    ⟨UniversalCover.proj, UniversalCover.continuous_proj 1⟩ (1 : UniversalCover (1 : G)) (1 : H)
    (by simp)
  have hψg (g : UniversalCover (1 : G)) : σ (ψ g) = g.proj := congrFun hψ g
  have hmul : (fun q : UniversalCover (1 : G) × UniversalCover (1 : G) ↦ ψ (q.1 * q.2)) =
      fun q ↦ ψ q.1 * ψ q.2 := by
    refine hσ.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ (1, 1) (by simp [hψ1])
    funext q
    simp [hψg]
  exact ⟨{ toFun := ψ, map_one' := hψ1, map_mul' := fun a b ↦ congrFun hmul (a, b) },
    ψ.continuous, hψg⟩

omit [ConnectedSpace G] in
/-- **Uniqueness of the covering group and its action** (Theorem I.9.1). Let `H` be a connected
topological group with a covering homomorphism `σ : H → G` and an effective continuous action on
`X'` covering the action of `G`. Then there is an isomorphism of topological groups `G' ≅ H` over
`G` carrying the action of `G'` to that of `H`. -/
theorem exists_continuousMulEquiv_coveringGroup (hp : IsCoveringMap p) {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [ConnectedSpace H] [MulAction H X']
    [ContinuousSMul H X'] [FaithfulSMul H X'] (σ : H →* G) (hσ : IsCoveringMap σ)
    (hcov : ∀ (h : H) (x' : X'), p (h • x') = σ h • p x') :
    ∃ φ : CoveringGroup G hp ≃ₜ* H,
      (∀ g, σ (φ g) = coveringGroupProj G hp g) ∧ ∀ g (x' : X'), φ g • x' = g • x' := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X')
  obtain ⟨ψ, hψc, hψ⟩ := exists_monoidHom_lift_universalCover σ hσ
  have hact (g : UniversalCover (1 : G)) (x' : X') : ψ g • x' = coveringLift G hp (g, x') :=
    coveringLift_eq_of_lifts hp (F := fun q ↦ ψ q.1 • q.2) (by fun_prop)
      (fun g x' ↦ by rw [hcov, hψ]) (x₁ := x₀) (by rw [map_one, one_smul]) g x'
  have hker : (coveringLiftPerm G hp).ker = ψ.ker := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Equiv.Perm.ext_iff]
    simp only [coveringLiftPerm_apply, Equiv.Perm.coe_one, id_eq, ← hact]
    exact ⟨fun h ↦ eq_of_smul_eq_smul fun x' : X' ↦ by rw [h, one_smul],
      fun h x' ↦ by rw [h, one_smul]⟩
  let φ : CoveringGroup G hp →* H := QuotientGroup.lift _ ψ hker.le
  have hφ (g : UniversalCover (1 : G)) : φ g = ψ g := rfl
  have hφinj : Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    induction g using QuotientGroup.induction_on with
    | H g =>
      rw [hφ] at hg
      rw [QuotientGroup.eq_one_iff, hker]
      exact hg
  have hψopen : IsOpenMap ψ := by
    have hloc : IsLocalHomeomorph (σ ∘ ψ) := by
      have : (σ ∘ ψ) = UniversalCover.proj := funext hψ
      rw [this]
      exact (UniversalCover.isCoveringMap (1 : G)).isLocalHomeomorph
    exact (hloc.of_comp hσ.isLocalHomeomorph hψc).isOpenMap
  have hφsurj : Surjective φ := by
    have hopen : IsOpen (ψ.range : Set H) := by
      rw [MonoidHom.coe_range]
      exact hψopen.isOpen_range
    have hclopen : IsClopen (ψ.range : Set H) :=
      ⟨Subgroup.isClosed_of_isOpen _ hopen, hopen⟩
    have huniv := hclopen.eq_univ ⟨1, ψ.range.one_mem⟩
    intro h
    have hh : h ∈ (ψ.range : Set H) := huniv ▸ mem_univ h
    obtain ⟨g, rfl⟩ := hh
    exact ⟨g, rfl⟩
  have hφc : Continuous φ := QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hψc
  have hφo : IsOpenMap φ := by
    intro U hU
    have : φ '' U = ψ '' (QuotientGroup.mk ⁻¹' U) := by
      ext h
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
        exact ⟨g, hu, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨g, hg, rfl⟩
    rw [this]
    exact hψopen _ (hU.preimage QuotientGroup.continuous_mk)
  let e := MulEquiv.ofBijective φ ⟨hφinj, hφsurj⟩
  let h := e.toEquiv.toHomeomorphOfContinuousOpen hφc hφo
  let e' : CoveringGroup G hp ≃ₜ* H :=
    { toMulEquiv := e
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }
  refine ⟨e', fun g ↦ ?_, fun g x' ↦ ?_⟩
  · induction g using QuotientGroup.induction_on with
    | H g => exact (hψ g).trans (coveringGroupProj_mk hp g).symm
  · induction g using QuotientGroup.induction_on with
    | H g => exact hact g x'

end Connected

end CoveringGroup

section Stationary

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {X' : Type*} [TopologicalSpace X'] [PathConnectedSpace X'] {p : X' → X}

/-- **Lifting a map fixing a point** (Bredon, *Introduction to Compact Transformation Groups*,
p. 64). A map `f : X → X` fixing `p x₀'` lifts to a map `X' → X'` fixing `x₀'` if and only if
`f_*` maps `J = p_* π₁(X', x₀')` into itself. -/
theorem exists_lift_fixing_iff (hp : IsCoveringMap p) (x₀' : X') (f : C(X, X))
    (hf : f (p x₀') = p x₀') :
    (∃ f' : C(X', X'), f' x₀' = x₀' ∧ p ∘ f' = f ∘ p) ↔
      (FundamentalGroup.map ⟨p, hp.continuous⟩ x₀').range.map (FundamentalGroup.mapOfEq f hf) ≤
        (FundamentalGroup.map ⟨p, hp.continuous⟩ x₀').range := by
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  have hcomp : FundamentalGroup.mapOfEq (f.comp ⟨p, hp.continuous⟩) hf =
      (FundamentalGroup.mapOfEq f hf).comp (FundamentalGroup.map ⟨p, hp.continuous⟩ x₀') := by
    ext γ : 1
    rw [MonoidHom.comp_apply, ← FundamentalGroup.mapOfEq_rfl ⟨p, hp.continuous⟩,
      FundamentalGroup.mapOfEq_comp]
  have h := IsCoveringMap.exists_continuousMap_comp_eq_iff_range_le (E := X') (F := X')
    (p := f ∘ p) (q := p) (e₀ := x₀') (f₀ := x₀') hp (f.continuous.comp hp.continuous) hf rfl
  rw [FundamentalGroup.mapOfEq_rfl] at h
  change _ ↔ (FundamentalGroup.mapOfEq (f.comp ⟨p, hp.continuous⟩) hf).range ≤ _ at h
  rw [hcomp, MonoidHom.range_comp] at h
  exact h

omit [LocallyPathConnectedSpace X] in
/-- Two lifts of the same map that agree at one point agree everywhere. -/
theorem eq_of_lift_fixing (hp : IsCoveringMap p) {x₀' : X'} {f : X → X} {f₁ f₂ : X' → X'}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (hf₁ : ∀ x', p (f₁ x') = f (p x'))
    (hf₂ : ∀ x', p (f₂ x') = f (p x')) (hx₁ : f₁ x₀' = x₀') (hx₂ : f₂ x₀' = x₀') : f₁ = f₂ :=
  hp.eq_of_comp_eq h₁ h₂ (funext fun x' ↦ (hf₁ x').trans (hf₂ x').symm) x₀' (hx₁.trans hx₂.symm)

variable {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X]

omit [LocallyPathConnectedSpace X] [TopologicalSpace G] [ContinuousSMul G X] in
/-- **Uniqueness in Theorem I.9.2:** two families of maps of `X'` that cover the action of `G`
and fix `x₀'` agree. -/
theorem eq_of_lifts_fixing (hp : IsCoveringMap p) {x₀' : X'} {Φ₁ Φ₂ : G → X' → X'}
    (h₁ : ∀ g, Continuous (Φ₁ g)) (h₂ : ∀ g, Continuous (Φ₂ g))
    (hΦ₁ : ∀ g x', p (Φ₁ g x') = g • p x') (hΦ₂ : ∀ g x', p (Φ₂ g x') = g • p x')
    (hx₁ : ∀ g, Φ₁ g x₀' = x₀') (hx₂ : ∀ g, Φ₂ g x₀' = x₀') : Φ₁ = Φ₂ :=
  funext fun g ↦ eq_of_lift_fixing hp (h₁ g) (h₂ g) (hΦ₁ g) (hΦ₂ g) (hx₁ g) (hx₂ g)

/-- The condition of Theorem I.9.2: `J = p_* π₁(X', x₀')` is invariant under the action of `G`
on `π₁(X, x₀)`, `x₀ = p x₀'`. -/
def IsLiftInvariant (hp : IsCoveringMap p) (x₀' : X') (hfix : ∀ g : G, g • p x₀' = p x₀') :
    Prop :=
  ∀ g : G, (FundamentalGroup.map ⟨p, hp.continuous⟩ x₀').range.map
    (FundamentalGroup.mapOfEq ⟨fun x ↦ g • x, continuous_const_smul g⟩ (hfix g)) ≤
      (FundamentalGroup.map ⟨p, hp.continuous⟩ x₀').range

variable {hp : IsCoveringMap p} {x₀' : X'} {hfix : ∀ g : G, g • p x₀' = p x₀'}

/-- The lift of `x ↦ g • x` fixing `x₀'`. -/
def stationaryLift (hJ : IsLiftInvariant hp x₀' hfix) (g : G) : C(X', X') :=
  ((exists_lift_fixing_iff hp x₀' ⟨fun x ↦ g • x, continuous_const_smul g⟩ (hfix g)).2
    (hJ g)).choose

theorem stationaryLift_base (hJ : IsLiftInvariant hp x₀' hfix) (g : G) :
    stationaryLift hJ g x₀' = x₀' :=
  ((exists_lift_fixing_iff hp x₀' ⟨fun x ↦ g • x, continuous_const_smul g⟩ (hfix g)).2
    (hJ g)).choose_spec.1

theorem stationaryLift_proj (hJ : IsLiftInvariant hp x₀' hfix) (g : G) (x' : X') :
    p (stationaryLift hJ g x') = g • p x' :=
  congrFun ((exists_lift_fixing_iff hp x₀' ⟨fun x ↦ g • x, continuous_const_smul g⟩
    (hfix g)).2 (hJ g)).choose_spec.2 x'

theorem stationaryLift_one (hJ : IsLiftInvariant hp x₀' hfix) (x' : X') :
    stationaryLift hJ (1 : G) x' = x' :=
  congrFun (eq_of_lift_fixing hp (f := id) (stationaryLift hJ 1).continuous continuous_id
    (fun x' ↦ (stationaryLift_proj hJ 1 x').trans (one_smul G (p x'))) (fun _ ↦ rfl)
    (stationaryLift_base hJ 1) rfl) x'

theorem stationaryLift_mul (hJ : IsLiftInvariant hp x₀' hfix) (g h : G) (x' : X') :
    stationaryLift hJ (g * h) x' = stationaryLift hJ g (stationaryLift hJ h x') := by
  refine congrFun (eq_of_lift_fixing hp (f := fun x ↦ (g * h) • x)
    (stationaryLift hJ (g * h)).continuous
    ((stationaryLift hJ g).continuous.comp (stationaryLift hJ h).continuous)
    (stationaryLift_proj hJ (g * h)) (fun y ↦ ?_) (stationaryLift_base hJ _) ?_) x'
  · simp only [comp_apply, stationaryLift_proj, mul_smul]
  · simp only [comp_apply, stationaryLift_base]

/-- **The lifted action** of Theorem I.9.2 (an action of `G` on `X'` fixing `x₀'` and covering
the action of `G` on `X`). -/
@[instance_reducible]
def stationaryMulAction (hJ : IsLiftInvariant hp x₀' hfix) : MulAction G X' where
  smul g x' := stationaryLift hJ g x'
  one_smul := stationaryLift_one hJ
  mul_smul := stationaryLift_mul hJ

section Continuity

variable [IsTopologicalGroup G] [LocallyPathConnectedSpace G] [SemilocallySimplyConnectedSpace G]

omit [IsTopologicalGroup G] in
/-- On the identity path component the lift of Theorem I.9.2 is the lifted action of Theorem
I.9.1: the lift of `π(g*)` fixing `x₀'` is `Φ*(g*, ·)`. -/
theorem stationaryLift_proj_eq_coveringLift (hJ : IsLiftInvariant hp x₀' hfix)
    (g : UniversalCover (1 : G)) (x' : X') :
    stationaryLift hJ g.proj x' = coveringLift G hp (g, x') := by
  have hbase : coveringLift G hp (g, x₀') = x₀' := by
    have := hp.const_of_comp (g := fun g : UniversalCover (1 : G) ↦ coveringLift G hp (g, x₀'))
      (by fun_prop) (fun a b ↦ by rw [coveringLift_proj hp, coveringLift_proj hp, hfix, hfix]) g 1
    rwa [coveringLift_one] at this
  exact congrFun (eq_of_lift_fixing hp (f := fun x ↦ g.proj • x) (stationaryLift hJ _).continuous
    (by fun_prop) (stationaryLift_proj hJ _) (fun x' ↦ coveringLift_proj hp g x')
    (stationaryLift_base hJ _) hbase) x'

/-- **The lifted action of Theorem I.9.2 is continuous** (p. 64): on `G₀ × X'` it is the lifted
action of Theorem I.9.1, and on `g G₀ × X'` it is a translate of it. -/
theorem continuous_stationaryLift (hJ : IsLiftInvariant hp x₀' hfix) :
    Continuous fun q : G × X' ↦ stationaryLift hJ q.1 q.2 := by
  set F := fun q : G × X' ↦ stationaryLift hJ q.1 q.2 with hFdef
  let s : Set (G × X') := range (UniversalCover.proj : UniversalCover (1 : G) → G) ×ˢ univ
  have hs : IsOpen s := by
    refine IsOpen.prod ?_ isOpen_univ
    rw [UniversalCover.range_proj]
    exact IsOpen.pathComponent 1
  have hFs : ContinuousOn F s := by
    rw [continuousOn_iff']
    intro t ht
    refine ⟨Prod.map UniversalCover.proj id '' ((coveringLift G hp) ⁻¹' t),
      ((UniversalCover.isOpenMap_proj 1).prodMap IsOpenMap.id) _
        (ht.preimage (coveringLift G hp).continuous), ?_⟩
    ext ⟨g, x'⟩
    constructor
    · rintro ⟨hgt, ⟨ĝ, rfl⟩, -⟩
      refine ⟨⟨(ĝ, x'), ?_, rfl⟩, ⟨ĝ, rfl⟩, mem_univ _⟩
      change coveringLift G hp (ĝ, x') ∈ t
      rw [← stationaryLift_proj_eq_coveringLift hJ]
      exact hgt
    · rintro ⟨⟨⟨ĝ, y⟩, hy, hĝ⟩, hs⟩
      simp only [Prod.map, id, Prod.mk.injEq] at hĝ
      obtain ⟨rfl, rfl⟩ := hĝ
      refine ⟨?_, hs⟩
      change stationaryLift hJ ĝ.proj y ∈ t
      rw [stationaryLift_proj_eq_coveringLift hJ]
      exact hy
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  obtain ⟨g₁, x₁⟩ := q
  have h1s : ((1 : G), x₁) ∈ s := ⟨⟨1, UniversalCover.proj_one⟩, mem_univ _⟩
  have hF : F = fun q ↦ stationaryLift hJ g₁ (F (g₁⁻¹ * q.1, q.2)) := by
    funext q
    simp only [hFdef]
    rw [← stationaryLift_mul, mul_inv_cancel_left]
  rw [hF]
  refine (stationaryLift hJ g₁).continuous.continuousAt.comp ?_
  exact ContinuousAt.comp_of_eq (hFs.continuousAt (hs.mem_nhds h1s)) (by fun_prop)
    (by simp)

/-- The lifted action of Theorem I.9.2 is continuous. -/
theorem continuousSMul_stationaryMulAction (hJ : IsLiftInvariant hp x₀' hfix) :
    @ContinuousSMul G X' (stationaryMulAction hJ).toSMul _ _ :=
  @ContinuousSMul.mk G X' (stationaryMulAction hJ).toSMul _ _ (continuous_stationaryLift hJ)

/-- **Theorem I.9.2** (Bredon, *Introduction to Compact Transformation Groups*, p. 64). Let `G`
act on `X` fixing `x₀ = p x₀'`. There is a continuous action of `G` on `X'` fixing `x₀'` and
covering the action on `X` if and only if `p_* π₁(X', x₀')` is invariant under the action of `G`
on `π₁(X, x₀)`. The action is unique (`eq_of_lifts_fixing`). -/
theorem exists_mulAction_lift_fixing_iff (hp : IsCoveringMap p) (x₀' : X')
    (hfix : ∀ g : G, g • p x₀' = p x₀') :
    (∃ _ : MulAction G X', ContinuousSMul G X' ∧ (∀ g : G, g • x₀' = x₀') ∧
      ∀ (g : G) (x' : X'), p (g • x') = g • p x') ↔ IsLiftInvariant hp x₀' hfix := by
  constructor
  · rintro ⟨_, _, h₀, hcov⟩ g
    exact (exists_lift_fixing_iff hp x₀' ⟨fun x ↦ g • x, continuous_const_smul g⟩ (hfix g)).1
      ⟨⟨fun x' ↦ g • x', continuous_const_smul g⟩, h₀ g, funext (hcov g)⟩
  · intro hJ
    exact ⟨stationaryMulAction hJ, continuousSMul_stationaryMulAction hJ, stationaryLift_base hJ,
      stationaryLift_proj hJ⟩

end Continuity

end Stationary

end TopComb
