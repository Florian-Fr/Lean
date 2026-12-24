module

public import Mathlib.Algebra.DirectSum.Basic
public import TopComb.EquivariantHomotopy.StableSplitting.FamilyInduction
public import TopComb.EquivariantHomotopy.StableSplittingLie.AdjacentSplitting
public import TopComb.EquivariantHomotopy.StableSplittingLie.FamilyExhaustion

/-!
# The splitting theorem for classifying spaces of families of closed subgroups

Let `G` be a compact Lie group and let `H_j`, `j ∈ J`, be a complete set of representatives of the
conjugacy classes of closed subgroups of `G`, with `W_j = NH_j/H_j` and free contractible
`W_j`-spaces `EW_j`. For a family `𝔉` of closed subgroups with classifying space `E` consider the
sum of the splitting maps

`⨁_j ω₀(T'_j; Sᵇ ∧ ((EW_j × E^{H_j})⁺ ∧ X^{H_j})) → ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X))`.

It is natural in `E` (`TopComb.map_splittingSumLie`). The family `𝔉` *splits*
(`TopComb.FamilySplits`) if this map is an isomorphism for all classifying spaces `E` of `𝔉` and all
sources `T`.

* `TopComb.FamilySplits.of_adjacent`: if `𝔉₂` splits, then so does the family `𝔉₁` which consists
  of `𝔉₂` and the conjugates of one further subgroup.
* `TopComb.FamilySplits.iUnion`: the union of an increasing sequence of families which split
  splits.

This follows the proof of Theorem II.(7.7) of T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, p. 153-155.
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped ContDiff Manifold DirectSum

namespace TopComb

universe u v w

/-! ### Representatives of the conjugacy classes of closed subgroups -/

/-- The subgroups `H j` form a complete set of representatives of the conjugacy classes of closed
subgroups of `G`. -/
structure IsClosedConjugacyRepresentatives {G : Type*} [Group G] [TopologicalSpace G] {J : Type*}
    (H : J → Subgroup G) : Prop where
  isClosed : ∀ j, IsClosed (H j : Set G)
  exists_eq : ∀ L : Subgroup G, IsClosed (L : Set G) →
    ∃ (j : J) (g : G), L = (H j).map (MulAut.conj g).toMonoidHom
  eq_of_conj : ∀ (j j' : J) (g : G), H j = (H j').map (MulAut.conj g).toMonoidHom → j = j'

/-- For a discrete group these are the systems of representatives of all conjugacy classes of
subgroups. -/
theorem isClosedConjugacyRepresentatives_iff {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {J : Type*} {H : J → Subgroup G} :
    IsClosedConjugacyRepresentatives H ↔ IsConjugacyRepresentatives H :=
  ⟨fun h ↦ ⟨fun L ↦ h.exists_eq L (isClosed_discrete _), h.eq_of_conj⟩,
    fun h ↦ ⟨fun _ ↦ isClosed_discrete _, fun L _ ↦ h.exists_eq L, h.eq_of_conj⟩⟩

/-! ### Sources -/

/-- The source `T` of the splitting theorem: a compact pointed `G`-space whose suspensions are
representation spheres, with models `T' j` of the fixed point spaces of the subgroups `H j`. The
examples are the spheres `Sⁿ` with trivial action. -/
structure SphereSourceSystem {G : Type u} [Group G] [TopologicalSpace G] {J : Type w}
    (H : J → Subgroup G) where
  /-- The `G`-space `T`. -/
  T : Type u
  [topology : TopologicalSpace T]
  [action : MulAction G T]
  [compact : CompactSpace T]
  [continuousAction : ContinuousSMul G T]
  /-- The base point of `T`. -/
  pt : T
  fix : ∀ g : G, g • pt = pt
  sphere : IsStableSphere fix
  /-- The model of the fixed points of `H j`. -/
  T' : J → Type u
  [topology' : ∀ j, TopologicalSpace (T' j)]
  [action' : ∀ j, MulAction (NormalizerQuotient (H j)) (T' j)]
  /-- The base point of `T' j`. -/
  pt' : ∀ j, T' j
  fix' : ∀ j (w : NormalizerQuotient (H j)), w • pt' j = pt' j
  /-- The space `T' j` is a model of the fixed points. -/
  model : ∀ j, SourceModel (H j) (pt' j) pt

namespace SphereSourceSystem

attribute [instance] topology action compact continuousAction topology' action'

variable {G : Type u} [Group G] [TopologicalSpace G] {J : Type w} (H : J → Subgroup G)

/-- The source `S⁰`. -/
def zeroSphere : SphereSourceSystem H where
  T := ZeroSphere.{u}
  continuousAction := ⟨continuous_snd.congr fun p ↦ (ZeroSphere.smul_eq p.1 p.2).symm⟩
  pt := Sum.inr ()
  fix := ZeroSphere.fix G
  sphere := isStableSphere_zeroSphere G
  T' _ := ZeroSphere.{u}
  pt' _ := Sum.inr ()
  fix' _ := ZeroSphere.fix _
  model j := SourceModel.zeroSphere (H j)

variable {H}

instance compactSpace' (S : SphereSourceSystem H) (j : J) : CompactSpace (S.T' j) :=
  (S.model j).model.isClosedEmbedding.compactSpace

/-- The source `Sⁿ ∧ T`. -/
def suspension [IsTopologicalGroup G] [CompactSpace G] (S : SphereSourceSystem H) (n : ℕ) :
    SphereSourceSystem H where
  T := RepSuspension G (TrivialRep G n) S.fix
  compact := compactSpace_repSuspension _ _
  continuousAction :=
    have : ContinuousSMul G (TrivialRep G n) := ⟨continuous_snd⟩
    StableOver.continuousSMul_repSuspension_of_compactGroup (TrivialRep G n) S.fix
  pt := Smash.base
  fix := suspBase (TrivialRep G n) S.fix
  sphere :=
    have : ContinuousSMul G (TrivialRep G n) := ⟨continuous_snd⟩
    S.sphere.repSuspension (TrivialRep G n)
  T' j := RepSuspension _ (TrivialRep (NormalizerQuotient (H j)) n) (S.fix' j)
  pt' _ := Smash.base
  fix' j := suspBase (TrivialRep _ n) (S.fix' j)
  model j := (S.model j).sphere n (S.fix' j) S.fix

end SphereSourceSystem

/-! ### The sum of the splitting maps -/

section Summands

variable {G : Type u} [Group G] [TopologicalSpace G] {J : Type w} {H : J → Subgroup G}
  {X : Type v} [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ)
  (EW : J → Type u) [∀ j, TopologicalSpace (EW j)]
  [∀ j, MulAction (NormalizerQuotient (H j)) (EW j)]

/-- The summand `ω₀(T'_j; Sᵇ ∧ ((EW_j × E^{H_j})⁺ ∧ X^{H_j}))` of the splitting theorem. -/
abbrev SplittingSummandLie (S : SphereSourceSystem H) (E : Type*) [TopologicalSpace E]
    [MulAction G E] (j : J) : Type _ :=
  HalfSmashClasses (S.fix' j) (fixedBase_fix (H j) hx₀) b (EW j × MulAction.fixedPoints (H j) E)

/-- The homomorphism between the sums of the summands given by a `G`-map `E → E'`. -/
def summandMapLie (S : SphereSourceSystem H) {E E' : Type*} [TopologicalSpace E] [MulAction G E]
    [TopologicalSpace E'] [MulAction G E'] (φ : EquivariantMap G E E') :
    (⨁ j, SplittingSummandLie hx₀ b EW S E j) →+ ⨁ j, SplittingSummandLie hx₀ b EW S E' j :=
  DirectSum.map fun j ↦ HalfSmashClasses.map (S.fix' j) (fixedBase_fix (H j) hx₀) b
    (weylProdMap (H j) (EW j) φ)

variable {hx₀ b EW} {S : SphereSourceSystem H}

/-- `G`-homotopic maps induce the same homomorphism of the summands. -/
theorem summandMapLie_congr {E E' : Type u} [TopologicalSpace E] [MulAction G E]
    [TopologicalSpace E'] [MulAction G E'] {φ ψ : EquivariantMap G E E'}
    (h : EquivariantHomotopic φ ψ) :
    summandMapLie hx₀ b EW S φ = summandMapLie hx₀ b EW S ψ :=
  congrArg DirectSum.map (funext fun j ↦ HalfSmashClasses.map_congr
    (weylProdMap_homotopic (H j) (EW j) h))

section Functor

variable [DecidableEq J] {E E' E'' : Type*} [TopologicalSpace E] [MulAction G E]
  [TopologicalSpace E'] [MulAction G E'] [TopologicalSpace E''] [MulAction G E'']

/-- The induced map of the sums on the elements of one summand. -/
theorem summandMapLie_of (φ : EquivariantMap G E E') (j : J)
    (z : SplittingSummandLie hx₀ b EW S E j) :
    summandMapLie hx₀ b EW S φ (DirectSum.of _ j z) = DirectSum.of _ j (HalfSmashClasses.map
      (S.fix' j) (fixedBase_fix (H j) hx₀) b (weylProdMap (H j) (EW j) φ) z) :=
  DirectSum.map_of _ _ _

/-- The identity of `E` induces the identity of the sum. -/
theorem summandMapLie_id (a : ⨁ j, SplittingSummandLie hx₀ b EW S E j) :
    summandMapLie hx₀ b EW S (.id G E) a = a := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero]
  | of j z =>
    rw [summandMapLie_of]
    exact congrArg _ (HalfSmashClasses.map_id z)
  | add a a' h h' => rw [map_add, h, h']

/-- The induced maps of the sums are compatible with composition. -/
theorem summandMapLie_summandMapLie (ψ : EquivariantMap G E' E'') (φ : EquivariantMap G E E')
    (a : ⨁ j, SplittingSummandLie hx₀ b EW S E j) :
    summandMapLie hx₀ b EW S ψ (summandMapLie hx₀ b EW S φ a) =
      summandMapLie hx₀ b EW S (ψ.comp φ) a := by
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of j z =>
    rw [summandMapLie_of, summandMapLie_of, summandMapLie_of]
    exact congrArg _ (HalfSmashClasses.map_map _ _ z)
  | add a a' h h' => rw [map_add, map_add, map_add, h, h']

end Functor

section Adjacent

variable [IsTopologicalGroup G] [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)]

/-- For `H j ∈ 𝔉₂` the summand of `E₁` comes from the summand of `E₂`. -/
theorem surjective_summand_of_mem {𝔉₁ 𝔉₂ : Set (Subgroup G)} (h : 𝔉₂ ⊆ 𝔉₁) {D : GTopPair G}
    (hD : IsFamilyPair 𝔉₁ 𝔉₂ D) {j : J} (hj : H j ∈ 𝔉₂)
    (hEW : IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j)) :
    Function.Surjective (HalfSmashClasses.map (S.fix' j) (fixedBase_fix (H j) hx₀) b
      (weylProdMap (H j) (EW j) D.subInclusion)) := by
  obtain ⟨χ, h3, h4⟩ := (isFamilyClassifying_prod_fixedPoints hD.sub hj hEW).exists_inverse
    (isFamilyClassifying_prod_fixedPoints hD.space (h hj) hEW)
      (weylProdMap (H j) (EW j) D.subInclusion)
  exact (HalfSmashClasses.bijective_map h3 h4).2

omit [IsTopologicalGroup G] [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)] in
/-- For `H j ∉ 𝔉` the summand of an `𝔉`-numerable space is zero. -/
theorem summand_eq_zero_of_notMem {𝔉 : Set (Subgroup G)} (h𝔉 : IsOpenSubgroupFamily 𝔉) {E : Type u}
    [TopologicalSpace E] [MulAction G E] (hE : IsFamilyNumerable 𝔉 E) {j : J} (hj : H j ∉ 𝔉)
    (hc : IsClosed (H j : Set G)) (z : SplittingSummandLie hx₀ b EW S E j) : z = 0 := by
  have : IsEmpty (EW j × MulAction.fixedPoints (H j) E) := ⟨fun p ↦
    hj (h𝔉.mem_of_fixed hE hc fun k hk ↦ p.2.2 ⟨k, hk⟩)⟩
  exact HalfSmashClasses.eq_zero_of_isEmpty z

/-- For a pair `(E₁, E₂)` of classifying spaces of adjacent families each element of the sum of the
summands of `E₁` is the sum of an element of the summand of `H j₀` and an element which comes from
`E₂`. -/
theorem exists_eq_of_add_summandMapLie [DecidableEq J] (hH : IsClosedConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j))
    {𝔉₁ 𝔉₂ : Set (Subgroup G)} {j₀ : J} (h : IsAdjacentClosedFamily 𝔉₁ 𝔉₂ (H j₀)) {D : GTopPair G}
    (hD : IsFamilyPair 𝔉₁ 𝔉₂ D) (a : ⨁ j, SplittingSummandLie hx₀ b EW S D.carrier j) :
    ∃ (y : SplittingSummandLie hx₀ b EW S D.carrier j₀)
      (c : ⨁ j, SplittingSummandLie hx₀ b EW S D.sub j),
        a = DirectSum.of _ j₀ y + summandMapLie hx₀ b EW S D.subInclusion c := by
  induction a using DirectSum.induction_on with
  | zero => exact ⟨0, 0, by simp only [map_zero, add_zero]⟩
  | add a a' h h' =>
    obtain ⟨y, c, rfl⟩ := h
    obtain ⟨y', c', rfl⟩ := h'
    exact ⟨y + y', c + c', by rw [map_add, map_add]; abel⟩
  | of j z =>
    by_cases hjj : j = j₀
    · subst hjj
      exact ⟨z, 0, by rw [map_zero, add_zero]⟩
    · by_cases hj2 : H j ∈ 𝔉₂
      · obtain ⟨c, rfl⟩ := surjective_summand_of_mem h.subset hD hj2 (hEW j) z
        exact ⟨0, DirectSum.of _ j c, by rw [map_zero, zero_add, summandMapLie_of]⟩
      · have hj1 : H j ∉ 𝔉₁ := fun hj1 ↦ (h.mem_or _ hj1).elim hj2 fun ⟨g, hg⟩ ↦
          hjj (hH.eq_of_conj j j₀ g⁻¹ (by rw [map_conj_eq_conjPreimage, inv_inv, hg]))
        refine ⟨0, 0, ?_⟩
        rw [summand_eq_zero_of_notMem h.left hD.space.isFamilyNumerable hj1 (hH.isClosed j) z]
        simp only [map_zero, add_zero]

end Adjacent

end Summands

section Sum

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {J : Type w} [DecidableEq J]
  {H : J → Subgroup G} (A : ∀ j, NormalizerTangent I (H j)) {X : Type v} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ)
  (EW : J → Type u) [∀ j, TopologicalSpace (EW j)]
  [∀ j, MulAction (NormalizerQuotient (H j)) (EW j)]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)]

/-- **The sum of the splitting maps** over the subgroups `H j`. -/
def splittingSumLie (S : SphereSourceSystem H) (E : Type*) [TopologicalSpace E] [MulAction G E]
    [ContinuousSMul G E] :
    (⨁ j, SplittingSummandLie hx₀ b EW S E j) →+ HalfSmashClasses S.fix hx₀ b E :=
  DirectSum.toAddMonoid fun j ↦ familySplittingLie (A j) hx₀ b (EW j) (S.model j) E

variable {A hx₀ b EW} {S : SphereSourceSystem H}

/-- The sum of the splitting maps on the elements of one summand. -/
theorem splittingSumLie_of {E : Type*} [TopologicalSpace E] [MulAction G E]
    [ContinuousSMul G E] (j : J) (z : SplittingSummandLie hx₀ b EW S E j) :
    splittingSumLie A hx₀ b EW S E (DirectSum.of _ j z) =
      familySplittingLie (A j) hx₀ b (EW j) (S.model j) E z :=
  DirectSum.toAddMonoid_of _ _ _

/-- **The sum of the splitting maps is natural** in the `G`-space `E`. -/
theorem map_splittingSumLie {E E' : Type*} [TopologicalSpace E] [MulAction G E]
    [ContinuousSMul G E] [TopologicalSpace E'] [MulAction G E'] [ContinuousSMul G E']
    (φ : EquivariantMap G E E') (a : ⨁ j, SplittingSummandLie hx₀ b EW S E j) :
    HalfSmashClasses.map S.fix hx₀ b φ (splittingSumLie A hx₀ b EW S E a) =
      splittingSumLie A hx₀ b EW S E' (summandMapLie hx₀ b EW S φ a) := by
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of j z =>
    rw [splittingSumLie_of, summandMapLie_of, splittingSumLie_of]
    exact map_familySplittingLie (A j) hx₀ b (S.model j) φ z
  | add a a' h h' => rw [map_add, map_add, map_add, map_add, h, h']

variable (A hx₀ b EW) in
/-- The family `𝔉` splits if the sum of the splitting maps is an isomorphism for all Hausdorff
classifying spaces of `𝔉` and all sources. -/
def FamilySplits (𝔉 : Set (Subgroup G)) : Prop :=
  ∀ (S : SphereSourceSystem H) (E : Type u) [TopologicalSpace E] [MulAction G E] [T2Space E]
    [ContinuousSMul G E], IsFamilyClassifying 𝔉 E →
      Function.Bijective (splittingSumLie A hx₀ b EW S E)

/-- For the empty `G`-space all groups are zero. -/
theorem familySplits_empty : FamilySplits A hx₀ b EW (∅ : Set (Subgroup G)) := by
  intro S E _ _ _ _ hE
  have hE0 : IsEmpty E := ⟨fun e ↦ by
    obtain ⟨L, hL, -⟩ := hE.isFamilyNumerable.exists_stabilizer_le e
    exact hL⟩
  have h1 : ∀ a : ⨁ j, SplittingSummandLie hx₀ b EW S E j, a = 0 := fun a ↦ by
    refine DFinsupp.ext fun j ↦ ?_
    have : IsEmpty (EW j × MulAction.fixedPoints (H j) E) := ⟨fun p ↦ hE0.elim p.2.1⟩
    exact HalfSmashClasses.eq_zero_of_isEmpty _
  exact ⟨fun a a' _ ↦ (h1 a).trans (h1 a').symm, fun z ↦
    ⟨0, (HalfSmashClasses.eq_zero_of_isEmpty _).trans (HalfSmashClasses.eq_zero_of_isEmpty z).symm⟩⟩

/-- It suffices to consider one classifying space. -/
theorem bijective_splittingSumLie_of_equiv {E E' : Type u} [TopologicalSpace E] [MulAction G E]
    [ContinuousSMul G E] [TopologicalSpace E'] [MulAction G E'] [ContinuousSMul G E']
    {φ : EquivariantMap G E E'} {ψ : EquivariantMap G E' E}
    (h : EquivariantHomotopic (ψ.comp φ) (.id G E))
    (h' : EquivariantHomotopic (φ.comp ψ) (.id G E'))
    (hE : Function.Bijective (splittingSumLie A hx₀ b EW S E)) :
    Function.Bijective (splittingSumLie A hx₀ b EW S E') := by
  have h1 : Function.Bijective (summandMapLie hx₀ b EW S φ) :=
    Function.bijective_iff_has_inverse.2 ⟨summandMapLie hx₀ b EW S ψ,
      fun a ↦ by rw [summandMapLie_summandMapLie, summandMapLie_congr h, summandMapLie_id],
      fun a ↦ by rw [summandMapLie_summandMapLie, summandMapLie_congr h', summandMapLie_id]⟩
  refine (Function.Bijective.of_comp_iff _ h1).1 ?_
  have h2 : splittingSumLie A hx₀ b EW S E' ∘ summandMapLie hx₀ b EW S φ =
      HalfSmashClasses.map S.fix hx₀ b φ ∘ splittingSumLie A hx₀ b EW S E :=
    funext fun a ↦ (map_splittingSumLie φ a).symm
  rw [h2]
  exact (HalfSmashClasses.bijective_map h h').comp hE

/-- **The inductive step**: if the family `𝔉₂` of closed subgroups splits, then so does the family
`𝔉₁` which consists of `𝔉₂` and the conjugates of its maximal element `H j₀`. -/
theorem FamilySplits.of_adjacent (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosedConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j))
    {𝔉₁ 𝔉₂ : Set (Subgroup G)} {j₀ : J} (h : IsAdjacentClosedFamily 𝔉₁ 𝔉₂ (H j₀))
    (h₂ : FamilySplits A hx₀ b EW 𝔉₂) : FamilySplits A hx₀ b EW 𝔉₁ := by
  intro S E _ _ _ _ hE
  -- the pair of classifying spaces
  let D := familyPair 𝔉₁ 𝔉₂
  have hD : IsFamilyPair 𝔉₁ 𝔉₂ D := isFamilyPair_familyPair h.subset
  have ht₁ : T2Space (FamilyClassifyingSpace 𝔉₁) := t2Space_familyClassifyingSpace h.left.isClosed
  have ht₂ : T2Space (FamilyClassifyingSpace 𝔉₂) := t2Space_familyClassifyingSpace h.right.isClosed
  have : T2Space D.carrier := inferInstanceAs (T2Space (MilnorJoinPair (FamilyClassifyingSpace 𝔉₂)
      (FamilyClassifyingSpace 𝔉₁)))
  obtain ⟨φ⟩ := hE.nonempty_map hD.space.isFamilyNumerable
  obtain ⟨ψ, hψ, hψ'⟩ := hD.space.exists_inverse hE φ
  refine bijective_splittingSumLie_of_equiv hψ hψ' ?_
  let F (S : SphereSourceSystem H) := HalfSmashClasses.map S.fix hx₀ b D.subInclusion
  let q (S : SphereSourceSystem H) := HalfSmashClasses.toCone S.fix hx₀ b D.subInclusion
  let ζ (S : SphereSourceSystem H) := familySplittingLie (ht₀ := S.fix) (ht₀' := S.fix' j₀) (A j₀)
    hx₀ b (EW j₀) (S.model j₀) D.carrier
  have hq : ∀ S : SphereSourceSystem H, Function.Bijective fun z ↦ q S (ζ S z) := fun S ↦
    bijective_cone_familySplittingLie (A j₀) hx₀ b hG h hD (hEW j₀) S.sphere (S.model j₀)
  have hexact : ∀ z, q S z = 0 ↔ ∃ y, F S y = z := StableClassesOver.exact_right _
  have hF : Function.Injective (F S) := StableClassesOver.mapHom_injective_of_surjective _ fun u ↦
    let ⟨z, hz⟩ := (hq (S.suspension 1)).2 u
    ⟨_, hz⟩
  have hdec := exists_eq_of_add_summandMapLie (hx₀ := hx₀) (b := b) (S := S) hH hEW h hD
  have hsum : ∀ y c, splittingSumLie A hx₀ b EW S D.carrier (DirectSum.of _ j₀ y +
      summandMapLie hx₀ b EW S D.subInclusion c) =
        ζ S y + F S (splittingSumLie A hx₀ b EW S D.sub c) :=
    fun y c ↦ by rw [map_add, splittingSumLie_of, ← map_splittingSumLie]
  have hqF : ∀ y, q S (F S y) = 0 := fun y ↦ (hexact _).2 ⟨y, rfl⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨y, c, rfl⟩ := hdec a
    rw [hsum] at ha
    have hy : y = 0 := by
      refine (hq S).1 (Eq.trans ?_ ((congrArg (q S) (map_zero (ζ S))).trans (map_zero _)).symm)
      have h1 := congrArg (q S) ha
      rwa [map_add, hqF, add_zero, map_zero] at h1
    rw [hy, map_zero, zero_add] at ha
    have hc : c = 0 := (injective_iff_map_eq_zero _).1 (h₂ S D.sub hD.sub).1 c
      ((injective_iff_map_eq_zero _).1 hF _ ha)
    rw [hy, hc]
    simp only [map_zero, add_zero]
  · obtain ⟨y, hy⟩ := (hq S).2 (q S z)
    obtain ⟨u, hu⟩ := (hexact (z - ζ S y)).1 ((map_sub _ _ _).trans (sub_eq_zero.2 hy.symm))
    obtain ⟨c, rfl⟩ := (h₂ S D.sub hD.sub).2 u
    exact ⟨_, (hsum y c).trans (by rw [hu, add_sub_cancel])⟩

end Sum

end TopComb
