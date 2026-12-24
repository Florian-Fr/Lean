module

public import TopComb.EquivariantHomotopy.StableSplitting.AdjacentSplitting
public import TopComb.EquivariantHomotopy.StableSplitting.ExactInjective

/-!
# The splitting theorem for classifying spaces of families

Let `G` be a finite group and let `H_j`, `j ∈ J`, be a complete set of representatives of the
conjugacy classes of subgroups of `G`, with `W_j = NH_j/H_j` and free contractible `W_j`-spaces
`EW_j`. For a family `𝔉` of subgroups with classifying space `E` the sum of the splitting maps

`⨁_j ω₀(T'_j; Sᵇ ∧ ((EW_j × E^{H_j})⁺ ∧ X^{H_j})) → ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X))`

is an isomorphism (`TopComb.bijective_splittingSum`). The proof is by induction on the number of
elements of `𝔉`; in the inductive step one removes the conjugates of a maximal element of `𝔉` and
uses the exact sequence of the mapping cone together with
`TopComb.bijective_cone_familySplitting`. This follows the pattern of the proof of Theorem (7.7) of
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 153-155.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint

namespace TopComb

universe u v w

/-! ### Representatives of the conjugacy classes of subgroups -/

/-- The subgroups `H j` form a complete set of representatives of the conjugacy classes of subgroups
of `G`. -/
structure IsConjugacyRepresentatives {G : Type*} [Group G] {J : Type*} (H : J → Subgroup G) :
    Prop where
  exists_eq : ∀ L : Subgroup G, ∃ (j : J) (g : G), L = (H j).map (MulAut.conj g).toMonoidHom
  eq_of_conj : ∀ (j j' : J) (g : G), H j = (H j').map (MulAut.conj g).toMonoidHom → j = j'

/-! ### Sources -/

/-- The source `T` of the splitting theorem: a pointed `G`-space with cell structures on its
suspensions and with models `T' j` of the fixed point spaces of the subgroups `H j`. The examples
are the spheres `Sⁿ` with trivial action. -/
structure SourceSystem {G : Type u} [Group G] [TopologicalSpace G] {J : Type w}
    (H : J → Subgroup G) where
  /-- The `G`-space `T`. -/
  T : Type u
  [topology : TopologicalSpace T]
  [action : MulAction G T]
  [t2 : T2Space T]
  [continuousAction : ContinuousConstSMul G T]
  /-- The base point of `T`. -/
  pt : T
  fix : ∀ g : G, g • pt = pt
  complex : IsRealStablyComplex fix
  /-- The model of the fixed points of `H j`. -/
  T' : J → Type u
  [topology' : ∀ j, TopologicalSpace (T' j)]
  [action' : ∀ j, MulAction (NormalizerQuotient (H j)) (T' j)]
  /-- The base point of `T' j`. -/
  pt' : ∀ j, T' j
  fix' : ∀ j (w : NormalizerQuotient (H j)), w • pt' j = pt' j
  /-- The space `T' j` is a model of the fixed points. -/
  model : ∀ j, SourceModel (H j) (pt' j) pt

namespace SourceSystem

attribute [instance] topology action t2 continuousAction topology' action'

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] {J : Type w}
  (H : J → Subgroup G)

/-- The source `S⁰`. -/
def zeroSphere [Finite G] : SourceSystem H where
  T := ZeroSphere.{u}
  continuousAction := ⟨fun g ↦ continuous_id.congr fun t ↦ (ZeroSphere.smul_eq g t).symm⟩
  pt := Sum.inr ()
  fix := ZeroSphere.fix G
  complex := isRealStablyComplex_zeroSphere G
  T' _ := ZeroSphere.{u}
  pt' _ := Sum.inr ()
  fix' _ := ZeroSphere.fix _
  model j := SourceModel.zeroSphere (H j)

variable {H}

/-- The source `Sⁿ ∧ T`. -/
def sphere (S : SourceSystem H) (n : ℕ) : SourceSystem H where
  T := RepSuspension G (TrivialRep G n) S.fix
  t2 := Smash.t2Space _ _
  continuousAction :=
    have := continuousSMul_repSuspension (TrivialRep G n) S.fix
    inferInstance
  pt := Smash.base
  fix := suspBase (TrivialRep G n) S.fix
  complex := S.complex.sphere n
  T' j := RepSuspension _ (TrivialRep (NormalizerQuotient (H j)) n) (S.fix' j)
  pt' _ := Smash.base
  fix' j := suspBase (TrivialRep _ n) (S.fix' j)
  model j := (S.model j).sphere n (S.fix' j) S.fix

end SourceSystem

/-! ### The sum of the splitting maps -/

section Homotopy

variable {G : Type u} [Group G] {H : Subgroup G} {EW : Type u} [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] {E E' : Type u} [TopologicalSpace E] [MulAction G E]
  [TopologicalSpace E'] [MulAction G E']

variable (H EW) in
theorem weylProdMap_homotopic {φ ψ : EquivariantMap G E E'} (h : EquivariantHomotopic φ ψ) :
    EquivariantHomotopic (weylProdMap H EW φ) (weylProdMap H EW ψ) := by
  obtain ⟨h⟩ := h
  exact ⟨{
    toFun := fun p ↦ (p.2.1, ⟨h (p.1, p.2.2.1), fun k ↦ (h.map_smul p.1 (k : G) p.2.2.1).symm.trans
      (congrArg (fun e ↦ h (p.1, e)) (p.2.2.2 k))⟩)
    continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
      ((h.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
        (continuous_snd.comp continuous_snd)))).subtype_mk _)
    map_zero_left := fun p ↦ Prod.ext rfl (Subtype.ext (h.apply_zero _))
    map_one_left := fun p ↦ Prod.ext rfl (Subtype.ext (h.apply_one _))
    prop' := fun t w p ↦ Prod.ext rfl (by
      induction w using QuotientGroup.induction_on with
      | H n => exact Subtype.ext (h.map_smul t (n : G) p.2.1)) }⟩

end Homotopy

section Sum

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] {J : Type w}
  {H : J → Subgroup G} {X : Type v} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [T2Space X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ)
  (EW : J → Type u) [∀ j, TopologicalSpace (EW j)]
  [∀ j, MulAction (NormalizerQuotient (H j)) (EW j)]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)]

/-- The summand `ω₀(T'_j; Sᵇ ∧ ((EW_j × E^{H_j})⁺ ∧ X^{H_j}))` of the splitting theorem. -/
abbrev SplittingSummand (S : SourceSystem H) (E : Type u) [TopologicalSpace E] [MulAction G E]
    (j : J) : Type _ :=
  StableClasses (S.fix' j) (SphereHalfSmash.fix (E := EW j × MulAction.fixedPoints (H j) E)
    (hx₀ := fixedBase_fix (H j) hx₀) (b := b))

/-- **The sum of the splitting maps** over the subgroups `H j`. -/
def splittingSum [Fintype J] (S : SourceSystem H) (E : Type u) [TopologicalSpace E] [MulAction G E]
    [ContinuousConstSMul G E] : (∀ j, SplittingSummand hx₀ b EW S E j) →+
      StableClasses S.fix (SphereHalfSmash.fix (E := E) (hx₀ := hx₀) (b := b)) :=
  ∑ j, (familySplitting hx₀ b (EW j) (S.model j) E).comp (Pi.evalAddMonoidHom _ j)

theorem splittingSum_apply [Fintype J] (S : SourceSystem H) (E : Type u) [TopologicalSpace E]
    [MulAction G E] [ContinuousConstSMul G E] (a : ∀ j, SplittingSummand hx₀ b EW S E j) :
    splittingSum hx₀ b EW S E a = ∑ j, familySplitting hx₀ b (EW j) (S.model j) E (a j) := by
  rw [splittingSum, AddMonoidHom.finsetSum_apply]
  rfl

/-- The maps between the summands given by a `G`-map `E → E'`. -/
def summandMap (S : SourceSystem H) {E E' : Type u} [TopologicalSpace E] [MulAction G E]
    [TopologicalSpace E'] [MulAction G E'] (φ : EquivariantMap G E E') (j : J) :
    SplittingSummand hx₀ b EW S E j →+ SplittingSummand hx₀ b EW S E' j :=
  StableClasses.mapHom (.id _ (S.pt' j))
    (SphereHalfSmash.map (fixedBase_fix (H j) hx₀) b (weylProdMap (H j) (EW j) φ))

/-- The sum of the splitting maps is natural in the `G`-space `E`. -/
theorem map_splittingSum [Fintype J] (S : SourceSystem H) {E E' : Type u} [TopologicalSpace E]
    [MulAction G E] [ContinuousConstSMul G E] [TopologicalSpace E'] [MulAction G E']
    [ContinuousConstSMul G E'] (φ : EquivariantMap G E E')
    (a : ∀ j, SplittingSummand hx₀ b EW S E j) :
    (StableClasses.mapHom (.id G S.pt) (SphereHalfSmash.map hx₀ b φ) :
      StableClasses S.fix SphereHalfSmash.fix →+ StableClasses S.fix SphereHalfSmash.fix)
        (splittingSum hx₀ b EW S E a) =
      splittingSum hx₀ b EW S E' fun j ↦ summandMap hx₀ b EW S φ j (a j) := by
  rw [splittingSum_apply, splittingSum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_familySplitting hx₀ b (S.model j) φ (a j)

omit [Finite G] [DiscreteTopology G] [ContinuousConstSMul G X] [T2Space X]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)] in
/-- If `E^H` is empty, then the summand of `H` is zero. -/
theorem summand_eq_zero (S : SourceSystem H) (E : Type u) [TopologicalSpace E] [MulAction G E]
    (j : J) [IsEmpty (MulAction.fixedPoints (H j) E)] (a : SplittingSummand hx₀ b EW S E j) :
    a = 0 := by
  have h : PointedEquivariantMap.id (NormalizerQuotient (H j)) (Smash.base : SphereHalfSmash
      (EW j × MulAction.fixedPoints (H j) E) (fixedBase_fix (H j) hx₀) b) =
        .const Smash.base SphereHalfSmash.fix :=
    Subtype.ext (EquivariantMap.ext fun z ↦ SphereHalfSmash.eq_base_of_isEmpty z)
  rw [← StableClasses.map_id a, h, StableClasses.map_const_right]

/-- The bijectivity of the sum of the splitting maps is invariant under `G`-homotopy equivalences
of the `G`-space `E`. -/
theorem bijective_splittingSum_of_equiv [Fintype J] (S : SourceSystem H) {E E' : Type u}
    [TopologicalSpace E] [MulAction G E] [ContinuousConstSMul G E] [TopologicalSpace E']
    [MulAction G E'] [ContinuousConstSMul G E'] {φ : EquivariantMap G E E'}
    {ψ : EquivariantMap G E' E} (h : EquivariantHomotopic (ψ.comp φ) (.id G E))
    (h' : EquivariantHomotopic (φ.comp ψ) (.id G E'))
    (hE : Function.Bijective (splittingSum hx₀ b EW S E)) :
    Function.Bijective (splittingSum hx₀ b EW S E') := by
  have h1 : ∀ j, Function.Bijective (summandMap hx₀ b EW S φ j) := fun j ↦
    SphereHalfSmash.bijective_map _ b (ψ := weylProdMap (H j) (EW j) ψ)
      (weylProdMap_homotopic (H j) (EW j) h) (weylProdMap_homotopic (H j) (EW j) h')
  have h2 : Function.Bijective fun (a : ∀ j, SplittingSummand hx₀ b EW S E j) (j : J) ↦
      summandMap hx₀ b EW S φ j (a j) := Function.Bijective.piMap h1
  have h3 := SphereHalfSmash.bijective_map (ht₀ := S.fix) hx₀ b h h'
  refine (Function.Bijective.of_comp_iff _ h2).1 ?_
  have h4 : splittingSum hx₀ b EW S E' ∘ (fun (a : ∀ j, SplittingSummand hx₀ b EW S E j) (j : J) ↦
      summandMap hx₀ b EW S φ j (a j)) =
        (fun z ↦ StableClasses.map (.id G S.pt) (SphereHalfSmash.map hx₀ b φ) z) ∘
          splittingSum hx₀ b EW S E :=
    funext fun a ↦ (map_splittingSum hx₀ b EW S φ a).symm
  rw [h4]
  exact h3.comp hE

/-! ### The induction -/

variable {EW}

/-- **The inductive step**: if the sum of the splitting maps is bijective for the classifying spaces
of `𝔉₂`, then this holds for the classifying spaces of `𝔉₁`, where `𝔉₁` consists of `𝔉₂` and the
conjugates of the maximal element `H j₀`. -/
theorem bijective_splittingSum_step [Fintype J] (hH : IsConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j))
    {𝔉₁ 𝔉₂ : Set (Subgroup G)} {j₀ : J} (h : IsAdjacentFamily 𝔉₁ 𝔉₂ (H j₀)) {D : GTopPair G}
    [T2Space D.carrier] (hD : IsFamilyPair 𝔉₁ 𝔉₂ D)
    (h₂ : ∀ S : SourceSystem H, Function.Bijective (splittingSum hx₀ b EW S D.sub))
    (S : SourceSystem H) : Function.Bijective (splittingSum hx₀ b EW S D.carrier) := by
  classical
  let f := SphereHalfSmash.map hx₀ b D.subInclusion
  let F (S : SourceSystem H) : StableClasses S.fix SphereHalfSmash.fix →+
      StableClasses S.fix SphereHalfSmash.fix := StableClasses.mapHom (.id G S.pt) f
  let q (S : SourceSystem H) : StableClasses S.fix SphereHalfSmash.fix →+
      StableClasses S.fix (MappingCone.smul_base _ f) :=
    StableClasses.mapHom (.id G S.pt) (MappingCone.incl SphereHalfSmash.fix f)
  have hq : ∀ S : SourceSystem H, Function.Bijective
      fun z : SplittingSummand hx₀ b EW S D.carrier j₀ ↦
        q S (familySplitting hx₀ b (EW j₀) (S.model j₀) D.carrier z) := fun S ↦
    bijective_cone_familySplitting hx₀ b h hD (hEW j₀) S.complex.isStablyComplex (S.model j₀)
  have hexact : ∀ z, q S z = 0 ↔ ∃ y, F S y = z := fun z ↦ StableClasses.exact_right f z
  have hF : Function.Injective (F S) :=
    StableClasses.mapHom_injective_of_surjective f fun u ↦
      let ⟨z, hz⟩ := (hq (S.sphere 1)).2 u
      ⟨_, hz⟩
  have hnat : ∀ a, F S (splittingSum hx₀ b EW S D.sub a) = splittingSum hx₀ b EW S D.carrier
      fun j ↦ summandMap hx₀ b EW S D.subInclusion j (a j) :=
    map_splittingSum hx₀ b EW S D.subInclusion
  -- the summands of the subgroups `H j` with `j ≠ j₀`
  have hj : ∀ j ≠ j₀, Function.Surjective (summandMap hx₀ b EW S D.subInclusion j) := by
    intro j hjj a
    by_cases hj2 : H j ∈ 𝔉₂
    · obtain ⟨ψ, h3, h4⟩ := (isFamilyClassifying_prod_fixedPoints hD.sub hj2
        (hEW j)).exists_inverse (isFamilyClassifying_prod_fixedPoints hD.space (h.subset hj2)
          (hEW j)) (weylProdMap (H j) (EW j) D.subInclusion)
      exact (SphereHalfSmash.bijective_map (ht₀ := S.fix' j) (fixedBase_fix (H j) hx₀) b h3
        h4).2 a
    · have hj1 : H j ∉ 𝔉₁ := fun hj1 ↦ (h.mem_or _ hj1).elim hj2 fun ⟨g, hg⟩ ↦
        hjj (hH.eq_of_conj j j₀ g hg)
      have := h.left.isEmpty_fixedPoints hD.space.isFamilyNumerable hj1
      exact ⟨0, (map_zero _).trans (summand_eq_zero hx₀ b EW S D.carrier j a).symm⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, fun z ↦ ?_⟩
  · -- the summand of `j₀` vanishes
    choose a' ha' using fun j : {j // j ≠ j₀} ↦ hj j.1 j.2 (a j.1)
    have h0 : a j₀ = 0 := by
      refine (hq S).1 (Eq.trans ?_ ((congrArg (q S) (map_zero _)).trans (map_zero _)).symm)
      have h1 := congrArg (q S) ha
      rw [splittingSum_apply, map_sum, map_zero] at h1
      rw [Finset.sum_eq_single j₀ (fun j _ hjj ↦ ?_) fun hj ↦ absurd (Finset.mem_univ j₀) hj]
        at h1
      · exact h1
      · refine (hexact _).2 ⟨familySplitting hx₀ b (EW j) (S.model j) D.sub (a' ⟨j, hjj⟩), ?_⟩
        refine (map_familySplitting hx₀ b (S.model j) D.subInclusion (a' ⟨j, hjj⟩)).trans ?_
        exact congrArg (familySplitting hx₀ b (EW j) (S.model j) D.carrier) (ha' ⟨j, hjj⟩)
    -- all summands come from `E₂`
    let c : ∀ j, SplittingSummand hx₀ b EW S D.sub j := fun j ↦
      if hjj : j ≠ j₀ then a' ⟨j, hjj⟩ else 0
    have hc : (fun j ↦ summandMap hx₀ b EW S D.subInclusion j (c j)) = a := by
      funext j
      by_cases hjj : j = j₀
      · subst hjj
        rw [h0, show c j = 0 from dite_eq_right (not_not.2 rfl), map_zero]
      · exact (congrArg (summandMap hx₀ b EW S D.subInclusion j)
          (dite_eq_left hjj : c j = a' ⟨j, hjj⟩)).trans (ha' ⟨j, hjj⟩)
    have h1 : c = 0 := by
      refine (injective_iff_map_eq_zero (splittingSum hx₀ b EW S D.sub)).1 (h₂ S).1 c
        ((injective_iff_map_eq_zero (F S)).1 hF _ ?_)
      rw [hnat, hc, ha]
    rw [← hc, h1]
    exact funext fun j ↦ map_zero _
  · obtain ⟨y, hy⟩ := (hq S).2 (q S z)
    obtain ⟨u, hu⟩ := (hexact (z - familySplitting hx₀ b (EW j₀) (S.model j₀) D.carrier y)).1
      ((map_sub _ _ _).trans (sub_eq_zero.2 hy.symm))
    obtain ⟨a, rfl⟩ := (h₂ S).2 u
    refine ⟨(fun j ↦ summandMap hx₀ b EW S D.subInclusion j (a j)) + Pi.single j₀ y, ?_⟩
    rw [map_add, ← hnat, hu, splittingSum_apply, Finset.sum_eq_single j₀ (fun j _ hjj ↦ by
      rw [Pi.single_eq_of_ne hjj, map_zero]) fun hj ↦ absurd (Finset.mem_univ j₀) hj,
      Pi.single_eq_same, sub_add_cancel]

/-- **The splitting theorem for classifying spaces of families**: for a family `𝔉` of subgroups with
classifying space `E` the sum of the splitting maps
`⨁_j ω₀(T'_j; Sᵇ ∧ ((EW_j × E^{H_j})⁺ ∧ X^{H_j})) → ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X))` is bijective. -/
theorem bijective_splittingSum [Fintype J] (hH : IsConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j))
    {𝔉 : Set (Subgroup G)} (h𝔉 : IsSubgroupFamily 𝔉) (S : SourceSystem H) (E : Type u)
    [TopologicalSpace E] [MulAction G E] [T2Space E] [ContinuousSMul G E]
    (hE : IsFamilyClassifying 𝔉 E) : Function.Bijective (splittingSum hx₀ b EW S E) := by
  induction hn : 𝔉.ncard using Nat.strong_induction_on generalizing 𝔉 S E with
  | ind n ih =>
  rcases 𝔉.eq_empty_or_nonempty with rfl | hne
  · have hE0 : IsEmpty E := ⟨fun e ↦ h𝔉.mem_of_fixed hE.isFamilyNumerable (J := ⊥) (e := e)
      fun k hk ↦ by rw [Subgroup.mem_bot.1 hk, one_smul]⟩
    have h1 : ∀ (S : SourceSystem H) (z : StableClasses S.fix (SphereHalfSmash.fix (E := E)
        (hx₀ := hx₀) (b := b))), z = 0 := fun S z ↦ by
      have h : PointedEquivariantMap.id G (Smash.base : SphereHalfSmash E hx₀ b) =
          .const Smash.base SphereHalfSmash.fix :=
        Subtype.ext (EquivariantMap.ext fun z ↦ SphereHalfSmash.eq_base_of_isEmpty z)
      rw [← StableClasses.map_id z, h, StableClasses.map_const_right]
    refine ⟨fun a a' _ ↦ funext fun j ↦ ?_, fun z ↦ ⟨0, (h1 S _).trans (h1 S z).symm⟩⟩
    have : IsEmpty (MulAction.fixedPoints (H j) E) := ⟨fun e ↦ hE0.elim e.1⟩
    exact (summand_eq_zero hx₀ b EW S E j _).trans (summand_eq_zero hx₀ b EW S E j _).symm
  -- a maximal element of the family and the family without its conjugates
  obtain ⟨M, hM⟩ := 𝔉.toFinite.exists_maximal hne
  obtain ⟨j₀, g₀, hg₀⟩ := hH.exists_eq M
  have hconj : ∀ (L : Subgroup G) (a c : G), (L.map (MulAut.conj a).toMonoidHom).map
      (MulAut.conj c).toMonoidHom = L.map (MulAut.conj (c * a)).toMonoidHom := fun L a c ↦ by
    rw [Subgroup.map_map]
    exact congrArg (fun f ↦ L.map f) (MonoidHom.ext fun x ↦ by simp [mul_assoc])
  let 𝔉₂ : Set (Subgroup G) := {L | L ∈ 𝔉 ∧ ∀ g : G, L ≠ (H j₀).map (MulAut.conj g).toMonoidHom}
  have h : IsAdjacentFamily 𝔉 𝔉₂ (H j₀) :=
    { left := h𝔉
      right :=
        { of_conj := fun L g hL ↦ ⟨h𝔉.of_conj L g hL.1, fun a ha ↦ hL.2 (g * a) (by
            rw [ha, hconj])⟩
          of_le := fun L hL L' hle ↦ ⟨h𝔉.of_le L hL.1 L' hle, fun a ha ↦ by
            have h1 : M ≤ L.map (MulAut.conj (g₀ * a⁻¹)).toMonoidHom := by
              refine le_trans (le_of_eq ?_) (Subgroup.map_mono hle)
              rw [ha, hconj, inv_mul_cancel_right, hg₀]
            have h2 := hM.eq_of_le (h𝔉.conj_mem hL.1 _) h1
            refine hL.2 a ?_
            have h3 := congrArg (fun K : Subgroup G ↦
              K.map (MulAut.conj (a * g₀⁻¹)).toMonoidHom) (h2.symm.trans hg₀)
            simp only [hconj] at h3
            rw [inv_mul_cancel_right, show a * g₀⁻¹ * (g₀ * a⁻¹) = 1 by group] at h3
            refine Eq.trans ?_ h3
            refine ((congrArg (fun f ↦ L.map f) ?_).trans (Subgroup.map_id L)).symm
            ext x
            simp⟩ }
      subset := fun L hL ↦ hL.1
      mem := h𝔉.of_conj _ g₀ (hg₀ ▸ hM.prop)
      notMem := fun h1 ↦ h1.2 1 (by
        refine ((congrArg (fun f ↦ (H j₀).map f) ?_).trans (Subgroup.map_id _)).symm
        ext x
        simp)
      mem_or := fun L hL ↦ by
        by_cases h1 : ∃ g : G, L = (H j₀).map (MulAut.conj g).toMonoidHom
        · exact .inr h1
        · exact .inl ⟨hL, fun g hg ↦ h1 ⟨g, hg⟩⟩ }
  have hlt : 𝔉₂.ncard < n := hn ▸ Set.ncard_lt_ncard
    ((Set.ssubset_iff_of_subset h.subset).2 ⟨H j₀, h.mem, h.notMem⟩) 𝔉.toFinite
  -- the pair of classifying spaces
  have hD : IsFamilyPair 𝔉 𝔉₂ (familyPair 𝔉 𝔉₂) := isFamilyPair_familyPair h.subset
  have ht (𝔉 : Set (Subgroup G)) : T2Space (FamilyClassifyingSpace 𝔉) :=
    t2Space_familyClassifyingSpace fun L _ ↦ isClosed_discrete _
  have ht' := ht 𝔉
  have ht₂ := ht 𝔉₂
  have : T2Space (familyPair 𝔉 𝔉₂).carrier :=
    inferInstanceAs (T2Space (MilnorJoinPair (FamilyClassifyingSpace 𝔉₂)
      (FamilyClassifyingSpace 𝔉)))
  have hbij := bijective_splittingSum_step hx₀ b hH hEW h hD
    (fun S ↦ ih _ hlt h.right S _ hD.sub rfl) S
  obtain ⟨φ⟩ := hE.nonempty_map hD.space.isFamilyNumerable
  obtain ⟨ψ, h1, h2⟩ := hD.space.exists_inverse hE φ
  exact bijective_splittingSum_of_equiv hx₀ b EW S h1 h2 hbij

end Sum

end TopComb
