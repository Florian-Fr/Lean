module

public import TopComb.AlexanderSpanier.Cohomology
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Metrizable.Basic

/-!
# Tautness in Alexander–Spanier cohomology

A subspace `A` of a topological space `X` is taut if `colim_N H̄ⁿ(N; M) → H̄ⁿ(A; M)` is an
isomorphism, the colimit over the open neighbourhoods `N` of `A`. In Alexander–Spanier
cohomology this follows from the existence of functions `f : N → A`, in general not continuous,
that are the identity on `A` and move the points of `N` by a small amount: `f` sends cocycles of `A`
to cocycles of `N`, and the prism operator of `f` and the identity shows that a cocycle of `X`
differs on `N` from the cocycle pulled back from `A` by a coboundary.

* `AlexanderSpanier.HasSmallRetractions A`: for every family `S` of open sets that covers `A` there
  are an open neighbourhood `N` of `A` and a function `f : N → A`, the identity on `A`, such that
  every point of `N` has a neighbourhood `O` with `O ∪ f(O)` contained in a member of `S`;
* `AlexanderSpanier.HasSmallRetractions.exists_extension`,
  `AlexanderSpanier.HasSmallRetractions.exists_restriction_eq_zero`: tautness;
* `AlexanderSpanier.hasSmallRetractions_of_isCompact`: compact subspaces of Hausdorff spaces;
* `AlexanderSpanier.hasSmallRetractions_of_isClosed`: closed subspaces of paracompact Hausdorff
  spaces;
* `AlexanderSpanier.hasSmallRetractions_of_paracompact`: subspaces with arbitrarily small
  open neighbourhoods that are paracompact Hausdorff spaces, e.g. all subspaces of metrizable
  spaces;
* `AlexanderSpanier.hasSmallRetractions_of_retraction`: retracts of neighbourhoods, with no
  condition on `X`.

These are the cases of W. S. Massey, *Homology and Cohomology Theory* (1978), Section 1.6 and
E. H. Spanier, *Algebraic Topology*, Section 6.6. In the first three cases the function `f` is
obtained from a star refinement `W` of `S`: a point `x` in a member of `W` that meets `A` is sent to
a point of `A` in the same member.
-/

@[expose] public section

open Topology Filter Set

namespace TopComb.AlexanderSpanier

variable {X : Type*} [TopologicalSpace X]

/-- **Small retractions**: for every family `S` of open sets that covers `A` there are an open
neighbourhood `N` of `A` and a function `f`, not necessarily continuous, that maps `N` to `A` and is
the identity on `A`, such that every point of `N` has a neighbourhood `O` with `O ∪ f(O)` contained
in a member of `S`. -/
def HasSmallRetractions (A : Set X) : Prop :=
  ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U) → A ⊆ ⋃₀ S →
    ∃ (N : Set X) (f : X → X), IsOpen N ∧ A ⊆ N ∧ MapsTo f N A ∧ EqOn f id A ∧
      ∀ x ∈ N, ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ N ∧ ∃ U ∈ S, ∀ y ∈ O, y ∈ U ∧ f y ∈ U

/-- **Barycentric refinements near `A`**: every family of open sets that covers `A` has a refinement
of the same kind such that the members that contain a given point all lie in one member of the
given family. -/
def HasBarycentricRefinements (A : Set X) : Prop :=
  ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U) → A ⊆ ⋃₀ S →
    ∃ W : Set (Set X), (∀ V ∈ W, IsOpen V) ∧ A ⊆ ⋃₀ W ∧
      ∀ x ∈ ⋃₀ W, ∃ U ∈ S, ∀ V ∈ W, x ∈ V → V ⊆ U

theorem HasBarycentricRefinements.hasSmallRetractions {A : Set X}
    (h : HasBarycentricRefinements A) : HasSmallRetractions A := by
  classical
  intro S hS hA
  obtain ⟨W₁, hW₁, hA₁, hb₁⟩ := h S hS hA
  obtain ⟨W₂, hW₂, hA₂, hb₂⟩ := h W₁ hW₁ hA₁
  -- the members of the star refinement `W₂` that meet `A`
  let W : Set (Set X) := {V | V ∈ W₂ ∧ (V ∩ A).Nonempty}
  have hx (x : X) (hx : x ∈ ⋃₀ W) : ∃ a ∈ A, ∃ V ∈ W₂, x ∈ V ∧ a ∈ V := by
    obtain ⟨V, ⟨hV, a, haV, ha⟩, hxV⟩ := hx
    exact ⟨a, ha, V, hV, hxV, haV⟩
  choose! g hgA V hV hxV hgV using hx
  refine ⟨⋃₀ W, fun x => if x ∈ A then x else g x, isOpen_sUnion fun U hU => hW₂ U hU.1,
    fun a ha => ?_, fun x hx => ?_, fun a ha => ite_eq_left ha, fun x hx => ?_⟩
  · obtain ⟨U, hU, haU⟩ := hA₂ ha
    exact ⟨U, ⟨hU, a, haU, ha⟩, haU⟩
  · by_cases ha : x ∈ A
    · simp [ha]
    · simpa [ha] using hgA x hx
  · obtain ⟨O, ⟨hO, a, haO, ha⟩, hxO⟩ := hx
    obtain ⟨U, hU, hUS⟩ := hb₁ x (by
      obtain ⟨T, hT, h⟩ := hb₂ x ⟨O, hO, hxO⟩
      exact ⟨T, hT, h O hO hxO hxO⟩)
    refine ⟨O, hW₂ O hO, hxO, subset_sUnion_of_mem ⟨hO, a, haO, ha⟩, U, hU, fun y hy => ?_⟩
    obtain ⟨T, hT, h⟩ := hb₂ y ⟨O, hO, hy⟩
    have hTU : T ⊆ U := hUS T hT (h O hO hy hxO)
    refine ⟨hTU (h O hO hy hy), ?_⟩
    have hyW : y ∈ ⋃₀ W := ⟨O, ⟨hO, a, haO, ha⟩, hy⟩
    by_cases hyA : y ∈ A
    · simpa [hyA] using hTU (h O hO hy hy)
    · simpa [hyA] using hTU (h _ (hV y hyW) (hxV y hyW) (hgV y hyW))

/-- **Neighbourhood retracts** have small retractions. -/
theorem hasSmallRetractions_of_retraction {A N : Set X} (hN : IsOpen N) (hA : A ⊆ N) {r : X → X}
    (hr : ContinuousOn r N) (hrA : MapsTo r N A) (hr' : EqOn r id A) : HasSmallRetractions A := by
  intro S hS hAS
  have ho (U : Set X) (hU : U ∈ S) : IsOpen (U ∩ (N ∩ r ⁻¹' U)) :=
    (hS U hU).inter (hr.isOpen_inter_preimage hN (hS U hU))
  refine ⟨⋃ U ∈ S, U ∩ (N ∩ r ⁻¹' U), r, isOpen_biUnion ho, fun a ha => ?_, fun x hx => ?_, hr',
    fun x hx => ?_⟩
  · obtain ⟨U, hU, haU⟩ := hAS ha
    exact mem_biUnion hU ⟨haU, hA ha, by simpa [hr' ha] using haU⟩
  · obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.1 hx
    exact hrA hxU.2.1
  · obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.1 hx
    exact ⟨_, ho U hU, hxU, subset_biUnion_of_mem (u := fun U => U ∩ (N ∩ r ⁻¹' U)) hU, U, hU,
      fun y hy => ⟨hy.1, hy.2.2⟩⟩

/-- Every open covering of a paracompact Hausdorff space has a barycentric refinement. -/
theorem exists_barycentric_refinement [ParacompactSpace X] [T2Space X] {ι : Type*}
    (u : ι → Set X) (hu : ∀ i, IsOpen (u i)) (hc : ⋃ i, u i = univ) :
    ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x, x ∈ W x) ∧
      ∀ y, ∃ i, ∀ x, y ∈ W x → W x ⊆ u i := by
  obtain ⟨v, hv, hvc, hlf, hvu⟩ := precise_refinement u hu hc
  obtain ⟨F, hFc, hF, hFv⟩ := exists_iUnion_eq_closed_subset hv hlf.point_finite hvc
  have hFlf : LocallyFinite F := hlf.subset hFv
  refine ⟨fun x => (⋂ i ∈ {i | x ∈ F i}, v i) ∩ (⋃ i : {i // x ∉ F i}, F i)ᶜ, fun x => ?_,
    fun x => ⟨mem_iInter₂.2 fun i hi => hFv i hi, ?_⟩, fun y => ?_⟩
  · exact ((hFlf.point_finite x).isOpen_biInter fun i _ => hv i).inter
      ((hFlf.comp_injective Subtype.val_injective).isClosed_iUnion fun i => hF i.1).isOpen_compl
  · simp
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hFc.symm ▸ mem_univ y : y ∈ ⋃ i, F i)
    refine ⟨i, fun x hy z hz => ?_⟩
    have hx : x ∈ F i := by
      by_contra hx
      exact hy.2 (mem_iUnion.2 ⟨⟨i, hx⟩, hi⟩)
    exact hvu i (mem_iInter₂.1 hz.1 i hx)

/-- **Closed subspaces of paracompact Hausdorff spaces** have barycentric refinements. -/
theorem hasBarycentricRefinements_of_isClosed [ParacompactSpace X] [T2Space X] {A : Set X}
    (hA : IsClosed A) : HasBarycentricRefinements A := by
  intro S hS hAS
  obtain ⟨W, hW, hxW, hb⟩ := exists_barycentric_refinement
    (fun i : Option S => i.elim Aᶜ fun U => U.1)
    (fun i => by cases i with
      | none => exact hA.isOpen_compl
      | some U => exact hS U.1 U.2)
    (eq_univ_of_forall fun x => by
      by_cases hx : x ∈ A
      · obtain ⟨U, hU, hxU⟩ := hAS hx
        exact mem_iUnion.2 ⟨some ⟨U, hU⟩, hxU⟩
      · exact mem_iUnion.2 ⟨none, hx⟩)
  refine ⟨{V | ∃ x, V = W x ∧ (V ∩ A).Nonempty}, ?_, fun a ha => ?_, ?_⟩
  · rintro _ ⟨x, rfl, -⟩
    exact hW x
  · exact ⟨W a, ⟨a, rfl, a, hxW a, ha⟩, hxW a⟩
  · rintro y ⟨_, ⟨x, rfl, a, hax, ha⟩, hy⟩
    obtain ⟨i, hi⟩ := hb y
    cases i with
    | none => exact absurd ha (hi x hy hax)
    | some U =>
      refine ⟨U.1, U.2, ?_⟩
      rintro _ ⟨x', rfl, -⟩ hy'
      exact hi x' hy'

/-- Subspaces with arbitrarily small open neighbourhoods that are paracompact Hausdorff spaces have
barycentric refinements. -/
theorem hasBarycentricRefinements_of_paracompact {A : Set X}
    (h : ∀ U, IsOpen U → A ⊆ U → ∃ V, IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧ ParacompactSpace V ∧ T2Space V) :
    HasBarycentricRefinements A := by
  intro S hS hAS
  obtain ⟨V, hV, hAV, hVS, _, _⟩ := h _ (isOpen_sUnion hS) hAS
  obtain ⟨W, hW, hxW, hb⟩ := exists_barycentric_refinement (X := V)
    (fun U : S => Subtype.val ⁻¹' U.1) (fun U => (hS U.1 U.2).preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => by
      obtain ⟨U, hU, hxU⟩ := hVS x.2
      exact mem_iUnion.2 ⟨⟨U, hU⟩, hxU⟩)
  refine ⟨range fun x => Subtype.val '' W x, ?_, fun a ha => ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hV.isOpenMap_subtype_val _ (hW x)
  · exact ⟨_, ⟨⟨a, hAV ha⟩, rfl⟩, ⟨a, hAV ha⟩, hxW _, rfl⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, y, hy, rfl⟩
    obtain ⟨U, hU⟩ := hb y
    refine ⟨U.1, U.2, ?_⟩
    rintro _ ⟨x', rfl⟩ ⟨y', hy', he⟩
    obtain rfl := Subtype.val_injective he
    exact image_subset_iff.2 (hU x' hy')

/-- **Compact subspaces of Hausdorff spaces** have barycentric refinements. -/
theorem hasBarycentricRefinements_of_isCompact [T2Space X] {A : Set X} (hA : IsCompact A) :
    HasBarycentricRefinements A := by
  intro S hS hAS
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover (fun U : S => U.1) (fun U => hS U.1 U.2)
    (by rwa [← sUnion_eq_iUnion])
  -- closed coverings `K ⊆ int L ⊆ L ⊆ U` of `A`
  have hc : ⋃ U : t, (Subtype.val ⁻¹' U.1.1 : Set A) = univ := eq_univ_of_forall fun a => by
    obtain ⟨U, hU, haU⟩ := mem_iUnion₂.1 (ht a.2)
    exact mem_iUnion.2 ⟨⟨U, hU⟩, haU⟩
  obtain ⟨V, hVc, hV, hVU⟩ := exists_iUnion_eq_closure_subset
    (fun U : t => (hS U.1.1 U.1.2).preimage (continuous_subtype_val (p := (· ∈ A))))
    (fun _ => toFinite _) hc
  obtain ⟨K, hKc, hK, hKV⟩ := exists_iUnion_eq_closed_subset hV (fun _ => toFinite _) hVc
  -- disjoint neighbourhoods of `K` and of the complement of `int L`
  have hsep (U : t) : SeparatedNhds (Subtype.val '' K U : Set X) (Subtype.val '' (V U)ᶜ) := by
    refine SeparatedNhds.of_isCompact_isCompact
      ((hK U).isCompact.image continuous_subtype_val)
      ((hV U).isClosed_compl.isCompact.image continuous_subtype_val) ?_
    rw [disjoint_image_iff Subtype.val_injective]
    exact disjoint_compl_right.mono_left (hKV U)
  choose O P hO hP hKO hVP hOP using hsep
  let W (a : A) : Set X := (⋂ U ∈ {U : t | a ∈ K U}, O U) ∩ (⋂ U ∈ {U : t | a ∈ V U}, U.1.1) ∩
    ⋂ U ∈ {U : t | a ∉ V U}, P U
  refine ⟨range W, ?_, fun a ha => ⟨W ⟨a, ha⟩, ⟨_, rfl⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact (((toFinite _).isOpen_biInter fun U _ => hO U).inter
      ((toFinite _).isOpen_biInter fun U _ => hS U.1.1 U.1.2)).inter
      ((toFinite _).isOpen_biInter fun U _ => hP U)
  · exact mem_iInter₂.2 fun U hU => hKO U ⟨_, hU, rfl⟩
  · exact mem_iInter₂.2 fun U hU => hVU U (subset_closure hU)
  · exact mem_iInter₂.2 fun U hU => hVP U ⟨_, hU, rfl⟩
  · rintro x ⟨_, ⟨a, rfl⟩, hx⟩
    obtain ⟨U, hU⟩ := mem_iUnion.1 (hKc.symm ▸ mem_univ a : a ∈ ⋃ U, K U)
    refine ⟨U.1.1, U.1.2, ?_⟩
    rintro _ ⟨b, rfl⟩ hxb y hy
    have hb : b ∈ V U := by
      by_contra hb
      exact (hOP U).ne_of_mem (mem_iInter₂.1 hx.1.1 U hU) (mem_iInter₂.1 hxb.2 U hb) rfl
    exact mem_iInter₂.1 hy.1.2 U hb

theorem hasSmallRetractions_of_isCompact [T2Space X] {A : Set X} (hA : IsCompact A) :
    HasSmallRetractions A :=
  (hasBarycentricRefinements_of_isCompact hA).hasSmallRetractions

theorem hasSmallRetractions_of_isClosed [ParacompactSpace X] [T2Space X] {A : Set X}
    (hA : IsClosed A) : HasSmallRetractions A :=
  (hasBarycentricRefinements_of_isClosed hA).hasSmallRetractions

theorem hasSmallRetractions_of_paracompact {A : Set X}
    (h : ∀ U, IsOpen U → A ⊆ U → ∃ V, IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧ ParacompactSpace V ∧ T2Space V) :
    HasSmallRetractions A :=
  (hasBarycentricRefinements_of_paracompact h).hasSmallRetractions

/-- Small retractions of a subset of an open subspace. -/
theorem HasSmallRetractions.preimage {V : Type*} [TopologicalSpace V] {e : V → X}
    (he : IsOpenEmbedding e) {A : Set X} (h : HasSmallRetractions A) (hA : A ⊆ range e) :
    HasSmallRetractions (e ⁻¹' A) := by
  classical
  intro S hS hAS
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, id, isOpen_empty, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  obtain ⟨N, f, hN, hAN, hfN, hfA, hf⟩ := h (image e '' S)
    (by rintro _ ⟨U, hU, rfl⟩; exact he.isOpenMap U (hS U hU))
    (fun a ha => by
      obtain ⟨v, rfl⟩ := hA ha
      obtain ⟨U, hU, hv⟩ := hAS ha
      exact ⟨_, ⟨U, hU, rfl⟩, v, hv, rfl⟩)
  have hinv (x : V) (hx : e x ∈ N) : e (Function.invFun e (f (e x))) = f (e x) :=
    Function.invFun_eq (hA (hfN hx))
  refine ⟨e ⁻¹' N, fun x => Function.invFun e (f (e x)), hN.preimage he.continuous,
    preimage_mono hAN, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [mem_preimage, hinv x hx]
    exact hfN hx
  · exact he.injective ((hinv x (hAN hx)).trans (hfA hx))
  · obtain ⟨O, hO, hxO, hON, _, ⟨U, hU, rfl⟩, hOU⟩ := hf _ hx
    refine ⟨e ⁻¹' O, hO.preimage he.continuous, hxO, preimage_mono hON, U, hU, fun y hy => ?_⟩
    obtain ⟨⟨y', hy', h₁⟩, z, hz, h₂⟩ := hOU _ hy
    refine ⟨he.injective h₁ ▸ hy', ?_⟩
    have : Function.invFun e (f (e y)) = z := by
      rw [← h₂]
      exact Function.leftInverse_invFun he.injective z
    change Function.invFun e (f (e y)) ∈ U
    rwa [this]

/-- Small retractions of a subset of an open subspace, as a subset of the whole space. -/
theorem HasSmallRetractions.image {V : Type*} [TopologicalSpace V] {e : V → X}
    (he : IsOpenEmbedding e) {A : Set V} (h : HasSmallRetractions A) :
    HasSmallRetractions (e '' A) := by
  classical
  intro S hS hAS
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, id, isOpen_empty, ?_, fun x hx => hx.elim, fun x _ => rfl, fun x hx => hx.elim⟩
    rintro _ ⟨v, -, rfl⟩
    exact isEmptyElim v
  obtain ⟨N, f, hN, hAN, hfN, hfA, hf⟩ := h (Set.preimage e '' S)
    (by rintro _ ⟨U, hU, rfl⟩; exact (hS U hU).preimage he.continuous)
    (fun a ha => by
      obtain ⟨U, hU, haU⟩ := hAS (mem_image_of_mem e ha)
      exact ⟨_, ⟨U, hU, rfl⟩, haU⟩)
  have hinv (x : V) : Function.invFun e (e x) = x := Function.leftInverse_invFun he.injective x
  refine ⟨e '' N, fun x => e (f (Function.invFun e x)), he.isOpenMap N hN,
    image_mono hAN, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hfN hx, congrArg (fun y => e (f y)) (hinv x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    change e (f (Function.invFun e (e x))) = e x
    rw [hinv, hfA hx]
    rfl
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨O, hO, hxO, hON, _, ⟨U, hU, rfl⟩, hOU⟩ := hf x hx
    refine ⟨e '' O, he.isOpenMap O hO, ⟨x, hxO, rfl⟩, image_mono hON, U, hU, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(hOU y hy).1, ?_⟩
    change e (f (Function.invFun e (e y))) ∈ U
    rw [hinv]
    exact (hOU y hy).2

/-! ### Tautness -/

section Taut

variable {A : Type*} [TopologicalSpace A] {M : Type*} [AddCommGroup M]
  (R : Type*) [CommRing R] [Module R M] {n : ℕ}

/-- **Tautness, surjectivity**: if the image of an embedding `i : A → X` has small retractions, then
every class of `A` is the restriction of a class of an open neighbourhood of `A`. -/
theorem HasSmallRetractions.exists_extension {i : C(A, X)} (hi : IsEmbedding i)
    (h : HasSmallRetractions (range i)) (c : Cohomology A M R n) :
    ∃ (N : Set X) (_ : IsOpen N) (hN : ∀ a, i a ∈ N) (d : Cohomology N M R n),
      map R (⟨fun a => ⟨i a, hN a⟩, i.continuous.subtype_mk _⟩ : C(A, N)) d = c := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cls R c
  obtain ⟨N, f, hN, hAN, hfN, hfA, hf⟩ := h
    {U | IsOpen U ∧ ∀ v : Fin (n + 2) → A, (∀ k, i (v k) ∈ U) → coboundary φ v = 0}
    (fun U hU => hU.1) (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨U, hU, ha, hp⟩ := eventually_diagonal_iff.1 (hφ a)
      obtain ⟨V, hV, rfl⟩ := hi.isInducing.isOpen_iff.1 hU
      exact ⟨V, ⟨hV, hp⟩, ha⟩)
  choose k hk using fun x : N => hfN x.2
  have hN' (a : A) : i a ∈ N := hAN (mem_range_self a)
  have hk' : IsCocycle (pull k φ) := by
    intro x
    obtain ⟨O, hO, hxO, -, U, hU, hOU⟩ := hf x x.2
    refine eventually_diagonal_iff.2 ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtype_val, hxO,
      fun v hv => ?_⟩
    rw [coboundary_pull, pull_apply]
    exact hU.2 _ fun j => by rw [Function.comp_apply, hk]; exact (hOU _ (hv j)).2
  refine ⟨N, hN, hN', cls R (pull k φ) hk', ?_⟩
  rw [map_cls]
  congr 1
  refine funext fun v => congrArg φ (funext fun j => hi.injective ?_)
  exact (hk _).trans (hfA ⟨v j, rfl⟩)

/-- **Tautness, injectivity**: if the image of an embedding `i : A → X` has small retractions, then
a class of `X` that vanishes on `A` vanishes on an open neighbourhood of `A`. -/
theorem HasSmallRetractions.exists_restriction_eq_zero {i : C(A, X)} (hi : IsEmbedding i)
    (h : HasSmallRetractions (range i)) {c : Cohomology X M R n} (hc : map R i c = 0) :
    ∃ N : Set X, IsOpen N ∧ (∀ a, i a ∈ N) ∧
      map R (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X)) c = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cls R c
  rw [map_cls, cls_eq_zero_iff] at hc
  obtain ⟨ψ, hψ₀, hψ⟩ := hc
  obtain ⟨N, f, hN, hAN, hfN, -, hf⟩ := h
    {U | IsOpen U ∧ (∀ v : Fin (n + 2) → X, (∀ k, v k ∈ U) → coboundary φ v = 0) ∧
      ∀ v : Fin (n + 1) → A, (∀ k, i (v k) ∈ U) → pull i φ v = coboundary ψ v}
    (fun U hU => hU.1) (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨U, hU, ha, hp⟩ := eventually_diagonal_iff.1 (hψ a)
      obtain ⟨V, hV, rfl⟩ := hi.isInducing.isOpen_iff.1 hU
      obtain ⟨V', hV', ha', hp'⟩ := eventually_diagonal_iff.1 (hφ (i a))
      exact ⟨V ∩ V', ⟨hV.inter hV', fun v hv => hp' v fun k => (hv k).2,
        fun v hv => hp v fun k => (hv k).1⟩, ha, ha'⟩)
  choose k hk using fun x : N => hfN x.2
  refine ⟨N, hN, fun a => hAN (mem_range_self a), ?_⟩
  rw [map_cls, cls_eq_zero_iff]
  refine ⟨pull k ψ - prism Subtype.val (i ∘ k) φ, fun hn => ?_, fun x => ?_⟩
  · subst hn
    rw [hψ₀ rfl, prism_arity_zero]
    exact sub_self _
  · obtain ⟨O, hO, hxO, -, U, hU, hOU⟩ := hf x x.2
    refine eventually_diagonal_iff.2 ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtype_val, hxO,
      fun v hv => ?_⟩
    have h₁ : ∀ j, (v j : X) ∈ U := fun j => (hOU _ (hv j)).1
    have h₂ : ∀ j, i (k (v j)) ∈ U := fun j => by rw [hk]; exact (hOU _ (hv j)).2
    have h₃ := congrFun (coboundary_prism Subtype.val (i ∘ k) φ) v
    rw [Pi.add_apply, prism_eq_zero _ _ hU.2.1 h₁ h₂, add_zero, Pi.sub_apply] at h₃
    have h₄ : pull (i ∘ k) φ v = coboundary (pull k ψ) v := hU.2.2 (k ∘ v) h₂
    rw [coboundary_sub, Pi.sub_apply, h₃, h₄, sub_sub_cancel]
    rfl

end Taut

end TopComb.AlexanderSpanier
