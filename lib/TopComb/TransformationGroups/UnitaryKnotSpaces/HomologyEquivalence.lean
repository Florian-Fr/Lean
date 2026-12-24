module

public import TopComb.AdditiveInvariant.PointedClassesLie.BoundedComplexes
public import TopComb.TransformationGroups.UnitaryKnotSpaces.CohomologyExtension

/-!
# Integral homology equivalences and maps to simply connected spaces

Let `ℓ : S → Z` be a map of spaces of CW type which induces isomorphisms of the integral singular
homology groups; no condition is made on the fundamental groups. Then for every simply connected
space `Y` the composition with `ℓ` is a bijection `[Z, Y] ≅ [S, Y]` of the sets of free homotopy
classes: every map `S → Y` is homotopic to a map `ω ∘ ℓ`, and maps `ω, ω' : Z → Y` with homotopic
compositions `ω ∘ ℓ`, `ω' ∘ ℓ` are homotopic (`TopComb.IntHomologyEquivalence.bijective_comp`).

The proof is obstruction theory for the mapping cylinder of `ℓ` relative to `S`, whose homology
vanishes.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval CategoryTheory Limits TauCeti

namespace TopComb

/-- A map **induces isomorphisms of the integral singular homology groups**. -/
def IntHomologyEquivalence {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z] (ℓ : C(S, Z)) :
    Prop :=
  ∀ n, Function.Bijective (ContinuousMap.singularHomologyMap ℤ n ℓ)

namespace IntHomologyEquivalence

variable {S Z W Y : Type} [TopologicalSpace S] [TopologicalSpace Z] [TopologicalSpace W]
  [TopologicalSpace Y]

theorem comp {f : C(Z, W)} {g : C(S, Z)} (hf : IntHomologyEquivalence f)
    (hg : IntHomologyEquivalence g) : IntHomologyEquivalence (f.comp g) := fun n => by
  rw [ContinuousMap.singularHomologyMap_comp']
  exact (hf n).comp (hg n)

theorem of_homotopic {f g : C(S, Z)} (h : f.Homotopic g) (hf : IntHomologyEquivalence f) :
    IntHomologyEquivalence g := fun n => by
  rw [← ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ n h]
  exact hf n

theorem of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv S Z) : IntHomologyEquivalence e.toFun :=
  fun n => e.bijective_singularHomologyMap ℤ n

theorem of_homeomorph (e : S ≃ₜ Z) : IntHomologyEquivalence (e : C(S, Z)) :=
  of_homotopyEquiv e.toHomotopyEquiv

end IntHomologyEquivalence

/-! ### Complexes relative to the source -/

section Model

variable {G S Z M Y : Type} [Group G] [Subsingleton G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace S] [TopologicalSpace Z] [TopologicalSpace M] [T2Space M] [TopologicalSpace Y]
  [SimplyConnectedSpace Y] [MulAction G M] [ContinuousSMul G M]

/-- The statement for a relative complex `(M, S)` with a homotopy equivalence `Z → M`. -/
theorem bijective_comp_of_relComplex {i : C(S, M)} (hi : IsEmbedding i)
    (K : RelGCWComplex.{0, 0} G (univ : Set M) (range i)) {ℓ : C(S, Z)}
    (hℓ : IntHomologyEquivalence ℓ) {j : C(Z, M)} (hj : IntHomologyEquivalence j) {r : C(M, Z)}
    (hij : (j.comp ℓ).Homotopic i) (hrj : r.comp j = .id Z) (hri : r.comp i = ℓ) :
    (∀ g : C(S, Y), ∃ ω : C(Z, Y), (ω.comp ℓ).Homotopic g) ∧
      ∀ ω ω' : C(Z, Y), (ω.comp ℓ).Homotopic (ω'.comp ℓ) → ω.Homotopic ω' := by
  let _ : MulAction G Y :=
    { smul _ x := x
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have _ : ContinuousSMul G Y := ⟨continuous_snd⟩
  have hs : ∀ (g : G) (x : M), g • x = x := fun g x => by
    rw [Subsingleton.elim g 1, one_smul]
  have hsY : ∀ (g : G) (x : Y), g • x = x := fun g x => rfl
  have hfree : ∀ x : M, MulAction.stabilizer G x = ⊥ := fun x => Subsingleton.elim _ _
  let u : S ≃ₜ range i := hi.toHomeomorph
  let v : M ≃ₜ (univ : Set M) := (Homeomorph.Set.univ M).symm
  let P := TopPair.ofInclusion (X := TopCat.of M) K.base_subset
  -- the inclusion of the base is a homology equivalence
  have hP : IntHomologyEquivalence P.map.hom := by
    have h1 : P.map.hom = (v : C(M, (univ : Set M))).comp (i.comp (u.symm : C(range i, S))) :=
      ContinuousMap.ext fun x => Subtype.ext (congrArg Subtype.val (u.apply_symm_apply x)).symm
    rw [h1]
    exact (IntHomologyEquivalence.of_homeomorph v).comp
      (((hj.comp hℓ).of_homotopic hij).comp (IntHomologyEquivalence.of_homeomorph u.symm))
  have hP' : ∀ n, IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) (ModuleCat.of ℤ ℤ) n) :=
    fun n => (ConcreteCategory.isIso_iff_bijective _).2 (hP n)
  have hK := K.subsingleton_cellularCohomology (fun x _ _ => hfree x) fun n => by
    cases n with
    | zero => exact P.isZero_singularHomology_zero_of_epi _ inferInstance
    | succ n => exact P.isZero_singularHomology_of_epi_of_mono _ rfl inferInstance inferInstance
  constructor
  · intro g
    obtain ⟨y₀⟩ : Nonempty Y := inferInstance
    let κ : M → Y := Function.extend i g fun _ => y₀
    have hκ : ∀ s, κ (i s) = g s := hi.injective.extend_apply _ _
    have hκc : ContinuousOn κ (range i) := by
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      have : domRestrict (range i) κ = g ∘ u.symm := funext fun p => by
        obtain ⟨s, rfl⟩ := u.surjective p
        change κ (i s) = g (u.symm (u s))
        rw [hκ, u.symm_apply_apply]
      rw [this]
      fun_prop
    obtain ⟨L, hL, -, hLκ⟩ := K.exists_extension (fun x _ _ => hfree x) hK κ hκc
      fun g x _ => by rw [hs, hsY]
    let L' : C(M, Y) := ⟨L, continuousOn_univ.1 hL⟩
    refine ⟨L'.comp j, ?_⟩
    have h1 : L'.comp i = g := ContinuousMap.ext fun s =>
      (hLκ _ (mem_range_self s)).trans (hκ s)
    have h2 := (ContinuousMap.Homotopic.refl L').comp hij
    rw [h1] at h2
    exact h2
  · rintro ω ω' ⟨H⟩
    have hr : ∀ s, r (i s) = ℓ s := fun s => ContinuousMap.congr_fun hri s
    obtain ⟨F, hF0, hF1, -, -⟩ := K.exists_homotopy_extension (fun x _ => hfree x) hK
      (ω.comp r) (ω'.comp r) (fun g x => by rw [hs, hsY]) (fun g x => by rw [hs, hsY])
      ⟨fun p => H (p.1, u.symm p.2), by fun_prop⟩ (fun x => by
        obtain ⟨s, rfl⟩ := u.surjective x
        change H (0, u.symm (u s)) = ω (r (i s))
        rw [u.symm_apply_apply, H.apply_zero, hr]
        rfl) (fun x => by
        obtain ⟨s, rfl⟩ := u.surjective x
        change H (1, u.symm (u s)) = ω' (r (i s))
        rw [u.symm_apply_apply, H.apply_one, hr]
        rfl) fun g t x => by
          rw [hsY]
          exact congrArg (fun y : range i => H (t, u.symm y)) (Subtype.ext (hs g x))
    have hrj' : ∀ z, r (j z) = z := fun z => ContinuousMap.congr_fun hrj z
    exact ⟨⟨F.comp (.prodMap (.id I) j), fun z => (hF0 _).trans (congrArg ω (hrj' z)),
      fun z => (hF1 _).trans (congrArg ω' (hrj' z))⟩⟩

end Model

/-! ### The mapping cylinder of a cellular map -/

section Cylinder

variable {G S Z Y : Type} [Group G] [Subsingleton G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace S] [TopologicalSpace Z] [MulAction G S] [MulAction G Z] [ContinuousSMul G S]
  [ContinuousSMul G Z]

/-- A space as a complex relative to itself. -/
def selfComplex (S : Type) [TopologicalSpace S] [MulAction G S] :
    RelGCWComplex G (univ : Set S) (univ : Set S) where
  skeletonLT _ := univ
  skeletonLT_zero := rfl
  isGCellAttachment n :=
    (PointedGSpace.noCells rfl (fun _ _ _ => mem_univ _) n).isGCellAttachment
  isClosed_base := isClosed_univ
  iUnion_skeletonLT := iUnion_const _
  isClosed_of_inter A _ h := by simpa using h 0

omit [Subsingleton G] [DiscreteTopology G] [ContinuousSMul G S] [ContinuousSMul G Z] in
/-- The disjoint union `Z ⊔ S` as a complex relative to `S`. -/
theorem exists_sumComplex (L : GCWComplex G (univ : Set Z)) :
    ∃ K : RelGCWComplex G (univ : Set (Z ⊕ S)) (range Sum.inr),
      (∀ n s, Sum.inr s ∈ K.skeletonLT n) ∧
        ∀ n, ∀ z ∈ L.skeletonLT n, Sum.inl z ∈ K.skeletonLT n := by
  let f : (∅ : Set Z) → S := fun x => x.2.elim
  have hf : Continuous f := continuous_of_discreteTopology
  have hg : AdjunctionSpace.IsEquivariantGluing G (∅ : Set Z) f :=
    ⟨fun _ _ h => h.elim, fun _ a => a.2.elim⟩
  let _ := AdjunctionSpace.mulAction hg
  let e : Z ⊕ S ≃ₜ AdjunctionSpace (∅ : Set Z) f :=
    { toFun := AdjunctionSpace.mk
      invFun := AdjunctionSpace.desc ⟨Sum.inl, continuous_inl⟩ ⟨Sum.inr, continuous_inr⟩
        fun a => (a.2 : (a : Z) ∈ (∅ : Set Z)).elim
      left_inv := by rintro (x | y) <;> rfl
      right_inv := fun z => by
        obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := AdjunctionSpace.inl_or_inr z <;> rfl
      continuous_toFun := AdjunctionSpace.continuous_mk
      continuous_invFun := ContinuousMap.continuous _ }
  let M := AdjunctionSpace.relGCWComplex hg hf L.cells (KY := selfComplex S)
    fun n j x _ hx => hx.elim
  refine ⟨(M.preimageHomeomorph e ?_).copy rfl ?_, fun n s => ?_, fun n z hz => ?_⟩
  · rintro g (x | y) <;> rfl
  · ext p
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, mem_univ _, rfl⟩
    · rintro ⟨s, -, hs⟩
      exact ⟨s, e.injective hs⟩
  · exact AdjunctionSpace.inr_mem_skelLT_iff.2 (mem_univ _)
  · exact (AdjunctionSpace.inl_mem_skelLT_iff (notMem_empty z)).2 hz

variable (ℓ : GMap G S Z)

/-- The statement for a cellular map of complexes. -/
theorem bijective_comp_of_cellular [T2Space S] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (KS : GCWComplex G (univ : Set S)) (KZ : GCWComplex G (univ : Set Z))
    (hcell : ∀ n, ∀ x ∈ KS.skeleton n, ℓ.1 x ∈ KZ.skeleton n) (hℓ : IntHomologyEquivalence ℓ.1) :
    (∀ g : C(S, Y), ∃ ω : C(Z, Y), (ω.comp ℓ.1).Homotopic g) ∧
      ∀ ω ω' : C(Z, Y), (ω.comp ℓ.1).Homotopic (ω'.comp ℓ.1) → ω.Homotopic ω' := by
  obtain ⟨L, hLS, hLZ⟩ := exists_sumComplex (S := S) KZ
  let f₀ : GMap G S (Z ⊕ S) := ⟨⟨Sum.inr, continuous_inr⟩, fun _ _ => rfl⟩
  let f₁ : GMap G S (Z ⊕ S) :=
    ⟨⟨fun q => Sum.inl (ℓ.1 q), by fun_prop⟩, fun g q => congrArg Sum.inl (ℓ.2 g q)⟩
  let b := HoCoeq.base f₀ f₁
  let i : C(S, HoCoeq f₀ f₁) := b.1.comp ⟨Sum.inr, continuous_inr⟩
  let j : C(Z, HoCoeq f₀ f₁) := b.1.comp ⟨Sum.inl, continuous_inl⟩
  have hi : IsEmbedding i :=
    (AdjunctionSpace.isClosedEmbedding_inr isClosed_cylEnds
      (HoCoeq.continuous_glue f₀ f₁)).isEmbedding.comp IsEmbedding.inr
  -- the relative complex
  let M : RelGCWComplex G (univ : Set (HoCoeq f₀ f₁)) (AdjunctionSpace.inr '' range Sum.inr) :=
    AdjunctionSpace.relGCWComplex (HoCoeq.isEquivariantGluing f₀ f₁)
      (HoCoeq.continuous_glue f₀ f₁) (HoCoeq.cylinderCells KS) (KY := L) (by
        intro n c x _ hx
        cases n with
        | zero => exact PEmpty.elim c
        | succ m =>
          have hm := (KS.cells m).charMap_mem c (cubeSuccHomeomorph m x).2
          unfold HoCoeq.glue
          split_ifs
          exacts [hLS _ _, hLZ _ _ (hcell m _ hm)])
  let K : RelGCWComplex G (univ : Set (HoCoeq f₀ f₁)) (range i) :=
    M.copy rfl (range_comp (AdjunctionSpace.inr : Z ⊕ S → HoCoeq f₀ f₁) Sum.inr)
  have : T2Space (range i) := hi.toHomeomorph.symm.isEmbedding.t2Space
  have : T2Space (HoCoeq f₀ f₁) :=
    have := K.t2Space
    (Homeomorph.Set.univ (HoCoeq f₀ f₁)).symm.isEmbedding.t2Space
  -- the retraction to `Z`
  obtain ⟨r, hrb, hrc⟩ := HoCoeq.exists_map (f₀ := f₀) (f₁ := f₁) (Z := Z)
    ⟨⟨Sum.elim id ℓ.1, by fun_prop⟩, by rintro g (x | x); exacts [rfl, ℓ.2 g x]⟩
    (fun p => ℓ.1 p.2) (by fun_prop) (fun q => rfl) (fun q => rfl) fun g t q => ℓ.2 g q
  have hrj : r.1.comp j = .id Z := ContinuousMap.ext fun z => hrb _
  have hri : r.1.comp i = ℓ.1 := ContinuousMap.ext fun z => hrb _
  have hij : (j.comp ℓ.1).Homotopic i :=
    ⟨⟨⟨fun p => HoCoeq.cyl f₀ f₁ (σ p.1, p.2), by fun_prop⟩, fun q => by
      change HoCoeq.cyl f₀ f₁ (σ 0, q) = _
      rw [unitInterval.symm_zero, HoCoeq.cyl_one]
      rfl, fun q => by
      change HoCoeq.cyl f₀ f₁ (σ 1, q) = _
      rw [unitInterval.symm_one, HoCoeq.cyl_zero]
      rfl⟩⟩
  have hjr : IsGHomotopic G (j.comp r.1) (.id _) := by
    refine HoCoeq.isGHomotopic
      (fun p => Sum.elim j (fun q => HoCoeq.cyl f₀ f₁ (σ p.1, q)) p.2)
      (fun p => HoCoeq.cyl f₀ f₁ (max (σ p.1) p.2.1, p.2.2)) ?_ (by fun_prop) (fun u q => ?_)
      (fun u q => ?_) ?_ (fun g u t q => rfl) ?_ (fun p => ?_) ?_ fun p => ?_
    · refine (Homeomorph.prodSumDistrib (X := I) (Y := Z) (Z := S)).symm
        |>.isQuotientMap.continuous_iff.2 ?_
      refine continuous_sum_dom.2 ⟨?_, ?_⟩
      · exact j.continuous.comp continuous_snd
      · change Continuous fun p : I × S => HoCoeq.cyl f₀ f₁ (σ p.1, p.2)
        fun_prop
    · change HoCoeq.cyl f₀ f₁ (max (σ u) 0, q) = HoCoeq.cyl f₀ f₁ (σ u, q)
      rw [max_eq_left unitInterval.nonneg']
    · change HoCoeq.cyl f₀ f₁ (max (σ u) 1, q) = _
      rw [max_eq_right unitInterval.le_one', HoCoeq.cyl_one]
      rfl
    · rintro g u (z | q)
      exacts [b.2 g (Sum.inl z), rfl]
    · rintro (z | q)
      · exact congrArg j (hrb _)
      · change j (r.1 (b.1 (Sum.inr q))) = HoCoeq.cyl f₀ f₁ (σ 0, q)
        rw [hrb, unitInterval.symm_zero, HoCoeq.cyl_one]
        rfl
    · change j (r.1 (HoCoeq.cyl f₀ f₁ p)) = HoCoeq.cyl f₀ f₁ (max (σ 0) p.1, p.2)
      rw [hrc, unitInterval.symm_zero, max_eq_left unitInterval.le_one', HoCoeq.cyl_one]
      rfl
    · rintro (z | q)
      · rfl
      · change b.1 (f₀.1 q) = HoCoeq.cyl f₀ f₁ (σ 1, q)
        rw [unitInterval.symm_one, HoCoeq.cyl_zero]
    · change HoCoeq.cyl f₀ f₁ p = HoCoeq.cyl f₀ f₁ (max (σ 1) p.1, p.2)
      rw [unitInterval.symm_one, max_eq_right unitInterval.nonneg']
  have hj : IntHomologyEquivalence j := by
    obtain ⟨F, -, hF0, hF1⟩ := hjr
    exact .of_homotopyEquiv ⟨j, r.1, hrj ▸ .refl _, ⟨⟨F, hF0, hF1⟩⟩⟩
  exact bijective_comp_of_relComplex hi K hℓ hj hij hrj hri

/-- The statement for a map of complexes. -/
theorem bijective_comp_of_complexes [T2Space S] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (KS : GCWComplex G (univ : Set S)) (KZ : GCWComplex G (univ : Set Z))
    {ℓ : C(S, Z)} (hℓ : IntHomologyEquivalence ℓ) :
    (∀ g : C(S, Y), ∃ ω : C(Z, Y), (ω.comp ℓ).Homotopic g) ∧
      ∀ ω ω' : C(Z, Y), (ω.comp ℓ).Homotopic (ω'.comp ℓ) → ω.Homotopic ω' := by
  have hs : ∀ (g : G) (z : Z), g • z = z := fun g z => by
    rw [Subsingleton.elim g 1, one_smul]
  have hs' : ∀ (g : G) (z : S), g • z = z := fun g z => by
    rw [Subsingleton.elim g 1, one_smul]
  obtain ⟨H, -, h0, h1⟩ := KS.exists_cellular_homotopy KZ ℓ fun g x => by rw [hs, hs']
  let ℓ' : GMap G S Z := ⟨⟨fun x => H (1, x), by fun_prop⟩, fun g x => by rw [hs, hs']⟩
  have h : ℓ.Homotopic ℓ'.1 := ⟨⟨H, h0, fun x => rfl⟩⟩
  obtain ⟨h₁, h₂⟩ := bijective_comp_of_cellular (Y := Y) ℓ' KS KZ h1 (hℓ.of_homotopic h)
  refine ⟨fun g => ?_, fun ω ω' hω => h₂ ω ω' ?_⟩
  · obtain ⟨ω, hω⟩ := h₁ g
    exact ⟨ω, ((ContinuousMap.Homotopic.refl ω).comp h).trans hω⟩
  · exact (((ContinuousMap.Homotopic.refl ω).comp h).symm.trans hω).trans
      ((ContinuousMap.Homotopic.refl ω').comp h)

end Cylinder

/-! ### Spaces of CW type -/

section CWType

/-- A CW complex as a complex of the trivial group. -/
theorem exists_trivialComplex {Y : Type} [TopologicalSpace Y] [T2Space Y] (C : Set Y)
    [CWComplex C] : ∃ (_ : MulAction (Multiplicative (Fin 1)) C)
      (_ : ContinuousSMul (Multiplicative (Fin 1)) C),
        Nonempty (GCWComplex (Multiplicative (Fin 1)) (univ : Set C)) := by
  let _ : MulAction (Multiplicative (Fin 1)) Y :=
    { smul _ x := x
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have _ : ContinuousSMul (Multiplicative (Fin 1)) Y := ⟨continuous_snd⟩
  have hs : ∀ (g : Multiplicative (Fin 1)) (y : Y), g • y = y := fun _ _ => rfl
  have h : IsCellularAction (Multiplicative (Fin 1)) C :=
    ⟨fun g n i => ⟨i, (image_congr fun y _ => hs g y).trans (image_id _)⟩,
      fun g n i _ x _ => hs g x⟩
  let C' : SubMulAction (Multiplicative (Fin 1)) Y := ⟨C, fun g x hx => hx⟩
  exact ⟨inferInstanceAs (MulAction (Multiplicative (Fin 1)) C'),
    inferInstanceAs (ContinuousSMul (Multiplicative (Fin 1)) C'),
    ⟨(RelGCWComplex.toSubtype (S := C') h.toGCWComplex).copy rfl rfl⟩⟩

variable {S Z Y : Type} [TopologicalSpace S] [TopologicalSpace Z] [TopologicalSpace Y]
  [SimplyConnectedSpace Y] [CWType S] [CWType Z] {ℓ : C(S, Z)}

/-- **Composition with an integral homology equivalence** `ℓ : S → Z` of spaces of CW type is a
bijection `[Z, Y] ≅ [S, Y]` for every simply connected space `Y`. -/
theorem IntHomologyEquivalence.bijective_comp (hℓ : IntHomologyEquivalence ℓ) :
    (∀ g : C(S, Y), ∃ ω : C(Z, Y), (ω.comp ℓ).Homotopic g) ∧
      ∀ ω ω' : C(Z, Y), (ω.comp ℓ).Homotopic (ω'.comp ℓ) → ω.Homotopic ω' := by
  obtain ⟨_, _, _, C, _, ⟨a⟩⟩ := CWType.exists_homotopyEquiv (X := S)
  obtain ⟨_, _, _, D, _, ⟨b⟩⟩ := CWType.exists_homotopyEquiv (X := Z)
  obtain ⟨_, _, ⟨KC⟩⟩ := exists_trivialComplex C
  obtain ⟨_, _, ⟨KD⟩⟩ := exists_trivialComplex D
  let ℓ' : C(C, D) := b.toFun.comp (ℓ.comp a.invFun)
  have hℓ' : IntHomologyEquivalence ℓ' :=
    (IntHomologyEquivalence.of_homotopyEquiv b).comp
      (hℓ.comp (IntHomologyEquivalence.of_homotopyEquiv a.symm))
  obtain ⟨h₁, h₂⟩ := bijective_comp_of_complexes (Y := Y) KC KD hℓ'
  have hb (ω : C(Z, Y)) : ((ω.comp b.invFun).comp b.toFun).Homotopic ω :=
    (ContinuousMap.Homotopic.refl ω).comp b.left_inv
  have ha (g : C(S, Y)) : ((g.comp a.invFun).comp a.toFun).Homotopic g :=
    (ContinuousMap.Homotopic.refl g).comp a.left_inv
  have hℓa : (ℓ'.comp a.toFun).Homotopic (b.toFun.comp ℓ) :=
    (ContinuousMap.Homotopic.refl b.toFun).comp
      ((ContinuousMap.Homotopic.refl ℓ).comp a.left_inv)
  refine ⟨fun g => ?_, fun ω ω' hω => ?_⟩
  · obtain ⟨ω, hω⟩ := h₁ (g.comp a.invFun)
    exact ⟨ω.comp b.toFun, (((ContinuousMap.Homotopic.refl ω).comp hℓa).symm.trans
      (hω.comp (.refl a.toFun))).trans (ha g)⟩
  · have h (ω : C(Z, Y)) : ((ω.comp b.invFun).comp ℓ').Homotopic ((ω.comp ℓ).comp a.invFun) :=
      (hb ω).comp (.refl (ℓ.comp a.invFun))
    have h₃ := h₂ (ω.comp b.invFun) (ω'.comp b.invFun)
      (((h ω).trans (hω.comp (.refl a.invFun))).trans (h ω').symm)
    exact ((hb ω).symm.trans (h₃.comp (.refl b.toFun))).trans (hb ω')

end CWType

end TopComb
