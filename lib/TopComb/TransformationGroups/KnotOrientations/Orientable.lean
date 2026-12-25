module

public import TopComb.TransformationGroups.SmoothKnots.TopologicalEquivalence
public import TopComb.TransformationGroups.SphereInvolutions.AcyclicFixedSets
public import TopComb.TransformationGroups.KnotSpaceSimplyConnected
public import TopComb.Cech.DoubleCoverSimplyConnected

/-!
# `O(n)`-knot manifolds are orientable

* `TopComb.IsKnotOrbitMap.simplyConnectedSpace`: an `O(n)`-knot manifold is simply connected
  (G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Section
  V.11);
* `TopComb.IsKnotOrbitMap.nonempty_orientation`: it is orientable;
* `TopComb.nonempty_orientation_of_trivialDoubleCovers`,
  `TopComb.nonempty_orientation_of_contractible`: manifolds with boundary that have no nontrivial
  double covers, in particular contractible ones, are orientable.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module MulAction Matrix

open scoped ContDiff Manifold

namespace TopComb

/-- The frames of the fixed set of the identity are the bases of the tangent space. -/
theorem isFixedFrame_id_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {A : Type*} [TopologicalSpace A] [ChartedSpace H A] {m : ℕ} (hE : finrank ℝ E = m) {x : A}
    {b : Fin m → TangentSpace I x} :
    IsFixedFrame I (id : A → A) x b ↔ LinearIndependent (M := E) ℝ b := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun v ↦ iff_of_true ?_ ?_⟩⟩
  · have h1 : Submodule.span ℝ (range (b : Fin m → E)) = ⊤ :=
      h.span_eq_top_of_card_eq_finrank' (by simp [hE])
    exact h1 ▸ Submodule.mem_top (x := (v : E))
  · rw [mfderiv_id]
    rfl

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] {m : ℕ}

/-- For three bases the signs of the changes of basis multiply. -/
theorem sameSide_iff_iff [NeZero m] (hE : finrank ℝ E = m) {b b' b'' : Fin m → E}
    (hb : LinearIndependent ℝ b) (hb' : LinearIndependent ℝ b') (hb'' : LinearIndependent ℝ b'') :
    SameSide b b'' ↔ (SameSide b b' ↔ SameSide b' b'') := by
  have hs : ∀ {c : Fin m → E}, LinearIndependent ℝ c → ∀ i, b i ∈ Submodule.span ℝ (range c) :=
    fun hc i ↦ (hc.span_eq_top_of_card_eq_finrank' (by simp [hE])) ▸ Submodule.mem_top
  by_cases h : SameSide b b'
  · exact ⟨fun h1 ↦ iff_of_true h (h.symm.trans h1), fun h1 ↦ h.trans (h1.1 h)⟩
  · have h1 := (sameSide_flipFrame_iff hb hb' (hs hb')).2 h
    have h2 := sameSide_flipFrame_iff hb hb'' (hs hb'')
    have h3 : SameSide b' b'' ↔ ¬SameSide b b'' :=
      ⟨fun h4 ↦ h2.1 (h1.trans h4), fun h4 ↦ h1.symm.trans (h2.2 h4)⟩
    rw [h3, iff_false_left h, not_not]

/-- **Manifolds with boundary that have no nontrivial double covers are orientable.** This is the
argument of `nonempty_fixedOrientation` for the identity, which does not use that the boundary is
empty. -/
theorem nonempty_orientation_of_trivialDoubleCovers [IsManifold I 1 A] [NeZero m]
    (hE : finrank ℝ E = m) (h : Cech.TrivialDoubleCoversOn (univ : Set A)) :
    Nonempty (FixedOrientation I (id : A → A) m) := by
  classical
  let e := fun x : A ↦ trivializationAt E (TangentSpace I : A → Type _) x
  let B := finBasisOfFinrankEq ℝ E hE
  -- The frames given by the trivialization of the tangent bundle at `x`.
  let V : A → A → Fin m → E := fun x y i ↦ (e x).symm y (B i)
  have hU : ∀ x, ∀ᶠ y in 𝓝 x, y ∈ (e x).baseSet := fun x ↦
    (e x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E _ x)
  have hV : ∀ {x y}, y ∈ (e x).baseSet → LinearIndependent ℝ (V x y) := fun {x y} hy ↦
    B.linearIndependent.map' ((e x).linearEquivAt ℝ y hy).symm.toLinearMap (LinearEquiv.ker _)
  have hVc : ∀ {x y}, y ∈ (e x).baseSet → ∀ i,
      ContinuousAt (fun z ↦ (⟨z, V x z i⟩ : TangentBundle I A)) y := fun {x y} hy i ↦
    ((e x).continuousOn_symm.continuousAt (x := (y, B i))
      (((e x).open_baseSet.prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩)).comp_of_eq
        (f := fun z ↦ (z, B i)) (by fun_prop) rfl
  have hself : ∀ x, x ∈ (e x).baseSet := fun x ↦ (hU x).self_of_nhds
  have hsp : ∀ {c : Fin m → E}, LinearIndependent ℝ c → ∀ v, v ∈ Submodule.span ℝ (range c) :=
    fun hc v ↦ (hc.span_eq_top_of_card_eq_finrank' (by simp [hE])) ▸ Submodule.mem_top
  let s : (Fin m → E) → (Fin m → E) → ZMod 2 := fun b b' ↦ if SameSide b b' then 0 else 1
  have hs : ∀ {b b' b'' : Fin m → E}, LinearIndependent ℝ b → LinearIndependent ℝ b' →
      LinearIndependent ℝ b'' → s b b'' = s b b' + s b' b'' := fun hb hb' hb'' ↦ by
    have h1 := sameSide_iff_iff hE hb hb' hb''
    simp only [s, h1]
    split_ifs <;> first | rfl | tauto
  have hs0 : ∀ b, s b b = 0 := fun b ↦ ite_eq_left (.refl b)
  obtain ⟨μ, hμ⟩ := h (fun x y ↦ s (V x y) (V y y)) fun x _ ↦ by
    filter_upwards [hU x] with y hy
    have h1 := eventually_sameSide_iff_of_continuousAt (γ := id)
      (b := fun z ↦ V x z) (b' := fun z ↦ V y z) (hVc hy) (hVc (hself y))
      continuousAt_id (hV hy) (hV (hself y)) ((hU y).mono fun z hz i ↦ hsp (hV hz) _)
    filter_upwards [(e x).open_baseSet.mem_nhds hy, hU y, h1] with z hz hz' h2
    rw [hs0, hs (hV hz) (hV hz') (hV (hself z)), add_sub_cancel_right, sub_zero]
    exact if_congr h2 rfl rfl
  refine ⟨⟨fun y b ↦ LinearIndependent (M := E) ℝ b ∧ s b (V y y) = μ y, fun _ ↦ rfl, fun x _ ↦ ?_⟩⟩
  have h1 : ∀ᶠ y in 𝓝 x, ∀ b : Fin m → E, LinearIndependent ℝ b →
      (s b (V y y) = μ y ↔ s b (V x y) = μ x) := by
    filter_upwards [hU x, hμ x (mem_univ x)] with y hy hy' b hb
    rw [hs0, zero_add] at hy'
    rw [hs hb (hV hy) (hV (hself y)), ← hy']
    generalize s b (V x y) = p, s (V x y) (V y y) = q, μ y = r
    revert p q r
    decide
  have h2 : OrientsNear I (id : A → A) (fun y b ↦ SameSide (E := E) b (V x y)) x := by
    refine ⟨V x, hVc (hself x), ?_⟩
    filter_upwards [hU x] with y hy _ using ⟨(isFixedFrame_id_iff hE).2 (hV hy), fun b ↦ .rfl⟩
  have h3 : ∀ {P : ∀ y : A, (Fin m → TangentSpace I y) → Prop}, OrientsNear I id P x →
      (∀ᶠ y in 𝓝 x, ∀ b : Fin m → E, LinearIndependent ℝ b → (P y b ↔ s b (V y y) = μ y)) →
      OrientsNear I (id : A → A)
        (fun y b ↦ LinearIndependent (M := E) ℝ b ∧ s b (V y y) = μ y) x := by
    rintro P ⟨W, hW, h⟩ h'
    refine ⟨W, hW, ?_⟩
    filter_upwards [h, h'] with y hy hy' _
    have h4 := (isFixedFrame_id_iff hE).1 (hy rfl).1
    exact ⟨(hy rfl).1, fun b ↦ ⟨fun hb ↦ ((hy rfl).2 b).1 ((hy' b hb.1).2 hb.2), fun hb ↦
      ⟨hb.linearIndependent h4, (hy' b (hb.linearIndependent h4)).1 (((hy rfl).2 b).2 hb)⟩⟩⟩
  by_cases h0 : μ x = 0
  · refine h3 h2 (h1.mono fun y hy b hb ↦ ?_)
    rw [hy b hb, h0]
    simp [s]
  · refine h3 h2.reverse ?_
    filter_upwards [h1, hU x] with y hy hy' b hb
    have h4 := sameSide_flipFrame_iff hb (hV hy') fun i ↦ hsp (hV hy') _
    refine h4.trans ?_
    rw [hy b hb, show μ x = 1 by revert h0; generalize μ x = p; revert p; decide]
    simp [s]

/-- **Contractible manifolds with boundary are orientable.** -/
theorem nonempty_orientation_of_contractible [LocallyPathConnectedSpace H] [ContractibleSpace A]
    [IsManifold I 1 A] [NeZero m] (hE : finrank ℝ E = m) :
    Nonempty (FixedOrientation I (id : A → A) m) :=
  have := ChartedSpace.locallyPathConnectedSpace H A
  nonempty_orientation_of_trivialDoubleCovers hE
    (Cech.trivialDoubleCoversOn_univ_of_simplyConnected A)

end Boundary

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}

omit [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] in
/-- **The boundary of a compact contractible manifold** of dimension at least three is connected. -/
theorem isPreconnected_boundary [ContractibleSpace X] :
    IsPreconnected ((𝓡∂ (k + 2 + 1)).boundary X) := by
  obtain ⟨c, hc, ⟨i1⟩, ⟨oB⟩⟩ := exists_boundaryData (k := k) (X := X)
  have := c.contractibleSpace_interior
  have := secondCountableTopology_of_chartedSpace k X
  have : CompactSpace ((𝓡∂ (k + 2 + 1)).boundary X) := isCompact_iff_compactSpace.1
    (𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional.isCompact
  obtain ⟨f, hf⟩ := c.exists_top_iso (k := k)
  let e := (AddEquiv.ofBijective
    (AlexanderDuality.topDuality oB finrank_euclideanSpace_fin).hom.toAddMonoidHom
    (AlexanderDuality.bijective_topDuality oB finrank_euclideanSpace_fin)).symm
  have := pathConnectedSpace_of_zeroth (f.comp e.toAddMonoidHom) (hf.comp e.bijective)
  exact isPreconnected_iff_preconnectedSpace.2 inferInstance

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M] {φ : M → X}

include I

/-- **`O(n)`-knot manifolds are simply connected.** -/
theorem IsKnotOrbitMap.simplyConnectedSpace (hφ : IsKnotOrbitMap n Z φ) (h : IsKnotPair Z)
    (hk : k ≠ 0) (hn : 2 ≤ n) : SimplyConnectedSpace M := by
  have := h.contractible
  obtain ⟨S, hS, hS'⟩ := h.exists_gramFamily I hk hn
  obtain ⟨s, -⟩ := hφ.exists_spaceOver
  obtain ⟨θ, -⟩ := hS' M s
  let e : M ≃ₜ GramSpace hn S := θ.toHomeomorph
  obtain ⟨a, ha⟩ := h.connected.nonempty
  have hB : {y | ‖(S y).1.2‖ = (S y).1.1} = (𝓡∂ (k + 2 + 1)).boundary X := by
    ext y
    refine ⟨fun hy ↦ ?_, hS.boundary y⟩
    by_contra hy'
    exact (hS.interior y hy').ne hy
  have := GramSpace.simplyConnectedSpace hn S (hS.zero a ⟨a, ha, rfl⟩)
    (hB ▸ isPreconnected_boundary) fun p ↦ ⟨2 * n + k, by
      have := (isLocallyEuclideanAt_of_chartedSpace
        (E := EuclideanSpace ℝ (Fin (2 * n + k))) (e.symm p)).map e.isOpenEmbedding
      simpa using this⟩
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- **`O(n)`-knot manifolds are orientable.** -/
theorem IsKnotOrbitMap.nonempty_orientation (hφ : IsKnotOrbitMap n Z φ) (h : IsKnotPair Z)
    (hk : k ≠ 0) (hn : 2 ≤ n) :
    Nonempty (FixedOrientation (𝓡 (2 * n + k)) (id : M → M) (2 * n + k)) := by
  have := hφ.simplyConnectedSpace I h hk hn
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M
  have : NeZero (2 * n + k) := ⟨by omega⟩
  refine nonempty_fixedOrientation (fun _ ↦ rfl) contMDiff_id (fun y _ ↦ ?_) ?_
  · exact ⟨EuclideanSpace.basisFun (Fin (2 * n + k)) ℝ, (isFixedFrame_id_iff
      finrank_euclideanSpace_fin).2 (EuclideanSpace.basisFun _ ℝ).toBasis.linearIndependent⟩
  · let e : {x : M | id x = x} ≃ₜ M := (Homeomorph.setCongr (eq_univ_of_forall fun _ ↦ rfl)).trans
      (Homeomorph.Set.univ M)
    have := e.toHomotopyEquiv.simplyConnectedSpace
    have : LocallyPathConnectedSpace {x : M | id x = x} := e.symm.locallyPathConnectedSpace
    exact Cech.trivialDoubleCoversOn_univ_of_simplyConnected _

end TopComb
