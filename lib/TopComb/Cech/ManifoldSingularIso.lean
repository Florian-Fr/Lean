module

public import TopComb.Cech.ManifoldSingularPieces
public import TopComb.Cech.ManifoldCells
public import TopComb.Dimension.Refinement

@[expose] public section

/-!
# Čech and singular cohomology agree on topological manifolds

`Cech.isIso_cechToSingular_of_isLocallyEuclideanAt`: let `X` be a Hausdorff, second countable
space in which every point has an open neighbourhood homeomorphic to `ℝᵏ` for some `k ≤ N` (the
dimension may vary from point to point). Then for every open set `W ⊆ X`, every commutative ring
`R` and every `R`-module `M`, the comparison map `Ȟ^q(W; M) → H^q(W; M)` from Čech to singular
cohomology is an isomorphism.

The proof: `X` is metrizable of covering dimension at most `N`, so a locally finite shrinking of
the cover by the Euclidean neighbourhoods has order at most `N + 1`. A partition of unity
subordinate to it splits `X` into finitely many open sets, each a disjoint union of open subsets
of Euclidean neighbourhoods of one dimension (`Cech.isIso_cechToSingular_of_pieces`), and the
Mayer–Vietoris argument of `Cech.isIso_cechToSingular_of_open_biUnion` assembles them.

The forms for manifolds modelled on a finite-dimensional real normed space
(`Cech.isIso_cechToSingular_of_chartedSpace`) and for locally Euclidean spaces in the sense of
`Cech.IsLocallyEuclidean` (`Cech.isIso_cechToSingular_of_isLocallyEuclidean`) follow.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology

namespace TopComb.Cech

variable (R : Type) [CommRing R] (M : ModuleCat.{0} R)

section Colouring

variable {X : Type} [TopologicalSpace X] [ParacompactSpace X] [T2Space X] {N : ℕ} {S : Type}

/-- **Colouring a cover of finite order**: if a locally finite open cover `W` of a paracompact
Hausdorff space has order at most `N + 1`, then the space is covered by the open sets `O σ`,
`σ` a finite set of indices with `1 ≤ |σ| ≤ N + 1`, where `O σ ⊆ W j` for `j ∈ σ` and the sets
`O σ` with `|σ|` fixed are pairwise disjoint. -/
theorem exists_colouring (W : S → Set X) (hWo : ∀ s, IsOpen (W s)) (hWlf : LocallyFinite W)
    (hWc : ⋃ s, W s = univ) (hWord : ∀ y, {s | y ∈ W s}.encard ≤ N + 1) :
    ∃ O : Finset S → Set X, (∀ σ, IsOpen (O σ)) ∧ (∀ σ j, j ∈ σ → O σ ⊆ W j) ∧
      (∀ σ σ' : Finset S, σ.card = σ'.card → ∀ y, y ∈ O σ → y ∈ O σ' → σ = σ') ∧
      ∀ y, ∃ σ : Finset S, 1 ≤ σ.card ∧ σ.card ≤ N + 1 ∧ y ∈ O σ := by
  classical
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W hWo (by rw [hWc])
  have hφW : ∀ s y, f s y ≠ 0 → y ∈ W s := fun s y hne => hf s (subset_tsupport _ hne)
  let O : Finset S → Set X := fun σ =>
    {y | ∀ j ∈ σ, 0 < f j y ∧ ∀ k, k ∉ σ → f k y < f j y}
  refine ⟨O, fun σ => ?_, fun σ j hj y hy => hφW j y (hy j hj).1.ne', ?_, fun y => ?_⟩
  · refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    obtain ⟨V, hV, hfin⟩ := hWlf y
    let T := hfin.toFinset
    have key : V ∩ ⋂ j ∈ σ, ({z | 0 < f j z} ∩
        ⋂ k ∈ T, {z | k ∈ σ ∨ f k z < f j z}) ∈ 𝓝 y := by
      refine Filter.inter_mem hV ((Filter.biInter_finset_mem σ).2 fun j hj => Filter.inter_mem
        ((isOpen_lt continuous_const (f j).continuous).mem_nhds (hy j hj).1)
        ((Filter.biInter_finset_mem T).2 fun k _ => ?_))
      by_cases hkσ : k ∈ σ
      · simp [hkσ]
      · have : {z | k ∈ σ ∨ f k z < f j z} = {z | f k z < f j z} := by simp [hkσ]
        rw [this]
        exact (isOpen_lt (f k).continuous (f j).continuous).mem_nhds ((hy j hj).2 k hkσ)
    refine Filter.mem_of_superset key fun z hz j hj => ⟨?_, fun k hk => ?_⟩
    · exact (mem_iInter₂.1 hz.2 j hj).1
    · by_cases hkT : k ∈ T
      · exact ((mem_iInter₂.1 (mem_iInter₂.1 hz.2 j hj).2 k hkT)).resolve_left hk
      · have h0 : f k z = 0 := by
          by_contra h0
          exact hkT (hfin.mem_toFinset.2 ⟨z, hφW k z h0, hz.1⟩)
        rw [h0]
        exact (mem_iInter₂.1 hz.2 j hj).1
  · intro σ σ' hc y hy hy'
    by_contra hne
    obtain ⟨j, hj, hj'⟩ : ∃ j ∈ σ, j ∉ σ' := by
      by_contra h
      push Not at h
      exact hne (Finset.eq_of_subset_of_card_le h hc.ge)
    obtain ⟨k, hk, hk'⟩ : ∃ k ∈ σ', k ∉ σ := by
      by_contra h
      push Not at h
      exact hne (Finset.eq_of_subset_of_card_le h hc.le).symm
    exact lt_asymm ((hy j hj).2 k hk') ((hy' k hk).2 j hj')
  · obtain ⟨V, hV, hfin⟩ := hWlf y
    have hfy : {s | f s y ≠ 0}.Finite :=
      hfin.subset fun s hs => ⟨y, hφW s y hs, mem_of_mem_nhds hV⟩
    let Tf := hfy.toFinset
    obtain ⟨s₀, hs₀⟩ := f.exists_pos (mem_univ y)
    have hs₀T : s₀ ∈ Tf := hfy.mem_toFinset.2 hs₀.ne'
    have hne : Tf.Nonempty := ⟨s₀, hs₀T⟩
    let m := Tf.sup' hne fun s => f s y
    have hmpos : 0 < m := lt_of_lt_of_le hs₀ (Finset.le_sup' (fun s => f s y) hs₀T)
    let σ := Tf.filter fun s => f s y = m
    obtain ⟨i, hi, him⟩ := Finset.exists_mem_eq_sup' hne fun s => f s y
    have hiσ : i ∈ σ := Finset.mem_filter.2 ⟨hi, him.symm⟩
    have hyO : y ∈ O σ := by
      intro j hj
      have hjm : f j y = m := (Finset.mem_filter.1 hj).2
      refine ⟨hjm ▸ hmpos, fun k hk => ?_⟩
      rw [hjm]
      by_cases hkT : k ∈ Tf
      · refine lt_of_le_of_ne (Finset.le_sup' (fun s => f s y) hkT) fun h => hk ?_
        exact Finset.mem_filter.2 ⟨hkT, h⟩
      · have : f k y = 0 := by
          by_contra h0
          exact hkT (hfy.mem_toFinset.2 h0)
        rw [this]
        exact hmpos
    refine ⟨σ, Finset.card_pos.2 ⟨i, hiσ⟩, ?_, hyO⟩
    have hsub : (σ : Set S) ⊆ {s | y ∈ W s} := fun j hj => hφW j y (hyO j hj).1.ne'
    have := (encard_le_encard hsub).trans (hWord y)
    rw [encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this

end Colouring

section Manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]

/-- **Čech and singular cohomology agree on locally Euclidean spaces**: let `X` be Hausdorff and
second countable, and let every point of `X` have an open neighbourhood homeomorphic to `ℝᵏ` for
some `k ≤ N`. Then for every open set `W ⊆ X` the comparison map `Ȟ^q(W; M) → H^q(W; M)` is an
isomorphism. -/
theorem isIso_cechToSingular_of_isLocallyEuclideanAt {N : ℕ}
    (h : ∀ x : X, ∃ k ≤ N, IsLocallyEuclideanAt x k) {W : Set X} (hW : IsOpen W) (q : ℕ) :
    IsIso (cechToSingular (TopCat.of W) R M q) := by
  classical
  have := metrizableSpace_of_forall_isLocallyEuclideanAt fun x => (h x).imp fun k hk => hk.2
  have := paracompactSpace_of_metrizableSpace X
  have hdim : HasCoveringDimLE X N :=
    coveringDim_le_iff.1 (coveringDim_le_of_forall_isLocallyEuclideanAt h)
  choose m hmN φ hφ hxφ using h
  obtain ⟨V, hVo, hVφ, hVlf, hVc, hVord⟩ := HasCoveringDimLE.exists_locallyFinite_shrinking hdim
    (fun x => range (φ x)) (fun x => (hφ x).isOpen_range)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hxφ x⟩)
  obtain ⟨O, hOo, hOV, hOd, hOc⟩ := exists_colouring V hVo hVlf hVc hVord
  -- the colour classes: `|σ| = c + 1` and the chosen chart has dimension `k`
  let pick : ∀ σ : Finset X, 1 ≤ σ.card → X := fun σ h => (Finset.card_pos.1 h).choose
  have hpick : ∀ σ h, pick σ h ∈ σ := fun σ h => (Finset.card_pos.1 h).choose_spec
  let ι : Fin (N + 1) × Fin (N + 1) → Type := fun ck =>
    {σ : Finset X // ∃ h : σ.card = ck.1.1 + 1, m (pick σ (by omega)) = ck.2.1}
  let pk : ∀ ck, ι ck → X := fun ck σ => pick σ.1 (by have := σ.2.1; omega)
  have hpk : ∀ ck (σ : ι ck), m (pk ck σ) = ck.2.1 := fun ck σ => σ.2.2
  let C : Fin (N + 1) × Fin (N + 1) → Set X := fun ck => ⋃ σ : ι ck, O σ.1
  have hCo : ∀ ck, IsOpen (C ck) := fun ck => isOpen_iUnion fun σ => hOo σ.1
  have hOφ : ∀ ck (σ : ι ck), O σ.1 ⊆ range (φ (pk ck σ)) := fun ck σ =>
    (hOV σ.1 (pk ck σ) (hpick σ.1 (by have := σ.2.1; omega))).trans (hVφ _)
  refine isIso_cechToSingular_of_open_biUnion R M Finset.univ C (fun ck _ => hCo ck)
    (fun ck _ W' hW' hW'C q' => ?_) hW (fun y _ => ?_) q
  · -- a colour class is a disjoint union of chart pieces
    let e : ∀ σ : ι ck, EuclideanSpace ℝ (Fin ck.2.1) → X := fun σ =>
      φ (pk ck σ) ∘ (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (hpk ck σ).symm)).toHomeomorph
    have he : ∀ σ, IsOpenEmbedding (e σ) := fun σ =>
      (hφ _).comp (Homeomorph.isOpenEmbedding _)
    have hre : ∀ σ, range (e σ) = range (φ (pk ck σ)) := fun σ =>
      (Homeomorph.surjective _).range_comp _
    refine isIso_cechToSingular_of_pieces_of_separableSpace R M hW' (fun σ : ι ck => O σ.1)
      (fun σ => hOo σ.1) (fun σ σ' hne => Set.disjoint_left.2 fun y hy hy' => hne ?_) hW'C
      (fun σ => ((he σ).toOpenPartialHomeomorph (e σ)).symm) (fun σ => ?_) q'
    · exact Subtype.ext (hOd _ _ (σ.2.1.trans σ'.2.1.symm) y hy hy')
    · rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
        hre]
      exact hOφ ck σ
  · obtain ⟨σ, h1, hN, hy⟩ := hOc y
    let c : Fin (N + 1) := ⟨σ.card - 1, by omega⟩
    let k : Fin (N + 1) := ⟨m (pick σ h1), Nat.lt_succ_of_le (hmN _)⟩
    refine mem_iUnion₂.2 ⟨(c, k), Finset.mem_univ _, mem_iUnion.2 ⟨⟨σ, by simp [c]; omega,
      rfl⟩, hy⟩⟩

/-- **Čech and singular cohomology agree on locally Euclidean spaces**: let `X` be Hausdorff and
second countable, and let every point of `X` have an open neighbourhood homeomorphic to `ℝᵏ` for
some `k ≤ N`. Then the comparison map `Ȟ^q(X; M) → H^q(X; M)` is an isomorphism. -/
theorem isIso_cechToSingular_of_forall_isLocallyEuclideanAt {N : ℕ}
    (h : ∀ x : X, ∃ k ≤ N, IsLocallyEuclideanAt x k) (q : ℕ) :
    IsIso (cechToSingular (TopCat.of X) R M q) := by
  have := isIso_cechToSingular_of_isLocallyEuclideanAt R M h isOpen_univ q
  exact isIso_cechToSingular_of_homeomorph (Y := TopCat.of (univ : Set X)) R M q
    (Homeomorph.Set.univ X).symm

/-- **Čech and singular cohomology agree on locally Euclidean spaces of dimension `n`**: for a
Hausdorff, second countable space `X` in which every point lies in an open `n`-cell, the
comparison map `Ȟ^q(X; M) → H^q(X; M)` is an isomorphism. -/
theorem isIso_cechToSingular_of_isLocallyEuclidean {n : ℕ} (h : IsLocallyEuclidean n X)
    (q : ℕ) : IsIso (cechToSingular (TopCat.of X) R M q) :=
  isIso_cechToSingular_of_forall_isLocallyEuclideanAt R M
    (fun x => ⟨n, le_rfl, isLocallyEuclidean_iff.1 h x⟩) q

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X]

include E

/-- **Čech and singular cohomology agree on the open subsets of topological manifolds**: for a
Hausdorff, second countable topological manifold `X` modelled on a finite-dimensional real
normed space `E` and an open set `W ⊆ X`, the comparison map `Ȟ^q(W; M) → H^q(W; M)` is an
isomorphism. -/
theorem isIso_cechToSingular_of_chartedSpace_of_isOpen {W : Set X} (hW : IsOpen W) (q : ℕ) :
    IsIso (cechToSingular (TopCat.of W) R M q) :=
  isIso_cechToSingular_of_isLocallyEuclideanAt R M
    (fun x => ⟨_, le_rfl, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩) hW q

/-- **Čech and singular cohomology agree on topological manifolds**: for a Hausdorff, second
countable topological manifold `X` modelled on a finite-dimensional real normed space `E`, the
comparison map `Ȟ^q(X; M) → H^q(X; M)` is an isomorphism. -/
theorem isIso_cechToSingular_of_chartedSpace (q : ℕ) :
    IsIso (cechToSingular (TopCat.of X) R M q) :=
  isIso_cechToSingular_of_forall_isLocallyEuclideanAt R M
    (fun x => ⟨_, le_rfl, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩) q

end Manifold

end TopComb.Cech
