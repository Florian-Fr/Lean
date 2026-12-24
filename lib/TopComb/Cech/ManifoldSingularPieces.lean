module

public import TopComb.Cech.ManifoldSingularMV

@[expose] public section

/-!
# Čech and singular cohomology: disjoint chart pieces and finite unions

* `Cech.isIso_cechToSingular_of_pieces`: an open set `W` covered by disjoint open sets `Q k`,
  countably many, each in the source of a chart `e k` into a real normed space `E`, is a retract
  of an open subset of `E × ℝ` (the pieces `e k (W ∩ Q k)` placed in disjoint slabs), so the
  comparison map from Čech to singular cohomology is an isomorphism for `W`;
  `Cech.isIso_cechToSingular_of_pieces_of_separableSpace` drops the countability in a separable
  space.
* `Cech.isIso_cechToSingular_of_open_union`: in a metrizable space, if the comparison map is an
  isomorphism for all open subsets of the open sets `A` and `B`, it is one for all open subsets
  of `A ∪ B`.
* `Cech.isIso_cechToSingular_of_open_biUnion`: the same for finitely many open sets.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set

namespace TopComb.Cech

variable (R : Type) [CommRing R] (M : ModuleCat.{0} R)

section Pieces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  {ι : Type} [Countable ι]

/-- **Disjoint chart pieces**: if an open set `W` is covered by countably many disjoint open sets
`Q k`, each in the source of a chart `e k` into a real normed space, the comparison map
`Ȟ^q(W; M) → H^q(W; M)` is an isomorphism. -/
theorem isIso_cechToSingular_of_pieces {W : Set X} (hW : IsOpen W) (Q : ι → Set X)
    (hQo : ∀ k, IsOpen (Q k)) (hQd : Pairwise (Function.onFun Disjoint Q)) (hWQ : W ⊆ ⋃ k, Q k)
    (e : ι → OpenPartialHomeomorph X E) (hQe : ∀ k, Q k ⊆ (e k).source) (q : ℕ) :
    IsIso (cechToSingular (TopCat.of W) R M q) := by
  classical
  obtain ⟨m, hm⟩ := Countable.exists_injective_nat ι
  choose κ hκ using fun x : W => mem_iUnion.1 (hWQ x.2)
  have hκu : ∀ (x : W) k, x.1 ∈ Q k → κ x = k := fun x k hk => by
    by_contra h
    exact Set.disjoint_left.1 (hQd h) (hκ x) hk
  let D : ι → Set E := fun k => e k '' (W ∩ Q k)
  have hDo : ∀ k, IsOpen (D k) := fun k =>
    (e k).isOpen_image_of_subset_source (hW.inter (hQo k)) (inter_subset_right.trans (hQe k))
  let T : ι → Set (E × ℝ) := fun k => D k ×ˢ Metric.ball (m k : ℝ) (1 / 3)
  have hTo : ∀ k, IsOpen (T k) := fun k => (hDo k).prod Metric.isOpen_ball
  have hTd : ∀ z k k', z ∈ T k → z ∈ T k' → k = k' := fun z k k' h h' => by
    refine hm ?_
    have h1 : dist (m k : ℝ) (m k') < 1 := by
      have := dist_triangle_left (m k : ℝ) (m k') z.2
      have h2 := Metric.mem_ball.1 h.2
      have h3 := Metric.mem_ball.1 h'.2
      linarith
    rw [Real.dist_eq] at h1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : (m k : ℝ) + 1 ≤ m k' := by exact_mod_cast hlt
      linarith [(abs_lt.1 h1).1]
    · have : (m k' : ℝ) + 1 ≤ m k := by exact_mod_cast hlt
      linarith [(abs_lt.1 h1).2]
  let Wh : Set (E × ℝ) := ⋃ k, T k
  have hWh : IsOpen Wh := isOpen_iUnion hTo
  choose κ' hκ' using fun z : Wh => mem_iUnion.1 z.2
  have hκ'u : ∀ (z : Wh) k, z.1 ∈ T k → κ' z = k := fun z k hk => hTd z.1 _ _ (hκ' z) hk
  have hmemT : ∀ x : W, ((e (κ x) x.1, (m (κ x) : ℝ)) : E × ℝ) ∈ T (κ x) := fun x =>
    ⟨⟨x.1, ⟨x.2, hκ x⟩, rfl⟩, Metric.mem_ball_self (by norm_num)⟩
  have hsrc : ∀ z : Wh, ∃ x ∈ W ∩ Q (κ' z), e (κ' z) x = z.1.1 := fun z => (hκ' z).1
  have hmemW : ∀ z : Wh, (e (κ' z)).symm z.1.1 ∈ W := fun z => by
    obtain ⟨x, hx, hxz⟩ := hsrc z
    rw [← hxz, (e (κ' z)).left_inv (hQe _ hx.2)]
    exact hx.1
  -- the embedding into `Wh`
  have hic : Continuous fun x : W => ((e (κ x) x.1, (m (κ x) : ℝ)) : E × ℝ) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hU : (Subtype.val ⁻¹' Q (κ x) : Set W) ∈ nhds x :=
      ((hQo _).preimage continuous_subtype_val).mem_nhds (hκ x)
    refine ContinuousAt.congr (f := fun y : W => ((e (κ x) y.1, (m (κ x) : ℝ)) : E × ℝ)) ?_ ?_
    · exact (((e (κ x)).continuousAt (hQe _ (hκ x))).comp
        continuous_subtype_val.continuousAt).prodMk continuousAt_const
    · filter_upwards [hU] with y hy
      rw [hκu y (κ x) hy]
  -- the retraction
  have hrc : Continuous fun z : Wh => (e (κ' z)).symm z.1.1 := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have hU : (Subtype.val ⁻¹' T (κ' z) : Set Wh) ∈ nhds z :=
      ((hTo _).preimage continuous_subtype_val).mem_nhds (hκ' z)
    refine ContinuousAt.congr (f := fun z' : Wh => (e (κ' z)).symm z'.1.1) ?_ ?_
    · obtain ⟨x, hx, hxz⟩ := hsrc z
      have ht : z.1.1 ∈ (e (κ' z)).target := hxz ▸ (e (κ' z)).map_source (hQe _ hx.2)
      exact ((e (κ' z)).continuousAt_symm ht).comp
        (f := fun z' : Wh => z'.1.1) (continuous_fst.comp continuous_subtype_val).continuousAt
    · filter_upwards [hU] with z' hz'
      rw [hκ'u z' (κ' z) hz']
  let i : TopCat.of W ⟶ TopCat.of Wh :=
    TopCat.ofHom ⟨fun x => ⟨_, mem_iUnion.2 ⟨κ x, hmemT x⟩⟩, hic.subtype_mk _⟩
  let r : TopCat.of Wh ⟶ TopCat.of W :=
    TopCat.ofHom ⟨fun z => ⟨_, hmemW z⟩, hrc.subtype_mk _⟩
  refine isIso_cechToSingular_of_retract_isOpen R M q hWh i r ?_
  ext x
  change (e (κ' (i x))).symm (e (κ x) x.1) = x.1
  rw [hκ'u (i x) (κ x) (hmemT x)]
  exact (e (κ x)).left_inv (hQe _ (hκ x))

/-- **Disjoint chart pieces in a separable space**: if an open set `W` of a separable space is
covered by disjoint open sets `Q k`, each in the source of a chart `e k` into a real normed
space, the comparison map `Ȟ^q(W; M) → H^q(W; M)` is an isomorphism. -/
theorem isIso_cechToSingular_of_pieces_of_separableSpace [SeparableSpace X] {κ : Type}
    {W : Set X} (hW : IsOpen W) (Q : κ → Set X) (hQo : ∀ k, IsOpen (Q k))
    (hQd : Pairwise (Function.onFun Disjoint Q)) (hWQ : W ⊆ ⋃ k, Q k)
    (e : κ → OpenPartialHomeomorph X E) (hQe : ∀ k, Q k ⊆ (e k).source) (q : ℕ) :
    IsIso (cechToSingular (TopCat.of W) R M q) := by
  let ι' := {k // (W ∩ Q k).Nonempty}
  have : Countable ι' := Pairwise.countable_of_isOpen_disjoint
    (s := fun k : ι' => W ∩ Q k.1)
    (fun k k' h => ((hQd (Subtype.coe_injective.ne h)).mono inter_subset_right
      inter_subset_right))
    (fun k => hW.inter (hQo k.1)) (fun k => k.2)
  refine isIso_cechToSingular_of_pieces R M hW (fun k : ι' => Q k.1) (fun k => hQo k.1)
    (fun k k' h => hQd (Subtype.coe_injective.ne h)) (fun x hx => ?_) (fun k => e k.1)
    (fun k => hQe k.1) q
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hWQ hx)
  exact mem_iUnion.2 ⟨⟨k, x, hx, hk⟩, hk⟩

end Pieces

section Union

variable {Y : Type} [TopologicalSpace Y] [MetrizableSpace Y]

/-- **Čech and singular cohomology agree on the open subsets of a union of two open sets**: if
`Y` is metrizable and the comparison maps `Ȟ^q(W; M) → H^q(W; M)` are isomorphisms for all open
sets `W` contained in the open set `A` or in the open set `B`, they are isomorphisms for all open
sets `W ⊆ A ∪ B`. -/
theorem isIso_cechToSingular_of_open_union {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    (hgA : ∀ W : Set Y, IsOpen W → W ⊆ A → ∀ q, IsIso (cechToSingular (TopCat.of W) R M q))
    (hgB : ∀ W : Set Y, IsOpen W → W ⊆ B → ∀ q, IsIso (cechToSingular (TopCat.of W) R M q))
    {W : Set Y} (hW : IsOpen W) (hWAB : W ⊆ A ∪ B) (q : ℕ) :
    IsIso (cechToSingular (TopCat.of W) R M q) := by
  have hg : ∀ C : Set Y, (∀ W : Set Y, IsOpen W → W ⊆ C → ∀ q,
      IsIso (cechToSingular (TopCat.of W) R M q)) → ∀ W' : Set (TopCat.of W), IsOpen W' →
      W' ⊆ Subtype.val ⁻¹' C → ∀ q, IsIso (cechToSingular (TopCat.of W') R M q) :=
    fun C hC W' hW' hW'C q => by
      have := hC (Subtype.val '' W') (hW.isOpenMap_subtype_val W' hW')
        (image_subset_iff.2 hW'C) q
      exact isIso_cechToSingular_of_homeomorph (Y := TopCat.of (Subtype.val '' W' : Set Y)) R M q
        (Topology.IsEmbedding.subtypeVal.homeomorphImage W')
  exact isIso_cechToSingular_of_union (Y := TopCat.of W) R M
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => hWAB x.2) (hg A hgA) (hg B hgB) q

/-- **Čech and singular cohomology agree on the open subsets of a finite union of open sets**: if
`Y` is metrizable and the comparison maps `Ȟ^q(W; M) → H^q(W; M)` are isomorphisms for all open
sets `W` contained in one of finitely many open sets `V i`, they are isomorphisms for all open
sets `W ⊆ ⋃ i ∈ s, V i`. -/
theorem isIso_cechToSingular_of_open_biUnion {ι : Type*} (s : Finset ι) (V : ι → Set Y)
    (hV : ∀ i ∈ s, IsOpen (V i)) (hg : ∀ i ∈ s, ∀ W : Set Y, IsOpen W → W ⊆ V i → ∀ q,
      IsIso (cechToSingular (TopCat.of W) R M q))
    {W : Set Y} (hW : IsOpen W) (hWV : W ⊆ ⋃ i ∈ s, V i) (q : ℕ) :
    IsIso (cechToSingular (TopCat.of W) R M q) := by
  classical
  induction s using Finset.induction_on generalizing W q with
  | empty =>
    exact isIso_cechToSingular_of_pieces (E := ℝ) R M hW (fun k : Empty => ∅)
      (fun k => k.elim) (fun k => k.elim) (fun x hx => by simpa using hWV hx) (fun k => k.elim)
      (fun k => k.elim) q
  | insert a s ha ih =>
    refine isIso_cechToSingular_of_open_union R M (hV a (Finset.mem_insert_self a s))
      (isOpen_biUnion fun i hi => hV i (Finset.mem_insert_of_mem hi))
      (hg a (Finset.mem_insert_self a s))
      (fun W' hW' hW's q' => ih (fun i hi => hV i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi)) hW' hW's q') hW ?_ q
    rwa [Finset.set_biUnion_insert] at hWV

end Union

end TopComb.Cech
