module

public import TopComb.Covering.Dold
public import Mathlib.Topology.Algebra.Indicator
public import TauCeti.Topology.IsLocalHomeomorph
public import TopComb.Covering.Principal

@[expose] public section

/-!
# Classification of principal covers

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/PrincipalClassification.lean`.
-/

noncomputable section

namespace TopComb.ConnectedCover

open Set Topology TauCeti AbstractSimplicialComplex

/-- Realize equivariant sheet weights in the countable join defining Milnor's total space.
The weights use only finitely many indices, so continuity can first be tested in a finite join. -/
private theorem join_of_weights {G V E : Type} [Group G] [Fintype G] [Fintype V]
    [TopologicalSpace E] [MulAction G E] (w : E → (Σ _ : V, G) → ℝ)
    (hw : ∀ v, Continuous (fun x => w x v)) (hn : ∀ x v, 0 ≤ w x v)
    (hs : ∀ x, ∑ v, w x v = 1)
    (hu : ∀ x i (g h : G), w x ⟨i,g⟩ ≠ 0 → w x ⟨i,h⟩ ≠ 0 → g = h)
    (he : ∀ t x i (g : G), w (t • x) ⟨i,t*g⟩ = w x ⟨i,g⟩) :
    ∃ u : C(E,universalGSpace G), Equivariant G u := by
  classical
  let _ : DecidableEq ℕ := Classical.decEq ℕ
  let _ : DecidableEq G := Classical.decEq G
  let J := indexedJoin (fun _ : V => G)
  let b (x : E) : (Σ _ : V, G) →₀ ℝ := Finsupp.equivFunOnFinite.symm (w x)
  have hb (x : E) : b x ∈ J.standardGeometricComplex.space := by
    apply mem_indexedJoin_realization_iff.mpr
    refine ⟨hn x, ?_, ?_⟩
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact hs x
    · rintro ⟨i,g⟩ ⟨j,h⟩ hg hh (rfl : i = j)
      exact congrArg (fun a : G => (⟨i,a⟩ : Σ _ : V, G)) (hu x i g h hg hh)
  let v : C(E,J.Realization) := ⟨fun x => ⟨b x,hb x⟩,
    (J.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.continuous_iff.mpr
      (continuous_pi hw)⟩
  let e : V → ℕ := fun i => (Fintype.equivFin V i).val
  have hinj : Function.Injective e := Fin.val_injective.comp (Fintype.equivFin V).injective
  let j := indexedJoinMap (A := fun _ : V => G) (B := fun _ : ℕ => G) e hinj (fun _ g => g)
  let moveLabel {I : Type} (t : G) (a : Σ _ : I, G) : Σ _ : I, G := ⟨a.1, t*a.2⟩
  have hmove (t : G) : Function.Injective (moveLabel (I := V) t) := by
    rintro ⟨i,g⟩ ⟨i',h⟩ eq
    simpa [moveLabel] using eq
  have equiv (t : G) (x : E) : b (t • x) = Finsupp.mapDomain (moveLabel t) (b x) := by
    ext a
    obtain ⟨i,g⟩ := a
    obtain ⟨h,rfl⟩ : ∃ h, t*h = g := ⟨t⁻¹*g, by simp⟩
    exact (he t x i h).trans
      (Finsupp.mapDomain_apply_of_injective (hmove t) (b x) ⟨i,h⟩).symm
  refine ⟨j.realizationMap.comp v, fun t x => ?_⟩
  apply Subtype.ext
  change (j.realizationMap (v (t • x))).1 = (t • j.realizationMap (v x)).1
  rw [universalGSpace_smul_val, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  change Finsupp.mapDomain j (b (t • x)) = Finsupp.mapDomain _ (Finsupp.mapDomain j (b x))
  rw [equiv, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext z
  simp [j, moveLabel]

/-- Classifying maps from a finite cover by open sets with sections and subordinate weights. -/
theorem classifying_of_sections {G V B E : Type} [Group G] [Fintype G] [Fintype V]
    [TopologicalSpace B] [TopologicalSpace E] [MulAction G E] {p : C(E,B)}
    (hp : IsQuotientCoveringMap p G) (U : V → Set B) (hop : ∀ i, IsOpen (U i))
    (a : ∀ i, C(U i,E)) (ha : ∀ i z, p (a i z) = z.val)
    (weight : V → C(B,ℝ)) (nonneg : ∀ i z, 0 ≤ weight i z)
    (sum_one : ∀ z, ∑ i, weight i z = 1)
    (subord : ∀ i z, weight i z ≠ 0 → z ∈ U i) :
    ∃ (f : C(B,classifyingSpace G)) (u : C(E,universalGSpace G)),
      Equivariant G u ∧ ∀ x, classifyingSpaceProj G (u x) = f (p x) := by
  classical
  let _ := hp.isCancelSMul
  let l (i : V) (g : G) := (action hp g).comp (a i)
  have hl i g (z : U i) : p (l i g z) = z.val := (hp.map_smul g).trans (ha i z)
  let S (i : V) (g : G) := range (l i g)
  have ho i g : IsOpen (S i g) := by
    have hi : IsOpenEmbedding (p ∘ l i g) := by
      rw [show p ∘ l i g = Subtype.val from funext (hl i g)]
      exact (hop i).isOpenEmbedding_subtypeVal
    exact (hp.isCoveringMap.isLocalHomeomorph.isOpenEmbedding_of_comp hi (l i g).continuous).isOpen_range
  have unique {i g h} {x : E} (hx : x ∈ S i g) (hy : x ∈ S i h) : g = h := by
    obtain ⟨z,rfl⟩ := hx
    obtain ⟨z',he⟩ := hy
    have eq : z' = z := Subtype.ext ((hl i h z').symm.trans ((congrArg p he).trans (hl i g z)))
    subst z'
    exact IsCancelSMul.right_cancel g h (a i z) he.symm
  have covers {i} {x : E} (hx : p x ∈ U i) : ∃ g, x ∈ S i g := by
    let z : U i := ⟨p x,hx⟩
    obtain ⟨g,hg⟩ := hp.apply_eq_iff_mem_orbit.mp ((ha i z).symm : p x = p (a i z))
    exact ⟨g,z,hg⟩
  let c (i : V) (x : E) := weight i (p x)
  have cn i x : 0 ≤ c i x := nonneg i (p x)
  have cc i : Continuous (c i) := (weight i).continuous.comp p.continuous
  let w (x : E) (v : Σ _ : V, G) := (S v.1 v.2).indicator (c v.1) x
  have cw (i : V) (g : G) : Continuous (fun x => w x ⟨i,g⟩) := by
    apply (cc i).indicator
    intro x hx
    by_contra h
    obtain ⟨k,hk⟩ := covers (subord i (p x) h)
    by_cases eq : k = g
    · subst k
      exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (ho i g)) hx hk
    have dis : Disjoint (S i k) (S i g) := Set.disjoint_left.mpr fun _ a b => eq (unique a b)
    exact Set.disjoint_left.mp (Disjoint.frontier_right (ho i k) dis) hk hx
  have nz {x : E} {i g} (h : w x ⟨i,g⟩ ≠ 0) : x ∈ S i g := by
    by_contra hx
    exact h (Set.indicator_of_notMem hx _)
  have sumSheet (x : E) (i : V) : ∑ g : G, w x ⟨i,g⟩ = c i x := by
    by_cases hx : c i x = 0
    · simp [w, Set.indicator_apply, hx]
    obtain ⟨g,hg⟩ := covers (subord i (p x) hx)
    rw [Finset.sum_eq_single g]
    · exact Set.indicator_of_mem hg _
    · intro h _ hh
      exact Set.indicator_of_notMem (fun hm => hh (unique hm hg)) _
    · simp
  have moveSheet (t : G) {i g} {x : E} : t • x ∈ S i (t*g) ↔ x ∈ S i g := by
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z, MulAction.injective t ((mul_smul t g (a i z)).symm.trans hz)⟩
    rintro ⟨z,rfl⟩
    exact ⟨z,mul_smul t g (a i z)⟩
  obtain ⟨u,he⟩ := join_of_weights w (fun v => cw v.1 v.2)
    (fun x v => by simp only [w,Set.indicator_apply]; split <;> simp [cn]) (fun x => by
      rw [Fintype.sum_sigma]
      simp_rw [sumSheet]
      exact sum_one (p x))
    (fun _ _ _ _ hg hh => unique (nz hg) (nz hh))
    (fun t x i g => by simp only [w, Set.indicator_apply, moveSheet, c, hp.map_smul])
  let q : C(universalGSpace G,classifyingSpace G) := ⟨_,continuous_classifyingSpaceProj G⟩
  have hf : Function.FactorsThrough (q.comp u) p := by
    intro x y hxy
    obtain ⟨g,hg⟩ := hp.apply_eq_iff_mem_orbit.mp hxy
    rw [← hg]
    change classifyingSpaceProj G (u (g • y)) = classifyingSpaceProj G (u y)
    rw [he, classifyingSpaceProj_smul]
  refine ⟨hp.toIsQuotientMap.lift (q.comp u) hf, u, he, fun x => ?_⟩
  exact (DFunLike.congr_fun (hp.toIsQuotientMap.lift_comp (q.comp u) hf) x).symm

/-- A principal cover of a compact Hausdorff base with finite group admits a map
of principal covers to Milnor's universal cover. -/
theorem classifying_compact {G B E : Type} [Group G] [Fintype G]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [TopologicalSpace E] [MulAction G E]
    {p : C(E,B)} (hp : IsQuotientCoveringMap p G) :
    ∃ (f : C(B,classifyingSpace G)) (u : C(E,universalGSpace G)),
      Equivariant G u ∧ ∀ x, classifyingSpaceProj G (u x) = f (p x) := by
  classical
  let L := hp.isLocalHomeomorph
  let U (e : E) := (L.localInverseAt e).source
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun e => (L.localInverseAt e).open_source)
    (fun b _ => by obtain ⟨e,rfl⟩ := hp.surjective b; exact mem_iUnion.mpr ⟨e,L.apply_self_mem_localInverseAt_source⟩)
  let W (i : s) := U i.val
  have hW : ∀ i, IsOpen (W i) := fun i => (L.localInverseAt i.val).open_source
  have hcov : univ ⊆ ⋃ i, W i := by
    intro b hb
    obtain ⟨e,he,hb'⟩ := mem_iUnion₂.mp (hs hb)
    exact mem_iUnion.mpr ⟨⟨e,he⟩,hb'⟩
  obtain ⟨w,hw⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ W hW (locallyFinite_of_finite _) hcov
  exact classifying_of_sections hp W hW
    (fun i => ⟨fun z => L.localInverseAt i.val z.val, continuousOn_iff_continuous_domRestrict.mp (L.localInverseAt i.val).continuousOn⟩)
    (fun _ z => L.apply_localInverseAt_of_mem z.property)
    (fun i => w i) w.nonneg (fun z => by simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ z))
    (fun i _ h => hw i (subset_closure h))

/-- The finite simplicial bases in [2609.10402, Corollary 25] satisfy the classification input. -/
theorem principal_classification : ClassificationInput := by
  intro G _ _ V _ K E _ _ p hp
  exact classifying_compact hp

end TopComb.ConnectedCover
