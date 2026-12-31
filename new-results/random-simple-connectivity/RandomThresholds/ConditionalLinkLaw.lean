import RandomThresholds.ConeMultiplicity
import TopComb.Probability.RandomGraph.Restrict

/-! # Exact conditional fresh graph law on an induced population -/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical ENNReal
namespace RandomThresholds

/-- The map of unordered original edges induced by an embedding is injective. -/
theorem sym2_map_injective {n m : ℕ} (e : Fin m ↪ Fin n) :
    Function.Injective (Sym2.map e) := by
  intro x y h
  induction x using Sym2.inductionOn with
  | hf a b =>
    induction y using Sym2.inductionOn with
    | hf c d =>
      rw [Sym2.map_mk,Sym2.map_mk] at h
      rcases Sym2.eq_iff.mp h with h | h
      · exact Sym2.eq_iff.mpr (Or.inl ⟨e.injective h.1,e.injective h.2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨e.injective h.1,e.injective h.2⟩)

/-- Original edge tests corresponding to nonedges of a prescribed smaller
graph. -/
def mappedNonedges {n m : ℕ} (e : Fin m ↪ Fin n) (H : SimpleGraph (Fin m)) :
    Finset (Sym2 (Fin n)) :=
  (univ.filter fun t : Sym2 (Fin m) => ¬ t.IsDiag ∧ t ∉ H.edgeSet).image (Sym2.map e)

theorem mappedNonedges_card {n m : ℕ} (e : Fin m ↪ Fin n) (H : SimpleGraph (Fin m)) :
    (mappedNonedges e H).card = (univ.filter fun t : Sym2 (Fin m) => ¬ t.IsDiag ∧ t ∉ H.edgeSet).card :=
  card_image_of_injOn (sym2_map_injective e).injOn

theorem mappedNonedges_notDiag {n m : ℕ} (e : Fin m ↪ Fin n) (H : SimpleGraph (Fin m)) :
    ∀ t ∈ mappedNonedges e H, ¬ t.IsDiag := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  have hn := (mem_filter.mp hs).2.1
  induction s using Sym2.inductionOn with
  | hf a b =>
    rw [Sym2.map_mk]
    exact fun h => hn (Sym2.mk_isDiag_iff.mpr (e.injective (Sym2.mk_isDiag_iff.mp h)))

/-- The lower-set event for the induced graph is exactly the fresh absence
event on the corresponding original edges. -/
theorem comap_Iic_eq_absence {n m : ℕ} (e : Fin m ↪ Fin n) (H : SimpleGraph (Fin m)) :
    (fun G : SimpleGraph (Fin n) => G.comap e) ⁻¹' Set.Iic H =
      graphSignedEvent ∅ (mappedNonedges e H) := by
  ext G
  simp only [Set.mem_preimage,Set.mem_Iic,graphSignedEvent,Set.mem_ofPred_eq,
    Finset.notMem_empty,IsEmpty.forall_iff,implies_true,true_and]
  constructor
  · intro h t ht hG
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    have hn := (mem_filter.mp hs).2.2
    apply hn
    apply edgeSet_mono h
    induction s using Sym2.inductionOn with
    | hf a b => exact (mem_edgeSet _).mpr ((mem_edgeSet G).mp hG)
  · intro h
    apply le_iff_adj.mpr
    intro a b ha
    by_contra hn
    have htest : s(e a,e b) ∈ mappedNonedges e H := by
      exact mem_image.mpr ⟨s(a,b),mem_filter.mpr ⟨mem_univ _,fun h => ha.ne (Sym2.mk_isDiag_iff.mp h),
        fun h => hn ((mem_edgeSet H).mp h)⟩,rfl⟩
    exact h _ htest ((mem_edgeSet G).mpr ha)

/-- Conditional law of the induced graph on a fixed embedding of vertices
whose internal original edges are all disjoint from the observed edge
set. It equals the actual binomial graph law on the smaller label space.
This also works for an embedding chosen as a function of an exact
observation, since each observation is treated separately. -/
theorem conditional_induced_graph_law {n m : ℕ} (p : unitInterval)
    (X A : Finset (Sym2 (Fin n))) (hA : A ⊆ X)
    (hX : ∀ t ∈ X, ¬ t.IsDiag) (hpos : (flagGraphLaw n p) {G | observedEdges X G = A} ≠ 0)
    (e : Fin m ↪ Fin n) (hd : ∀ a b, a ≠ b → s(e a,e b) ∉ X) :
    (cond (flagGraphLaw n p) {G | observedEdges X G = A}).map (fun G => G.comap e) =
      flagGraphLaw m p := by
  let μ := cond (flagGraphLaw n p) {G | observedEdges X G = A}
  let f : SimpleGraph (Fin n) → SimpleGraph (Fin m) := fun G => G.comap e
  have hf : Measurable f := measurable_of_finite _
  let : IsProbabilityMeasure μ := cond_isProbabilityMeasure hpos
  let : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  apply probability_ext_of_Iic
  intro H
  have hdis : Disjoint X (mappedNonedges e H) := by
    apply Finset.disjoint_left.mpr
    intro t ht hm
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
    have hn := (mem_filter.mp hs).2.1
    induction s using Sym2.inductionOn with
    | hf a b => exact hd a b (fun he => hn (Sym2.mk_isDiag_iff.mpr he)) ht
  change (μ.map f).real (Set.Iic H) = _
  rw [measureReal_def,Measure.map_apply hf (Set.toFinite _).measurableSet,← measureReal_def]
  change μ.real ((fun G : SimpleGraph (Fin n) => G.comap e) ⁻¹' Set.Iic H) = _
  rw [comap_Iic_eq_absence]
  change (cond (flagGraphLaw n p) {G | observedEdges X G = A}).real _ = _
  rw [observedEdges_cond_absence p X A (mappedNonedges e H) hA hX
    (mappedNonedges_notDiag e H) hdis hpos, mappedNonedges_card,graphLaw_Iic]

/-- Exactly the original edges tested when the neighborhood of one vertex
is exposed. -/
def rootStarTests {n : ℕ} (r : Fin n) : Finset (Sym2 (Fin n)) :=
  crossingPairs {r} (univ.erase r)

/-- All observed neighbors recorded by the exact root-star observation. -/
def observedRootNeighbors {n : ℕ} (r : Fin n) (A : Finset (Sym2 (Fin n))) :
    Finset (Fin n) := (univ.erase r).filter fun x => s(r,x) ∈ A

theorem observedRootNeighbors_eq {n : ℕ} (r : Fin n) (G : SimpleGraph (Fin n)) :
    observedRootNeighbors r (observedEdges (rootStarTests r) G) = neighborLabels G r := by
  ext x
  simp only [observedRootNeighbors,mem_filter,mem_erase,mem_univ,and_true,observedEdges,mem_neighborLabels]
  constructor
  · intro h; exact (mem_edgeSet G).mp h.2.2
  · intro h
    exact ⟨h.ne.symm,mem_image.mpr ⟨(r,x),mem_product.mpr ⟨mem_singleton_self _,mem_erase.mpr ⟨h.ne.symm,mem_univ _⟩⟩,rfl⟩,
      (mem_edgeSet G).mpr h⟩

/-- The exact conditional link graph law, on any embedding into the
observed neighborhood (in particular a chosen enumeration of all its
vertices). No unobserved internal edge is conditioned upon. -/
theorem conditional_rootLink_law {n m : ℕ} (p : unitInterval) (r : Fin n)
    (A : Finset (Sym2 (Fin n))) (hA : A ⊆ rootStarTests r)
    (hpos : (flagGraphLaw n p) {G | observedEdges (rootStarTests r) G = A} ≠ 0)
    (e : Fin m ↪ Fin n) (he : ∀ i, e i ∈ observedRootNeighbors r A) :
    (cond (flagGraphLaw n p) {G | observedEdges (rootStarTests r) G = A}).map (fun G => G.comap e) =
      flagGraphLaw m p := by
  have hdis : Disjoint ({r} : Finset (Fin n)) (univ.erase r) := by simp
  apply conditional_induced_graph_law p (rootStarTests r) A hA
    (crossingPairs_not_diag _ _ hdis) hpos e
  intro a b hab h
  obtain ⟨xy,hxy,heq⟩ := mem_image.mp h
  have hr := mem_singleton.mp (mem_product.mp hxy).1
  have ha := (mem_erase.mp (mem_filter.mp (he a)).1).1
  have hb := (mem_erase.mp (mem_filter.mp (he b)).1).1
  rcases Sym2.eq_iff.mp heq with h | h
  · exact ha (h.1 ▸ hr)
  · exact hb (h.1 ▸ hr)

/-- The same conditional induced graph law on any finite vertex type,
including the subtype of the revealed neighborhood. -/
theorem conditional_induced_graph_law_general {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (X A : Finset (Sym2 (Fin n))) (hA : A ⊆ X)
    (hX : ∀ t ∈ X, ¬ t.IsDiag) (hpos : (flagGraphLaw n p) {G | observedEdges X G = A} ≠ 0)
    (f : V ↪ Fin n) (hd : ∀ a b, a ≠ b → s(f a,f b) ∉ X) :
    (cond (flagGraphLaw n p) {G | observedEdges X G = A}).map (fun G => G.comap f) =
      SimpleGraph.binomialRandom V p := by
  let e := Fintype.equivFin V
  let f' := e.symm.toEmbedding.trans f
  have h := conditional_induced_graph_law p X A hA hX hpos f'
    (fun a b h => hd _ _ (fun he => h (e.symm.injective he)))
  have hc := congrArg (Measure.map (fun G : SimpleGraph (Fin (Fintype.card V)) => G.comap e.toEmbedding)) h
  rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)] at hc
  have hcomp : ((fun G : SimpleGraph (Fin (Fintype.card V)) => G.comap e.toEmbedding) ∘
      (fun G : SimpleGraph (Fin n) => G.comap f')) = fun G => G.comap f := by
    funext G
    ext u v
    change G.Adj (f (e.symm (e u))) (f (e.symm (e v))) ↔ G.Adj (f u) (f v)
    simp
  rw [hcomp] at hc
  have hh : (flagGraphLaw (Fintype.card V) p).map (fun G => G.comap e.toEmbedding) = SimpleGraph.binomialRandom V p := by
    rw [flagGraphLaw,← inhomogeneousRandomMeasure_const_eq_binomialRandom,
      TopComb.RandomGraph.map_comap_inhomogeneousRandomMeasure,
      inhomogeneousRandomMeasure_const_eq_binomialRandom]
  exact hc.trans hh

/-- Conditional root link law on the actual observed-neighbor subtype,
with no need to choose a Fin enumeration. -/
theorem conditional_rootLink_subtype_law {n : ℕ} (p : unitInterval) (r : Fin n)
    (A : Finset (Sym2 (Fin n))) (hA : A ⊆ rootStarTests r)
    (hpos : (flagGraphLaw n p) {G | observedEdges (rootStarTests r) G = A} ≠ 0) :
    (cond (flagGraphLaw n p) {G | observedEdges (rootStarTests r) G = A}).map
      (fun G => G.induce (↑(observedRootNeighbors r A) : Set (Fin n))) =
      SimpleGraph.binomialRandom (↑(observedRootNeighbors r A) : Set (Fin n)) p := by
  let f : (↑(observedRootNeighbors r A) : Set (Fin n)) ↪ Fin n := Function.Embedding.subtype _
  have hdis : Disjoint ({r} : Finset (Fin n)) (univ.erase r) := by simp
  change (cond (flagGraphLaw n p) {G | observedEdges (rootStarTests r) G = A}).map
      (fun G => G.comap f) = _
  apply conditional_induced_graph_law_general p (rootStarTests r) A hA
    (crossingPairs_not_diag _ _ hdis) hpos f
  intro a b hab h
  obtain ⟨xy,hxy,heq⟩ := mem_image.mp h
  have hr := mem_singleton.mp (mem_product.mp hxy).1
  have ha := (mem_erase.mp (mem_filter.mp a.property).1).1
  have hb := (mem_erase.mp (mem_filter.mp b.property).1).1
  rcases Sym2.eq_iff.mp heq with h | h
  · exact ha ((show xy.1 = (a:Fin n) from h.1) ▸ hr)
  · exact hb ((show xy.1 = (b:Fin n) from h.1) ▸ hr)

/-- The actual binomial graph edge family is independent, including
diagonal events, which are empty rather than Bernoulli-p. -/
theorem binomialRandom_edge_iIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) :
    iIndepSet (fun e : Sym2 V => {G : SimpleGraph V | e ∈ G.edgeSet})
      (SimpleGraph.binomialRandom V p) := by
  let μ := SimpleGraph.binomialRandom V p
  let E : Sym2 V → Set (SimpleGraph V) := fun e => {G | e ∈ G.edgeSet}
  apply (iIndepSet_iff_meas_biInter (fun _ => (Set.toFinite _).measurableSet)).mpr
  intro S
  by_cases hd : ∀ e ∈ S, ¬ e.IsDiag
  · have hjoint (T : Finset (Sym2 V)) (hT : ∀ e ∈ T, ¬ e.IsDiag) :
        μ (⋂ e ∈ T,E e) = (ENNReal.ofReal (p:ℝ))^T.card := by
      have he : (⋂ e ∈ T,E e) = {G : SimpleGraph V |
          (∀ e ∈ T, e ∈ G.edgeSet) ∧ (∀ e ∈ (∅ : Finset (Sym2 V)), e ∉ G.edgeSet)} := by
        ext G
        simp [E]
      rw [he]
      change (SimpleGraph.binomialRandom V p) _ = _
      rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom V p,
        inhomogeneousRandomMeasure_cylinder _ hT (by simp) (by simp)]
      simp [Finset.prod_const]
      exact ENNReal.ofReal_pow p.2.1 _
    rw [hjoint S hd,← prod_const]
    apply prod_congr rfl
    intro e he
    have h := hjoint {e} (fun t ht => mem_singleton.mp ht ▸ hd e he)
    simpa using h.symm
  · push Not at hd
    obtain ⟨e,he,hdiag⟩ := hd
    have hEmpty : E e = ∅ := by
      ext G
      simp only [E,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      exact fun h => not_isDiag_of_mem_edgeSet G h hdiag
    have hInter : (⋂ t ∈ S,E t) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro G hG
      have hh := Set.mem_iInter.mp (Set.mem_iInter.mp hG e) he
      simp [hEmpty] at hh
    rw [hInter,measure_empty]
    symm
    exact prod_eq_zero he (by change μ (E e) = 0; rw [hEmpty,measure_empty])

/-- Exact marginal of the generic actual binomial graph, zero for
diagonal events and p for ordinary unordered edges. -/
theorem binomialRandom_edge_marginal {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (e : Sym2 V) :
    (SimpleGraph.binomialRandom V p).real {G | e ∈ G.edgeSet} =
      if e.IsDiag then 0 else (p:ℝ) := by
  by_cases hd : e.IsDiag
  · have he : {G : SimpleGraph V | e ∈ G.edgeSet} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      exact fun h => not_isDiag_of_mem_edgeSet G h hd
    simp [hd]
  · have he : {G : SimpleGraph V | e ∈ G.edgeSet} = {G : SimpleGraph V |
      (∀ t ∈ ({e}:Finset (Sym2 V)), t ∈ G.edgeSet) ∧
      (∀ t ∈ (∅ : Finset (Sym2 V)), t ∉ G.edgeSet)} := by ext G; simp
    rw [he,measureReal_def,← inhomogeneousRandomMeasure_const_eq_binomialRandom V p,
      inhomogeneousRandomMeasure_cylinder _ (fun t ht => mem_singleton.mp ht ▸ hd) (by simp) (by simp)]
    simp [hd,ENNReal.toReal_ofReal p.2.1]

/-- General conditional failure transfer after an exact graph observation.
All zero-mass observations are ignored automatically. This is useful
for spectral estimates on a revealed random neighborhood. -/
theorem observed_conditional_event_bound {n : ℕ} (p : unitInterval)
    (X : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n)) → Set (SimpleGraph (Fin n)))
    (good : Finset (Sym2 (Fin n)) → Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ A ⊆ X, good A →
      (flagGraphLaw n p) {G | observedEdges X G = A} ≠ 0 →
      (cond (flagGraphLaw n p) {G | observedEdges X G = A}).real (E A) ≤ ε) :
    (flagGraphLaw n p).real {G | good (observedEdges X G) ∧ G ∈ E (observedEdges X G)} ≤ ε := by
  let μ := flagGraphLaw n p
  let O : Finset (Sym2 (Fin n)) → Set (SimpleGraph (Fin n)) := fun A => {G | observedEdges X G = A}
  let F := X.powerset.filter good
  have he : {G : SimpleGraph (Fin n) | good (observedEdges X G) ∧ G ∈ E (observedEdges X G)} =
      ⋃ A ∈ F, O A ∩ E A := by
    ext G
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,O]
    constructor
    · rintro ⟨hg,hb⟩
      exact ⟨observedEdges X G,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hg⟩,rfl,hb⟩
    · rintro ⟨A,hA,rfl,hb⟩
      exact ⟨(mem_filter.mp hA).2,hb⟩
  change μ.real _ ≤ _
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ A ∈ F, μ.real (O A)*ε := by
      apply sum_le_sum
      intro A hA
      have hAs := mem_powerset.mp (mem_filter.mp hA).1
      have hg := (mem_filter.mp hA).2
      by_cases hzero : μ (O A) = 0
      · have hm := measure_mono (μ := μ) (Set.inter_subset_left : O A ∩ E A ⊆ O A)
        rw [hzero] at hm
        simp [measureReal_def,hzero,le_zero_iff.mp hm]
      · have hcond := h A hAs hg hzero
        change (cond μ (O A)).real (E A) ≤ _ at hcond
        rw [measureReal_def,cond_apply (Set.toFinite _).measurableSet,ENNReal.toReal_mul,
          ENNReal.toReal_inv,← measureReal_def,← measureReal_def] at hcond
        have hpos : 0 < μ.real (O A) := ENNReal.toReal_pos hzero (measure_ne_top _ _)
        rwa [← div_eq_inv_mul,div_le_iff₀ hpos,mul_comm] at hcond
    _ ≤ ∑ A ∈ X.powerset, μ.real (O A)*ε :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg measureReal_nonneg hε)
    _ = _ := by
      rw [← sum_mul]
      change (∑ A ∈ X.powerset, (flagGraphLaw n p).real {G | observedEdges X G = A})*ε = _
      rw [observedEdges_partition_mass,one_mul]

end RandomThresholds
