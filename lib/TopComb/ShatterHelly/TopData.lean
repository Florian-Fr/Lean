module

public import TopComb.ShatterHelly.TopCech
public import TopComb.ShatterHelly.TopBaseChange
public import TopComb.AlgebraicHelly.ShatterGeometricRanks

/-!
# The input of the counting argument for subsets of a thin space

For a finite family of arbitrary subsets of a metrizable `d`-thin space over a field `F` whose
numbers `b_q(S)` with `|S| + q ≤ d` are finite, this file constructs the data for the counting
argument over an infinite extension of `F`: finite diagrams of singular chains inside the given
sets in `d + 1` stages, in which the map from each stage to the next has rank at most `b_q(S)` on
homology, and open sets with the same intersecting subfamilies whose singular chains contain all of
these diagrams.

## Main results

* `TopComb.ShatterHelly.exists_hellyData`.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module TopologicalSpace Set Convexity
open TopComb TopComb.AlgebraicHelly TopComb.AlgebraicHelly.SubchainDiagram

universe u

namespace TopComb.ShatterHelly

section Reindex

variable {K : Type u} [Field K] {n : ℕ} {E : ℕ → Type u} [∀ q, AddCommGroup (E q)]
  [∀ q, Module K (E q)] {bd : ∀ q, E (q + 1) →ₗ[K] E q}

/-- The indices in the universe of the space. -/
abbrev upSet (S : Finset (Fin n)) : Finset (ULift.{u} (Fin n)) :=
  S.map Equiv.ulift.symm.toEmbedding

/-- The diagram on sets of labels given by a diagram on sets of lifted labels. -/
def pullDiagram (D : SubchainDiagram (ι := Finset (ULift.{u} (Fin n))) bd) : Diagram n bd where
  V S q := D.V (upSet S) q
  antitone h q := D.antitone (Finset.map_subset_map.2 h) q
  boundary S q := D.boundary (upSet S) q

theorem familyIntersection_upSet {X : TopCat.{u}} (A : Fin n → Set X) (S : Finset (Fin n)) :
    familyIntersection X (fun i : ULift.{u} (Fin n) => A i.down) (upSet S) = inter A S := by
  ext x
  simp [familyIntersection, inter]

/-- The data for a family without nonempty members. -/
def trivialHellyData (hbd : ∀ q x, bd q (bd (q + 1) x) = 0) (d t : ℕ)
    (b : Finset (Fin n) → ℕ → ℕ) : HellyData bd d t b ∅ :=
  let O : Diagram n bd :=
    { V := fun _ _ => ⊥, antitone := fun _ _ => le_rfl, boundary := fun _ _ => by simp }
  { C := O
    D := fun _ => O
    bd_bd := hbd
    mono := fun _ _ _ _ _ => le_rfl
    le_C := fun _ _ _ => le_rfl
    rank := fun q _ S _ _ => ⟨0, fun x _ => by
      have h : (x : E q) = 0 := x.2.1
      rw [h]
      exact Submodule.zero_mem _⟩
    exact_C := fun S _ q _ x hx => by
      have h : x = 0 := hx.1
      rw [h]
      exact Submodule.zero_mem _
    zero_C := fun _ _ _ => rfl
    cech := by
      intro T _ m _ c hc _
      refine ⟨fun _ _ => 0, fun _ _ _ _ _ => Submodule.zero_mem _, fun W hW hne q hq => ?_⟩
      have h : c W q = 0 := hc W hW hne q hq
      simp [h]
    z := fun _ => 0
    z_mem := fun S hS => by simp at hS
    aug := 0
    aug_bd := fun _ => rfl
    aug_z := fun S hS => by simp at hS }

end Reindex

section Exactness

variable {X : TopCat.{u}} {K : Type u} [Field K]

/-- If the homology of a set vanishes in a degree, then the supported cycles are boundaries of
supported chains. -/
theorem supported_cycle_le_boundary (B : Set X) (q : ℕ) (h : IsZero (fieldHomology K B q)) :
    supportedSingularChains X K B q ⊓ ambientCycles (singularBoundary X K) q ≤
      Submodule.map (singularBoundary X K q) (supportedSingularChains X K B (q + 1)) := by
  intro x hx
  have h1 : Subsingleton (fieldHomology K B q) := ModuleCat.subsingleton_of_isZero h
  have h2 : Subsingleton (homologySpace (supportedSetDiagram X K B) () q) :=
    (supportedHomologyEquiv X K B q).toEquiv.subsingleton
  let z : cycleSpace (supportedSetDiagram X K B) () q := ⟨x, hx⟩
  have h3 : (Submodule.Quotient.mk z : homologySpace (supportedSetDiagram X K B) () q) = 0 :=
    Subsingleton.elim _ _
  have h4 : z ∈ cycleBoundaries (supportedSetDiagram X K B) () q :=
    (Submodule.Quotient.mk_eq_zero _).1 h3
  exact h4

end Exactness

/-- The rank condition for two consecutive stages of a finite approximation. -/
theorem rankLE_of_fill {ι : Type*} [Preorder ι] {K : Type u} [Field K] {E : ℕ → Type u}
    [∀ q, AddCommGroup (E q)] [∀ q, Module K (E q)] {bd : ∀ q, E (q + 1) →ₗ[K] E q}
    {P Q A : SubchainDiagram (ι := ι) bd} (hPA : ∀ i q, P.V i q ≤ A.V i q) (i : ι) (q b : ℕ)
    (hfill : P.V i q ⊓ boundarySpace A i q ≤ boundarySpace Q i q)
    [Module.Finite K (homologySpace A i q)] (hb : finrank K (homologySpace A i q) = b) :
    ∃ θ : ↥(P.cycleSpace i q) →ₗ[K] (Fin b → K),
      ∀ x, θ x = 0 → (x : E q) ∈ Q.boundarySpace i q := by
  let e : homologySpace A i q ≃ₗ[K] (Fin b → K) := LinearEquiv.ofFinrankEq _ _ (by simp [hb])
  refine ⟨e.toLinearMap.comp ((homologyMap hPA i q).comp (cycleBoundaries P i q).mkQ),
    fun x hx => hfill ⟨x.2.1, ?_⟩⟩
  have h1 : homologyMap hPA i q (Submodule.Quotient.mk x) = 0 :=
    e.injective (hx.trans (map_zero e).symm)
  rw [homologyMap, Submodule.mapQ_apply] at h1
  have h2 : Submodule.inclusion (cycleSpace_mono hPA i q) x ∈ cycleBoundaries A i q :=
    (Submodule.Quotient.mk_eq_zero _).1 h1
  exact h2

variable {n : ℕ}

/-- Finite chain diagrams in `d + 1` stages inside the intersections of a family of arbitrary
subsets of a metrizable space, and open sets with the same intersecting subfamilies that contain
them. The map from each stage to the next has rank at most `b_q(S)` on homology. -/
theorem exists_stages (K : Type u) [Field K] {X : Type u} [TopologicalSpace X] [MetrizableSpace X]
    [Nonempty X] (A : Fin n → Set X) (d : ℕ) :
    ∃ (D : ℕ → Diagram (E := SingularChainSpace (TopCat.of X) K) n
        (singularBoundary (TopCat.of X) K)) (U : Fin n → Set X),
      (∀ i, IsOpen (U i)) ∧ (∀ S, (inter U S).Nonempty → (inter A S).Nonempty) ∧
      (∀ j S q, (D j).V S q ≤ (D (j + 1)).V S q) ∧
      (∀ S q, (D d).V S q ≤ (familyDiagram (TopCat.of X) K U).V S q) ∧
      (∀ q < d, ∀ S, ∀ b, Module.Finite K (fieldHomology K (inter A S) q) →
        finrank K (fieldHomology K (inter A S) q) = b → RankLE (D q) (D (q + 1)) S q b) ∧
      ∀ S, (inter A S).Nonempty → ∃ x : X,
        Finsupp.single (ContinuousMap.const (StdSimplex ℝ (Fin 1)) x) (1 : K) ∈ (D 0).V S 0 := by
  classical
  let _ : MetricSpace X := metrizableSpaceMetric X
  let A' : ULift.{u} (Fin n) → Set X := fun i => A i.down
  obtain ⟨T, U', hT0, -, hUo, hnerve, hTA, -, hmono, -, hfill, hTU⟩ :=
    exists_geometric_rank_stages K A' d
  have hUU : ∀ S : Finset (Fin n), familyIntersection (TopCat.of X) U' (upSet S) =
      inter (fun i => U' ⟨i⟩) S :=
    fun S => familyIntersection_upSet (X := TopCat.of X) (fun i => U' ⟨i⟩) S
  have hAA : ∀ S : Finset (Fin n), familyIntersection (TopCat.of X) A' (upSet S) = inter A S :=
    fun S => familyIntersection_upSet (X := TopCat.of X) A S
  refine ⟨fun j => pullDiagram (T j), fun i => U' ⟨i⟩, fun i => hUo ⟨i⟩, fun S hS => ?_,
    fun j S q => hmono j (upSet S) q, fun S q => ?_, fun q hq S b hf hb => ?_, fun S hS => ?_⟩
  · rw [← hUU] at hS
    rw [← hAA]
    have h : upSet S ∈ Leray.nerveFaces U' := hS
    rw [hnerve] at h
    exact h
  · change (T d).V (upSet S) q ≤ supportedSingularChains (TopCat.of X) K (inter _ S) q
    rw [← hUU]
    exact hTU (upSet S) q
  · have h1 : ∀ B : Set X, B = inter A S → Module.Finite K (fieldHomology K B q) ∧
        finrank K (fieldHomology K B q) = b := by
      rintro _ rfl
      exact ⟨hf, hb⟩
    obtain ⟨h2, h3⟩ := h1 _ (hAA S)
    let e := intersectionHomologyEquiv (TopCat.of X) K A' (upSet S) q
    have : Module.Finite K
        ((singularIntersectionDiagram (TopCat.of X) K A').homologySpace (upSet S) q) :=
      Module.Finite.equiv e.symm
    exact rankLE_of_fill (P := T q) (Q := T (q + 1)) (hTA q) (upSet S) q _
      (hfill q (upSet S) q hq) (e.finrank_eq.trans h3)
  · rw [← hAA] at hS
    obtain ⟨x, -, hx, -⟩ := exists_witness_chain (TopCat.of X) K A' (upSet S) hS
    refine ⟨x, ?_⟩
    change _ ∈ (T 0).V (upSet S) 0
    rw [hT0]
    exact hx

/-- If more than `t` of the sets have no common point, then the diagram of their singular chains
vanishes there. -/
theorem familyDiagram_eq_bot {X : TopCat.{u}} (K : Type u) [Field K] {U : Fin n → Set X}
    {S : Finset (Fin n)} (h : ¬ (inter U S).Nonempty) (q : ℕ) :
    (familyDiagram X K U).V S q = ⊥ := by
  rw [Set.not_nonempty_iff_eq_empty] at h
  change supportedSingularChains X K (inter U S) q = ⊥
  rw [h, supportedSingularChains]
  have h1 : {σ : C(StdSimplex ℝ (Fin (q + 1)), X) | range σ ⊆ ∅} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun σ hσ => ?_
    obtain ⟨p⟩ : Nonempty (StdSimplex ℝ (Fin (q + 1))) := inferInstance
    exact hσ ⟨p, rfl⟩
  rw [h1, Finsupp.supported_empty]

/-- The data for the counting argument over any extension `K` of the field `F`. -/
theorem nonempty_hellyData (F K : Type u) [Field F] [Field K] [Algebra F K] {X : Type u}
    [TopologicalSpace X] [MetrizableSpace X] {d : ℕ} (hd : 1 ≤ d) (hX : IsThin F d X)
    (A : Fin n → Set X) (hA : FiniteLowBetti F A d) :
    Nonempty (HellyData (E := SingularChainSpace (TopCat.of X) K)
      (singularBoundary (TopCat.of X) K) d (maxIntersecting A)
      (bettiInter F A) (intersectingSets A)) := by
  classical
  have hbd : ∀ q x, singularBoundary (TopCat.of X) K q
      (singularBoundary (TopCat.of X) K (q + 1) x) = 0 := fun q x =>
    DFunLike.congr_fun (singularBoundary_comp (TopCat.of X) K q) x
  rcases isEmpty_or_nonempty X with hXe | hXn
  · have h0 : intersectingSets A = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun S hS => ?_
      obtain ⟨x, -⟩ := (mem_intersectingSets.1 hS).2
      exact hXe.elim x
    rw [h0]
    exact ⟨trivialHellyData hbd _ _ _⟩
  obtain ⟨D, U, hUo, hne, hmono, hDU, hrank, hz⟩ := exists_stages K A d
  have hthin : IsThin K d X := hX.baseChange F K
  have hzero : ∀ S : Finset (Fin n), maxIntersecting A < S.card → ∀ q,
      (familyDiagram (TopCat.of X) K U).V S q = ⊥ := fun S hS q =>
    familyDiagram_eq_bot (X := TopCat.of X) K
      (fun h => (not_lt.2 (card_le_maxIntersecting (hne S h))) hS) q
  have hexact : ∀ S : Finset (Fin n), S.Nonempty → ∀ q, d ≤ q →
      (familyDiagram (TopCat.of X) K U).cycleSpace S q ≤
        (familyDiagram (TopCat.of X) K U).boundarySpace S q := fun S _ q hq =>
    supported_cycle_le_boundary (X := TopCat.of X) (inter U S) q
      (hthin ⟨inter U S, isOpen_biInter_finset fun i _ => hUo i⟩ q hq)
  have hrank' : ∀ q < d, ∀ S : Finset (Fin n), S.Nonempty → S.card + q ≤ d →
      RankLE (D q) (D (q + 1)) S q (bettiInter F A S q) := fun q hq S hS hSq => by
    have := hA S hS q hSq
    exact hrank q hq S _ (finite_baseChange F K _ q) (betti_baseChange F K _ q)
  have hcech : CechExact (familyDiagram (TopCat.of X) K U) d :=
    cechExact_familyDiagram (X := TopCat.of X) (K := K) hd hthin U hUo
  choose! x hx using hz
  exact ⟨{
    C := familyDiagram (TopCat.of X) K U
    D := D
    bd_bd := hbd
    mono := fun j _ S _ q => hmono j S q
    le_C := fun S _ q => hDU S q
    rank := hrank'
    exact_C := hexact
    zero_C := hzero
    cech := hcech
    z := fun S => Finsupp.single (ContinuousMap.const (StdSimplex ℝ (Fin 1)) (x S)) (1 : K)
    z_mem := fun S hS => hx S (mem_intersectingSets.1 hS).2
    aug := shatterSingularAugmentation (TopCat.of X) K
    aug_bd := fun x => DFunLike.congr_fun (shatterSingularAugmentation_boundary (TopCat.of X) K) x
    aug_z := fun S _ => shatterSingularAugmentation_single (TopCat.of X) K _ 1 }⟩

/-- **The input of the counting argument.** For a finite family of arbitrary subsets of a metrizable
space that is `d`-thin over a field `F`, with finite numbers `b_q(S)` for `|S| + q ≤ d`, there are
finite chain diagrams and an open approximation as they are needed for the counting argument, over
an extension of `F` with sufficiently many elements. -/
theorem exists_hellyData (F : Type u) [Field F] {X : Type u} [TopologicalSpace X]
    [MetrizableSpace X] {d : ℕ} (hd : 1 ≤ d) (hX : IsThin F d X) (A : Fin n → Set X)
    (hA : FiniteLowBetti F A d) :
    ∃ (K : Type u) (_ : Field K) (a : Fin n → K), Function.Injective a ∧
      Nonempty (HellyData (E := SingularChainSpace (TopCat.of X) K)
        (singularBoundary (TopCat.of X) K) d (maxIntersecting A)
        (bettiInter F A) (intersectingSets A)) := by
  have hK : Infinite (RatFunc F) := infinite_ratFunc F
  exact ⟨RatFunc F, inferInstance, fun i => Infinite.natEmbedding (RatFunc F) i.val,
    (Infinite.natEmbedding (RatFunc F)).injective.comp Fin.val_injective,
    nonempty_hellyData F (RatFunc F) hd hX A hA⟩

end TopComb.ShatterHelly
