module

public import TopComb.Homotopy.RelativeExtension
public import TopComb.StarClusters.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# The strong category of independence complexes and the chromatic number

The strong Lusternik–Schnirelmann category `TopComb.strongCategory X` of a space `X` is the least
number `n` such that some CW complex that is homotopy equivalent to `X` is covered by `n + 1`
contractible subcomplexes. It is `⊤` if there is no such number, for example for the empty space.
It is `0` if and only if `X` is contractible (`TopComb.strongCategory_eq_zero_iff`).

The results are due to J. A. Barmak:

* `TopComb.strongCategory_indepComplex_le_chromaticNumber_neighborSet`: the strong category of the
  independence complex of a graph is at most the chromatic number of the subgraph that is induced on
  the set of neighbors of any vertex;
* `TopComb.strongCategory_indepComplex_add_one_le_chromaticNumber`: the chromatic number of a finite
  nonempty graph is at least the strong category of its independence complex plus one.

In both cases the color classes are simplices of the independence complex, and the contractible
subcomplexes are their star clusters and, in the first case, the star of the vertex.

## References

* J. A. Barmak, *Star clusters in independence complexes of graphs*, arXiv:1007.0418, Section 6.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex TopComb.Nerve Topology
open scoped ContinuousMap

namespace TopComb

universe u

/-! ### The strong category -/

/-- The space `X` is homotopy equivalent to a CW complex that is the union of `n` contractible
subcomplexes. -/
def HasContractibleCover (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CWComplex (Set.univ : Set Y))
    (S : Fin n → CWComplex.Subcomplex (Set.univ : Set Y)), Nonempty (X ≃ₕ Y) ∧
      (∀ i, ContractibleSpace (S i : Set Y)) ∧ ⋃ i, (S i : Set Y) = Set.univ

/-- The strong Lusternik–Schnirelmann category: the least `n` such that `X` is homotopy equivalent
to a CW complex that is covered by `n + 1` contractible subcomplexes. -/
def strongCategory (X : Type u) [TopologicalSpace X] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : HasContractibleCover X (n + 1)), (n : ℕ∞)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem strongCategory_le {n : ℕ} (h : HasContractibleCover X (n + 1)) : strongCategory X ≤ n :=
  iInf₂_le n h

theorem HasContractibleCover.of_homotopyEquiv (e : X ≃ₕ Y) {n : ℕ}
    (h : HasContractibleCover X n) : HasContractibleCover Y n :=
  have ⟨Z, h₁, h₂, h₃, S, ⟨f⟩, h₄⟩ := h
  ⟨Z, h₁, h₂, h₃, S, ⟨e.symm.trans f⟩, h₄⟩

/-- The strong category is invariant under homotopy equivalences. -/
theorem strongCategory_congr (e : X ≃ₕ Y) : strongCategory X = strongCategory Y :=
  iInf_congr fun _ => iInf_congr_Prop ⟨.of_homotopyEquiv e, .of_homotopyEquiv e.symm⟩ fun _ => rfl

/-- The infimum in the definition is attained. -/
theorem strongCategory_eq_natCast {n : ℕ} (h : strongCategory X = n) :
    HasContractibleCover X (n + 1) := by
  by_contra hcon
  have h' : ((n + 1 : ℕ) : ℕ∞) ≤ strongCategory X := le_iInf₂ fun k hk => by
    have h₁ : (n : ℕ∞) ≤ k := h ▸ strongCategory_le hk
    have h₂ : n ≤ k := by exact_mod_cast h₁
    have h₃ : n ≠ k := fun h => hcon (h ▸ hk)
    exact_mod_cast (by omega : n + 1 ≤ k)
  rw [h] at h'
  have : n + 1 ≤ n := by exact_mod_cast h'
  omega

/-- If the simplicial complex `P` is the union of the contractible subcomplexes `S 0, …, S n`, then
its strong category is at most `n`. -/
theorem strongCategory_poly_le {ι : Type u} {P : PreAbstractSimplicialComplex ι}
    (hP : ∀ v, {v} ∈ P) {n : ℕ} (S : Fin (n + 1) → PreAbstractSimplicialComplex ι)
    (hS : ∀ i, S i ≤ P ∧ ContractibleSpace (Poly (S i))) (hcov : ∀ σ ∈ P, ∃ i, σ ∈ S i) :
    strongCategory (Poly P) ≤ n := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let K : AbstractSimplicialComplex ι := ⟨P, fun v => hP v⟩
  let _ : CWComplex (Set.univ : Set K.Realization) :=
    AbstractSimplicialComplex.realizationCWComplex K
  refine strongCategory_le ⟨K.Realization, inferInstance, inferInstance, inferInstance,
    fun i => HomotopyExtension.supportSubcomplex K (S i), ⟨?_⟩, fun i => ?_, ?_⟩
  · exact ((Nerve.polyHomeomorph P (K := K) le_rfl).trans ((Homeomorph.setCongr
      (poly_self K)).trans (Homeomorph.Set.univ _))).toHomotopyEquiv
  · have := (hS i).2
    rw [HomotopyExtension.coe_supportSubcomplex]
    exact (Nerve.polyHomeomorph (S i) (K := K) (hS i).1).toHomotopyEquiv.contractibleSpace_iff.mp
      this
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
    obtain ⟨i, hi⟩ := hcov _ (AbstractSimplicialComplex.support_mem K x)
    refine ⟨i, ?_⟩
    rw [HomotopyExtension.coe_supportSubcomplex]
    exact hi

/-- The strong category is `0` if and only if the space is contractible. -/
theorem strongCategory_eq_zero_iff : strongCategory X = 0 ↔ ContractibleSpace X := by
  constructor
  · intro h
    obtain ⟨Y, _, _, _, S, ⟨e⟩, hS, hcov⟩ := strongCategory_eq_natCast (n := 0) (by simpa using h)
    have h₀ : (S 0 : Set Y) = Set.univ := Set.eq_univ_of_forall fun y => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ y)
      rwa [Fin.fin_one_eq_zero i] at hi
    have h₁ := hS 0
    rw [h₀] at h₁
    exact e.contractibleSpace_iff.mpr
      ((Homeomorph.Set.univ Y).toHomotopyEquiv.contractibleSpace_iff.mp h₁)
  · intro h
    have hc : ContractibleSpace (Poly (⊤ : PreAbstractSimplicialComplex PUnit.{u + 1})) :=
      contractibleSpace_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _) (v := PUnit.unit)
        ⟨singleton_nonempty _, fun _ _ => insert_nonempty _ _⟩
    have h' := strongCategory_poly_le (P := (⊤ : PreAbstractSimplicialComplex PUnit.{u + 1}))
      (fun v => singleton_nonempty v) (n := 0) (fun _ => ⊤) (fun _ => ⟨le_rfl, hc⟩)
      fun _ hσ => ⟨0, hσ⟩
    rw [strongCategory_congr (ContractibleSpace.hequiv X
      (Poly (⊤ : PreAbstractSimplicialComplex PUnit.{u + 1}))).some]
    simpa using h'

/-! ### Independence complexes -/

variable {V : Type u} {G : SimpleGraph V}

/-- **Theorem 6.2 of arXiv:1007.0418** (J. A. Barmak). For every vertex `v` with finitely many
neighbors, the strong category of the independence complex is at most the chromatic number of the
subgraph that is induced on the set of neighbors of `v`. -/
theorem strongCategory_indepComplex_le_chromaticNumber_neighborSet (v : V)
    [Finite (G.neighborSet v)] :
    strongCategory (Poly (indepComplex G.Adj)) ≤
      (G.induce (G.neighborSet v)).chromaticNumber := by
  classical
  have := Fintype.ofFinite (G.neighborSet v)
  refine le_iInf₂ fun n hn => ?_
  obtain ⟨C⟩ := hn
  set I := indepComplex G.Adj with hI
  let σ : Fin n → Finset V := fun i =>
    (univ.filter fun w => C w = i).map (Function.Embedding.subtype _)
  have hmem : ∀ i w, w ∈ σ i ↔ ∃ h : G.Adj v w, C ⟨w, h⟩ = i := fun i w => by simp [σ]
  have hσ : ∀ i, (σ i).Nonempty → σ i ∈ I := fun i hne => ⟨hne, fun a ha b hb hab => by
    obtain ⟨h₁, h₂⟩ := (hmem i a).mp ha
    obtain ⟨h₃, h₄⟩ := (hmem i b).mp hb
    exact C.valid (v := ⟨a, h₁⟩) (w := ⟨b, h₃⟩) hab (h₂.trans h₄.symm)⟩
  have hv : ContractibleSpace (Poly (starCluster I {v})) :=
    contractibleSpace_starCluster (isFlag_indepComplex _) ⟨singleton_nonempty v, by simp⟩
  refine strongCategory_poly_le (fun w => singleton_mem_indepComplex.mpr G.irrefl)
    (Fin.cons (starCluster I {v}) fun i =>
      if (σ i).Nonempty then starCluster I (σ i) else starCluster I {v}) (fun i => ?_)
    fun τ hτ => ?_
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨starCluster_le _, hv⟩
    · rw [Fin.cons_succ]
      by_cases h : (σ i).Nonempty
      · rw [ite_eq_left h]
        exact ⟨starCluster_le _, contractibleSpace_starCluster (isFlag_indepComplex _) (hσ i h)⟩
      · rw [ite_eq_right h]
        exact ⟨starCluster_le _, hv⟩
  · by_cases h : ∃ w ∈ τ, G.Adj v w
    · obtain ⟨w, hw, hvw⟩ := h
      have hw' : w ∈ σ (C ⟨w, hvw⟩) := (hmem _ w).mpr ⟨hvw, rfl⟩
      refine ⟨(C ⟨w, hvw⟩).succ, ?_⟩
      rw [Fin.cons_succ, ite_eq_left ⟨w, hw'⟩]
      exact mem_starCluster_iff.mpr ⟨hτ.1, w, hw', by rwa [insert_eq_of_mem hw]⟩
    · push Not at h
      exact ⟨0, mem_starCluster_iff.mpr ⟨hτ.1, v, mem_singleton_self v,
        (insert_mem_indepComplex_iff hτ.1).mpr ⟨hτ, h⟩⟩⟩

/-- **Corollary 6.3 of arXiv:1007.0418** (J. A. Barmak). The chromatic number of a finite graph with
at least one vertex is at least the strong category of its independence complex plus one. -/
theorem strongCategory_indepComplex_add_one_le_chromaticNumber [Finite V] [Nonempty V] :
    strongCategory (Poly (indepComplex G.Adj)) + 1 ≤ G.chromaticNumber := by
  classical
  have := Fintype.ofFinite V
  refine le_iInf₂ fun n hn => ?_
  obtain ⟨C⟩ := hn
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (C v₀).2; omega⟩
  set I := indepComplex G.Adj with hI
  let σ : Fin (m + 1) → Finset V := fun i => {w | C w = i}
  have hσ : ∀ i, (σ i).Nonempty → ContractibleSpace (Poly (starCluster I (σ i))) := fun i hne =>
    contractibleSpace_starCluster (isFlag_indepComplex _) ⟨hne, fun a ha b hb hab =>
      C.valid hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)⟩
  have h := strongCategory_poly_le (P := I) (fun w => singleton_mem_indepComplex.mpr G.irrefl)
    (fun i => if (σ i).Nonempty then starCluster I (σ i) else starCluster I (σ (C v₀)))
    (fun i => ?_) fun τ hτ => ?_
  · exact_mod_cast add_le_add_left h 1
  · by_cases h : (σ i).Nonempty
    · rw [ite_eq_left h]
      exact ⟨starCluster_le _, hσ i h⟩
    · rw [ite_eq_right h]
      exact ⟨starCluster_le _, hσ _ ⟨v₀, by simp [σ]⟩⟩
  · obtain ⟨w, hw⟩ := hτ.1
    have hw' : w ∈ σ (C w) := by simp [σ]
    refine ⟨C w, ?_⟩
    rw [ite_eq_left ⟨w, hw'⟩]
    exact mem_starCluster_iff.mpr ⟨hτ.1, w, hw', by rwa [insert_eq_of_mem hw]⟩

end TopComb
