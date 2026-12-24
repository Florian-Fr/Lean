module

public import TopComb.Examples.MatroidCircuits
public import TopComb.Examples.MatroidComplex

/-!
# Chapter 9, Section 1: complexes arising from matroids

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsections 9.1.5 and 9.1.7, pp. 134 and 137–138:
Definitions 9.11 and 9.15.

The ground set `V` is a finite type. `IsIndependenceFamily ℐ` and `IsCircuitCollection 𝒞` are the
axioms of the two definitions for families of finite subsets of `V`. Both are compared with the
matroids `M : Matroid V` of Mathlib with the ground set `M.E = V` (`definition_9_11`,
`definition_9_15`) and with each other (`definition_9_15_equiv`). The complex of the independent
sets of `M` is `matroidComplex M`; it consists of the nonempty independent sets.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

variable {V : Type*}

/-! ### Definition 9.11: independent sets -/

/-- **Definition 9.11** (p. 134). The axioms for the collection `ℐ` of the independent sets of a
matroid: `ℐ` is nonempty, every subset of a member is a member, and if `σ, τ ∈ ℐ` and `|σ| > |τ|`,
then `τ ∪ {x} ∈ ℐ` for some `x ∈ σ ∖ τ`. -/
structure IsIndependenceFamily [DecidableEq V] (ℐ : Set (Finset V)) : Prop where
  /-- The collection is nonempty. -/
  nonempty : ℐ.Nonempty
  /-- Subsets of independent sets are independent. -/
  mem_of_subset : ∀ σ ∈ ℐ, ∀ τ ⊆ σ, τ ∈ ℐ
  /-- The augmentation property. -/
  augmentation : ∀ σ ∈ ℐ, ∀ τ ∈ ℐ, τ.card < σ.card → ∃ x ∈ σ \ τ, τ ∪ {x} ∈ ℐ

variable [Finite V] [DecidableEq V]

/-- **Definition 9.11** (p. 134): the collections of the definition are the families of the
independent sets of the matroids of Mathlib with the ground set `V`, and the matroid is determined
by the collection. -/
theorem definition_9_11 (ℐ : Set (Finset V)) :
    IsIndependenceFamily ℐ ↔
      ∃! M : Matroid V, M.E = Set.univ ∧ ∀ σ : Finset V, M.Indep (σ : Set V) ↔ σ ∈ ℐ := by
  constructor
  · intro h
    have h₀ : ∅ ∈ ℐ := h.nonempty.elim fun σ hσ =>
      h.mem_of_subset σ hσ ∅ (Finset.empty_subset σ)
    have h₁ : ∀ ⦃I J : Finset V⦄, J ∈ ℐ → I ⊆ J → I ∈ ℐ := fun I J hJ hIJ =>
      h.mem_of_subset J hJ I hIJ
    have h₂ : ∀ ⦃I J : Finset V⦄, I ∈ ℐ → J ∈ ℐ → I.card < J.card →
        ∃ e ∈ J, e ∉ I ∧ insert e I ∈ ℐ := fun I J hI hJ hc => by
      obtain ⟨x, hx, hx'⟩ := h.augmentation J hJ I hI hc
      rw [Finset.mem_sdiff] at hx
      exact ⟨x, hx.1, hx.2, by rwa [Finset.insert_eq, Finset.union_comm]⟩
    let M : Matroid V := (IndepMatroid.ofFinset Set.univ (· ∈ ℐ) h₀ h₁ h₂
      fun _ _ => Set.subset_univ _).matroid
    have hM : ∀ σ : Finset V, M.Indep (σ : Set V) ↔ σ ∈ ℐ := fun σ =>
      IndepMatroid.ofFinset_indep Set.univ (· ∈ ℐ) h₀ h₁ h₂ fun _ _ => Set.subset_univ _
    refine ⟨M, ⟨rfl, hM⟩, fun N ⟨hN, hN'⟩ => Matroid.ext_indep hN fun I _ => ?_⟩
    have hI := I.toFinite.coe_toFinset
    rw [← hI, hN', hM]
  · rintro ⟨M, ⟨-, hM⟩, -⟩
    refine ⟨⟨∅, (hM ∅).1 (by simp)⟩, fun σ hσ τ hτ => (hM τ).1
      (((hM σ).2 hσ).subset (Finset.coe_subset.2 hτ)), fun σ hσ τ hτ hc => ?_⟩
    obtain ⟨x, hx, hx'⟩ := ((hM τ).2 hτ).augment ((hM σ).2 hσ)
      (by rwa [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt])
    refine ⟨x, by simpa using hx, (hM _).1 ?_⟩
    rwa [Finset.union_comm, ← Finset.insert_eq, Finset.coe_insert]

omit [Finite V] [DecidableEq V] in
/-- The text after **Definition 9.11** (p. 134): the nonempty independent sets form a simplicial
complex. Its vertices are the elements of `V` that are not loops of the matroid. -/
theorem definition_9_11_complex (M : Matroid V) :
    (∀ σ : Finset V, σ ∈ matroidComplex M ↔ σ.Nonempty ∧ M.Indep (σ : Set V)) ∧
      ∀ v : V, {v} ∈ matroidComplex M ↔ M.IsNonloop v :=
  ⟨fun _ => mem_matroidComplex, fun _ => singleton_mem_matroidComplex⟩

omit [DecidableEq V] in
/-- The text after **Definition 9.11** (p. 134): the bases are the maximal independent sets, so the
nonempty bases are the maximal simplices, and all bases have the same number of elements. -/
theorem definition_9_11_bases (M : Matroid V) :
    (∀ B : Finset V, M.IsBase B ↔ Maximal (fun σ : Finset V => M.Indep (σ : Set V)) B) ∧
    (∀ B : Finset V, B.Nonempty → (M.IsBase B ↔ Maximal (· ∈ matroidComplex M) B)) ∧
    ∀ B B' : Finset V, M.IsBase B → M.IsBase B' → B.card = B'.card := by
  have h₁ : ∀ B : Finset V, M.IsBase B ↔
      Maximal (fun σ : Finset V => M.Indep (σ : Set V)) B := by
    intro B
    rw [Matroid.isBase_iff_maximal_indep]
    refine and_congr_right fun _ => ⟨fun h σ hσ hB => ?_, fun h σ hσ hB => ?_⟩
    · exact Finset.coe_subset.1 (h hσ (Finset.coe_subset.2 hB))
    · have e := σ.toFinite.coe_toFinset
      rw [← e] at hσ hB ⊢
      exact Finset.coe_subset.2 (h hσ (Finset.coe_subset.1 hB))
  refine ⟨h₁, fun B hB => (h₁ B).trans ?_, fun B B' hB hB' => ?_⟩
  · exact ⟨fun h => ⟨⟨hB, h.1⟩, fun σ hσ => h.2 hσ.2⟩,
      fun h => ⟨h.1.2, fun σ hσ hBσ => h.2 ⟨hB.mono hBσ, hσ⟩ hBσ⟩⟩
  · have := hB.encard_eq_encard_of_isBase hB'
    rwa [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at this

omit [DecidableEq V] in
/-- The text after **Definition 9.11** (p. 134): the complex of the independent sets of a matroid of
rank `d + 1` is homotopy equivalent to a wedge of spheres of dimension `d`, one less than the rank.
The complex is also shellable. The wedge may have no spheres; then it is a point. -/
theorem definition_9_11_wedge (M : Matroid V) {d : ℕ} (hd : M.eRank = d + 1) :
    (∃ k : ℕ, Nonempty (Nerve.Poly (matroidComplex M) ≃ₕ TopCat.sphereBouquet k d)) ∧
      (matroidComplex M).IsShellable d :=
  have := M.finite_of_finite
  ⟨exists_homotopyEquiv_sphereBouquet_matroidComplex hd, isShellable_matroidComplex hd⟩

omit [Finite V] [DecidableEq V] in
/-- The case of rank `0` (p. 134), which the statement about the wedge does not include: the empty
set is the only independent set, and the complex has no nonempty simplex. -/
theorem definition_9_11_rankZero (M : Matroid V) : matroidComplex M = ⊥ ↔ M.eRank = 0 :=
  matroidComplex_eq_bot_iff

/-! ### Definition 9.15: circuits -/

/-- **Definition 9.15** (p. 138). The axioms for the collection `𝒞` of the circuits of a matroid:
the members are nonempty, no proper subset of a member is a member, and if `x ∈ C₁ ∩ C₂` for two
different members, then `(C₁ ∪ C₂) ∖ {x}` contains a member. -/
structure IsCircuitCollection (𝒞 : Set (Finset V)) : Prop where
  /-- Circuits are nonempty. -/
  nonempty : ∀ C ∈ 𝒞, C.Nonempty
  /-- No proper subset of a circuit is a circuit. -/
  notMem_of_ssubset : ∀ C ∈ 𝒞, ∀ D, D ⊂ C → D ∉ 𝒞
  /-- The elimination property. -/
  elimination : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → ∀ x ∈ C₁ ∩ C₂, ∃ C ∈ 𝒞, C ⊆ (C₁ ∪ C₂) \ {x}

omit [Finite V] in
/-- The axioms of Definition 9.15 are those of `TopComb.IsCircuitFamily` for the ground set `V`. -/
theorem isCircuitCollection_iff {𝒞 : Set (Finset V)} :
    IsCircuitCollection 𝒞 ↔ IsCircuitFamily Set.univ 𝒞 := by
  have key : ∀ (C C₁ C₂ : Finset V) (x : V),
      C ⊆ (C₁ ∪ C₂) \ {x} ↔ (C : Set V) ⊆ (C₁ ∪ C₂) \ {x} := fun C C₁ C₂ x => by
    rw [← Finset.coe_subset]
    simp
  refine ⟨fun h => ⟨fun _ _ => Set.subset_univ _, h.nonempty, h.notMem_of_ssubset, ?_⟩,
    fun h => ⟨h.nonempty, h.notMem_of_ssubset, ?_⟩⟩
  · intro C₁ h₁ C₂ h₂ hne x hx₁ hx₂
    obtain ⟨C, hC, hs⟩ := h.elimination C₁ h₁ C₂ h₂ hne x (Finset.mem_inter.2 ⟨hx₁, hx₂⟩)
    exact ⟨C, hC, (key _ _ _ _).1 hs⟩
  · intro C₁ h₁ C₂ h₂ hne x hx
    obtain ⟨C, hC, hs⟩ := h.elimination C₁ h₁ C₂ h₂ hne x (Finset.mem_inter.1 hx).1
      (Finset.mem_inter.1 hx).2
    exact ⟨C, hC, (key _ _ _ _).2 hs⟩

/-- **Definition 9.15** (p. 138): the collections of the definition are the families of the circuits
of the matroids of Mathlib with the ground set `V`, and the matroid is determined by its circuits.
-/
theorem definition_9_15 (𝒞 : Set (Finset V)) :
    IsCircuitCollection 𝒞 ↔
      ∃! M : Matroid V, M.E = Set.univ ∧ ∀ C : Finset V, M.IsCircuit (C : Set V) ↔ C ∈ 𝒞 := by
  rw [isCircuitCollection_iff]
  constructor
  · intro h
    have hM : ∀ C : Finset V, (matroidOfCircuits h).IsCircuit (C : Set V) ↔ C ∈ 𝒞 := fun C => by
      rw [isCircuit_matroidOfCircuits]
      exact ⟨fun ⟨D, hD, e⟩ => Finset.coe_injective e ▸ hD, fun hC => ⟨C, hC, rfl⟩⟩
    refine ⟨matroidOfCircuits h, ⟨matroidOfCircuits_ground h, hM⟩, fun N ⟨hN, hN'⟩ => ?_⟩
    refine Matroid.ext_isCircuit (hN.trans (matroidOfCircuits_ground h).symm) fun C _ => ?_
    have hC := C.toFinite.coe_toFinset
    rw [← hC, hN', hM]
  · rintro ⟨M, ⟨hE, hM⟩, -⟩
    have := M.finite_of_finite
    have h := isCircuitFamily_setOf_isCircuit M
    rwa [hE, show {C : Finset V | M.IsCircuit C} = 𝒞 from Set.ext hM] at h

omit [Finite V] [DecidableEq V] in
/-- The circuits of a matroid with the ground set `V` are the minimal sets that are not independent.
-/
theorem isCircuit_iff_minimal_notIndep {M : Matroid V} (hE : M.E = Set.univ) {C : Finset V} :
    M.IsCircuit (C : Set V) ↔ Minimal (fun σ : Finset V => ¬ M.Indep (σ : Set V)) C := by
  have hdep : ∀ X : Set V, M.Dep X ↔ ¬ M.Indep X := fun X =>
    ⟨fun h => h.not_indep, fun h => ⟨h, hE ▸ Set.subset_univ X⟩⟩
  rw [Matroid.isCircuit_def]
  refine ⟨fun h => ⟨(hdep _).1 h.1, fun σ hσ hC => ?_⟩,
    fun h => ⟨(hdep _).2 h.1, fun X hX hXC => ?_⟩⟩
  · exact Finset.coe_subset.1 (h.2 ((hdep _).2 hσ) (Finset.coe_subset.2 hC))
  · obtain ⟨σ, rfl⟩ := (C.finite_toSet.subset hXC).exists_finset_coe
    exact Finset.coe_subset.2 (h.2 ((hdep _).1 hX) (Finset.coe_subset.1 hXC))

/-- **Definition 9.15** (p. 138): the two definitions of a matroid agree. The collections of
independent sets correspond to the collections of circuits: the circuits are the minimal sets that
are not independent, that is, the minimal nonsimplices, and a set is independent if and only if it
contains no circuit. -/
theorem definition_9_15_equiv :
    ∃ e : {ℐ : Set (Finset V) // IsIndependenceFamily ℐ} ≃
        {𝒞 : Set (Finset V) // IsCircuitCollection 𝒞},
      ∀ ℐ, (∀ C, C ∈ (e ℐ).1 ↔ Minimal (· ∉ ℐ.1) C) ∧
        ∀ σ, σ ∈ ℐ.1 ↔ ∀ C ∈ (e ℐ).1, ¬ C ⊆ σ := by
  -- a set is in `ℐ` if and only if it contains no minimal set outside `ℐ`
  have hmem : ∀ (ℐ : Set (Finset V)), IsIndependenceFamily ℐ → ∀ σ, σ ∈ ℐ ↔
      ∀ C ∈ {C | Minimal (· ∉ ℐ) C}, ¬ C ⊆ σ := by
    intro ℐ h σ
    refine ⟨fun hσ C hC hs => hC.1 (h.mem_of_subset σ hσ C hs), fun hσ => ?_⟩
    by_contra hc
    obtain ⟨C, hC, hC'⟩ := exists_minimal_le_of_wellFoundedLT (· ∉ ℐ) σ hc
    exact hσ C hC' hC
  have hc : ∀ ℐ : Set (Finset V), IsIndependenceFamily ℐ →
      IsCircuitCollection {C | Minimal (· ∉ ℐ) C} := by
    intro ℐ h
    obtain ⟨M, ⟨hE, hM⟩, -⟩ := (definition_9_11 ℐ).1 h
    have := M.finite_of_finite
    have h' := isCircuitFamily_setOf_isCircuit M
    rw [hE, ← isCircuitCollection_iff] at h'
    convert h' using 1
    ext C
    simp only [Set.mem_ofPred_eq, isCircuit_iff_minimal_notIndep hE, hM]
  have hi : ∀ 𝒞 : Set (Finset V), IsCircuitCollection 𝒞 →
      IsIndependenceFamily {σ | ∀ C ∈ 𝒞, ¬ C ⊆ σ} ∧
        {C | Minimal (· ∉ {σ | ∀ C ∈ 𝒞, ¬ C ⊆ σ}) C} = 𝒞 := by
    intro 𝒞 h
    have h' := isCircuitCollection_iff.1 h
    have hM : ∀ σ : Finset V, (matroidOfCircuits h').Indep (σ : Set V) ↔
        σ ∈ {σ | ∀ C ∈ 𝒞, ¬ C ⊆ σ} := fun σ =>
      (indep_matroidOfCircuits h').trans (and_iff_right (Set.subset_univ _))
    have hE := matroidOfCircuits_ground h'
    refine ⟨(definition_9_11 _).2 ⟨_, ⟨hE, hM⟩, fun N ⟨hN, hN'⟩ => Matroid.ext_indep
      (hN.trans hE.symm) fun I _ => ?_⟩, ?_⟩
    · rw [← I.toFinite.coe_toFinset, hN', hM]
    · ext C
      simp only [← hM]
      change Minimal (fun σ : Finset V => ¬ (matroidOfCircuits h').Indep (σ : Set V)) C ↔ _
      rw [← isCircuit_iff_minimal_notIndep hE, isCircuit_matroidOfCircuits]
      exact ⟨fun ⟨D, hD, e⟩ => Finset.coe_injective e ▸ hD, fun hC => ⟨C, hC, rfl⟩⟩
  exact ⟨⟨fun ℐ => ⟨_, hc ℐ.1 ℐ.2⟩, fun 𝒞 => ⟨_, (hi 𝒞.1 𝒞.2).1⟩,
    fun ℐ => Subtype.ext (Set.ext fun σ => (hmem ℐ.1 ℐ.2 σ).symm),
    fun 𝒞 => Subtype.ext (hi 𝒞.1 𝒞.2).2⟩, fun ℐ => ⟨fun _ => Iff.rfl, hmem ℐ.1 ℐ.2⟩⟩

omit [Finite V] [DecidableEq V] in
/-- The text before **Definition 9.15** (p. 137): the circuits of a matroid are the minimal
nonsimplices of the complex of its independent sets. -/
theorem definition_9_15_minimalNonsimplices (M : Matroid V) (hE : M.E = Set.univ) (C : Finset V) :
    M.IsCircuit (C : Set V) ↔ (matroidComplex M).IsMinimalNonFace C :=
  (isMinimalNonFace_matroidComplex_iff (hE ▸ Set.subset_univ _)).symm

end CombinatorialAlgebraicTopology
