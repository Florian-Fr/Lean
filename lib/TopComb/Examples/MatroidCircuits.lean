module

public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import TopComb.Examples.MatroidComplex

/-!
# Matroids from circuits

A family `𝒞` of nonempty finite subsets of a set `E` is the family of circuits of a matroid if no
member of `𝒞` contains another one, and if for two different members `C₁` and `C₂` and a common
element `x` there is a member of `𝒞` that is contained in `(C₁ ∪ C₂) ∖ {x}`.

* `TopComb.IsCircuitFamily E 𝒞`: these axioms.
* `TopComb.matroidOfCircuits`: **the matroid of a circuit family.** A finite set is independent if
  it is contained in `E` and contains no member of `𝒞`. Its circuits are the members of `𝒞`
  (`TopComb.isCircuit_matroidOfCircuits`).
* `TopComb.matroidEquivCircuitFamily`: the finitary matroids with ground set `E` correspond to the
  circuit families in `E`.
* `TopComb.isMinimalNonFace_matroidComplex_iff`: the circuits of a matroid are the minimal nonempty
  sets that are not simplices of the complex of its independent sets.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Definition 9.15, p. 138.
* J. Oxley, *Matroid theory*, 2nd edition, Oxford University Press, 2011, Theorem 1.1.4.
-/

@[expose] public section

open Matroid

namespace TopComb

variable {α : Type*} {E : Set α} {𝒞 : Set (Finset α)}

/-- **The circuit axioms** for a family `𝒞` of finite subsets of `E`: the members are nonempty, none
is a proper subset of another one, and if `x` is a common element of two different members `C₁` and
`C₂`, then `(C₁ ∪ C₂) ∖ {x}` contains a member. -/
structure IsCircuitFamily (E : Set α) (𝒞 : Set (Finset α)) : Prop where
  /-- The members are subsets of `E`. -/
  subset_ground : ∀ C ∈ 𝒞, (C : Set α) ⊆ E
  /-- The members are nonempty. -/
  nonempty : ∀ C ∈ 𝒞, C.Nonempty
  /-- No proper subset of a member is a member. -/
  notMem_of_ssubset : ∀ C ∈ 𝒞, ∀ D, D ⊂ C → D ∉ 𝒞
  /-- The elimination axiom. -/
  elimination : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → ∀ x ∈ C₁, x ∈ C₂ →
    ∃ C ∈ 𝒞, (C : Set α) ⊆ (C₁ ∪ C₂) \ {x}

namespace IsCircuitFamily

/-- **The augmentation property** (J. Oxley, *Matroid theory*, Theorem 1.1.4): if `I` and `J`
contain no circuit and `J` has more elements than `I`, there is an element of `J ∖ I` whose addition
to `I` gives no circuit. -/
theorem exists_insert [DecidableEq α] (h : IsCircuitFamily E 𝒞) {I J : Finset α}
    (hI : ∀ C ∈ 𝒞, ¬ C ⊆ I) (hJ : ∀ C ∈ 𝒞, ¬ C ⊆ J) (hcard : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ ∀ C ∈ 𝒞, ¬ C ⊆ insert e I := by
  classical
  by_contra! hcon
  -- the sets without circuits in `I ∪ J` with more elements than `I`
  let S : Finset (Finset α) := {K ∈ (I ∪ J).powerset | (∀ C ∈ 𝒞, ¬ C ⊆ K) ∧ I.card < K.card}
  have hS : S.Nonempty := ⟨J, Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 Finset.subset_union_right, hJ, hcard⟩⟩
  obtain ⟨K, hK, hmin⟩ := S.exists_min_image (fun K => (I \ K).card) hS
  obtain ⟨hKs, hK𝒞, hKc⟩ := Finset.mem_filter.1 hK
  rw [Finset.mem_powerset] at hKs
  -- `I` is not contained in `K`
  obtain ⟨e, heI, heK⟩ : ∃ e ∈ I, e ∉ K := by
    by_contra! hsub
    obtain ⟨x, hx, hxI⟩ := Finset.exists_mem_notMem_of_card_lt_card hKc
    obtain ⟨C, hC, hCs⟩ := hcon x ((Finset.mem_union.1 (hKs hx)).resolve_left hxI) hxI
    exact hK𝒞 C hC (hCs.trans (Finset.insert_subset hx hsub))
  -- the circuit that is obtained by exchanging `f` and `e`
  have key : ∀ f ∈ K, f ∉ I → ∃ C ∈ 𝒞, C ⊆ insert e K ∧ f ∉ C ∧ e ∈ C := by
    intro f hf hfI
    have hef : e ≠ f := fun h => heK (h ▸ hf)
    have hnot : insert e (K.erase f) ∉ S := fun hmem => by
      refine (hmin _ hmem).not_gt (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2
        ⟨e, Finset.mem_sdiff.2 ⟨heI, heK⟩, fun h => (Finset.mem_sdiff.1 h).2
          (Finset.mem_insert_self _ _)⟩))
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hx
      exact Finset.mem_sdiff.2 ⟨hx.1, fun hxK => hx.2 (Or.inr ⟨fun h => hfI (h ▸ hx.1), hxK⟩)⟩
    have hsub : insert e (K.erase f) ⊆ I ∪ J := Finset.insert_subset
      (Finset.mem_union_left _ heI) ((Finset.erase_subset _ _).trans hKs)
    have hc : (insert e (K.erase f)).card = K.card := by
      rw [Finset.card_insert_of_notMem fun h => heK (Finset.mem_of_mem_erase h),
        Finset.card_erase_add_one hf]
    have : ∃ C ∈ 𝒞, C ⊆ insert e (K.erase f) := by
      by_contra! hno
      exact hnot (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hno, hc ▸ hKc⟩)
    obtain ⟨C, hC, hCs⟩ := this
    refine ⟨C, hC, hCs.trans (Finset.insert_subset_insert _ (Finset.erase_subset _ _)),
      fun h => ?_, ?_⟩
    · rcases Finset.mem_insert.1 (hCs h) with h | h
      exacts [hef h.symm, Finset.notMem_erase _ _ h]
    · by_contra he
      exact hK𝒞 C hC fun x hx => (Finset.mem_erase.1
        ((Finset.mem_insert.1 (hCs hx)).resolve_left fun h => he (h ▸ hx))).2
  obtain ⟨f, hf, hfI⟩ := Finset.exists_mem_notMem_of_card_lt_card hKc
  obtain ⟨C, hC, hCs, hfC, heC⟩ := key f hf hfI
  -- `C` has an element `g` in `K ∖ I`
  obtain ⟨g, hgC, hgI⟩ : ∃ g ∈ C, g ∉ I := by
    by_contra! hsub
    exact hI C hC hsub
  have hgK : g ∈ K := (Finset.mem_insert.1 (hCs hgC)).resolve_left fun h => hgI (h ▸ heI)
  obtain ⟨D, hD, hDs, hgD, heD⟩ := key g hgK hgI
  obtain ⟨F, hF, hFs⟩ := h.elimination C hC D hD (fun h => hgD (h ▸ hgC)) e heC heD
  refine hK𝒞 F hF fun x hx => ?_
  obtain ⟨hx, hxe⟩ := hFs (Finset.mem_coe.2 hx)
  exact (Finset.mem_insert.1 (hx.elim (fun h => hCs h) fun h => hDs h)).resolve_left hxe

end IsCircuitFamily

open Classical in
/-- **The matroid of a circuit family**: a finite set is independent if it is contained in `E` and
contains no member of `𝒞`. -/
noncomputable def matroidOfCircuits (h : IsCircuitFamily E 𝒞) : Matroid α :=
  (IndepMatroid.ofFinset E (fun I => (I : Set α) ⊆ E ∧ ∀ C ∈ 𝒞, ¬ C ⊆ I)
    ⟨by simp, fun C hC h' => (h.nonempty C hC).ne_empty (Finset.subset_empty.1 h')⟩
    (fun _ _ hJ hIJ => ⟨(Finset.coe_subset.2 hIJ).trans hJ.1, fun C hC h' =>
      hJ.2 C hC (h'.trans hIJ)⟩)
    (fun _ _ hI hJ hcard => by
      obtain ⟨e, heJ, heI, he⟩ := h.exists_insert hI.2 hJ.2 hcard
      refine ⟨e, heJ, heI, ?_, he⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset (hJ.1 heJ) hI.1)
    fun _ hI => hI.1).matroid

@[simp] theorem matroidOfCircuits_ground (h : IsCircuitFamily E 𝒞) :
    (matroidOfCircuits h).E = E := rfl

/-- The independent finite sets of the matroid of a circuit family. -/
theorem indep_matroidOfCircuits (h : IsCircuitFamily E 𝒞) {I : Finset α} :
    (matroidOfCircuits h).Indep I ↔ (I : Set α) ⊆ E ∧ ∀ C ∈ 𝒞, ¬ C ⊆ I := by
  classical
  rw [matroidOfCircuits, IndepMatroid.matroid_indep_iff, IndepMatroid.ofFinset_indep]

/-- The independent sets of the matroid of a circuit family. -/
theorem indep_matroidOfCircuits' (h : IsCircuitFamily E 𝒞) {I : Set α} :
    (matroidOfCircuits h).Indep I ↔ I ⊆ E ∧ ∀ C ∈ 𝒞, ¬ (C : Set α) ⊆ I := by
  classical
  rw [matroidOfCircuits, IndepMatroid.matroid_indep_iff, IndepMatroid.ofFinset_indep']
  refine ⟨fun h' => ⟨fun x hx => ?_, fun C hC hCI => ?_⟩,
    fun h' J hJ => ⟨hJ.trans h'.1, fun C hC hCJ => h'.2 C hC ((Finset.coe_subset.2 hCJ).trans hJ)⟩⟩
  · exact (h' {x} (by simpa using hx)).1 (by simp)
  · exact (h' C hCI).2 C hC subset_rfl

/-- **The circuits of the matroid of a circuit family are the members of the family.** -/
theorem isCircuit_matroidOfCircuits (h : IsCircuitFamily E 𝒞) {C : Set α} :
    (matroidOfCircuits h).IsCircuit C ↔ ∃ D ∈ 𝒞, (D : Set α) = C := by
  have hdep : ∀ D ∈ 𝒞, (matroidOfCircuits h).Dep D := fun D hD =>
    ⟨fun hi => ((indep_matroidOfCircuits' h).1 hi).2 D hD subset_rfl, h.subset_ground D hD⟩
  constructor
  · intro hC
    have hni := hC.not_indep
    rw [indep_matroidOfCircuits', not_and] at hni
    have := hni hC.subset_ground
    push Not at this
    obtain ⟨D, hD, hDC⟩ := this
    exact ⟨D, hD, hC.eq_of_dep_subset (hdep D hD) hDC⟩
  · rintro ⟨D, hD, rfl⟩
    refine isCircuit_iff_forall_ssubset.2 ⟨hdep D hD, fun I hI => ?_⟩
    refine (indep_matroidOfCircuits' h).2 ⟨hI.subset.trans (h.subset_ground D hD),
      fun C hC hCI => ?_⟩
    exact h.notMem_of_ssubset D hD C (Finset.coe_ssubset.1 (hCI.trans_ssubset hI)) hC

/-- The matroid of a circuit family is finitary. -/
instance finitary_matroidOfCircuits (h : IsCircuitFamily E 𝒞) : (matroidOfCircuits h).Finitary :=
  finitary_iff_forall_isCircuit_finite.2 fun _ hC => by
    obtain ⟨D, -, rfl⟩ := (isCircuit_matroidOfCircuits h).1 hC
    exact D.finite_toSet

/-- The circuits of a finitary matroid satisfy the circuit axioms. -/
theorem isCircuitFamily_setOf_isCircuit (M : Matroid α) [M.Finitary] :
    IsCircuitFamily M.E {C : Finset α | M.IsCircuit C} where
  subset_ground _ hC := hC.subset_ground
  nonempty _ hC := Finset.coe_nonempty.1 hC.nonempty
  notMem_of_ssubset _ hC _ hDC hD :=
    IsCircuit.not_ssubset hC hD (Finset.coe_ssubset.2 hDC)
  elimination C₁ h₁ C₂ h₂ hne x _ _ := by
    obtain ⟨C, hCs, hC⟩ := IsCircuit.elimination h₁ h₂ (Finset.coe_injective.ne hne) x
    exact ⟨hC.finite.toFinset, by simpa using hC, by simpa using hCs⟩

/-- **Finitary matroids and circuit families.** The finitary matroids with ground set `E`
correspond to the families of finite subsets of `E` that satisfy the circuit axioms. -/
noncomputable def matroidEquivCircuitFamily (E : Set α) :
    {M : Matroid α // M.E = E ∧ M.Finitary} ≃ {𝒞 : Set (Finset α) // IsCircuitFamily E 𝒞} where
  toFun M := ⟨{C | M.1.IsCircuit C}, by
    have := M.2.2
    have h := isCircuitFamily_setOf_isCircuit M.1
    rwa [M.2.1] at h⟩
  invFun 𝒞 := ⟨matroidOfCircuits 𝒞.2, rfl, inferInstance⟩
  left_inv M := by
    obtain ⟨M, rfl, hM⟩ := M
    refine Subtype.ext (ext_indep rfl fun I hI => ?_)
    change I ⊆ M.E at hI
    rw [indep_matroidOfCircuits', ← not_dep_iff hI, dep_iff_superset_isCircuit']
    constructor
    · rintro ⟨-, h⟩ ⟨⟨C, hCI, hC⟩, -⟩
      exact h hC.finite.toFinset (by simpa using hC) (by simpa using hCI)
    · exact fun h => ⟨hI, fun C hC hCI => h ⟨⟨C, hCI, hC⟩, hI⟩⟩
  right_inv 𝒞 := by
    refine Subtype.ext (Set.ext fun C => ?_)
    refine (isCircuit_matroidOfCircuits 𝒞.2).trans ⟨?_, fun h => ⟨C, h, rfl⟩⟩
    rintro ⟨D, hD, h⟩
    obtain rfl := Finset.coe_injective h
    exact hD

theorem mem_matroidEquivCircuitFamily {M : {M : Matroid α // M.E = E ∧ M.Finitary}} {C : Finset α} :
    C ∈ (matroidEquivCircuitFamily E M).1 ↔ M.1.IsCircuit C := Iff.rfl

/-- **Circuits are the minimal nonsimplices.** For a subset `S` of the ground set of a matroid, `S`
is a circuit if and only if `S` is a minimal nonempty set that is not a simplex of the complex of
the independent sets. A circuit with one element is a loop, which is not a vertex. -/
theorem isMinimalNonFace_matroidComplex_iff {M : Matroid α} {S : Finset α}
    (hS : (S : Set α) ⊆ M.E) :
    (matroidComplex M).IsMinimalNonFace S ↔ M.IsCircuit S := by
  rw [PreAbstractSimplicialComplex.isMinimalNonFace_iff, isCircuit_iff_forall_ssubset]
  constructor
  · rintro ⟨hne, hmem, hmin⟩
    refine ⟨⟨fun h => hmem ⟨hne, h⟩, hS⟩, fun I hI => ?_⟩
    lift I to Finset α using S.finite_toSet.subset hI.subset
    rcases I.eq_empty_or_nonempty with rfl | hI0
    · simp
    · exact (hmin hI0 (Finset.coe_ssubset.1 hI)).2
  · rintro ⟨hdep, hmin⟩
    refine ⟨Finset.coe_nonempty.1 hdep.nonempty, fun h => hdep.not_indep h.2, fun T hT hTS =>
      ⟨hT, hmin (Finset.coe_ssubset.2 hTS)⟩⟩

end TopComb
