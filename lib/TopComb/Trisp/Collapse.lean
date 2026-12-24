module

public import TopComb.AcyclicCat.Nerve
public import TopComb.Hom.FoldCells
public import TopComb.Morse.CollapseSequence
public import TopComb.Nerve.CellCollapse
public import TopComb.Shelling.Realization

/-!
# Collapses of regular trisps

The cells of a regular trisp `X` are its nondegenerate simplices. They form the poset `X.N`, and the
subcomplexes of `X` are the lower sets of this poset. An elementary collapse of a subcomplex removes
a free pair of cells `τ ⋖ σ`: every cell above `τ` is equal to `τ` or to `σ`
(`TopComb.ElementaryCellCollapse`).

* `TopComb.reflTransGen_elementaryCellCollapse_iff`: a finite poset of cells collapses to a lower
  set `L` by elementary collapses if and only if there is an acyclic matching with the set `L` of
  critical elements.
* `TopComb.IsCollapsibleTrisp X`: a sequence of elementary collapses leads from `X` to a vertex.
* `TopComb.isCollapsibleTrisp_iff_exists_isAcyclic`: a finite regular trisp is collapsible if and
  only if there is an acyclic matching on its cells with one critical cell, which is a vertex.
* `TopComb.isCollapsibleTrisp_iff_isCollapsible`: this is the case if and only if the realization is
  a collapsible CW complex (`TopComb.CellPoset.IsCollapsible`).
* `TopComb.IsCollapsibleTrisp.contractibleSpace`: the realization is then contractible.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 6.13, p. 94, and
  Theorem 11.13, p. 189.
-/

@[expose] public section

open Set Relation Topology Topology.RelCWComplex CategoryTheory SSet
open scoped Simplicial ContinuousMap

namespace TopComb

universe u

/-! ### Elementary collapses in a poset of cells -/

section Poset

variable {P : Type u} [PartialOrder P]

/-- **From acyclic matchings to elementary collapses.** Let `L ⊆ K` be invariant sets of an acyclic
matching such that `L` is a lower set and contains the critical elements of `K`. If `K ∖ L` is
finite, elementary collapses lead from `K` to `L`. -/
theorem PosetMatching.IsAcyclic.reflTransGen_elementaryCellCollapse {M : PosetMatching P}
    (hM : M.IsAcyclic) {K L : Set P} (hK : M.IsInvariant K) (hL : M.IsInvariant L)
    (hLK : L ⊆ K) (hlow : IsLowerSet L) (hcrit : K ∩ M.critical ⊆ L) (hfin : (K \ L).Finite) :
    ReflTransGen ElementaryCellCollapse K L := by
  induction hn : (K \ L).ncard using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    rcases (K \ L).eq_empty_or_nonempty with he | hne
    · obtain rfl : K = L := (sdiff_eq_empty.mp he).antisymm hLK
      exact .refl
    obtain ⟨a, ha, haK, hbK, hfree⟩ := hM.exists_freePair hK hL hlow hcrit hfin hne
    have hsub : (K \ {a, M.up a}) \ L ⊂ K \ L :=
      ⟨fun x hx => ⟨hx.1.1, hx.2⟩, fun h => (h haK).1.2 (Or.inl rfl)⟩
    refine .head ⟨a, M.up a, M.covBy_up ha, ⟨haK.1, hbK.1, lt_up ha, fun c hc hac => ?_⟩, rfl⟩
      (ih _ (hn ▸ ncard_lt_ncard hsub hfin) (hK.diff_pair ha) (fun x hx => ⟨hLK hx, ?_⟩)
        ((inter_subset_inter_left _ sdiff_subset).trans hcrit) (hfin.subset hsub.subset) rfl)
    · rcases hfree c hc hac with rfl | rfl
      exacts [(lt_up ha).le, le_rfl]
    · rintro (rfl | rfl)
      exacts [haK.2 hx, hbK.2 hx]

/-- **Elementary collapses and acyclic matchings.** The set of all elements of a finite poset
collapses to a lower set `L` by elementary collapses if and only if there is an acyclic matching
whose critical elements are the elements of `L`. -/
theorem reflTransGen_elementaryCellCollapse_iff [Finite P] {L : Set P} (hL : IsLowerSet L) :
    ReflTransGen ElementaryCellCollapse univ L ↔
      ∃ M : PosetMatching P, M.IsAcyclic ∧ M.critical = L := by
  constructor
  · intro h
    obtain ⟨n, E, h₀, hn, hE⟩ := CellPoset.exists_sequence_of_reflTransGen h
    rcases isEmpty_or_nonempty P with hP | hP
    · exact ⟨default, fun x => isEmptyElim x, Subsingleton.elim _ _⟩
    choose! a b hcov hfree hE using hE
    obtain ⟨M, hM, -, hcrit⟩ := PosetMatching.exists_isAcyclic_of_freePairs (n := n)
      (K := E) (a := a) (b := b) (h₀ ▸ isLowerSet_univ) (fun i hi => (hfree i hi).lt)
      (fun i hi => (hfree i hi).upper_mem)
      (fun i hi x hx h => (hcov i hi).eq_or_eq h ((hfree i hi).le_upper hx h)) hE
    refine ⟨M, hM, Set.ext fun x => ?_⟩
    have h := Set.ext_iff.mp hcrit x
    rw [h₀, hn, mem_sdiff, mem_ofPred_eq] at h
    exact (not_iff_not.mp ((and_iff_right trivial).symm.trans h)).symm
  · rintro ⟨M, hM, rfl⟩
    exact hM.reflTransGen_elementaryCellCollapse (fun _ _ => iff_of_true trivial trivial)
      (PosetMatching.isInvariant_critical hL) (subset_univ _) hL inter_subset_right (toFinite _)

end Poset

/-! ### Collapsible trisps -/

section Trisp

variable {X : SSet.{u}}

/-- **A regular trisp is collapsible** if a sequence of elementary collapses leads from the trisp to
one of its vertices. The cells are the nondegenerate simplices. -/
def IsCollapsibleTrisp (X : SSet.{u}) : Prop :=
  ∃ v : X.N, v.dim = 0 ∧ ReflTransGen ElementaryCellCollapse (univ : Set X.N) {v}

variable [X.Nonsingular]

/-- **Collapsible trisps and acyclic matchings.** A finite regular trisp is collapsible if and only
if there is an acyclic matching on its cells with exactly one critical cell, which is a vertex. -/
theorem isCollapsibleTrisp_iff_exists_isAcyclic [Finite X.N] : IsCollapsibleTrisp X ↔
    ∃ M : PosetMatching X.N, M.IsAcyclic ∧ ∃ v : X.N, v.dim = 0 ∧ M.critical = {v} := by
  have key : ∀ v : X.N, v.dim = 0 → IsLowerSet ({v} : Set X.N) := by
    rintro v hv _ x hx rfl
    exact le_antisymm hx (AcyclicCat.N_isMin_iff.2 hv hx)
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨M, hM, hcrit⟩ := (reflTransGen_elementaryCellCollapse_iff (key v hv)).1 h
    exact ⟨M, hM, v, hv, hcrit⟩
  · rintro ⟨M, hM, v, hv, hcrit⟩
    exact ⟨v, hv, (reflTransGen_elementaryCellCollapse_iff (key v hv)).2 ⟨M, hM, hcrit⟩⟩

/-- The realization of a simplicial set with finitely many nondegenerate simplices is a finite CW
complex. -/
theorem finite_realization_of_finite_N (X : SSet.{u}) [Finite X.N] :
    RelCWComplex.Finite (univ : Set |X|) :=
  finite_realization_iff.2 (Finite.of_injective
    (fun y : Σ n, X.nonDegenerate n => N.mk y.2.1 y.2.2) (by
      rintro ⟨n, x, hx⟩ ⟨m, y, hy⟩ h
      have h' := congrArg (fun z : X.N => (⟨z.dim, z.simplex, z.nonDegenerate⟩ :
        Σ n, X.nonDegenerate n)) h
      exact h'))

/-- **The two notions of collapsibility agree**: a finite regular trisp is collapsible if and only
if its realization is a collapsible CW complex. -/
theorem isCollapsibleTrisp_iff_isCollapsible [Finite X.N] :
    IsCollapsibleTrisp X ↔ CellPoset.IsCollapsible (univ : Set |X|) := by
  have := finite_realization_of_finite_N X
  rw [isCollapsibleTrisp_iff_exists_isAcyclic, CellPoset.isCollapsible_iff_exists_isAcyclic]
  constructor
  · rintro ⟨M, hM, v, hv, hcrit⟩
    refine ⟨M.comap (nOrderIsoCellPoset X).symm.toOrderEmbedding, hM.comap _,
      nOrderIsoCellPoset X v, (nOrderIsoCellPoset X).isMin_apply.2 (AcyclicCat.N_isMin_iff.2 hv),
      Set.ext fun x => ?_⟩
    rw [PosetMatching.mem_critical_comap_orderIso, hcrit]
    exact (nOrderIsoCellPoset X).symm_apply_eq
  · rintro ⟨M, hM, v, hv, hcrit⟩
    refine ⟨M.comap (nOrderIsoCellPoset X).toOrderEmbedding, hM.comap _,
      (nOrderIsoCellPoset X).symm v,
      AcyclicCat.N_isMin_iff.1 ((nOrderIsoCellPoset X).symm.isMin_apply.2 hv), Set.ext fun x => ?_⟩
    rw [PosetMatching.mem_critical_comap_orderIso, hcrit]
    exact (nOrderIsoCellPoset X).eq_symm_apply.symm

end Trisp

/-! ### Contractibility -/

/-- **A collapsible CW complex is contractible.** -/
theorem CellPoset.IsCollapsible.contractibleSpace {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {K : Set Y} [CWComplex K] (h : CellPoset.IsCollapsible K) : ContractibleSpace K := by
  obtain ⟨⟨n, e⟩, L, hv, hL, h⟩ := h
  obtain rfl : n = 0 := hv
  have hpt : (L : Set Y) = {RelCWComplex.map 0 e ![]} := by
    ext p
    rw [CellPoset.mem_subcomplex_iff, hL]
    simp only [mem_empty_iff_false, false_or, mem_singleton_iff, exists_eq_left]
    change p ∈ RelCWComplex.openCell 0 e ↔ _
    rw [openCell_zero_eq_singleton]
    rfl
  obtain ⟨e⟩ := h.deformsOnto.nonempty_homotopyEquiv
  have : ContractibleSpace (L : Set Y) := by
    rw [hpt]
    infer_instance
  exact e.contractibleSpace

/-- **The realization of a finite collapsible regular trisp is contractible.** -/
theorem IsCollapsibleTrisp.contractibleSpace {X : SSet.{u}} [X.Nonsingular] [Finite X.N]
    (h : IsCollapsibleTrisp X) : ContractibleSpace |X| :=
  have := (isCollapsibleTrisp_iff_isCollapsible.1 h).contractibleSpace
  (Homeomorph.Set.univ |X|).symm.toHomotopyEquiv.contractibleSpace

/-- A collapsible trisp is not empty. -/
theorem IsCollapsibleTrisp.nonempty {X : SSet.{u}} (h : IsCollapsibleTrisp X) : Nonempty X.N :=
  ⟨h.choose⟩

end TopComb
