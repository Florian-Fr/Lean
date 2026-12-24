module

public import TopComb.Morse.CellAttachment
public import TopComb.Morse.CellPoset
public import TopComb.Morse.FreePair
public import TopComb.Morse.SmallFibers

@[expose] public section

/-!
# Discrete Morse theory for CW complexes

Let `C` be a CW complex and `M` an acyclic matching on its poset of cells `CellPoset C`. A matched
pair `(a, b)` is *regular* if the characteristic maps of `a` and `b` are injective on the closed
ball and the open cell of `a` lies in the boundary of `b` (`CellPoset.IsRegularPair`). All pairs of
cells of a polyhedral complex with `a ⋖ b` are regular (`CellPoset.isRegularPair_of_covBy`).
Nothing is assumed of the critical cells.

* `TopComb.CellPoset.ElementaryCollapse`, `TopComb.CellPoset.CollapsesTo`: removal of a free pair
  of cells from a subcomplex, and sequences of such steps. In each case the smaller subcomplex is a
  strong deformation retract (`CollapsesTo.deformsOnto`).
* `TopComb.PosetMatching.IsAcyclic.collapsesTo`: if the critical cells of a finite complex form a
  subcomplex, the complex collapses to it.
* `TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv`: **the main theorem of discrete
  Morse theory**. A finite CW complex with an acyclic matching whose pairs are regular is homotopy
  equivalent to a CW complex with exactly one `m`-cell for each critical `m`-cell.
* `TopComb.CellPoset.exists_cwComplex_of_filtration`: the same conclusion for a CW complex with a
  filtration by subcomplexes, each of which is obtained from the preceding one by adding one cell
  or is homotopy equivalent to it.

There are relative forms of both theorems, for a pair of subcomplexes that respect the pairs of the
matching and differ by finitely many cells.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 11.13, p. 189, and
  Theorem 11.15, p. 192.
* R. Forman, *Morse theory for cell complexes*, Adv. Math. 134 (1998), 90–145.
* M. K. Chari, *On discrete Morse functions and combinatorial decompositions*, Discrete Math. 217
  (2000), 101–113.
-/

open Set Metric Topology Topology.RelCWComplex Relation
open scoped ContinuousMap

namespace TopComb

universe u v

namespace PosetMatching

variable {P : Type u} [PartialOrder P] {M : PosetMatching P}

/-- Each finite nonempty set `S` that is invariant under an acyclic matching contains a critical
element that is maximal in `S`, or a pair `(a, M.up a)` such that `a` lies below no other element of
`S`. -/
theorem IsAcyclic.exists_critical_or_freePair (h : M.IsAcyclic) {S : Set P} (hS : M.IsInvariant S)
    (hfin : S.Finite) (hne : S.Nonempty) :
    (∃ c ∈ M.critical, c ∈ S ∧ ∀ x ∈ S, c ≤ x → x = c) ∨
      ∃ a ∈ M.lower, a ∈ S ∧ M.up a ∈ S ∧ ∀ x ∈ S, a ≤ x → x = a ∨ x = M.up a := by
  obtain ⟨L, hL, hM⟩ := isAcyclic_iff_exists_linearOrder.mp h
  obtain ⟨m, hm, hmax⟩ := @Set.exists_max_image P P L S id hfin hne
  rcases mem_lower_or_upper_or_critical (M := M) m with h' | ⟨a, ha, rfl⟩ | h'
  · have h₁ := hmax _ ((hS m h').mpr hm)
    exact (@lt_irrefl _ L.toPartialOrder.toPreorder _
      (@lt_of_lt_of_le _ L.toPartialOrder.toPreorder _ _ _ (hM m h').1 h₁)).elim
  · refine Or.inr ⟨a, ha, (hS a ha).mp hm, hm, fun x hx hax => ?_⟩
    by_contra! hne'
    have h₁ : L.lt a x := @lt_of_le_of_ne _ L.toPartialOrder _ _ (hL _ _ hax) (Ne.symm hne'.1)
    exact (hM a ha).2 x ⟨h₁, @lt_of_le_of_ne _ L.toPartialOrder _ _ (hmax x hx) hne'.2⟩
  · exact Or.inl ⟨m, h', hm, fun x hx hmx => @le_antisymm _ L.toPartialOrder _ _ (hmax x hx)
      (hL _ _ hmx)⟩

/-- Removing one critical element from an invariant set gives an invariant set. -/
theorem IsInvariant.diff_critical {S : Set P} (hS : M.IsInvariant S) {c : P} (hc : c ∈ M.critical) :
    M.IsInvariant (S \ {c}) := fun a ha => by
  refine and_congr (hS a ha) (iff_of_true ?_ ?_)
  · rintro rfl
    exact hc.2 (up_mem_upper ha)
  · rintro rfl
    exact hc.1 ha

/-- Removing one pair from an invariant set gives an invariant set. -/
theorem IsInvariant.diff_pair {S : Set P} (hS : M.IsInvariant S) {a : P} (ha : a ∈ M.lower) :
    M.IsInvariant (S \ {a, M.up a}) := fun c hc => by
  refine and_congr (hS c hc) (not_congr ?_)
  constructor
  · rintro (e | e)
    · exact (M.up_notMem hc (e ▸ ha)).elim
    · exact Or.inl (M.injOn_up hc ha e)
  · rintro (rfl | rfl)
    · exact Or.inr rfl
    · exact (M.up_notMem ha hc).elim

end PosetMatching

variable {X : Type u} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

namespace CellPoset

/-- A pair of cells `(a, b)` is regular if the characteristic maps of both cells are injective on
the closed ball and the open cell of `a` is contained in the boundary of `b`. -/
structure IsRegularPair (a b : CellPoset C) : Prop where
  injOn_lower : InjOn (map (C := C) a.dim a.cell) (closedBall 0 1)
  injOn_upper : InjOn (map (C := C) b.dim b.cell) (closedBall 0 1)
  openCell_subset : a.openCell ⊆ b.frontier

/-- The lower cell of a regular pair is smaller than the upper cell. -/
theorem IsRegularPair.lt {a b : CellPoset C} (h : IsRegularPair a b) : a < b := by
  obtain ⟨p, hp⟩ := a.openCell_nonempty
  exact lt_of_frontier ⟨p, hp, h.openCell_subset hp⟩

/-- **Regular CW complexes.** Suppose that the characteristic maps of `a` and `b` are injective on
the closed ball and that the closed cell of `b` contains every open cell that it meets. This holds
for all cells of a polyhedral complex. If `b` covers `a`, then `(a, b)` is a regular pair. -/
theorem isRegularPair_of_covBy {a b : CellPoset C} (hab : a ⋖ b)
    (ha : InjOn (map (C := C) a.dim a.cell) (closedBall 0 1))
    (hb : InjOn (map (C := C) b.dim b.cell) (closedBall 0 1))
    (h : ∀ x : CellPoset C, x.Meets b → x.openCell ⊆ b.closedCell) : IsRegularPair a b := by
  refine ⟨ha, hb, fun p hp => ?_⟩
  have hp' := h a (meets_of_covBy hab) hp
  rw [← frontier_union_openCell] at hp'
  exact hp'.resolve_right fun hpb => (disjoint_openCell hab.ne).le_bot ⟨hp, hpb⟩

/-- A free pair of a subcomplex `E`: a regular pair `(a, b)` of cells of `E` such that `a` lies
below no cells of `E` except `a` and `b`. -/
structure IsFreePair (E : Subcomplex C) (a b : CellPoset C) : Prop extends IsRegularPair a b where
  upper_mem : b ∈ cells E
  eq_or_eq : ∀ x ∈ cells E, a ≤ x → x = a ∨ x = b

/-- `ElementaryCollapse E E'`: the subcomplex `E'` is obtained from `E` by the removal of a free
pair of cells. -/
def ElementaryCollapse (E E' : Subcomplex C) : Prop :=
  ∃ a b, IsFreePair E a b ∧ cells E' = cells E \ {a, b}

/-- `CollapsesTo E E'`: the subcomplex `E'` is obtained from `E` by the successive removal of free
pairs of cells. -/
def CollapsesTo : Subcomplex C → Subcomplex C → Prop := ReflTransGen ElementaryCollapse

/-- An elementary collapse of `E` gives a subcomplex of `E`. -/
theorem ElementaryCollapse.le {E E' : Subcomplex C} (h : ElementaryCollapse E E') : E' ≤ E := by
  obtain ⟨a, b, -, h⟩ := h
  exact cells_subset_cells.mp (h ▸ sdiff_subset)

/-- A collapse of `E` gives a subcomplex of `E`. -/
theorem CollapsesTo.le {E E' : Subcomplex C} (h : CollapsesTo E E') : E' ≤ E := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact h.le.trans ih

variable [T2Space X]

/-- The lower cell of a free pair belongs to the subcomplex. -/
theorem IsFreePair.lower_mem {E : Subcomplex C} {a b : CellPoset C} (h : IsFreePair E a b) :
    a ∈ cells E := isLowerSet_cells E h.lt.le h.upper_mem

/-- A free pair can be removed. -/
theorem IsFreePair.exists_elementaryCollapse {E : Subcomplex C} {a b : CellPoset C}
    (h : IsFreePair E a b) : ∃ E', ElementaryCollapse E E' ∧ cells E' = cells E \ {a, b} := by
  have hlow : IsLowerSet (cells E \ {a, b}) := by
    rintro y x hxy ⟨hy, hyab⟩
    refine ⟨isLowerSet_cells E hxy hy, ?_⟩
    rintro (rfl | rfl)
    · exact hyab (h.eq_or_eq y hy hxy)
    · exact hyab (h.eq_or_eq y hy (h.lt.le.trans hxy))
  exact ⟨subcomplex _ hlow, ⟨a, b, h, cells_subcomplex _ _⟩, cells_subcomplex _ _⟩

omit [T2Space X] in
/-- The points of a subcomplex, in terms of those of a smaller one. -/
theorem coe_eq_union {E E' : Subcomplex C} {S : Set (CellPoset C)} (h : cells E = cells E' ∪ S) :
    (E : Set X) = (E' : Set X) ∪ ⋃ x ∈ S, x.openCell := by
  ext p
  rw [mem_union, mem_subcomplex_iff, mem_subcomplex_iff, h, or_assoc]
  refine or_congr_right ?_
  simp only [mem_union, mem_iUnion₂, or_and_right, exists_or, exists_prop]

/-- **An elementary collapse is a strong deformation retraction.** -/
theorem ElementaryCollapse.deformsOnto {E E' : Subcomplex C} (h : ElementaryCollapse E E') :
    DeformsOnto (E : Set X) E' := by
  obtain ⟨a, b, hab, hE⟩ := h
  have ha : a ∉ cells E' := fun h => (hE ▸ h).2 (Or.inl rfl)
  have hb : b ∉ cells E' := fun h => (hE ▸ h).2 (Or.inr rfl)
  have hEE' : cells E = cells E' ∪ {a, b} := by
    rw [hE, sdiff_union_self, union_eq_self_of_subset_right]
    rintro x (rfl | rfl)
    exacts [hab.lower_mem, hab.upper_mem]
  have e : (E : Set X) = (E' : Set X) ∪ (a.openCell ∪ b.openCell) := by
    rw [coe_eq_union hEE', biUnion_pair]
  rw [e]
  refine deformsOnto_union_openCell a.cell b.cell hab.injOn_lower hab.injOn_upper
    hab.openCell_subset E'.closed (disjoint_openCell_of_notMem ha) (disjoint_openCell_of_notMem hb)
    fun p hp => ?_
  have hpE : p ∈ (E : Set X) :=
    closedCell_subset hab.upper_mem (cellFrontier_subset_closedCell _ _ hp)
  rw [e] at hpE
  rcases hpE with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (b.disjoint_frontier_openCell.le_bot ⟨hp, h⟩).elim

/-- **A collapse is a strong deformation retraction.** -/
theorem CollapsesTo.deformsOnto {E E' : Subcomplex C} (h : CollapsesTo E E') :
    DeformsOnto (E : Set X) E' := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans h.deformsOnto

omit [T2Space X] in
/-- A finite set of cells is the disjoint union of its subsets of cells of dimension `m`. -/
theorem finite_sigma_dim (S : Set (CellPoset C)) [_root_.Finite S] :
    _root_.Finite (Σ m, {x : CellPoset C // x ∈ S ∧ x.dim = m}) :=
  .of_injective (β := S) (fun x => ⟨x.2.1, x.2.2.1⟩) (by
    rintro ⟨m, x, hx, rfl⟩ ⟨n, y, hy, rfl⟩ h
    obtain rfl : x = y := congrArg Subtype.val h
    rfl)

/-- **Attaching one cell to a model.** Let `E` be a subcomplex with exactly one cell `c` more than
the subcomplex `E'`. If `E'` is homotopy equivalent to a CW complex whose cells correspond to `J`
and to a set `S` of cells of `E'`, then `E` is homotopy equivalent to a CW complex whose cells
correspond to `J` and to `S ∪ {c}`. -/
theorem hasCWModel_insert {J : ℕ → Type v} {E E' : Subcomplex C} {S : Set (CellPoset C)}
    (h : HasCWModel (E' : Set X) fun m => J m ⊕ {x : CellPoset C // x ∈ S ∧ x.dim = m})
    (hS : S ⊆ cells E') {c : CellPoset C} (hc : c ∉ cells E') (hE : cells E = cells E' ∪ {c}) :
    HasCWModel (E : Set X) fun m => J m ⊕ {x : CellPoset C // x ∈ insert c S ∧ x.dim = m} := by
  have e : (E : Set X) = (E' : Set X) ∪ c.openCell := by
    rw [coe_eq_union hE, biUnion_singleton]
  have hcE : c ∈ cells E := hE ▸ Or.inr rfl
  have hfr : c.frontier ⊆ E' := fun p hp => by
    have hpE : p ∈ (E : Set X) := closedCell_subset hcE (cellFrontier_subset_closedCell _ _ hp)
    rw [e] at hpE
    exact hpE.resolve_right fun h => c.disjoint_frontier_openCell.le_bot ⟨hp, h⟩
  have key := HasCWModel.union_openCell E'.closed h c.cell hfr (disjoint_openCell_of_notMem hc)
  rw [e]
  refine key.congr (.refl _) fun m => (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (.refl _) ?_)
  classical
  refine
    { toFun := Sum.elim (fun x => ⟨x, Or.inr x.2.1, x.2.2⟩) fun h => ⟨c, Or.inl rfl, h.down⟩
      invFun := fun x => if hx : x.1 = c then Sum.inr ⟨hx ▸ x.2.2⟩ else
        Sum.inl ⟨x, x.2.1.resolve_left hx, x.2.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro (⟨x, hx, _⟩ | h)
    · have : x ≠ c := fun h => hc (hS (h ▸ hx))
      simp [this]
    · simp
  · rintro ⟨x, hx, _⟩
    by_cases h : x = c
    · subst h
      simp
    · simp [h]

/-- **Filtrations by cells and homotopy equivalences.** Let `F 0 ≤ F 1 ≤ … ≤ F t` be subcomplexes of
a CW complex such that, for each `i < t`, either `F (i + 1)` has exactly one cell more than `F i` or
the two are homotopy equivalent. If `F 0` is homotopy equivalent to a CW complex with cells `J`,
then `F t` is homotopy equivalent to a CW complex which has, in addition to the cells `J`, one
`m`-cell for each `m`-cell that is the only cell of some `F (i + 1)` outside of `F i`. -/
theorem hasCWModel_of_filtration {J : ℕ → Type v} (F : ℕ → Subcomplex C) (t : ℕ)
    (hmono : ∀ i < t, F i ≤ F (i + 1))
    (hF : ∀ i < t, (∃ x, cells (F (i + 1)) \ cells (F i) = {x}) ∨
      Nonempty ((F i : Set X) ≃ₕ (F (i + 1) : Set X)))
    (h : HasCWModel (F 0 : Set X) J) :
    HasCWModel (F t : Set X) fun m => J m ⊕
      {x : CellPoset C // (∃ i < t, cells (F (i + 1)) \ cells (F i) = {x}) ∧ x.dim = m} := by
  suffices key : ∀ s ≤ t, {x | ∃ i < s, cells (F (i + 1)) \ cells (F i) = {x}} ⊆ cells (F s) ∧
      HasCWModel (F s : Set X) fun m => J m ⊕
        {x : CellPoset C // x ∈ {x | ∃ i < s, cells (F (i + 1)) \ cells (F i) = {x}} ∧ x.dim = m}
    from (key t le_rfl).2
  intro s hs
  induction s with
  | zero =>
    have (m : ℕ) : IsEmpty {x : CellPoset C //
        x ∈ {x | ∃ i < 0, cells (F (i + 1)) \ cells (F i) = {x}} ∧ x.dim = m} :=
      ⟨fun ⟨x, ⟨i, hi, _⟩, _⟩ => absurd hi (Nat.not_lt_zero i)⟩
    exact ⟨fun x ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i),
      h.congr (.refl _) fun m => (Equiv.sumEmpty _ _).symm⟩
  | succ s ih =>
    obtain ⟨hsub, ih⟩ := ih (by omega)
    have hle := cells_subset_cells.mpr (hmono s (by omega))
    by_cases hx : ∃ x, cells (F (s + 1)) \ cells (F s) = {x}
    · obtain ⟨x, hx⟩ := hx
      have hxs : x ∈ cells (F (s + 1)) \ cells (F s) := hx ▸ rfl
      have hset : {x | ∃ i < s + 1, cells (F (i + 1)) \ cells (F i) = {x}} =
          insert x {x | ∃ i < s, cells (F (i + 1)) \ cells (F i) = {x}} := by
        ext y
        constructor
        · rintro ⟨i, hi, hy⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact Or.inr ⟨i, hi, hy⟩
          · exact Or.inl (singleton_injective (hy.symm.trans hx))
        · rintro (rfl | ⟨i, hi, hy⟩)
          · exact ⟨s, by omega, hx⟩
          · exact ⟨i, by omega, hy⟩
      rw [hset]
      refine ⟨insert_subset hxs.1 (hsub.trans hle), hasCWModel_insert ih hsub hxs.2 ?_⟩
      rw [← hx, union_sdiff_self, union_eq_self_of_subset_left hle]
    · have hset : {x | ∃ i < s + 1, cells (F (i + 1)) \ cells (F i) = {x}} =
          {x | ∃ i < s, cells (F (i + 1)) \ cells (F i) = {x}} := by
        ext y
        constructor
        · rintro ⟨i, hi, hy⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact ⟨i, hi, hy⟩
          · exact (hx ⟨y, hy⟩).elim
        · rintro ⟨i, hi, hy⟩
          exact ⟨i, by omega, hy⟩
      rw [hset]
      obtain ⟨e⟩ := (hF s (by omega)).resolve_left hx
      exact ⟨hsub.trans hle, ih.congr e.symm fun _ => .refl _⟩

end CellPoset

open CellPoset

namespace PosetMatching

variable {M : PosetMatching (CellPoset C)} [T2Space X]

/-- **Removal of the matched pairs, relative form.** Let `L ≤ E` be subcomplexes that contain, with
one cell of a matched pair, also the other one, and suppose that `E` has only finitely many cells
that are not in `L`, none of them critical. If the pairs of the acyclic matching are regular, then
`L` is obtained from `E` by the successive removal of matched pairs that are free. Here `R` is a
relation that holds for each such step. -/
theorem IsAcyclic.reflTransGen_of_isInvariant (hM : M.IsAcyclic) {E L : Subcomplex C} (hLE : L ≤ E)
    (hE : M.IsInvariant (cells E)) (hL : M.IsInvariant (cells L))
    (hcrit : cells E ∩ M.critical ⊆ cells L) (hfin : (cells E \ cells L).Finite)
    (hreg : ∀ a ∈ M.lower, a ∈ cells E \ cells L → IsRegularPair a (M.up a))
    {R : Subcomplex C → Subcomplex C → Prop} (hR : ∀ a ∈ M.lower, ∀ E₁ E₂ : Subcomplex C,
      IsFreePair E₁ a (M.up a) → cells E₂ = cells E₁ \ {a, M.up a} → R E₁ E₂) :
    ReflTransGen R E L := by
  induction hn : (cells E \ cells L).ncard using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    rcases (cells E \ cells L).eq_empty_or_nonempty with he | hne
    · obtain rfl : E = L :=
        le_antisymm (cells_subset_cells.mp (sdiff_eq_empty.mp he)) hLE
      exact .refl
    obtain ⟨a, ha, haE, hbE, hfree⟩ :=
      hM.exists_freePair hE hL (isLowerSet_cells L) hcrit hfin hne
    have hpair : IsFreePair E a (M.up a) := ⟨hreg a ha haE, hbE.1, hfree⟩
    obtain ⟨E', hstep, hE'⟩ := hpair.exists_elementaryCollapse
    have hsub : cells E' \ cells L ⊂ cells E \ cells L := by
      rw [hE']
      exact ⟨fun x hx => ⟨hx.1.1, hx.2⟩, fun h => (h haE).1.2 (Or.inl rfl)⟩
    refine .head (hR a ha E E' hpair hE') (ih _ (hn ▸ ncard_lt_ncard hsub hfin)
      (cells_subset_cells.mp ?_) ?_
      ((inter_subset_inter_left _ (cells_subset_cells.mpr hstep.le)).trans hcrit)
      (hfin.subset hsub.subset) (fun c hc hcE => hreg c hc (hsub.subset hcE)) rfl)
    · rw [hE']
      refine fun x hx => ⟨cells_subset_cells.mpr hLE hx, ?_⟩
      rintro (rfl | rfl)
      exacts [haE.2 hx, hbE.2 hx]
    · exact hE' ▸ hE.diff_pair ha

/-- **Acyclic matchings give collapses, relative form.** Let `L ≤ E` be subcomplexes that contain,
with one cell of a matched pair, also the other one, and suppose that `E` has only finitely many
cells that are not in `L`, none of them critical. If the pairs of the acyclic matching are regular,
then `E` collapses to `L`. -/
theorem IsAcyclic.collapsesTo_of_isInvariant (hM : M.IsAcyclic) {E L : Subcomplex C} (hLE : L ≤ E)
    (hE : M.IsInvariant (cells E)) (hL : M.IsInvariant (cells L))
    (hcrit : cells E ∩ M.critical ⊆ cells L) (hfin : (cells E \ cells L).Finite)
    (hreg : ∀ a ∈ M.lower, a ∈ cells E \ cells L → IsRegularPair a (M.up a)) : CollapsesTo E L :=
  hM.reflTransGen_of_isInvariant hLE hE hL hcrit hfin hreg fun a _ _ _ h h' => ⟨a, M.up a, h, h'⟩

/-- **Acyclic matchings give collapses.** Let `M` be an acyclic matching on the cells of a finite CW
complex, with regular pairs. If the critical cells are the cells of a subcomplex `L`, then the
complex collapses to `L`; in particular `L` is a strong deformation retract
(`CellPoset.CollapsesTo.deformsOnto`). -/
theorem IsAcyclic.collapsesTo [RelCWComplex.Finite C] (hM : M.IsAcyclic)
    (hreg : ∀ a ∈ M.lower, IsRegularPair a (M.up a)) {L : Subcomplex C}
    (hL : cells L = M.critical) : CollapsesTo ⊤ L :=
  hM.collapsesTo_of_isInvariant le_top (fun _ _ => iff_of_true trivial trivial)
    (hL ▸ isInvariant_critical (hL ▸ isLowerSet_cells L)) (hL ▸ inter_subset_right) (toFinite _)
    fun a ha _ => hreg a ha

/-- **Discrete Morse theory, relative form.** Let `L ≤ E` be subcomplexes that contain, with one
cell of a matched pair, also the other one, and suppose that only finitely many cells of `E` are not
in `L`. If the pairs of the acyclic matching are regular and `L` is homotopy equivalent to a CW
complex with cells `J`, then `E` is homotopy equivalent to a CW complex which has, in addition to
the cells `J`, one `m`-cell for each critical `m`-cell of `E` that is not in `L`. -/
theorem IsAcyclic.hasCWModel (hM : M.IsAcyclic) {E L : Subcomplex C} (hLE : L ≤ E)
    (hE : M.IsInvariant (cells E)) (hL : M.IsInvariant (cells L))
    (hfin : (cells E \ cells L).Finite)
    (hreg : ∀ a ∈ M.lower, a ∈ cells E \ cells L → IsRegularPair a (M.up a)) {J : ℕ → Type v}
    (hJ : HasCWModel (L : Set X) J) :
    HasCWModel (E : Set X) fun m =>
      J m ⊕ {x : CellPoset C // x ∈ (cells E \ cells L) ∩ M.critical ∧ x.dim = m} := by
  induction hn : (cells E \ cells L).ncard using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    rcases (cells E \ cells L).eq_empty_or_nonempty with he | hne
    · obtain rfl : E = L :=
        le_antisymm (cells_subset_cells.mp (sdiff_eq_empty.mp he)) hLE
      have (m : ℕ) : IsEmpty {x : CellPoset C //
          x ∈ (cells E \ cells E) ∩ M.critical ∧ x.dim = m} :=
        ⟨fun x => x.2.1.1.2 x.2.1.1.1⟩
      exact hJ.congr (.refl _) fun m => (Equiv.sumEmpty _ _).symm
    have hinv : M.IsInvariant (cells E \ cells L) := fun a ha =>
      and_congr (hE a ha) (not_congr (hL a ha))
    -- A cell of `E` above a cell outside of `L` lies outside of `L`.
    have hup : ∀ {a x}, a ∈ cells E \ cells L → x ∈ cells E → a ≤ x → x ∈ cells E \ cells L :=
      fun ha hx hax => ⟨hx, fun hxL => ha.2 (isLowerSet_cells L hax hxL)⟩
    rcases hM.exists_critical_or_freePair hinv hfin hne with
      ⟨c, hc, hcE, hmax⟩ | ⟨a, ha, haE, hbE, hfree⟩
    · -- The last cell is critical and is attached to the rest.
      have hlow : IsLowerSet (cells E \ {c}) := by
        rintro y x hxy ⟨hy, hyc⟩
        refine ⟨isLowerSet_cells E hxy hy, ?_⟩
        rintro rfl
        exact hyc (hmax y (hup hcE hy hxy) hxy)
      let E' : Subcomplex C := subcomplex _ hlow
      have hE' : cells E' = cells E \ {c} := cells_subcomplex _ _
      have hsub : cells E' \ cells L ⊂ cells E \ cells L := by
        rw [hE']
        exact ⟨fun x hx => ⟨hx.1.1, hx.2⟩, fun h => (h hcE).1.2 rfl⟩
      have hLE' : L ≤ E' := by
        refine cells_subset_cells.mp (hE' ▸ fun x hx => ⟨cells_subset_cells.mpr hLE hx, ?_⟩)
        rintro rfl
        exact hcE.2 hx
      have ih := ih _ (hn ▸ ncard_lt_ncard hsub hfin) hLE' (hE' ▸ hE.diff_critical hc)
        (hfin.subset hsub.subset) (fun c hc hcE => hreg c hc (hsub.subset hcE)) rfl
      have hset : (cells E \ cells L) ∩ M.critical =
          insert c ((cells E' \ cells L) ∩ M.critical) := by
        ext x
        rw [hE']
        constructor
        · rintro ⟨hx, hxc⟩
          by_cases h : x = c
          · exact Or.inl h
          · exact Or.inr ⟨⟨⟨hx.1, h⟩, hx.2⟩, hxc⟩
        · rintro (rfl | ⟨hx, hxc⟩)
          · exact ⟨hcE, hc⟩
          · exact ⟨⟨hx.1.1, hx.2⟩, hxc⟩
      rw [hset]
      refine hasCWModel_insert ih (inter_subset_left.trans sdiff_subset)
        (fun h => (hE' ▸ h).2 rfl) ?_
      rw [hE', sdiff_union_self, union_eq_self_of_subset_right (singleton_subset_iff.mpr hcE.1)]
    · -- The last pair is free and is removed by a collapse.
      have hpair : IsFreePair E a (M.up a) :=
        ⟨hreg a ha haE, hbE.1, fun x hx hax => hfree x (hup haE hx hax) hax⟩
      obtain ⟨E', hstep, hE'⟩ := hpair.exists_elementaryCollapse
      have hsub : cells E' \ cells L ⊂ cells E \ cells L := by
        rw [hE']
        exact ⟨fun x hx => ⟨hx.1.1, hx.2⟩, fun h => (h haE).1.2 (Or.inl rfl)⟩
      have hLE' : L ≤ E' := by
        refine cells_subset_cells.mp (hE' ▸ fun x hx => ⟨cells_subset_cells.mpr hLE hx, ?_⟩)
        rintro (rfl | rfl)
        exacts [haE.2 hx, hbE.2 hx]
      have ih := ih _ (hn ▸ ncard_lt_ncard hsub hfin) hLE' (hE' ▸ hE.diff_pair ha)
        (hfin.subset hsub.subset) (fun c hc hcE => hreg c hc (hsub.subset hcE)) rfl
      refine ih.congr hstep.deformsOnto.nonempty_homotopyEquiv.some fun m =>
        Equiv.sumCongr (.refl _) (Equiv.subtypeEquivRight fun x => and_congr_left fun _ => ?_)
      refine and_congr_left fun hx => ⟨fun h => hsub.subset h, fun h => ⟨hE' ▸ ⟨h.1, ?_⟩, h.2⟩⟩
      rintro (rfl | rfl)
      exacts [hx.1 ha, hx.2 (up_mem_upper ha)]

end PosetMatching

/-- **The main theorem of discrete Morse theory.** Let `C` be a finite CW complex in a Hausdorff
space and let `M` be an acyclic matching on its cells such that all matched pairs are regular. Then
`C` is homotopy equivalent to a finite CW complex whose `m`-cells are in bijection with the critical
`m`-cells of `M`, for every `m`. -/
theorem PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv {X : Type u} [TopologicalSpace X]
    [T2Space X] {C : Set X} [CWComplex C] [RelCWComplex.Finite C] {M : PosetMatching (CellPoset C)}
    (hM : M.IsAcyclic) (hreg : ∀ a ∈ M.lower, IsRegularPair a (M.up a)) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W)),
      RelCWComplex.Finite (univ : Set W) ∧ Nonempty (C ≃ₕ W) ∧
        ∀ m, Nonempty (RelCWComplex.cell (univ : Set W) m ≃
          {x : CellPoset C // x ∈ M.critical ∧ x.dim = m}) := by
  have h₀ : HasCWModel ((⊥ : Subcomplex C) : Set X) fun _ => PEmpty.{1} := by
    rw [Subcomplex.coe_bot]
    exact .of_isEmpty
  have key := hM.hasCWModel (E := ⊤) (L := ⊥) bot_le (fun _ _ => iff_of_true trivial trivial)
    (fun _ _ => iff_of_false id id) (toFinite _) (fun a ha _ => hreg a ha) h₀
  have key : HasCWModel C fun m => {x : CellPoset C // x ∈ M.critical ∧ x.dim = m} :=
    key.congr (.refl _) fun m => (Equiv.emptySum _ _).trans
      (Equiv.subtypeEquivRight fun x => and_congr_left fun _ => by simp)
  have := finite_sigma_dim M.critical
  exact key.exists_finite

/-- **CW complexes with a filtration.** Let `F 0 ≤ F 1 ≤ … ≤ F t = ⊤` be subcomplexes of a CW
complex `C`, not necessarily finite, such that `F 0` is a single vertex `v` and, for each `i < t`,
either `F (i + 1)` has exactly one cell more than `F i` or the two are homotopy equivalent. Then `C`
is homotopy equivalent to a finite CW complex whose `m`-cells are in bijection with the `m`-cells of
`C` that are equal to `v` or the only cell of some `F (i + 1)` outside of `F i`. -/
theorem CellPoset.exists_cwComplex_of_filtration {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] (F : ℕ → Subcomplex C) (t : ℕ) {v : CellPoset C} (hv : v.dim = 0)
    (h₀ : cells (F 0) = {v}) (hmono : ∀ i < t, F i ≤ F (i + 1)) (ht : F t = ⊤)
    (hF : ∀ i < t, (∃ x, cells (F (i + 1)) \ cells (F i) = {x}) ∨
      Nonempty ((F i : Set X) ≃ₕ (F (i + 1) : Set X))) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W)),
      RelCWComplex.Finite (univ : Set W) ∧ Nonempty (C ≃ₕ W) ∧
        ∀ m, Nonempty (RelCWComplex.cell (univ : Set W) m ≃ {x : CellPoset C //
          (x = v ∨ ∃ i < t, cells (F (i + 1)) \ cells (F i) = {x}) ∧ x.dim = m}) := by
  -- Add the empty complex at the beginning of the filtration.
  let G : ℕ → Subcomplex C := fun i => Nat.casesOn i ⊥ F
  have hG : ∀ x, (∃ i < t + 1, cells (G (i + 1)) \ cells (G i) = {x}) ↔
      x = v ∨ ∃ i < t, cells (F (i + 1)) \ cells (F i) = {x} := by
    intro x
    have h0 : cells (G 1) \ cells (G 0) = {v} := by
      change cells (F 0) \ cells ⊥ = {v}
      rw [cells_bot, sdiff_empty, h₀]
    constructor
    · rintro ⟨_ | i, hi, hx⟩
      · exact Or.inl (singleton_injective (hx.symm.trans h0))
      · exact Or.inr ⟨i, by omega, hx⟩
    · rintro (rfl | ⟨i, hi, hx⟩)
      · exact ⟨0, by omega, h0⟩
      · exact ⟨i + 1, by omega, hx⟩
  have hbot : HasCWModel (SetLike.coe (G 0)) fun _ => PEmpty.{1} := by
    change HasCWModel ((⊥ : Subcomplex C) : Set X) _
    rw [Subcomplex.coe_bot]
    exact .of_isEmpty
  have key := hasCWModel_of_filtration G (t + 1)
    (by
      rintro (_ | i) hi
      · exact bot_le
      · exact hmono i (by omega))
    (by
      rintro (_ | i) hi
      · exact Or.inl ⟨v, by
          change cells (F 0) \ cells ⊥ = {v}
          rw [cells_bot, sdiff_empty, h₀]⟩
      · exact hF i (by omega)) hbot
  have key : HasCWModel C fun m => {x : CellPoset C //
      (x = v ∨ ∃ i < t, cells (F (i + 1)) \ cells (F i) = {x}) ∧ x.dim = m} := by
    have e : ((G (t + 1) : Subcomplex C) : Set X) = C := by
      change (F t : Set X) = C
      rw [ht, Subcomplex.coe_top]
    rw [e] at key
    exact key.congr (.refl _) fun m => (Equiv.emptySum _ _).trans
      (Equiv.subtypeEquivRight fun x => and_congr_left fun _ => hG x)
  have hfin : {x | x = v ∨ ∃ i < t, cells (F (i + 1)) \ cells (F i) = {x}}.Finite := by
    have h : (⋃ i ∈ Iio t, {x | cells (F (i + 1)) \ cells (F i) = {x}}).Finite :=
      (finite_Iio t).biUnion fun i _ =>
        Set.Subsingleton.finite fun x hx y hy => singleton_injective (hx.symm.trans hy)
    refine ((finite_singleton v).union h).subset ?_
    rintro x (rfl | ⟨i, hi, hx⟩)
    · exact Or.inl rfl
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, hx⟩)
  have := hfin.to_subtype
  have := finite_sigma_dim {x | x = v ∨ ∃ i < t, cells (F (i + 1)) \ cells (F i) = {x}}
  exact key.exists_finite

end TopComb
