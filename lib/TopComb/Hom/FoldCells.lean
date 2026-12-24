module

public import TopComb.Graph.Fold
public import TopComb.Hom.Cells
public import TopComb.Nerve.CellCollapse
import Mathlib.Data.Finset.Grade

/-!
# Folds and collapses of cells of Hom complexes

If the vertex `v` folds to `u` in the relation `r`, then the complex `Hom(t, r)`, as a complex of
products of simplices, collapses to the subcomplex `Hom(t, r - v)` of the cells whose sets do not
contain `v`. The collapse is a sequence of elementary collapses.

* `ElementaryCellCollapse C D`: the set `D` of cells arises from `C` by removing two cells `τ ⋖ σ`
  that form a free pair. This is a step of `CellCollapsesTo`
  (`ElementaryCellCollapse.cellCollapsesTo`).
* `reflTransGen_elementaryCellCollapse_of_insert`: one coordinate `x`. If `C` is closed under
  smaller cells and `u` can be added to `c x` whenever `v ∈ c x`, the cells with `v ∈ c x` can be
  removed: the pairs are `c` and `c` with `u` added to `c x`, in the order of decreasing dimension.
* `IsFold.reflTransGen_elementaryCellCollapse_homCells`: all coordinates, one after the other.
* `setOf_forall_notMem_homCells`: the cells that remain are those of `Hom(t, r - v)`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 18.22(2), p. 323, and
  its proof, p. 324.
-/

@[expose] public section

open Finset

namespace TopComb

open ProductComplex

/-! ### Elementary collapses of cells -/

section Elementary

variable {X : Type*} [PartialOrder X]

/-- An elementary collapse in a set `C` of cells: two cells `τ ⋖ σ` are removed such that `σ`
contains every cell above `τ`. -/
def ElementaryCellCollapse (C D : Set X) : Prop :=
  ∃ τ σ, τ ⋖ σ ∧ IsFreeCellPair C τ σ ∧ D = C \ {τ, σ}

/-- An elementary collapse of cells is a collapse of cells. -/
theorem ElementaryCellCollapse.cellCollapsesTo {C D : Set X} (h : ElementaryCellCollapse C D) :
    CellCollapsesTo C D := by
  obtain ⟨τ, σ, hcov, hfree, rfl⟩ := h
  refine .single ⟨τ, σ, hfree, Set.ext fun c => and_congr_right fun hc => not_congr ?_⟩
  constructor
  · rintro (rfl | rfl)
    exacts [le_rfl, hcov.le]
  · exact fun h => (hcov.eq_or_eq h (hfree.le_upper hc h)).imp id id

/-- A sequence of elementary collapses of cells is a sequence of collapses. -/
theorem cellCollapsesTo_of_reflTransGen {C D : Set X}
    (h : Relation.ReflTransGen ElementaryCellCollapse C D) : CellCollapsesTo C D := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans h.cellCollapsesTo

end Elementary

/-! ### One coordinate -/

variable {V W : Type*}

section Coordinate

variable [DecidableEq V] [DecidableEq W]

/-- The cell with the element `u` added to the factor at `x`. -/
def ProductComplex.addElement (u : W) (x : V) (c : V → NonemptyFinset W) : V → NonemptyFinset W :=
  Function.update c x ⟨insert u (c x).1, insert_nonempty _ _⟩

theorem ProductComplex.coe_addElement_self (u : W) (x : V) (c : V → NonemptyFinset W) :
    (addElement u x c x).1 = insert u (c x).1 := by simp [addElement]

theorem ProductComplex.addElement_of_ne (u : W) {x y : V} (h : y ≠ x) (c : V → NonemptyFinset W) :
    addElement u x c y = c y := by simp [addElement, h]

theorem ProductComplex.le_addElement (u : W) (x : V) (c : V → NonemptyFinset W) :
    c ≤ addElement u x c := by
  intro y
  by_cases h : y = x
  · subst h
    change (c y).1 ⊆ (addElement u y c y).1
    rw [coe_addElement_self]
    exact subset_insert _ _
  · rw [addElement_of_ne u h]

/-- A cell that contains `u` in the factor at `x`, and in this factor also another element `v`,
comes from a cell without `u` in this factor. -/
theorem ProductComplex.exists_addElement_eq {u v : W} (huv : u ≠ v) {x : V}
    {c : V → NonemptyFinset W} (hu : u ∈ (c x).1) (hv : v ∈ (c x).1) :
    ∃ d, addElement u x d = c ∧ u ∉ (d x).1 ∧ v ∈ (d x).1 ∧
      (d x).1 = (c x).1.erase u ∧ ∀ y, y ≠ x → d y = c y := by
  have hne : ((c x).1.erase u).Nonempty := ⟨v, mem_erase.2 ⟨huv.symm, hv⟩⟩
  refine ⟨Function.update c x ⟨_, hne⟩, ?_, ?_, ?_, ?_, fun y hy => Function.update_of_ne hy _ _⟩
  · funext y
    by_cases h : y = x
    · subst h
      refine Subtype.ext ?_
      rw [coe_addElement_self, Function.update_self]
      exact insert_erase hu
    · rw [addElement_of_ne u h, Function.update_of_ne h]
  · simp
  · simpa using ⟨huv.symm, hv⟩
  · simp

/-- Adding an element to one factor gives a cell that covers the given one. -/
theorem ProductComplex.covBy_addElement {u : W} {x : V} {c : V → NonemptyFinset W}
    (hu : u ∉ (c x).1) : c ⋖ addElement u x c := by
  refine ⟨(le_addElement u x c).lt_of_ne fun h => hu ?_, fun d hcd hd => ?_⟩
  · rw [h, coe_addElement_self]
    exact mem_insert_self _ _
  · have hoff (y : V) (hy : y ≠ x) : d y = c y :=
      le_antisymm (by simpa [addElement_of_ne u hy] using hd.le y) (hcd.le y)
    have h₁ : (c x).1 ⊆ (d x).1 := hcd.le x
    have h₂ : (d x).1 ⊆ insert u (c x).1 := coe_addElement_self u x c ▸ hd.le x
    by_cases hud : u ∈ (d x).1
    · refine hd.not_ge fun y => ?_
      by_cases hy : y = x
      · subst hy
        change (addElement u y c y).1 ⊆ (d y).1
        rw [coe_addElement_self]
        exact insert_subset hud h₁
      · rw [addElement_of_ne u hy, hoff y hy]
    · refine hcd.not_ge fun y => ?_
      by_cases hy : y = x
      · subst hy
        exact fun w hw => (mem_insert.1 (h₂ hw)).resolve_left fun h => hud (h ▸ hw)
      · rw [hoff y hy]

/-- **Removing an element from one factor.** Let `C` be a finite set of cells that contains with a
cell all smaller ones, and let `u ≠ v`. If `u` can be added to the factor at `x` of every cell of
`C` that contains `v` in this factor, then `C` collapses, by elementary collapses, to the set of the
cells that do not contain `v` in the factor at `x`. -/
theorem reflTransGen_elementaryCellCollapse_of_insert {u v : W} (huv : u ≠ v) (x : V)
    {C : Set (V → NonemptyFinset W)} (hC : C.Finite) (hlow : IsLowerSet C)
    (hadd : ∀ c ∈ C, v ∈ (c x).1 → addElement u x c ∈ C) :
    Relation.ReflTransGen ElementaryCellCollapse C {c | c ∈ C ∧ v ∉ (c x).1} := by
  induction hn : {c | c ∈ C ∧ v ∈ (c x).1}.ncard using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    have hfin : {c | c ∈ C ∧ v ∈ (c x).1}.Finite := hC.subset fun _ h => h.1
    by_cases hne : {c | c ∈ C ∧ v ∈ (c x).1}.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hne
      rw [show {c | c ∈ C ∧ v ∉ (c x).1} = C from
        Set.ext fun c => ⟨fun h => h.1, fun h => ⟨h, fun h' => hne c ⟨h, h'⟩⟩⟩]
    -- a maximal cell `τ` with `v ∈ τ x` and `u ∉ τ x`
    have hle {c d : V → NonemptyFinset W} (h₁ : (d x).1 = (c x).1.erase u)
        (h₂ : ∀ y, y ≠ x → d y = c y) : d ≤ c := by
      intro y
      by_cases hy : y = x
      · subst hy
        change (d y).1 ⊆ (c y).1
        rw [h₁]
        exact erase_subset _ _
      · rw [h₂ y hy]
    have hneA : {c | c ∈ C ∧ v ∈ (c x).1 ∧ u ∉ (c x).1}.Nonempty := by
      obtain ⟨c, hc, hv⟩ := hne
      by_cases hu : u ∈ (c x).1
      · obtain ⟨d, -, hud, hvd, h₁, h₂⟩ := exists_addElement_eq huv hu hv
        exact ⟨d, hlow (hle h₁ h₂) hc, hvd, hud⟩
      · exact ⟨c, hc, hv, hu⟩
    obtain ⟨τ, ⟨hτC, hvτ, huτ⟩, hmax⟩ :=
      (hfin.subset fun c hc => ⟨hc.1, hc.2.1⟩ :
        {c | c ∈ C ∧ v ∈ (c x).1 ∧ u ∉ (c x).1}.Finite).exists_maximal hneA
    have hσC := hadd τ hτC hvτ
    have hcov := covBy_addElement huτ
    have hvσ : v ∈ (addElement u x τ x).1 := le_addElement u x τ x hvτ
    -- every cell above `τ` is `τ` or `σ`
    have habove : ∀ c ∈ C, τ ≤ c → c = τ ∨ c = addElement u x τ := by
      intro c hc hτc
      have hvc : v ∈ (c x).1 := hτc x hvτ
      by_cases hu : u ∈ (c x).1
      · obtain ⟨d, hd, hud, hvd, h₁, h₂⟩ := exists_addElement_eq huv hu hvc
        have hτd : τ ≤ d := by
          intro y
          by_cases hy : y = x
          · subst hy
            change (τ y).1 ⊆ (d y).1
            rw [h₁]
            exact fun w hw => mem_erase.2 ⟨fun h => huτ (h ▸ hw), hτc y hw⟩
          · rw [h₂ y hy]
            exact hτc y
        have := le_antisymm (hmax ⟨hlow (hle h₁ h₂) hc, hvd, hud⟩ hτd) hτd
        exact Or.inr (by rw [← hd, this])
      · exact Or.inl (le_antisymm (hmax ⟨hc, hvc, hu⟩ hτc) hτc)
    have hstep : ElementaryCellCollapse C (C \ {τ, addElement u x τ}) :=
      ⟨τ, _, hcov, ⟨hτC, hσC, hcov.lt, fun c hc hτc => by
        rcases habove c hc hτc with rfl | rfl
        exacts [hcov.le, le_rfl]⟩, rfl⟩
    have hrest : {c | c ∈ C \ {τ, addElement u x τ} ∧ v ∉ (c x).1} = {c | c ∈ C ∧ v ∉ (c x).1} := by
      ext c
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
      rintro (rfl | rfl)
      exacts [h.2 hvτ, h.2 hvσ]
    refine .head hstep ?_
    rw [← hrest]
    refine ih _ ?_ (hC.subset Set.sdiff_subset) ?_ ?_ rfl
    · rw [← hn]
      refine Set.ncard_lt_ncard ⟨fun c hc => ⟨hc.1.1, hc.2⟩, fun h => ?_⟩ hfin
      exact (h ⟨hτC, hvτ⟩).1.2 (Or.inl rfl)
    · intro c d hdc hc
      refine ⟨hlow hdc hc.1, fun hd => hc.2 (habove c hc.1 ?_)⟩
      rcases hd with rfl | rfl
      exacts [hdc, hcov.le.trans hdc]
    · intro c hc hvc
      refine ⟨hadd c hc.1 hvc, ?_⟩
      rintro (h | h)
      · exact huτ (h ▸ coe_addElement_self u x c ▸ mem_insert_self _ _)
      · -- `c` lies below `σ` and contains `τ`, or it is `τ`
        have huc : (c x).1 = (τ x).1 ∨ u ∈ (c x).1 := by
          by_cases hu : u ∈ (c x).1
          · exact Or.inr hu
          · have := congrArg (fun e => (e x).1.erase u) h
            simp only [coe_addElement_self, erase_insert hu, erase_insert huτ] at this
            exact Or.inl this
        have hoff (y : V) (hy : y ≠ x) : c y = τ y := by
          rw [← addElement_of_ne u hy c, h, addElement_of_ne u hy]
        refine hc.2 (habove c hc.1 fun y => ?_)
        by_cases hy : y = x
        · subst hy
          change (τ y).1 ⊆ (c y).1
          rcases huc with huc | huc
          · rw [huc]
          · have := congrArg (fun e => (e y).1) h
            simp only [coe_addElement_self, insert_eq_of_mem huc] at this
            rw [this]
            exact subset_insert _ _
        · rw [hoff y hy]

end Coordinate

/-! ### Hom complexes -/

variable {t : V → V → Prop} {r : W → W → Prop} {u v : W}

/-- **Folds in the second argument, on the level of cells.** If `v` folds to `u` in the relation
`r`, then `Hom(t, r)` collapses, by elementary collapses of cells, to the subcomplex of the cells
whose sets do not contain `v`. -/
theorem IsFold.reflTransGen_elementaryCellCollapse_homCells [Finite V] [Finite W]
    (h : IsFold r u v) (t : V → V → Prop) :
    Relation.ReflTransGen ElementaryCellCollapse (homCells t r : Set (V → NonemptyFinset W))
      {c | c ∈ homCells t r ∧ ∀ x, v ∉ (c x).1} := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  suffices key : ∀ S : Finset V, Relation.ReflTransGen ElementaryCellCollapse
      (homCells t r : Set (V → NonemptyFinset W)) {c | c ∈ homCells t r ∧ ∀ x ∈ S, v ∉ (c x).1} by
    simpa using key univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
    exact .refl
  | insert x S hx ih =>
    refine ih.trans ?_
    have := reflTransGen_elementaryCellCollapse_of_insert h.ne x
      (C := {c | c ∈ homCells t r ∧ ∀ x ∈ S, v ∉ (c x).1}) (Set.toFinite _)
      (fun c d hdc hc => ⟨(homCells t r).lower hdc hc.1, fun y hy hv => hc.2 y hy (hdc y hv)⟩)
      fun c hc hv => ⟨?_, fun y hy => ?_⟩
    · convert this using 1
      ext c
      simp only [mem_insert, forall_eq_or_imp, Set.mem_ofPred_eq]
      tauto
    · -- `u` can be added wherever `v` occurs
      have hmem (y : V) (w : W) (hw : w ∈ (addElement u x c y).1) :
          w ∈ (c y).1 ∨ w = u ∧ v ∈ (c y).1 := by
        by_cases hy : y = x
        · subst hy
          rw [coe_addElement_self] at hw
          exact (mem_insert.1 hw).elim (fun h => Or.inr ⟨h, hv⟩) Or.inl
        · rw [addElement_of_ne u hy] at hw
          exact Or.inl hw
      intro a b hab w hw w' hw'
      rcases hmem a w hw with h₁ | ⟨rfl, h₁⟩ <;> rcases hmem b w' hw' with h₂ | ⟨rfl, h₂⟩
      · exact hc.1 a b hab w h₁ w' h₂
      · exact h.right _ (hc.1 a b hab w h₁ v h₂)
      · exact h.left _ (hc.1 a b hab v h₁ w' h₂)
      · exact h.right _ (h.left _ (hc.1 a b hab v h₁ v h₂))
    · have hyx : y ≠ x := fun e => hx (e ▸ hy)
      rw [addElement_of_ne u hyx]
      exact hc.2 y hy

/-- If `v` folds to `u` in the relation `r`, the cells of `Hom(t, r)` collapse to the cells whose
sets do not contain `v`. -/
theorem IsFold.cellCollapsesTo_homCells [Finite V] [Finite W] (h : IsFold r u v)
    (t : V → V → Prop) :
    CellCollapsesTo (homCells t r : Set (V → NonemptyFinset W))
      {c | c ∈ homCells t r ∧ ∀ x, v ∉ (c x).1} :=
  cellCollapsesTo_of_reflTransGen (h.reflTransGen_elementaryCellCollapse_homCells t)

/-- The cells of `Hom(t, r)` whose sets lie in `S` are the images of the cells of `Hom(t, r|S)`. -/
theorem setOf_forall_subset_homCells [DecidableEq W] (t : V → V → Prop) (r : W → W → Prop)
    (S : Set W) :
    {c | c ∈ homCells t r ∧ ∀ x, ((c x).1 : Set W) ⊆ S} =
      Set.range fun c : HomCell t (inducedRel r S) => (HomCell.map (inducedRel.val r S) c).1 := by
  classical
  ext c
  constructor
  · rintro ⟨hc, hS⟩
    refine ⟨⟨fun x => ⟨(c x).1.subtype (· ∈ S), ?_⟩, fun a b hab w hw w' hw' =>
      hc a b hab _ (mem_subtype.1 hw) _ (mem_subtype.1 hw')⟩, ?_⟩
    · obtain ⟨w, hw⟩ := (c x).2
      exact ⟨⟨w, hS x hw⟩, mem_subtype.2 hw⟩
    · refine funext fun x => Subtype.ext ?_
      ext w
      simp only [HomCell.map_apply, mem_image, mem_subtype, inducedRel.val_apply]
      exact ⟨by rintro ⟨w', hw', rfl⟩; exact hw', fun hw => ⟨⟨w, hS x hw⟩, hw, rfl⟩⟩
  · rintro ⟨c, rfl⟩
    refine ⟨(HomCell.map (inducedRel.val r S) c).2, fun x w hw => ?_⟩
    obtain ⟨w', -, rfl⟩ := mem_image.1 (mem_coe.1 hw)
    exact w'.2

/-- The cells of `Hom(t, r)` whose sets do not contain `v` are those of `Hom(t, r - v)`. -/
theorem setOf_forall_notMem_homCells [DecidableEq W] (t : V → V → Prop) (r : W → W → Prop)
    (v : W) :
    {c | c ∈ homCells t r ∧ ∀ x, v ∉ (c x).1} =
      Set.range fun c : HomCell t (inducedRel r {v}ᶜ) =>
        (HomCell.map (inducedRel.val r {v}ᶜ) c).1 := by
  rw [← setOf_forall_subset_homCells]
  simp only [Set.subset_compl_singleton_iff, mem_coe]

end TopComb
