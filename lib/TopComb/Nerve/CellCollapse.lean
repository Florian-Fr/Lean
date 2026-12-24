module

public import TopComb.Nerve.ClosureCollapse
import Mathlib.Data.Finset.Grade

/-!
# Collapses of cells and collapses of order complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 6.4, p. 94; collapses of complexes whose
cells are products of simplices are used from Chapter 11 on.

The cells of a complex are the elements of a set `C` in a partially ordered set, ordered by
inclusion. The complex is represented by its barycentric subdivision, the order complex of `C`.

* `TopComb.IsFreeCellPair C τ σ`: `τ < σ` are cells in `C`, and every cell above `τ` lies in `σ`.
  The corresponding collapse removes all cells above `τ`, that is, all cells between `τ` and `σ`.
* `TopComb.CellCollapsesTo C D`: a finite sequence of such collapses leads from `C` to `D`.
* `TopComb.cellCollapsesTo_faces_iff`: for the faces of a simplicial complex this is TauCeti's
  relation `CollapsesTo`; the collapse of a free pair is a sequence of elementary collapses
  (`TopComb.collapsesTo_deletion_of_isFreeCellPair`).
* `TopComb.Nerve.collapsesTo_fullSub_of_isFreeCellPair`: the collapse of a free pair is a collapse
  of order complexes if the cells of `σ` that do not contain `τ` have a collapsible order complex.
* `TopComb.Nerve.collapsesTo_fullSub_of_isFreeCellPair_pi`: this is always so for cells that are
  products of simplices. Such cells are functions `c` with `c v` a nonempty finite set for each `v`,
  ordered pointwise, and `C` is any finite set of them that is closed under smaller cells.
* `TopComb.Nerve.collapsesTo_fullSub_of_isFreeCellPair_of_orderIso`: the same in any poset if the
  cells of `σ` form the poset of a product of simplices.
* `TopComb.Nerve.collapsesTo_fullSub_of_cellCollapsesTo_pi`,
  `TopComb.Nerve.sameSimpleHomotopyType_of_cellCollapsesTo_pi`: the same for sequences of
  collapses.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb

namespace TopComb

variable {X : Type*} [PartialOrder X]

/-- **A free pair of cells.** `τ < σ` are cells in `C`, and every cell in `C` above `τ` lies below
`σ`. In particular `σ` is maximal, and it is the only maximal cell above `τ`. -/
structure IsFreeCellPair (C : Set X) (τ σ : X) : Prop where
  /-- The lower cell belongs to the complex. -/
  lower_mem : τ ∈ C
  /-- The upper cell belongs to the complex. -/
  upper_mem : σ ∈ C
  /-- The lower cell is a proper face of the upper cell. -/
  lt : τ < σ
  /-- All cells above the lower cell lie in the upper cell. -/
  le_upper : ∀ ⦃c⦄, c ∈ C → τ ≤ c → c ≤ σ

/-- `CellCollapsesTo C D`: the set `D` of cells arises from `C` by finitely many collapses. Each of
them removes, for a free pair `(τ, σ)`, all cells between `τ` and `σ`, which are the cells above
`τ`. -/
def CellCollapsesTo : Set X → Set X → Prop :=
  Relation.ReflTransGen fun C D => ∃ τ σ, IsFreeCellPair C τ σ ∧ D = {c | c ∈ C ∧ ¬ τ ≤ c}

/-- In a finite set of cells, `(τ, σ)` is a free pair if and only if `τ < σ` belong to the set and
`σ` is the only maximal cell above `τ`. -/
theorem isFreeCellPair_iff_forall_maximal {C : Set X} (hC : C.Finite) {τ σ : X} (hτ : τ ∈ C)
    (hlt : τ < σ) : IsFreeCellPair C τ σ ↔
      Maximal (· ∈ C) σ ∧ ∀ ρ, Maximal (· ∈ C) ρ → τ ≤ ρ → ρ = σ := by
  constructor
  · intro h
    have hmax : Maximal (· ∈ C) σ :=
      ⟨h.upper_mem, fun c hc hσc => h.le_upper hc (h.lt.le.trans hσc)⟩
    exact ⟨hmax, fun ρ hρ hτρ => hρ.eq_of_le hmax.prop (h.le_upper hρ.prop hτρ)⟩
  · rintro ⟨hσ, h⟩
    refine ⟨hτ, hσ.prop, hlt, fun c hc hτc => ?_⟩
    obtain ⟨ρ, hcρ, hρ⟩ := hC.exists_le_maximal hc
    exact hcρ.trans (h ρ hρ (hτc.trans hcρ)).le

/-! ### The cells of a simplicial complex -/

section Faces

variable {ι : Type*} [DecidableEq ι] {K L : PreAbstractSimplicialComplex ι}

/-- **A collapse of a simplicial complex that need not be elementary** is a sequence of elementary
collapses. -/
theorem collapsesTo_deletion_of_isFreeCellPair {τ σ : Finset ι}
    (h : IsFreeCellPair K.faces τ σ) : CollapsesTo K (deletion K τ) :=
  collapsesTo_deletion_of_forall_subset (K.isRelLowerSet_faces h.lower_mem).1 h.upper_mem h.lt
    fun _ hρ hτρ => h.le_upper hρ hτρ

omit [DecidableEq ι] in
/-- The elementary collapses are those in which `τ` has codimension one in `σ`. -/
theorem isFreePair_iff_isFreeCellPair_and_card {τ σ : Finset ι} :
    IsFreePair K τ σ ↔ IsFreeCellPair K.faces τ σ ∧ σ.card = τ.card + 1 := by
  constructor
  · intro h
    exact ⟨⟨h.lower_mem, h.upper_mem, h.lower_ssubset_upper,
      fun _ hc hτc => h.subset_upper_of_lower_subset hc hτc⟩,
      (Nat.covBy_iff_add_one_eq.1 (CovBy.card_finset h.covBy)).symm⟩
  · rintro ⟨h, hcard⟩
    refine ⟨h.lower_mem, h.upper_mem, h.lt, fun ω hω hτω => ?_⟩
    have hωσ := h.le_upper hω hτω
    rcases hτω.eq_or_ssubset with rfl | hlt
    · exact Or.inl rfl
    · refine Or.inr (Finset.eq_of_subset_of_card_le hωσ ?_)
      have := Finset.card_lt_card hlt
      omega

/-- For simplicial complexes the sequences of collapses of cells are the sequences of elementary
collapses. -/
theorem cellCollapsesTo_faces_iff : CellCollapsesTo K.faces L.faces ↔ CollapsesTo K L := by
  constructor
  · intro h
    have key : ∀ {C D : Set (Finset ι)}, CellCollapsesTo C D →
        ∀ K L : PreAbstractSimplicialComplex ι, K.faces = C → L.faces = D → CollapsesTo K L := by
      intro C D h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro K L hK hL
        obtain rfl : K = L := PreAbstractSimplicialComplex.ext (hK.trans hL.symm)
        exact .refl _
      | head hstep _ ih =>
        intro K L hK hL
        obtain ⟨τ, σ, hfree, rfl⟩ := hstep
        subst hK
        exact (collapsesTo_deletion_of_isFreeCellPair hfree).trans
          (ih _ _ (Set.ext fun ρ => mem_deletion) hL)
    exact key h K L rfl rfl
  · intro h
    induction h using CollapsesTo.trans_induction_on with
    | refl K => exact Relation.ReflTransGen.refl
    | @single K L h =>
      obtain ⟨τ, σ, hfree, -, hL⟩ := h.exists_pair
      refine Relation.ReflTransGen.single ⟨τ, σ, (isFreePair_iff_isFreeCellPair_and_card.1 hfree).1,
        Set.ext fun ρ => ?_⟩
      exact (hL ρ).trans (mem_deletion_of_isFreePair K hfree).symm
    | trans _ _ ih ih' => exact Relation.ReflTransGen.trans ih ih'

end Faces

namespace Nerve

/-! ### A free pair in a general set of cells -/

/-- **The collapse of a free pair of cells.** If the cells of `σ` that do not contain `τ` have a
collapsible order complex, the order complex of `C` collapses to that of the cells that do not
contain `τ`. -/
theorem collapsesTo_fullSub_of_isFreeCellPair {C : Set X} (hC : C.Finite) {τ σ : X}
    (h : IsFreeCellPair C τ σ)
    (hcol : Collapsible (fullSub (orderComplex X).toPreAbstractSimplicialComplex
      {c | c ∈ C ∧ c ≤ σ ∧ ¬ τ ≤ c})) :
    CollapsesTo (fullSub (orderComplex X).toPreAbstractSimplicialComplex C)
      (fullSub (orderComplex X).toPreAbstractSimplicialComplex {c | c ∈ C ∧ ¬ τ ≤ c}) := by
  -- First remove the cells between `τ` and `σ` other than `σ`: they are dominated by `σ`.
  have h₁ : CollapsesTo (fullSub (orderComplex X).toPreAbstractSimplicialComplex C)
      (fullSub (orderComplex X).toPreAbstractSimplicialComplex
        {c | c ∈ C ∧ (τ ≤ c → c = σ)}) := by
    refine collapsesTo_fullSub_of_exists_dominated hC (fun _ h => h.1) fun S' hS' _ hne => ?_
    obtain ⟨x, hxS, hx⟩ := hne
    have hxC := hS' hxS
    have hτx : τ ≤ x := by
      by_contra hτx
      exact hx ⟨hxC, fun h => (hτx h).elim⟩
    have hxσ := h.le_upper hxC hτx
    refine ⟨x, ⟨hxS, hx⟩, σ, ⟨h.upper_mem, fun _ => rfl⟩, Or.inr hxσ, fun y hy hyx => Or.inl ?_⟩
    exact hyx.elim (fun hyx => hyx.trans hxσ) fun hxy => h.le_upper (hS' hy) (hτx.trans hxy)
  -- Then remove `σ`, whose link consists of the cells of `σ` that do not contain `τ`.
  have hσ : σ ∈ {c | c ∈ C ∧ (τ ≤ c → c = σ)} := ⟨h.upper_mem, fun _ => rfl⟩
  have hlink : {y | y ∈ {c | c ∈ C ∧ (τ ≤ c → c = σ)} ∧ (y < σ ∨ σ < y)} =
      {c | c ∈ C ∧ c ≤ σ ∧ ¬ τ ≤ c} := by
    ext y
    constructor
    · rintro ⟨⟨hy, hy'⟩, hlt | hlt⟩
      · exact ⟨hy, hlt.le, fun hτy => hlt.ne (hy' hτy)⟩
      · exact (hlt.not_ge (h.le_upper hy (h.lt.le.trans hlt.le))).elim
    · rintro ⟨hy, hyσ, hτy⟩
      exact ⟨⟨hy, fun h => (hτy h).elim⟩, Or.inl (lt_of_le_of_ne hyσ fun e => hτy (e ▸ h.lt.le))⟩
  have h₂ := collapsesTo_fullSub_diff_singleton hσ (hlink ▸ hcol)
  have hdiff : {c | c ∈ C ∧ (τ ≤ c → c = σ)} \ {σ} = {c | c ∈ C ∧ ¬ τ ≤ c} := by
    ext y
    constructor
    · rintro ⟨⟨hy, hy'⟩, hne⟩
      exact ⟨hy, fun hτy => hne (hy' hτy)⟩
    · rintro ⟨hy, hτy⟩
      exact ⟨⟨hy, fun h => (hτy h).elim⟩, fun e => hτy ((e : y = σ) ▸ h.lt.le)⟩
  rw [hdiff] at h₂
  exact h₁.trans h₂

/-! ### Cells that are products of simplices -/

section Pi

variable {V : Type*} {W : V → Type*}

/-- **The proper part of a product of simplices.** Let `τ < σ` be products of nonempty finite sets.
The order complex of the products of nonempty finite sets inside `σ` that do not contain `τ` is
collapsible. -/
theorem collapsible_fullSub_pi_not_le {τ σ : ∀ v, Finset (W v)} (hτ : ∀ v, (τ v).Nonempty)
    (hlt : τ < σ) (hfin : {c : ∀ v, Finset (W v) | (∀ v, (c v).Nonempty) ∧ c ≤ σ}.Finite) :
    Collapsible (fullSub (orderComplex (∀ v, Finset (W v))).toPreAbstractSimplicialComplex
      {c | (∀ v, (c v).Nonempty) ∧ c ≤ σ ∧ ¬ τ ≤ c}) := by
  classical
  obtain ⟨hle, v₀, hv₀⟩ := Pi.lt_def.1 hlt
  obtain ⟨w₀, hwσ, hwτ⟩ := Finset.exists_of_ssubset hv₀
  let A : Set (∀ v, Finset (W v)) := {c | (∀ v, (c v).Nonempty) ∧ c ≤ σ ∧ ¬ τ ≤ c}
  have hA : A.Finite := hfin.subset fun c hc => ⟨hc.1, hc.2.1⟩
  -- Add the vertex `w₀` in the factor `v₀`.
  have h₁ : CollapsesTo
      (fullSub (orderComplex (∀ v, Finset (W v))).toPreAbstractSimplicialComplex A)
      (fullSub (orderComplex (∀ v, Finset (W v))).toPreAbstractSimplicialComplex
        {c | c ∈ A ∧ w₀ ∈ c v₀}) := by
    refine collapsesTo_fullSub_of_ascending hA (fun _ h => h.1)
      (fun c => Function.update c v₀ (insert w₀ (c v₀))) ?_ ?_ ?_ ?_
    · intro c _ d _ hcd
      exact update_le_update_iff.2 ⟨Finset.insert_subset_insert _ (hcd v₀), fun v _ => hcd v⟩
    · rintro c ⟨hne, hcσ, hτc⟩
      refine ⟨⟨fun v => ?_, ?_, fun h => hτc fun v => ?_⟩, by simp⟩
      · by_cases hv : v = v₀
        · subst hv
          simp
        · simpa [Function.update_of_ne hv] using hne v
      · exact update_le_iff.2 ⟨Finset.insert_subset hwσ (hcσ v₀), fun v _ => hcσ v⟩
      · by_cases hv : v = v₀
        · subst hv
          intro w hw
          have := h v hw
          simp only [Function.update_self] at this
          exact (Finset.mem_insert.1 this).resolve_left fun e => hwτ (e ▸ hw)
        · simpa [Function.update_of_ne hv] using h v
    · rintro c ⟨-, hc⟩
      simp [Finset.insert_eq_of_mem hc]
    · intro c _
      exact le_update_iff.2 ⟨Finset.subset_insert _ _, fun _ _ => le_rfl⟩
  -- Remove all other vertices in the factor `v₀`.
  have h₂ : CollapsesTo (fullSub (orderComplex (∀ v, Finset (W v))).toPreAbstractSimplicialComplex
        {c | c ∈ A ∧ w₀ ∈ c v₀})
      (fullSub (orderComplex (∀ v, Finset (W v))).toPreAbstractSimplicialComplex
        {c | c ∈ A ∧ c v₀ = {w₀}}) := by
    refine collapsesTo_fullSub_of_descending (hA.subset fun _ h => h.1)
      (fun c h => ⟨h.1, h.2 ▸ Finset.mem_singleton_self _⟩)
      (fun c => Function.update c v₀ {w₀}) ?_ ?_ ?_ ?_
    · intro c _ d _ hcd
      exact update_le_update_iff.2 ⟨le_rfl, fun v _ => hcd v⟩
    · rintro c ⟨⟨hne, hcσ, hτc⟩, -⟩
      refine ⟨⟨fun v => ?_, ?_, fun h => ?_⟩, by simp⟩
      · by_cases hv : v = v₀
        · subst hv
          simp
        · simpa [Function.update_of_ne hv] using hne v
      · exact update_le_iff.2 ⟨Finset.singleton_subset_iff.2 hwσ, fun v _ => hcσ v⟩
      · obtain ⟨w, hw⟩ := hτ v₀
        have := h v₀ hw
        simp only [Function.update_self] at this
        exact hwτ (Finset.mem_singleton.1 this ▸ hw)
    · rintro c ⟨-, hc⟩
      simp [← hc]
    · rintro c ⟨-, hc⟩
      exact update_le_iff.2 ⟨Finset.singleton_subset_iff.2 hc, fun _ _ => le_rfl⟩
  -- What remains has a largest element.
  refine .of_collapsesTo (h₁.trans h₂) ?_
  refine collapsible_fullSub_of_comparable (c := Function.update σ v₀ {w₀})
    (hA.subset fun _ h => h.1) ⟨⟨fun v => ?_, ?_, fun h => ?_⟩, by simp⟩ ?_
  · by_cases hv : v = v₀
    · subst hv
      simp
    · simpa [Function.update_of_ne hv] using (hτ v).mono (hle v)
  · exact update_le_iff.2 ⟨Finset.singleton_subset_iff.2 hwσ, fun _ _ => le_rfl⟩
  · obtain ⟨w, hw⟩ := hτ v₀
    have := h v₀ hw
    simp only [Function.update_self] at this
    exact hwτ (Finset.mem_singleton.1 this ▸ hw)
  · rintro c ⟨⟨-, hcσ, -⟩, hc⟩
    exact Or.inl (le_update_iff.2 ⟨hc.le, fun v _ => hcσ v⟩)

/-- **Free pairs whose upper cell is a product of simplices.** Let `C` be a finite set in any poset
and `(τ, σ)` a free pair such that the cells of `σ` form a poset isomorphic to that of the products
of nonempty finite sets inside a fixed product `s`. Then the order complex of `C` collapses to that
of the cells that do not contain `τ`. The cells of `C` may meet in more than one cell, as in a
regular generalized simplicial complex. -/
theorem collapsesTo_fullSub_of_isFreeCellPair_of_orderIso {C : Set X} (hC : C.Finite) {τ σ : X}
    (h : IsFreeCellPair C τ σ) (s : ∀ v, Finset (W v))
    (e : {c : X // c ∈ C ∧ c ≤ σ} ≃o
      {c : ∀ v, Finset (W v) // (∀ v, (c v).Nonempty) ∧ c ≤ s}) :
    CollapsesTo (fullSub (orderComplex X).toPreAbstractSimplicialComplex C)
      (fullSub (orderComplex X).toPreAbstractSimplicialComplex {c | c ∈ C ∧ ¬ τ ≤ c}) := by
  refine collapsesTo_fullSub_of_isFreeCellPair hC h ?_
  let t := e ⟨τ, h.lower_mem, h.lt.le⟩
  have hfin' : Finite {c : X // c ∈ C ∧ c ≤ σ} := (hC.subset fun _ h => h.1 :
    {c | c ∈ C ∧ c ≤ σ}.Finite)
  have hfin : {c : ∀ v, Finset (W v) | (∀ v, (c v).Nonempty) ∧ c ≤ s}.Finite :=
    Finite.of_equiv _ e.toEquiv
  have hts : t.1 < s := by
    have hlt : t < e ⟨σ, h.upper_mem, le_rfl⟩ := e.lt_iff_lt.2 h.lt
    exact (Subtype.coe_lt_coe.2 hlt).trans_le (e ⟨σ, h.upper_mem, le_rfl⟩).2.2
  have hcol := collapsible_fullSub_pi_not_le t.2.1 hts hfin
  let f : {c : X // c ∈ C ∧ c ≤ σ ∧ ¬ τ ≤ c} ≃o
      {c : ∀ v, Finset (W v) // (∀ v, (c v).Nonempty) ∧ c ≤ s ∧ ¬ t.1 ≤ c} :=
    { toFun := fun c => ⟨(e ⟨c.1, c.2.1, c.2.2.1⟩).1, (e ⟨c.1, c.2.1, c.2.2.1⟩).2.1,
        (e ⟨c.1, c.2.1, c.2.2.1⟩).2.2, fun hle => c.2.2.2 (e.le_iff_le.1 hle)⟩
      invFun := fun c => ⟨(e.symm ⟨c.1, c.2.1, c.2.2.1⟩).1, (e.symm ⟨c.1, c.2.1, c.2.2.1⟩).2.1,
        (e.symm ⟨c.1, c.2.1, c.2.2.1⟩).2.2, fun hle => c.2.2.2 (by
          have := e.le_iff_le.2 (show (⟨τ, h.lower_mem, h.lt.le⟩ : {c : X // c ∈ C ∧ c ≤ σ}) ≤
            e.symm ⟨c.1, c.2.1, c.2.2.1⟩ from hle)
          rwa [e.apply_symm_apply] at this)⟩
      left_inv := fun c => Subtype.ext (by simp)
      right_inv := fun c => Subtype.ext (by simp)
      map_rel_iff' := fun {a b} => e.le_iff_le (x := ⟨a.1, a.2.1, a.2.2.1⟩)
        (y := ⟨b.1, b.2.1, b.2.2.1⟩) }
  have h₁ := collapsible_fullSub_range_iff (OrderEmbedding.subtype fun c : X =>
    c ∈ C ∧ c ≤ σ ∧ ¬ τ ≤ c)
  have h₂ := collapsible_fullSub_range_iff (OrderEmbedding.subtype fun c : ∀ v, Finset (W v) =>
    (∀ v, (c v).Nonempty) ∧ c ≤ s ∧ ¬ t.1 ≤ c)
  have hr₁ : Set.range (OrderEmbedding.subtype fun c : X => c ∈ C ∧ c ≤ σ ∧ ¬ τ ≤ c) =
      {c | c ∈ C ∧ c ≤ σ ∧ ¬ τ ≤ c} := Subtype.range_val_subtype
  have hr₂ : Set.range (OrderEmbedding.subtype fun c : ∀ v, Finset (W v) =>
      (∀ v, (c v).Nonempty) ∧ c ≤ s ∧ ¬ t.1 ≤ c) =
      {c | (∀ v, (c v).Nonempty) ∧ c ≤ s ∧ ¬ t.1 ≤ c} := Subtype.range_val_subtype
  rw [hr₁] at h₁
  rw [hr₂] at h₂
  exact h₁.2 ((collapsible_orderComplex_congr f).2 (h₂.1 hcol))

/-- **A collapse of cells that are products of simplices is a collapse of the barycentric
subdivisions.** Let `C` be a finite set of functions `c` with values nonempty finite sets, closed
under smaller functions of this kind. If `(τ, σ)` is a free pair of cells, the order complex of `C`
collapses to that of the cells that do not contain `τ`. -/
theorem collapsesTo_fullSub_of_isFreeCellPair_pi {C : Set (∀ v, Finset (W v))} (hC : C.Finite)
    (hne : ∀ c ∈ C, ∀ v, (c v).Nonempty)
    (hlow : ∀ c ∈ C, ∀ d ≤ c, (∀ v, (d v).Nonempty) → d ∈ C) {τ σ : ∀ v, Finset (W v)}
    (h : IsFreeCellPair C τ σ) :
    CollapsesTo (fullSub (orderComplex (∀ v, Finset (W v))).toPreAbstractSimplicialComplex C)
      (fullSub (orderComplex (∀ v, Finset (W v))).toPreAbstractSimplicialComplex
        {c | c ∈ C ∧ ¬ τ ≤ c}) := by
  refine collapsesTo_fullSub_of_isFreeCellPair hC h ?_
  have hset : {c | c ∈ C ∧ c ≤ σ ∧ ¬ τ ≤ c} =
      {c | (∀ v, (c v).Nonempty) ∧ c ≤ σ ∧ ¬ τ ≤ c} := by
    ext c
    exact ⟨fun hc => ⟨hne c hc.1, hc.2⟩, fun hc => ⟨hlow σ h.upper_mem c hc.2.1 hc.1, hc.2⟩⟩
  rw [hset]
  exact collapsible_fullSub_pi_not_le (hne τ h.lower_mem) h.lt
    (hC.subset fun c hc => hlow σ h.upper_mem c hc.2 hc.1)

/-- **Sequences of collapses of cells that are products of simplices** are sequences of elementary
collapses of the barycentric subdivisions. -/
theorem collapsesTo_fullSub_of_cellCollapsesTo_pi {C D : Set (∀ v, Finset (W v))} (hC : C.Finite)
    (hne : ∀ c ∈ C, ∀ v, (c v).Nonempty)
    (hlow : ∀ c ∈ C, ∀ d ≤ c, (∀ v, (d v).Nonempty) → d ∈ C) (h : CellCollapsesTo C D) :
    CollapsesTo (fullSub (orderComplex (∀ v, Finset (W v))).toPreAbstractSimplicialComplex C)
      (fullSub (orderComplex (∀ v, Finset (W v))).toPreAbstractSimplicialComplex D) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl _
  | @head C C' hstep _ ih =>
    obtain ⟨τ, σ, hfree, rfl⟩ := hstep
    refine (collapsesTo_fullSub_of_isFreeCellPair_pi hC hne hlow hfree).trans
      (ih (hC.subset fun _ h => h.1) (fun c hc => hne c hc.1) fun c hc d hdc hd => ?_)
    exact ⟨hlow c hc.1 d hdc hd, fun h => hc.2 (h.trans hdc)⟩

/-- If one complex of products of simplices collapses to another, their barycentric subdivisions
have the same simple homotopy type. Here the barycentric subdivisions are the order complexes of
the sets of cells. -/
theorem sameSimpleHomotopyType_of_cellCollapsesTo_pi {C D : Set (∀ v, Finset (W v))}
    (hC : C.Finite) (hne : ∀ c ∈ C, ∀ v, (c v).Nonempty)
    (hlow : ∀ c ∈ C, ∀ d ≤ c, (∀ v, (d v).Nonempty) → d ∈ C) (h : CellCollapsesTo C D) :
    SameSimpleHomotopyType (orderComplex C).toPreAbstractSimplicialComplex
      (orderComplex D).toPreAbstractSimplicialComplex := by
  have hcol := collapsesTo_fullSub_of_cellCollapsesTo_pi hC hne hlow h
  have hD : D.Finite := by
    refine hC.subset fun d hd => ?_
    have hmem : ({d} : Finset (∀ v, Finset (W v))) ∈
        fullSub (orderComplex (∀ v, Finset (W v))).toPreAbstractSimplicialComplex D :=
      ⟨(orderComplex _).singleton_mem d, by simpa using hd⟩
    simpa using (hcol.le hmem).2
  exact ((sameSimpleHomotopyType_orderComplex_fullSub hC).trans
    (.of_collapsesTo (finite_faces_fullSub _ hC) hcol)).trans
      (sameSimpleHomotopyType_orderComplex_fullSub hD).symm

end Pi

end Nerve

end TopComb
