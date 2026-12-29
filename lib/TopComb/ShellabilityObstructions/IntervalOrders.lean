module

public import TopComb.LexShelling.Intervals
public import TopComb.LexShelling.Products

/-!
# Interval orders

An interval order is a poset whose elements can be represented by closed intervals of a linear order
such that `x < y` if and only if the interval of `x` lies entirely before that of `y`. Equivalently,
`a < b` and `c < d` imply `a < d` or `c < b`; that is, there is no induced subposet that consists of
two disjoint chains with two elements each.

In an interval order the sets `{y | a < y}` are linearly ordered by inclusion. If the elements that
cover `x` are listed such that these sets decrease, the list is a recursive atom ordering. Hence
finite bounded interval orders are CL-shellable. In the chains from `⊥` to `⊤` that are falling
for the corresponding labeling the first atom `a₀` does not occur, and every falling chain from
another atom to `⊤` extends to a falling chain from `⊥`. This gives a recursion for the Betti
numbers.

## Main results

* `TopComb.IsIntervalOrder`, `TopComb.isIntervalOrder_iff_exists_intervals`: the condition on pairs
  of relations and the representation by intervals.
* `TopComb.IsIntervalOrder.isCLShellable`: **finite bounded interval orders are CL-shellable.**
* `TopComb.IsIntervalOrder.isNonpureShellable_orderComplex`: **finite interval orders are
  shellable.**
* `TopComb.IsIntervalOrder.properBetti_eq_sum`: **the recursion for the Betti numbers.**

## References

* M. L. Wachs, *Obstructions to shellability*, arXiv:math/9707216, Proposition 10, Theorem 11,
  Corollary 12.
* A. Björner, M. L. Wachs, *Shellable nonpure complexes and posets. I*, Trans. Amer. Math. Soc. 348
  (1996), 1299–1327.
-/

@[expose] public section

open CategoryTheory SSet Simplicial TauCeti.AbstractSimplicialComplex

universe w v u

namespace TopComb

open LexShelling AcyclicCat ArrowChain

/-- An **interval order** is a poset without an induced subposet that consists of two disjoint
chains with two elements each: if `a < b` and `c < d`, then `a < d` or `c < b`. For the
representation by intervals see `isIntervalOrder_iff_exists_intervals`. -/
def IsIntervalOrder (P : Type u) [Preorder P] : Prop :=
  ∀ a b c d : P, a < b → c < d → a < d ∨ c < b

section Representation

variable {P : Type u} [PartialOrder P]

/-- A poset is an interval order if and only if there are closed intervals `[l x, r x]` of a linear
order such that `x < y` if and only if `r x < l y`. -/
theorem isIntervalOrder_iff_exists_intervals : IsIntervalOrder P ↔
    ∃ (L : Type u) (_ : LinearOrder L) (l r : P → L), (∀ x, l x ≤ r x) ∧
      ∀ x y, x < y ↔ r x < l y := by
  classical
  constructor
  · intro h
    -- unions of the sets of elements below an element
    let U : Set P → Set P := fun Y => {z | ∃ y ∈ Y, z < y}
    let L : Type u := {s : Set P // ∃ Y, s = U Y}
    have htot : ∀ s t : L, s ≤ t ∨ t ≤ s := by
      rintro ⟨_, Y, rfl⟩ ⟨_, Z, rfl⟩
      by_contra hcon
      obtain ⟨h₁, h₂⟩ := not_or.mp hcon
      obtain ⟨a, ⟨y, hy, hay⟩, ha⟩ := Set.not_subset.mp h₁
      obtain ⟨c, ⟨z, hz, hcz⟩, hc⟩ := Set.not_subset.mp h₂
      rcases h a y c z hay hcz with h | h
      · exact ha ⟨z, hz, h⟩
      · exact hc ⟨y, hy, h⟩
    let inst : LinearOrder L :=
      { (inferInstance : PartialOrder L) with
        le_total := htot
        toDecidableLE := Classical.decRel _ }
    refine ⟨L, inst, fun x => ⟨U {x}, _, rfl⟩, fun x => ⟨U {y | ¬ x < y}, _, rfl⟩, fun x => ?_,
      fun x y => ⟨fun hxy => lt_of_le_not_ge ?_ fun hle => ?_, fun hlt => ?_⟩⟩
    · rintro z ⟨_, rfl, hz⟩
      exact ⟨_, lt_irrefl _, hz⟩
    · rintro z ⟨y', hy', hz⟩
      exact ⟨y, rfl, (h x y z y' hxy hz).resolve_left hy'⟩
    · obtain ⟨y', hy', hx⟩ := hle ⟨y, rfl, hxy⟩
      exact hy' hx
    · by_contra hxy
      refine absurd hlt (not_lt_of_ge ?_)
      rintro z ⟨_, rfl, hz⟩
      exact ⟨_, hxy, hz⟩
  · rintro ⟨L, _, l, r, -, h⟩ a b c d hab hcd
    rw [h] at hab hcd
    rw [h a d, h c b]
    rcases le_total (l b) (l d) with h' | h'
    · exact .inl (hab.trans_le h')
    · exact .inr (hcd.trans_le h')

/-- Induced subposets of interval orders are interval orders. -/
theorem IsIntervalOrder.of_orderEmbedding {Q : Type v} [PartialOrder Q] (h : IsIntervalOrder Q)
    (ι : P ↪o Q) : IsIntervalOrder P := fun a b c d hab hcd => by
  have := h (ι a) (ι b) (ι c) (ι d) (ι.lt_iff_lt.mpr hab) (ι.lt_iff_lt.mpr hcd)
  rwa [ι.lt_iff_lt, ι.lt_iff_lt] at this

/-- An interval order with an additional least and an additional greatest element is an interval
order. -/
theorem IsIntervalOrder.withBot_withTop (h : IsIntervalOrder P) :
    IsIntervalOrder (WithBot (WithTop P)) := by
  have h₁ : IsIntervalOrder (WithTop P) := by
    intro a b c d hab hcd
    lift a to P using hab.ne_top
    lift c to P using hcd.ne_top
    cases b with
    | top => exact .inr (WithTop.coe_lt_top c)
    | coe b =>
      cases d with
      | top => exact .inl (WithTop.coe_lt_top a)
      | coe d =>
        simp only [WithTop.coe_lt_coe] at *
        exact h a b c d hab hcd
  intro a b c d hab hcd
  lift b to WithTop P using hab.ne_bot
  lift d to WithTop P using hcd.ne_bot
  cases a with
  | bot => exact .inl (WithBot.bot_lt_coe d)
  | coe a =>
    cases c with
    | bot => exact .inr (WithBot.bot_lt_coe b)
    | coe c =>
      simp only [WithBot.coe_lt_coe] at *
      exact h₁ a b c d hab hcd

end Representation

/-! ### Recursive atom orderings -/

namespace IsIntervalOrder

section Atoms

variable {Q : Type u} [PartialOrder Q] {x a₀ : Q}

/-- In a finite interval order there is a list of the elements that cover `x` in which the sets
`{y | a < y}` decrease. Every element for which this set is greatest can be put in front. -/
theorem exists_list [Finite Q] (h : IsIntervalOrder Q) (ha₀ : x ⋖ a₀)
    (hmin : ∀ a, x ⋖ a → ∀ y, a < y → a₀ < y) :
    ∃ l : List Q, (a₀ :: l).Nodup ∧ (∀ a, a ∈ a₀ :: l ↔ x ⋖ a) ∧
      (a₀ :: l).Pairwise fun a b => ∀ y, b < y → a < y := by
  classical
  let r : Q → Q → Prop := fun a b => ∀ y, b < y → a < y
  have : Std.Total r := ⟨fun a b => by
    by_contra hcon
    simp only [r, not_or, not_forall] at hcon
    obtain ⟨⟨y, hy, hy'⟩, z, hz, hz'⟩ := hcon
    exact (h _ _ _ _ hy hz).elim hz' hy'⟩
  have : IsTrans Q r := ⟨fun a b c hab hbc y hy => hab y (hbc y hy)⟩
  have hfin := Set.toFinite {a | x ⋖ a ∧ a ≠ a₀}
  have hp := List.perm_insertionSort r hfin.toFinset.toList
  have hmem : ∀ a, a ∈ hfin.toFinset.toList.insertionSort r ↔ x ⋖ a ∧ a ≠ a₀ := fun a => by
    rw [hp.mem_iff, Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨_, List.nodup_cons.mpr ⟨fun h' => ((hmem _).mp h').2 rfl,
    hp.nodup_iff.mpr (Finset.nodup_toList _)⟩, fun a => ?_, List.pairwise_cons.mpr
    ⟨fun a ha => hmin a ((hmem a).mp ha).1, List.pairwise_insertionSort r _⟩⟩
  rw [List.mem_cons, hmem]
  by_cases e : a = a₀
  · simp [e, ha₀]
  · simp [e]

/-- In a finite interval order, one of the elements that cover `x` lies below all elements that are
greater than one of the others. -/
theorem exists_minimal [Finite Q] (h : IsIntervalOrder Q) (hx : ∃ a, x ⋖ a) :
    ∃ a₀, x ⋖ a₀ ∧ ∀ a, x ⋖ a → ∀ y, a < y → a₀ < y := by
  obtain ⟨a₀, ha₀, hmax⟩ := (Set.toFinite {a | x ⋖ a}).exists_maximalFor (fun a => Set.Ioi a) _ hx
  refine ⟨a₀, ha₀, fun a ha y hy => ?_⟩
  by_contra hcon
  refine hcon (hmax ha (fun z hz => ?_) hy)
  exact (h _ _ _ _ hy hz).resolve_right hcon

/-- **Recursive atom orderings of interval orders.** Every list of the elements that cover `x` in
which the sets `{y | a < y}` decrease is a recursive atom ordering. -/
theorem isRecursiveAtomOrder [Finite Q] (h : IsIntervalOrder Q) {l : List Q} (hl : l.Nodup)
    (hmem : ∀ a, a ∈ l ↔ x ⋖ a) (hdec : l.Pairwise fun a b => ∀ y, b < y → a < y) :
    IsRecursiveAtomOrder x l := by
  induction x using WellFoundedGT.induction generalizing l with
  | ind x ih =>
    have hnext : ∀ a, ∃ l : List Q, l.Nodup ∧ (∀ b, b ∈ l ↔ a ⋖ b) ∧
        l.Pairwise fun a b => ∀ y, b < y → a < y := fun a => by
      by_cases ha : ∃ b, a ⋖ b
      · obtain ⟨b, hb, hmin⟩ := h.exists_minimal ha
        obtain ⟨l, hl⟩ := h.exists_list hb hmin
        exact ⟨_, hl⟩
      · exact ⟨[], List.nodup_nil, fun b => by simpa using fun hb => ha ⟨b, hb⟩, .nil⟩
    choose next h₁ h₂ h₃ using hnext
    have hlt : ∀ u a v, l = u ++ a :: v → ∀ b ∈ u, ∀ y, a < y → b < y := by
      rintro u a v rfl b hb
      exact (List.pairwise_append.mp hdec).2.2 b hb a (List.mem_cons_self ..)
    refine .intro next hl hmem (fun a ha => ih a ha.lt (h₁ a) (h₂ a) (h₃ a)) ?_ ?_
    · rintro u a v e
      cases u with
      | nil => exact ⟨[], next a, rfl, by simp, by simp⟩
      | cons b u => exact ⟨next a, [], (List.append_nil _).symm, fun z hz => ⟨b, by simp,
          hlt _ a v e b (by simp) z ((h₂ a z).mp hz).lt⟩, by simp⟩
    · intro u a v e b hb y hay _
      obtain ⟨z, hz, hzy⟩ := exists_covBy_le_of_lt hay
      exact ⟨z, hz, hzy, b, hb, hlt u a v e b hb z hz.lt⟩

/-- **Theorem 11 of arXiv:math/9707216** (M. L. Wachs). Every finite bounded interval order is
CL-shellable. -/
theorem isCLShellable [Finite Q] [BoundedOrder Q] (h : IsIntervalOrder Q) : IsCLShellable Q := by
  refine isCLShellable_iff.mpr ?_
  by_cases ha : ∃ b, (⊥ : Q) ⋖ b
  · obtain ⟨b, hb, hmin⟩ := h.exists_minimal ha
    obtain ⟨l, h₁, h₂, h₃⟩ := h.exists_list hb hmin
    exact ⟨_, h.isRecursiveAtomOrder h₁ h₂ h₃⟩
  · exact ⟨[], h.isRecursiveAtomOrder List.nodup_nil
      (fun b => by simpa using fun hb => ha ⟨b, hb⟩) .nil⟩

end Atoms

/-- **Proposition 10 of arXiv:math/9707216** (L. Billera and A. Meyers, with a proof by recursive
atom orderings as in Theorem 11). The order complex of every finite interval order is shellable, not
necessarily pure. -/
theorem isNonpureShellable_orderComplex {P : Type u} [PartialOrder P] [Finite P] [Nonempty P]
    (h : IsIntervalOrder P) :
    IsNonpureShellable (orderComplex P).toPreAbstractSimplicialComplex := by
  have : Finite (WithBot (WithTop P)) := inferInstanceAs (Finite (Option (Option P)))
  obtain ⟨l, hl⟩ := isCLShellable_iff.mp h.withBot_withTop.isCLShellable
  refine hl.isNonpureShellable_orderComplex
    (ι := WithTop.coeOrderHom.trans WithBot.coeOrderHom) fun x => ?_
  cases x with
  | bot => simp
  | coe x =>
    cases x with
    | top => simp
    | coe x => simp

end IsIntervalOrder

/-! ### Betti numbers -/

section Betti

variable (R : Type w) [Ring R]

open Classical in
/-- The reduced Betti number of the order complex of the poset `P` in degree `i`, with coefficients
in `R`: the rank of the reduced cohomology of the nerve. In degree `-1` it is `1` if `P` is empty
and `0` otherwise. -/
noncomputable def properBetti (P : Type u) [Preorder P] (i : ℤ) : ℕ :=
  Int.casesOn i (fun n => Module.finrank R (reducedCellCohomology R R (nerve P) n))
    fun n => if n = 0 ∧ IsEmpty P then 1 else 0

/-- The empty poset has no Betti numbers in degrees `n ≥ 0`. -/
theorem properBetti_of_isEmpty [StrongRankCondition R] (P : Type u) [Preorder P] [IsEmpty P]
    (n : ℕ) : properBetti R P n = 0 := by
  have : Nontrivial R := inferInstance
  have : IsEmpty ((nerve P) _⦋n⦌) := ⟨fun F => isEmptyElim (F.obj 0)⟩
  have h : ∀ c : (cellCochains R R (nerve P) ⊥).homology n, c = 0 := fun c => by
    obtain ⟨φ, rfl⟩ := surjective_cellClass (R := R) (M := R) (X := nerve P) n c
    rw [show φ = 0 from Subtype.ext (funext fun σ => isEmptyElim σ), map_zero]
  have : Subsingleton (reducedCellCohomology R R (nerve P) n) :=
    
    subsingleton_of_forall_eq 0 fun c => by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rw [h c, Submodule.Quotient.mk_zero]
  exact Module.finrank_zero_of_subsingleton

variable {Q : Type u} [PartialOrder Q] [Finite Q] [BoundedOrder Q]

variable {R} in
/-- The Betti numbers of upper intervals and the falling chains, in all degrees `≥ -1`. -/
theorem LexShelling.IsCLLabeling.properBetti_Ioo [StrongRankCondition R] {x : Q} (hx : x ≠ ⊤)
    {κ : RootedLabeling x ℤ} (h : IsCLLabeling κ) (n : ℕ) :
    properBetti R (Set.Ioo x ⊤) (n - 1) =
      Nat.card {c : SaturatedChain x (⊤ : Q) // IsFalling κ (.nil x) c.1 ∧ c.1.length = n + 1} := by
  rcases isEmpty_or_nonempty (Set.Ioo x (⊤ : Q)) with hP | hP
  · -- the only saturated chain is the step from `x` to `⊤`
    have hcov : x ⋖ ⊤ := ⟨hx.lt_top, fun y h₁ h₂ => hP.false ⟨y, h₁, h₂⟩⟩
    have huniq : ∀ c : SaturatedChain x (⊤ : Q), c.1 = covCons hcov (.nil ⊤) := by
      rintro ⟨c, hc⟩
      obtain ⟨y, hy, d, rfl, -⟩ := exists_eq_covCons hc hx
      obtain rfl : y = ⊤ := by
        by_contra hne
        exact hP.false ⟨y, hy.lt, lt_top_iff_ne_top.mpr hne⟩
      exact congrArg (covCons hy) d.eq_nil
    cases n with
    | zero =>
      have : properBetti R (Set.Ioo x (⊤ : Q)) ((0 : ℕ) - 1) = 1 := ite_eq_left ⟨rfl, hP⟩
      rw [this]
      refine (Nat.card_eq_one_iff_unique.mpr ⟨⟨fun c d => Subtype.ext (Subtype.ext
        ((huniq c.1).trans (huniq d.1).symm))⟩, ⟨⟨⟨covCons hcov (.nil ⊤),
        (isSaturated_covCons _ _).mpr trivial⟩, List.isChain_singleton _, rfl⟩⟩⟩).symm
    | succ n =>
      have : IsEmpty {c : SaturatedChain x (⊤ : Q) //
          IsFalling κ (.nil x) c.1 ∧ c.1.length = n + 1 + 1} := ⟨fun c => by
        have := c.2.2
        rw [huniq c.1] at this
        simp at this⟩
      rw [Nat.card_of_isEmpty, show ((n + 1 : ℕ) : ℤ) - 1 = n by omega,
        properBetti_of_isEmpty]
  · cases n with
    | zero =>
      have : properBetti R (Set.Ioo x (⊤ : Q)) ((0 : ℕ) - 1) = 0 :=
        ite_eq_right fun h => not_isEmpty_iff.mpr hP h.2
      rw [this]
      refine (Nat.card_eq_zero.mpr (.inl ⟨fun ⟨⟨c, hc⟩, _, hl⟩ => ?_⟩)).symm
      obtain ⟨y, hy, d, rfl, -⟩ := exists_eq_covCons hc hx
      cases d with
      | nil => exact hy.2 hP.some.2.1 hP.some.2.2
      | cons f hf d => simp at hl
    | succ n =>
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by omega]
      exact h.finrank_reducedCellCohomology_Ioo (r := .nil x) trivial R n

/-- **Corollary 12 of arXiv:math/9707216** (M. L. Wachs). Let `Q` be a finite bounded interval order
of length at least two, and let `a₀` be an atom that lies below every element that covers an atom.
Then the Betti number of the proper part `(⊥, ⊤)` in degree `i ≥ 0` is the sum of the Betti numbers
in degree `i - 1` of the open intervals `(a, ⊤)` for the atoms `a ≠ a₀`. An atom `a₀` with the
required property exists by `IsIntervalOrder.exists_minimal`. -/
theorem IsIntervalOrder.properBetti_eq_sum [StrongRankCondition R]
    (h : IsIntervalOrder Q) (hlen : ∃ x : Q, ⊥ < x ∧ x < ⊤) {a₀ : Q} (ha₀ : ⊥ ⋖ a₀)
    (hmin : ∀ a, ⊥ ⋖ a → ∀ b, a ⋖ b → a₀ < b) (i : ℕ) :
    properBetti R (Set.Ioo (⊥ : Q) ⊤) i = ∑ᶠ (a : Q) (_ : ⊥ ⋖ a ∧ a ≠ a₀),
      properBetti R (Set.Ioo a (⊤ : Q)) (i - 1) := by
  have hmin' : ∀ a, ⊥ ⋖ a → ∀ y, a < y → a₀ < y := fun a ha y hy => by
    obtain ⟨b, hb, hby⟩ := exists_covBy_le_of_lt hy
    exact (hmin a ha b hb).trans_le hby
  obtain ⟨x, hx, hx'⟩ := hlen
  have : Nonempty (Set.Ioo (⊥ : Q) ⊤) := ⟨⟨x, hx, hx'⟩⟩
  have htop : ∀ a : Q, ⊥ ⋖ a → a ≠ ⊤ := fun a ha e => ha.2 hx (e ▸ hx')
  obtain ⟨l, h₁, h₂, h₃⟩ := h.exists_list ha₀ hmin'
  obtain ⟨φ, hφ, -⟩ := exists_int_labels (m₁ := []) (m₂ := a₀ :: l) h₁ 0
  obtain ⟨κ, hκφ, hκ⟩ := (h.isRecursiveAtomOrder h₁ h₂ h₃).exists_isCLLabeling φ hφ
  have hφ₀ : ∀ a, ⊥ ⋖ a → a ≠ a₀ → φ a₀ < φ a := fun a ha hne =>
    (List.pairwise_cons.mp hφ).1 a ((List.mem_cons.mp ((h₂ a).mpr ha)).resolve_left hne)
  -- the first two labels increase exactly for the chains through `a₀`
  have key : ∀ (a b : Q) (ha : ⊥ ⋖ a) (hb : a ⋖ b),
      κ (.nil ⊥) (covHom ha) < LexShelling.restrictStep κ ha (.nil a) (covHom hb) ↔ a = a₀ := by
    intro a b ha hb
    constructor
    · intro hlt
      by_contra hne
      have hi : IsRising κ (.nil ⊥) (covCons ha (covCons hb (.nil b))) :=
        List.isChain_cons_cons.mpr ⟨hlt, List.isChain_singleton _⟩
      have := hκ.lt_of_isRising ((isSaturated_covCons hb (.nil b)).mpr trivial) hi ha₀
        (hmin a ha b hb).le (Ne.symm hne)
      rw [hκφ, hκφ] at this
      exact (hφ₀ a ha hne).asymm this
    · rintro rfl
      obtain ⟨c, ⟨hc, -⟩, hi, -⟩ := hκ (.nil ⊥) trivial (homOfLE (bot_le : ⊥ ≤ b))
      obtain ⟨a', ha', d, rfl, hd⟩ := exists_eq_covCons hc (ha.lt.trans hb.lt).ne
      obtain rfl : a' = a := by
        by_contra hne
        have := hκ.lt_of_isRising hd hi ha hb.le (Ne.symm hne)
        rw [hκφ, hκφ] at this
        exact (hφ₀ a' ha' hne).asymm this
      obtain ⟨b', hb', e, rfl, -⟩ := exists_eq_covCons hd hb.ne
      obtain rfl : b' = b := by
        by_contra hne
        exact hb.2 hb'.lt (lt_of_le_of_ne e.le hne)
      exact ((isRising_covCons_iff ha' hd).mp hi).2 b' hb' e rfl
  have hfall : ∀ (a : Q) (ha : ⊥ ⋖ a) (c : ArrowChain a (⊤ : Q)), c.IsSaturated →
      (IsFalling κ (.nil ⊥) (covCons ha c) ↔
        a ≠ a₀ ∧ IsFalling (LexShelling.restrictStep κ ha) (.nil a) c) := by
    intro a ha c hc
    obtain ⟨b, hb, d, rfl, -⟩ := exists_eq_covCons hc (htop a ha)
    rw [IsFalling, rootedLabels_covCons, IsFalling, rootedLabels_covCons, List.isChain_cons_cons,
      ← rootedLabels_covCons, key a b ha hb]
  let S := {a : Q // ⊥ ⋖ a ∧ a ≠ a₀}
  have hleft : properBetti R (Set.Ioo (⊥ : Q) ⊤) i = Nat.card {c : SaturatedChain (⊥ : Q) ⊤ //
      IsFalling κ (.nil ⊥) c.1 ∧ c.1.length = i + 2} :=
    hκ.finrank_reducedCellCohomology_Ioo (r := .nil ⊥) trivial R i
  have hright : ∀ a : S, properBetti R (Set.Ioo a.1 (⊤ : Q)) (i - 1) =
      Nat.card {c : SaturatedChain a.1 (⊤ : Q) //
        IsFalling (LexShelling.restrictStep κ a.2.1) (.nil a.1) c.1 ∧ c.1.length = i + 1} :=
    fun a => (hκ.restrictStep a.2.1).properBetti_Ioo (htop _ a.2.1) i
  have hfin : ∀ a : S, Finite {c : SaturatedChain a.1 (⊤ : Q) //
      IsFalling (LexShelling.restrictStep κ a.2.1) (.nil a.1) c.1 ∧ c.1.length = i + 1} := by
    intro a
    have := finite_length_eq (C := Q) (i + 1) a.1 ⊤
    exact Finite.of_injective (fun c => (⟨c.1.1, c.2.2⟩ :
      {c : ArrowChain a.1 (⊤ : Q) // c.length = i + 1})) fun c d e =>
        Subtype.ext (Subtype.ext (Subtype.mk.inj e))
  have : Fintype S := Fintype.ofFinite S
  rw [hleft, ← finsum_subtype_eq_finsum_cond
    (f := fun a : Q => properBetti R (Set.Ioo a (⊤ : Q)) (i - 1)) fun a => ⊥ ⋖ a ∧ a ≠ a₀,
    finsum_eq_sum_of_fintype]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun a _ => (hright a).symm)
  rw [← Nat.card_sigma]
  refine (Nat.card_congr (Equiv.ofBijective (fun p : Σ a : S, {c : SaturatedChain a.1 (⊤ : Q) //
      IsFalling (LexShelling.restrictStep κ a.2.1) (.nil a.1) c.1 ∧ c.1.length = i + 1} =>
    (⟨⟨covCons p.1.2.1 p.2.1.1, (isSaturated_covCons _ _).mpr p.2.1.2⟩,
      (hfall _ _ _ p.2.1.2).mpr ⟨p.1.2.2, p.2.2.1⟩, congrArg (· + 1) p.2.2.2⟩ :
      {c : SaturatedChain (⊥ : Q) ⊤ // IsFalling κ (.nil ⊥) c.1 ∧ c.1.length = i + 2}))
    ⟨?_, ?_⟩)).symm
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩, hc'⟩ ⟨⟨b, hb⟩, ⟨d, hd⟩, hd'⟩ e
    have e' : covCons ha.1 c = covCons hb.1 d := congrArg (fun q => q.1.1) e
    obtain rfl := eq_of_covCons_eq e'
    obtain rfl := covCons_injective e'
    rfl
  · rintro ⟨⟨c, hc⟩, hi, hl⟩
    obtain ⟨a, ha, d, rfl, hd⟩ := exists_eq_covCons hc (hx.trans hx').ne
    obtain ⟨hne, hf⟩ := (hfall a ha d hd).mp hi
    exact ⟨⟨⟨a, ha, hne⟩, ⟨d, hd⟩, hf, Nat.succ.inj hl⟩, rfl⟩

end Betti

end TopComb
