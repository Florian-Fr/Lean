module

public import TopComb.Shelling.PosetLabeling
public import TopComb.Shelling.ChangeOfLabels

/-!
# Rank selections and LEX-labelings

Let `Q` be a finite poset with a rank function `r`, which increases by `1` along covering relations,
and let `ℓ` be a LEX-labeling of `Q` with labels in a linear order `Λ`. For a set `R` of ranks let
`Q_R` be the poset of the elements with rank in `R`. A covering relation `x ⋖ y` of `Q_R` is
labelled by the label sequence of the lexicographically least maximal chain of the interval `[x, y]`
of `Q`; these sequences are compared in the dictionary order.

## Main results

* `TopComb.IsLexLabeling.rankSelection`: this is a LEX-labeling of `Q_R`.
* `TopComb.exists_isLexLabeling_rankSelection`: so `Q_R` has a LEX-labeling with integers as labels.

The maximal chains of `Q` may have different lengths; within an interval they have the same length.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 12.2.3, p. 223.
-/

@[expose] public section

open CategoryTheory

universe w u

namespace TopComb

open AcyclicCat ArrowChain

variable {Q : Type u} [PartialOrder Q] {Λ : Type w} {ℓ : Q → Q → Λ} {r : Q → ℤ} {R : Set ℤ}

/-- The elements with rank in `R`. -/
abbrev RankSelection (r : Q → ℤ) (R : Set ℤ) : Type u := {x : Q // r x ∈ R}

/-- A maximal chain of an interval of a poset with a rank function meets all ranks. -/
theorem exists_mem_objs_rank (hr : ∀ x y : Q, x ⋖ y → r y = r x + 1) {x z : Q}
    {c : ArrowChain x z} (hc : c.IsSaturated) {ρ : ℤ} (h₁ : r x < ρ) (h₂ : ρ ≤ r z) :
    ∃ y ∈ c.objs, r y = ρ := by
  induction c with
  | nil => exact (h₁.not_ge h₂).elim
  | @cons x y z f hf c ih =>
    have h := hr _ _ ((indecomposable_iff_covBy f).mp hc.1)
    rcases (show r y ≤ ρ by omega).eq_or_lt with h' | h'
    · exact ⟨y, List.mem_cons_self, h'⟩
    · obtain ⟨w, hw, hw'⟩ := ih hc.2 h' h₂
      exact ⟨w, List.mem_cons_of_mem _ hw, hw'⟩

/-- The number of steps of a maximal chain is the difference of the ranks. -/
theorem length_add_rank (hr : ∀ x y : Q, x ⋖ y → r y = r x + 1) {x z : Q}
    {c : ArrowChain x z} (hc : c.IsSaturated) : (c.length : ℤ) + r x = r z := by
  induction c with
  | nil => simp
  | cons f hf c ih =>
    have h := hr _ _ ((indecomposable_iff_covBy f).mp hc.1)
    rw [length_cons, ← ih hc.2, h]
    push_cast
    ring

theorem rank_lt (hr : ∀ x y : Q, x ⋖ y → r y = r x + 1) [Finite Q] {x z : Q} (h : x < z) :
    r x < r z := by
  obtain ⟨c, hc, -⟩ := exists_isSaturated (homOfLE h.le)
  have h₁ := length_add_rank hr hc
  have h₂ := length_eq_zero h.ne c
  omega

/-- If `x ⋖ y` in the rank selection, no element of `Q` with a rank strictly between those of `x`
and `y` has its rank in `R`. -/
theorem rank_notMem_of_covBy (hr : ∀ x y : Q, x ⋖ y → r y = r x + 1) [Finite Q]
    {x y : RankSelection r R} (h : x ⋖ y) {ρ : ℤ} (h₁ : r x.1 < ρ) (h₂ : ρ < r y.1) : ρ ∉ R := by
  intro hρ
  obtain ⟨c, hc, -⟩ := exists_isSaturated (homOfLE (show x.1 ≤ y.1 from h.le))
  obtain ⟨w, hw, rfl⟩ := exists_mem_objs_rank hr hc h₁ h₂.le
  obtain ⟨a, b, -⟩ := exists_eq_append hw
  exact h.2 (c := ⟨w, hρ⟩) (lt_of_le_of_ne a.le fun e => h₁.ne (congrArg (fun x => r x.1) e))
    (lt_of_le_of_ne b.le fun e => h₂.ne (congrArg (fun x => r x.1) e))

/-- Two covering relations in the rank selection that begin at the same rank, and that end below a
common element, end at the same rank. -/
theorem rank_eq_of_covBy (hr : ∀ x y : Q, x ⋖ y → r y = r x + 1) [Finite Q]
    {x y x' y' : RankSelection r R} (h : x ⋖ y) (h' : x' ⋖ y') (hx : r x.1 = r x'.1) :
    r y.1 = r y'.1 := by
  rcases lt_trichotomy (r y.1) (r y'.1) with hlt | heq | hlt
  · exact (rank_notMem_of_covBy hr h' (hx ▸ rank_lt hr h.lt) hlt y.2).elim
  · exact heq
  · exact (rank_notMem_of_covBy hr h (hx ▸ rank_lt hr h'.lt) hlt y'.2).elim

/-- Two chains of a poset with the same ends and the same elements are equal. -/
theorem eq_of_forall_mem_objs {x z : Q} {c d : ArrowChain x z}
    (h : ∀ y, y ∈ c.objs ↔ y ∈ d.objs) : c = d := by
  induction c with
  | nil => exact d.eq_nil.symm
  | @cons x y z f hf c ih =>
    cases d with
    | nil => exact (hf (IsAcyclicCat.obj_eq f c.comp)).elim
    | @cons _ y' _ g hg d =>
      have hle : ∀ {x y y' z : Q} {f : x ⟶ y} {hf : x ≠ y} {c : ArrowChain y z},
          y' ∈ (cons f hf c).objs → y ≤ y' := by
        intro x y y' z f hf c h
        rcases List.mem_cons.mp h with rfl | h
        · exact le_rfl
        · obtain ⟨a, -, -⟩ := exists_eq_append h
          exact a.le
      obtain rfl : y = y' := (hle ((h y').mpr List.mem_cons_self)).antisymm
        (hle ((h y).mp List.mem_cons_self))
      obtain rfl : f = g := Subsingleton.elim _ _
      rw [ih fun w => ?_]
      have hw := h w
      rw [objs_cons, objs_cons, List.mem_cons, List.mem_cons] at hw
      by_cases hwy : w = y
      · subst hwy
        exact iff_of_false c.notMem_objs d.notMem_objs
      · simpa [hwy] using hw

/-- A chain between different elements has a last step. -/
theorem exists_eq_append_single {x z : Q} (c : ArrowChain x z) (h : x ≠ z) :
    ∃ (w : Q) (a : ArrowChain x w) (f : w ⟶ z) (hf : w ≠ z), c = a ++ single f hf := by
  induction c with
  | nil => exact (h rfl).elim
  | @cons x y z f hf c ih =>
    by_cases hyz : y = z
    · subst hyz
      obtain rfl := c.eq_nil
      exact ⟨x, .nil x, f, hf, rfl⟩
    · obtain ⟨w, a, g, hg, rfl⟩ := ih hyz
      exact ⟨w, cons f hf a, g, hg, rfl⟩

/-- The last step of a chain is determined by the chain. -/
theorem eq_of_append_single_eq {x w w' z : Q} {a : ArrowChain x w} {a' : ArrowChain x w'}
    {f : w ⟶ z} {hf : w ≠ z} {f' : w' ⟶ z} {hf' : w' ≠ z}
    (h : a ++ single f hf = a' ++ single f' hf') : w = w' := by
  have key : ∀ {w w' : Q} {f : w ⟶ z} {hf : w ≠ z} {f' : w' ⟶ z} {hf' : w' ≠ z}
      {e : ArrowChain w w'}, single f hf = e ++ single f' hf' → w = w' := by
    intro w w' f hf f' hf' e he
    by_contra hne
    have h₁ := congrArg length he
    have h₂ := length_eq_zero hne e
    simp [single] at h₁
    omega
  rcases append_eq_append h with ⟨e, -, he⟩ | ⟨e, -, he⟩
  exacts [key he, (key he).symm]

/-- Replace each step of a chain of the rank selection by a given chain of `Q`. -/
def blowUp (b : ∀ x y : RankSelection r R, x ≤ y → ArrowChain x.1 y.1) :
    {x z : RankSelection r R} → ArrowChain x z → ArrowChain x.1 z.1
  | _, _, .nil _ => .nil _
  | _, _, .cons f _ c => b _ _ (leOfHom f) ++ blowUp b c

section BlowUp

variable {b : ∀ x y : RankSelection r R, x ≤ y → ArrowChain x.1 y.1} {x y z : RankSelection r R}

theorem blowUp_append (c : ArrowChain x y) (d : ArrowChain y z) :
    blowUp b (c ++ d) = blowUp b c ++ blowUp b d := by
  induction c with
  | nil => rfl
  | cons f hf c ih => rw [cons_append, blowUp, blowUp, ih, append_assoc]

theorem isSaturated_blowUp (hb : ∀ x y h, (b x y h).IsSaturated) (c : ArrowChain x z) :
    (blowUp b c).IsSaturated := by
  induction c with
  | nil => trivial
  | cons f hf c ih => exact isSaturated_append.mpr ⟨hb _ _ _, ih⟩

/-- The elements of a maximal chain of the rank selection are the elements with rank in `R` of the
chain of `Q`. -/
theorem mem_objs_blowUp {c : ArrowChain x z}
    (hc : c.IsSaturated) {w : RankSelection r R} : w.1 ∈ (blowUp b c).objs ↔ w ∈ c.objs := by
  induction c with
  | nil => simp [blowUp]
  | @cons x y z f hf c ih =>
    have hxy := (indecomposable_iff_covBy f).mp hc.1
    have hy : y.1 ∈ (b x y (leOfHom f)).objs :=
      mem_objs_of_ne (fun e => hf (Subtype.ext e)) _
    rw [blowUp, objs_append, List.mem_append, ih hc.2, objs_cons, List.mem_cons]
    refine or_congr_left ⟨fun h => ?_, fun h => h ▸ hy⟩
    obtain ⟨a, a', -⟩ := exists_eq_append h
    have hxw : x < w := lt_of_le_of_ne a.le fun e =>
      ne_of_mem_objs h (congrArg Subtype.val e).symm
    by_contra hne
    exact hxy.2 hxw (lt_of_le_of_ne a'.le hne)

/-- Different maximal chains of the rank selection give different chains of `Q`. -/
theorem blowUp_injective {c d : ArrowChain x z}
    (hc : c.IsSaturated) (hd : d.IsSaturated) (h : blowUp b c = blowUp b d) : c = d := by
  refine eq_of_forall_mem_objs fun y => ?_
  rw [← mem_objs_blowUp hc (b := b), h, mem_objs_blowUp hd]

/-- Two successive steps of `blowUp b c` whose common element is not in `c` lie in one of the chains
that replace the steps of `c`. -/
theorem exists_eq_of_blowUp_eq {c : ArrowChain x z} {u q v : Q} {a : ArrowChain x.1 u} {f : u ⟶ q}
    {hf : u ≠ q} {g : q ⟶ v} {hg : q ≠ v} {a' : ArrowChain v z.1}
    (h : blowUp b c = a ++ cons f hf (cons g hg a')) (hq : ∀ w ∈ c.objs, w.1 ≠ q) :
    ∃ (x' y' : RankSelection r R) (h' : x' ≤ y') (e : ArrowChain x'.1 u) (e' : ArrowChain v y'.1),
      b x' y' h' = e ++ cons f hf (cons g hg e') := by
  induction c with
  | nil =>
    have := congrArg length h
    simp [blowUp] at this
  | @cons x y z F hF c ih =>
    have hq' : ∀ w ∈ c.objs, w.1 ≠ q := fun w hw => hq w (List.mem_cons_of_mem _ hw)
    rcases append_eq_append h with ⟨e, -, he⟩ | ⟨e, he, he'⟩
    · exact ih he hq'
    · cases e with
      | nil => exact ih (a := .nil _) he'.symm hq'
      | cons f₁ hf₁ e =>
        obtain ⟨rfl, hh⟩ := cons.inj he'
        obtain rfl := eq_of_heq hh.1
        have he' := eq_of_heq hh.2
        cases e with
        | nil => exact (hq y List.mem_cons_self rfl).elim
        | cons g₁ hg₁ e =>
          obtain ⟨rfl, hh⟩ := cons.inj he'
          obtain rfl := eq_of_heq hh.1
          exact ⟨x, y, _, a, e, he⟩

end BlowUp

/-- If the first parts of two sequences have the same length, the comparison of the sequences begins
with these parts. -/
theorem lexPrec_append_iff_of_length_eq [Preorder Λ] {l m l' m' : List Λ}
    (h : l.length = m.length) :
    LexPrec (l ++ l') (m ++ m') ↔ LexPrec l m ∨ l = m ∧ LexPrec l' m' := by
  induction l generalizing m with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp h.symm
    simp
  | cons a l ih =>
    cases m with
    | nil => simp at h
    | cons b m =>
      rw [List.cons_append, List.cons_append, lexPrec_cons_cons, ih (Nat.succ_injective h),
        lexPrec_cons_cons, List.cons.injEq]
      tauto

/-! ### The labeling of the rank selection -/

section Labeling

variable [LinearOrder Λ] {lab : RankSelection r R → RankSelection r R → List Λ}
  {b : ∀ x y : RankSelection r R, x ≤ y → ArrowChain x.1 y.1}

/-- Let `c` and `d` be maximal chains of intervals of the rank selection that begin at the same rank
and end at the same element. If the blow-up of `c` precedes that of `d`, then `c` precedes `d` with
respect to the labels of the rank selection. -/
theorem lexPrec_of_lexPrec_blowUp [Finite Q] (hr : ∀ x y : Q, x ⋖ y → r y = r x + 1)
    (hb : ∀ x y h, (b x y h).IsSaturated)
    (hlab : ∀ (x y : RankSelection r R) (h : x ⋖ y),
      lab x y = (b x y h.le).labels (edgeLabeling ℓ))
    {x x' z : RankSelection r R} {c : ArrowChain x z} {d : ArrowChain x' z} (hc : c.IsSaturated)
    (hd : d.IsSaturated) (hx : r x.1 = r x'.1)
    (h : LexPrec ((blowUp b c).labels (edgeLabeling ℓ)) ((blowUp b d).labels (edgeLabeling ℓ))) :
    LexPrec (c.labels (edgeLabeling lab)) (d.labels (edgeLabeling lab)) := by
  induction c generalizing x' with
  | nil => exact (not_lexPrec_nil_left _ h).elim
  | @cons x y z f hf c ih =>
    cases d with
    | nil => exact (not_lexPrec_nil_right _ h).elim
    | @cons _ y' _ g hg d =>
      have hxy := (indecomposable_iff_covBy f).mp hc.1
      have hxy' := (indecomposable_iff_covBy g).mp hd.1
      have hy := rank_eq_of_covBy hr hxy hxy' hx
      have hlen : ((b x y (leOfHom f)).labels (edgeLabeling ℓ)).length =
          ((b x' y' (leOfHom g)).labels (edgeLabeling ℓ)).length := by
        rw [length_labels, length_labels]
        have h₁ := length_add_rank hr (hb x y (leOfHom f))
        have h₂ := length_add_rank hr (hb x' y' (leOfHom g))
        omega
      rw [blowUp, blowUp, labels_append, labels_append, lexPrec_append_iff_of_length_eq hlen] at h
      rw [labels_cons, labels_cons, lexPrec_cons_cons, edgeLabeling_apply, edgeLabeling_apply,
        hlab x y hxy, hlab x' y' hxy']
      exact h.imp LexPrec.lt fun ⟨e, h⟩ => ⟨e, ih hc.2 hd.2 hy h⟩

/-- **Rank selections of LEX-labelings.** Let `Q` be a finite poset with a rank function `r`, let
`ℓ` be a LEX-labeling of `Q`, and let `R` be a set of ranks. If each covering relation `x ⋖ y` of
the rank selection is labelled by the label sequence of the lexicographically least maximal chain of
the interval `[x, y]` of `Q`, this is a LEX-labeling of the rank selection. The label sequences are
compared in the dictionary order. -/
theorem IsLexLabeling.rankSelection [Finite Q] (hr : ∀ x y : Q, x ⋖ y → r y = r x + 1)
    (hℓ : IsLexLabeling (edgeLabeling ℓ))
    (hlab : ∀ x y : RankSelection r R, x ⋖ y → ∃ c : ArrowChain x.1 y.1, c.IsSaturated ∧
      IsLexLeast (edgeLabeling ℓ) c ∧ lab x y = c.labels (edgeLabeling ℓ)) :
    IsLexLabeling (edgeLabeling lab) := by
  have hT := hℓ.1
  have h : ∀ x y : RankSelection r R, x ≤ y → ∃ c : ArrowChain x.1 y.1, c.IsSaturated ∧
      IsLexLeast (edgeLabeling ℓ) c := fun x y h =>
    let ⟨c, hc, _, hl⟩ := hT.exists_isLexLeast (homOfLE (show x.1 ≤ y.1 from h))
    ⟨c, hc, hl⟩
  choose b hb hl using h
  have hlab' : ∀ (x y : RankSelection r R) (h : x ⋖ y),
      lab x y = (b x y h.le).labels (edgeLabeling ℓ) := by
    intro x y h
    obtain ⟨c, hc, hcl, e⟩ := hlab x y h
    rw [e]
    by_contra hne
    have hne' : c ≠ b x y h.le := fun e => hne (e ▸ rfl)
    exact (hcl _ (hb x y h.le) (Subsingleton.elim _ _) hne'.symm).asymm
      (hl x y h.le _ hc (Subsingleton.elim _ _) hne')
  have hsat : ∀ {x z : RankSelection r R} (c : ArrowChain x z), (blowUp b c).IsSaturated :=
    isSaturated_blowUp hb
  -- chains with the same ends are comparable
  have hT' : IsLexTotal (edgeLabeling lab) := fun x z c d hc hd _ hne =>
    (hT _ _ (hsat c) (hsat d) (Subsingleton.elim _ _) fun e => hne (blowUp_injective hc hd e)).imp
      (lexPrec_of_lexPrec_blowUp hr hb hlab' hc hd rfl)
      (lexPrec_of_lexPrec_blowUp hr hb hlab' hd hc rfl)
  refine hT'.isLexLabeling_iff.mpr fun x z c hc hcl => ?_
  have hcl' : ¬ IsLexLeast (edgeLabeling ℓ) (blowUp b c) := fun hl' => hcl fun d hd _ hne =>
    lexPrec_of_lexPrec_blowUp hr hb hlab' hc hd rfl (hl' _ (hsat d) (Subsingleton.elim _ _)
      fun e => hne (blowUp_injective hd hc e))
  obtain ⟨u, q, v, a, f, hf, g, hg, a', e, himp⟩ := hℓ.hasImprovements _ (hsat c) hcl'
  -- the common element `q` of the two steps is an element of `c`
  obtain ⟨q', hq', rfl⟩ : ∃ q' ∈ c.objs, q'.1 = q := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x', y', h', e₁, e₂, he⟩ := exists_eq_of_blowUp_eq e hcon
    refine himp.not_isLexLeast hf hg (IsLexLeast.of_append hT.prefixCondition (a := e₁)
      (c := cons f hf (single g hg)) (b := e₂) ?_ ?_)
    · change (e₁ ++ cons f hf (cons g hg e₂)).IsSaturated
      exact he ▸ hb x' y' h'
    · change IsLexLeast (edgeLabeling ℓ) (e₁ ++ cons f hf (cons g hg e₂))
      exact he ▸ hl x' y' h'
  have hqz : q' ≠ z := by
    rintro rfl
    exact hg (IsAcyclicCat.obj_eq g a'.comp)
  obtain ⟨x₁, x₂, A, F, hF, G, hG, B, rfl⟩ := exists_eq_append_cons_cons hq' hqz
  refine ⟨x₁, q', x₂, A, F, hF, G, hG, B, rfl, ?_⟩
  have hs := (isSaturated_append.mp hc).2
  have hcF := (indecomposable_iff_covBy F).mp hs.1
  have hcG := (indecomposable_iff_covBy G).mp hs.2.1
  -- the steps `f, g` are the last step from `x₁` to `q'` and the first one from `q'` to `x₂`
  obtain ⟨w, a₁, f₁, hf₁, hbF⟩ := exists_eq_append_single (b x₁ q' (leOfHom F))
    fun e => hF (Subtype.ext e)
  obtain ⟨w', hw', a₂, hbG, -⟩ := exists_eq_covCons (hb q' x₂ (leOfHom G))
    fun e => hG (Subtype.ext e)
  have e' : (blowUp b A ++ b x₁ q' (leOfHom F)) ++ (b q' x₂ (leOfHom G) ++ blowUp b B) =
      (a ++ single f hf) ++ cons g hg a' := by
    rw [append_assoc, append_assoc]
    rw [blowUp_append] at e
    exact e
  obtain ⟨e₁, e₂⟩ := append_inj e'
  rw [hbF, ← append_assoc] at e₁
  obtain rfl := eq_of_append_single_eq e₁
  rw [hbG] at e₂
  obtain rfl : w' = v := (cons.inj e₂).1
  obtain rfl : f₁ = f := Subsingleton.elim _ _
  -- an improvement of `f, g` in the chain from `x₁` to `x₂`
  obtain ⟨γ, hγ, -, hγ'⟩ := himp
  have hsF := isSaturated_append.mp (hbF ▸ hb x₁ q' (leOfHom F))
  have hsG := (isSaturated_covCons hw' a₂).mp (hbG ▸ hb q' x₂ (leOfHom G))
  have hE : (a₁ ++ (γ ++ a₂)).IsSaturated :=
    isSaturated_append.mpr ⟨hsF.1, isSaturated_append.mpr ⟨hγ, hsG⟩⟩
  have hEl : LexPrec ((a₁ ++ (γ ++ a₂)).labels (edgeLabeling ℓ))
      ((b x₁ q' (leOfHom F) ++ b q' x₂ (leOfHom G)).labels (edgeLabeling ℓ)) := by
    rw [hbF, hbG]
    simp only [labels_append, List.append_assoc, lexPrec_append_left_iff]
    exact hγ'.append_right _ _
  -- it contains an element with the rank of `q'`
  obtain ⟨y, hy, hyr⟩ := exists_mem_objs_rank hr hE (rank_lt hr hcF.lt) (rank_lt hr hcG.lt).le
  obtain ⟨E₁, E₂, hE'⟩ := exists_eq_append hy
  rw [hE'] at hE hEl
  obtain ⟨hE₁, hE₂⟩ := isSaturated_append.mp hE
  let y' : RankSelection r R := ⟨y, hyr ▸ q'.2⟩
  have hx₁y : x₁ < y' := lt_of_le_of_ne E₁.le fun h =>
    (rank_lt hr hcF.lt).ne ((congrArg (fun x => r x.1) h).trans hyr)
  have hyx₂ : y' < x₂ := lt_of_le_of_ne E₂.le fun h =>
    (rank_lt hr hcG.lt).ne (hyr.symm.trans (congrArg (fun x => r x.1) h))
  have hc₁ : x₁ ⋖ y' := ⟨hx₁y, fun w h₁ h₂ => rank_notMem_of_covBy hr hcF (rank_lt hr h₁)
    ((rank_lt hr h₂).trans_eq hyr) w.2⟩
  have hc₂ : y' ⋖ x₂ := ⟨hyx₂, fun w h₁ h₂ => rank_notMem_of_covBy hr hcG
    (hyr.symm.trans_lt (rank_lt hr h₁)) (rank_lt hr h₂) w.2⟩
  have hnew : (covCons hc₁ (covCons hc₂ (.nil x₂))).IsSaturated := by
    simp only [isSaturated_covCons, isSaturated_nil]
  refine ⟨_, hnew, Subsingleton.elim _ _, ?_⟩
  refine lexPrec_of_lexPrec_blowUp hr hb hlab' (d := cons F hF (single G hG)) hnew
    (isSaturated_pair hs.1 hs.2.1 hF hG) rfl ?_
  change LexPrec
    ((b x₁ y' hc₁.le ++ (b y' x₂ hc₂.le ++ ArrowChain.nil x₂.1)).labels (edgeLabeling ℓ))
    ((b x₁ q' (leOfHom F) ++ (b q' x₂ (leOfHom G) ++ ArrowChain.nil x₂.1)).labels (edgeLabeling ℓ))
  rw [append_nil, append_nil]
  -- the least chains through `y'` precede the improvement or are equal to it
  have h₁ : b x₁ y' hc₁.le = E₁ ∨ LexPrec ((b x₁ y' hc₁.le).labels (edgeLabeling ℓ))
      (E₁.labels (edgeLabeling ℓ)) :=
    or_iff_not_imp_left.mpr fun hne =>
      hl x₁ y' hc₁.le E₁ hE₁ (Subsingleton.elim _ _) (Ne.symm hne)
  have h₂ : b y' x₂ hc₂.le = E₂ ∨ LexPrec ((b y' x₂ hc₂.le).labels (edgeLabeling ℓ))
      (E₂.labels (edgeLabeling ℓ)) :=
    or_iff_not_imp_left.mpr fun hne =>
      hl y' x₂ hc₂.le E₂ hE₂ (Subsingleton.elim _ _) (Ne.symm hne)
  rw [labels_append] at hEl ⊢
  rcases h₁ with h₁ | h₁
  · rcases h₂ with h₂ | h₂
    · rwa [h₁, h₂]
    · refine LexPrec.trans ?_ hEl
      rw [h₁, lexPrec_append_left_iff]
      exact h₂
  · exact (h₁.append_right _ _).trans hEl

/-- **Rank selections are lexshellable.** If a finite poset with a rank function has a LEX-labeling,
with labels in any poset, each rank selection has a LEX-labeling with integers as labels. -/
theorem exists_isLexLabeling_rankSelection [Finite Q] (hr : ∀ x y : Q, x ⋖ y → r y = r x + 1)
    {Λ' : Type*} [Preorder Λ'] {ℓ' : ArrowLabeling Q Λ'} (hℓ : IsLexLabeling ℓ') (R : Set ℤ) :
    ∃ ℓ'' : ArrowLabeling (RankSelection r R) ℤ, IsLexLabeling ℓ'' := by
  classical
  obtain ⟨ℓ₁, h₁, -⟩ := hℓ.exists_int
  let ℓ₂ : Q → Q → ℤ := fun x y => if h : x ≤ y then ℓ₁ (homOfLE h) else 0
  have he : edgeLabeling ℓ₂ = ℓ₁ := by
    funext x y f
    exact dite_eq_left (leOfHom f)
  have h₂ : IsLexLabeling (edgeLabeling ℓ₂) := he ▸ h₁
  have hex : ∀ x y : RankSelection r R, ∃ l : List ℤ, x ⋖ y → ∃ c : ArrowChain x.1 y.1,
      c.IsSaturated ∧ IsLexLeast (edgeLabeling ℓ₂) c ∧ l = c.labels (edgeLabeling ℓ₂) := by
    intro x y
    by_cases h : x ⋖ y
    · obtain ⟨c, hc, -, hl⟩ := h₂.1.exists_isLexLeast (homOfLE (show x.1 ≤ y.1 from h.le))
      exact ⟨_, fun _ => ⟨c, hc, hl, rfl⟩⟩
    · exact ⟨[], fun h' => (h h').elim⟩
  choose lab hlab using hex
  obtain ⟨ℓ₃, h₃, -⟩ := (IsLexLabeling.rankSelection hr h₂ hlab).exists_int
  exact ⟨ℓ₃, h₃⟩

end Labeling

end TopComb
