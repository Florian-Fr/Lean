module

public import TopComb.Shelling.Labeling
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Int.Order.Basic
import TopComb.Shelling.Lexicographic
import Mathlib.Data.Set.Card
import Mathlib.Basic.Countable.Basic

/-!
# Lexicographic labelings with integers as labels

A LEX-labeling with labels in a partially ordered set can be replaced by a LEX-labeling with
integers as labels, and a category with an EL-labeling has a LEX-labeling with integers as labels.

## Main results

* `TopComb.AcyclicCat.IsLexLabeling.map`: the composition of a LEX-labeling with a strictly monotone
  map, for instance with a linear extension of the poset of labels, is a LEX-labeling. The
  comparison of the chains, and with it the least and the mediocre chains, does not change.
* `TopComb.AcyclicCat.IsLexLabeling.exists_int`: labels in `ℤ` suffice for finite categories.
* `TopComb.AcyclicCat.IsLexTotal.exists_isLexLeast`: for a finite category the lexicographically
  least chain with a given composition exists.
* `TopComb.AcyclicCat.IsELLabeling.isLexLabeling_of_pairs`: let `ℓ` be an EL-labeling. A labeling
  `ℓ'` for which chains with the same composition are comparable is a LEX-labeling if, for every
  lexicographically least chain of two arrows with respect to `ℓ'`, the two labels with respect to
  `ℓ` increase.
* `TopComb.AcyclicCat.IsELLabeling.exists_isLexLabeling_int`: if a finite acyclic category has an
  EL-labeling, it has a LEX-labeling with integers as labels.

Here LEX-labelings are understood such that chains with the same composition are lexicographically
comparable (`TopComb.AcyclicCat.IsLexTotal`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Remark 12.12, p. 219.
-/

@[expose] public section

open CategoryTheory

universe w' w v u

namespace TopComb

/-- A map that is strictly monotone on the entries preserves the lexicographic relation. -/
theorem LexPrec.map_of_forall {Λ : Type w} {Λ' : Type w'} [LT Λ] [LT Λ'] {φ : Λ → Λ'}
    {l m : List Λ} (hφ : ∀ a ∈ l, ∀ b ∈ m, a < b → φ a < φ b) (h : LexPrec l m) :
    LexPrec (l.map φ) (m.map φ) := by
  obtain ⟨u, a, b, l₁, m₁, hab, rfl, rfl⟩ := lexPrec_iff_exists.mp h
  exact lexPrec_iff_exists.mpr ⟨u.map φ, φ a, φ b, l₁.map φ, m₁.map φ,
    hφ a (by simp) b (by simp) hab, by simp, by simp⟩

/-- For every finite set `S` of labels there is an integer valued function that is strictly monotone
on `S`: the number of the smaller elements of `S`. -/
theorem exists_strictMonoOn_int {Λ : Type w} [Preorder Λ] {S : Set Λ} (hS : S.Finite) :
    ∃ φ : Λ → ℤ, StrictMonoOn φ S := by
  refine ⟨fun a => ({b ∈ S | b < a}.ncard : ℤ), fun a ha b hb hab => ?_⟩
  refine Nat.cast_lt.mpr (Set.ncard_lt_ncard ⟨fun c hc => ⟨hc.1, hc.2.trans hab⟩, fun h => ?_⟩
    (hS.subset fun c hc => hc.1))
  exact lt_irrefl a (h ⟨ha, hab⟩).2

namespace AcyclicCat

open ArrowChain

variable {C : Type u} [Category.{v} C] {Λ : Type w} {Λ' : Type w'} {ℓ : ArrowLabeling C Λ}
  {x y z : C}

/-- The composition of a labeling with a map between the sets of labels. -/
def ArrowLabeling.map (ℓ : ArrowLabeling C Λ) (φ : Λ → Λ') : ArrowLabeling C Λ' :=
  fun _ _ f => φ (ℓ f)

theorem ArrowChain.labels_map (φ : Λ → Λ') (c : ArrowChain x z) :
    c.labels (ℓ.map φ) = (c.labels ℓ).map φ := by
  induction c with
  | nil => rfl
  | cons f hf c ih => rw [labels_cons, ih, labels_cons, List.map_cons]; rfl

theorem ArrowChain.mem_labels {c : ArrowChain x z} {a : Λ} (h : a ∈ c.labels ℓ) :
    ∃ (u v : C) (f : u ⟶ v), ℓ f = a := by
  induction c with
  | nil => exact (List.not_mem_nil h).elim
  | cons f hf c ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, _, f, rfl⟩
    · exact ih h

/-! ### Two labelings with the same comparisons -/

section Compare

variable [Preorder Λ] [Preorder Λ'] {ℓ' : ArrowLabeling C Λ'}

/-- The lexicographic comparisons of the chains with the same composition with respect to `ℓ`
hold also with respect to `ℓ'`. -/
def LexRefines (ℓ' : ArrowLabeling C Λ') (ℓ : ArrowLabeling C Λ) : Prop :=
  ∀ ⦃x z : C⦄ (c d : ArrowChain x z), c.IsSaturated → d.IsSaturated → c.comp = d.comp →
    LexPrec (c.labels ℓ) (d.labels ℓ) → LexPrec (c.labels ℓ') (d.labels ℓ')

/-- If any two chains with the same composition are comparable with respect to `ℓ`, a refinement has
the same comparisons. -/
theorem LexRefines.lexPrec_iff (h : LexRefines ℓ' ℓ) (hT : IsLexTotal ℓ) {c d : ArrowChain x z}
    (hc : c.IsSaturated) (hd : d.IsSaturated) (hcd : c.comp = d.comp) :
    LexPrec (c.labels ℓ') (d.labels ℓ') ↔ LexPrec (c.labels ℓ) (d.labels ℓ) := by
  refine ⟨fun h' => ?_, h c d hc hd hcd⟩
  have hne : c ≠ d := by
    rintro rfl
    exact not_lexPrec_self _ h'
  exact (hT c d hc hd hcd hne).resolve_right fun h'' => h'.asymm (h d c hd hc hcd.symm h'')

theorem LexRefines.isLexTotal (h : LexRefines ℓ' ℓ) (hT : IsLexTotal ℓ) : IsLexTotal ℓ' :=
  fun _ _ c d hc hd hcd hne =>
    (hT c d hc hd hcd hne).imp (h c d hc hd hcd) (h d c hd hc hcd.symm)

theorem LexRefines.isLexLeast_iff (h : LexRefines ℓ' ℓ) (hT : IsLexTotal ℓ) {c : ArrowChain x z}
    (hc : c.IsSaturated) : IsLexLeast ℓ' c ↔ IsLexLeast ℓ c :=
  forall₃_congr fun _ hd hd' => forall_congr' fun _ => h.lexPrec_iff hT hc hd hd'.symm

/-- The mediocre chains are the same. -/
theorem LexRefines.isMediocre_iff (h : LexRefines ℓ' ℓ) (hT : IsLexTotal ℓ) {c : ArrowChain x z}
    (hc : c.IsSaturated) : IsMediocre ℓ' c ↔ IsMediocre ℓ c := by
  refine forall₃_congr fun u y v => forall₃_congr fun a f hf => forall₃_congr fun g hg b =>
    forall_congr' fun e => not_congr ?_
  subst e
  have hs := (isSaturated_append.mp hc).2
  exact h.isLexLeast_iff hT (isSaturated_pair hs.1 hs.2.1 hf hg)

theorem LexRefines.isLexLabeling (h : LexRefines ℓ' ℓ) (hℓ : IsLexLabeling ℓ) :
    IsLexLabeling ℓ' := by
  refine ⟨h.isLexTotal hℓ.1, fun x y z t p q r hxy hyz hzt hp hq hr h₁ h₂ => ?_⟩
  rw [h.isLexLeast_iff hℓ.1 (isSaturated_append.mpr ⟨hp, hq⟩)] at h₁
  rw [h.isLexLeast_iff hℓ.1 (isSaturated_append.mpr ⟨hq, hr⟩)] at h₂
  rw [h.isLexLeast_iff hℓ.1 (isSaturated_append.mpr ⟨hp, isSaturated_append.mpr ⟨hq, hr⟩⟩)]
  exact hℓ.2 p q r hxy hyz hzt hp hq hr h₁ h₂

omit [Preorder Λ'] in
theorem lexRefines_map [Preorder Λ'] {φ : Λ → Λ'} (hφ : StrictMono φ) :
    LexRefines (ℓ.map φ) ℓ := fun _ _ c d _ _ _ h => by
  rw [labels_map, labels_map]
  exact h.map hφ

/-- **Linear extensions of the labels.** Let `ℓ` be a LEX-labeling and `φ` a strictly monotone map,
for instance the map to a linear extension of the poset of labels. Then `φ ∘ ℓ` is a LEX-labeling.
-/
theorem IsLexLabeling.map (h : IsLexLabeling ℓ) {φ : Λ → Λ'} (hφ : StrictMono φ) :
    IsLexLabeling (ℓ.map φ) := (lexRefines_map hφ).isLexLabeling h

end Compare

/-! ### Finite categories -/

section Finite

variable [Finite C] [∀ x y : C, Finite (x ⟶ y)]

/-- For a labeling of a finite category there is an integer valued labeling that preserves all
strict inequalities between labels. -/
theorem exists_lexRefines_int [Preorder Λ] (ℓ : ArrowLabeling C Λ) : ∃ φ : Λ → ℤ,
    (∀ ⦃x y x' y' : C⦄ (f : x ⟶ y) (g : x' ⟶ y'), ℓ f < ℓ g → φ (ℓ f) < φ (ℓ g)) ∧
      LexRefines (ℓ.map φ) ℓ := by
  obtain ⟨φ, hφ⟩ := exists_strictMonoOn_int
    (Set.finite_range fun f : Σ x y : C, x ⟶ y => ℓ f.2.2)
  have h : ∀ ⦃x y x' y' : C⦄ (f : x ⟶ y) (g : x' ⟶ y'), ℓ f < ℓ g → φ (ℓ f) < φ (ℓ g) :=
    fun x y x' y' f g => hφ ⟨⟨x, y, f⟩, rfl⟩ ⟨⟨x', y', g⟩, rfl⟩
  refine ⟨φ, h, fun x z c d _ _ _ hcd => ?_⟩
  rw [labels_map, labels_map]
  refine hcd.map_of_forall fun a ha b hb hab => ?_
  obtain ⟨_, _, f, rfl⟩ := mem_labels ha
  obtain ⟨_, _, g, rfl⟩ := mem_labels hb
  exact h f g hab

/-- **Integers as labels.** If a finite acyclic category has a LEX-labeling with labels in some
poset, it has a LEX-labeling with integers as labels, with the same comparisons of chains. -/
theorem IsLexLabeling.exists_int [Preorder Λ] (h : IsLexLabeling ℓ) :
    ∃ ℓ' : ArrowLabeling C ℤ, IsLexLabeling ℓ' ∧ LexRefines ℓ' ℓ :=
  let ⟨φ, _, hφ⟩ := exists_lexRefines_int ℓ
  ⟨ℓ.map φ, hφ.isLexLabeling h, hφ⟩

variable [IsAcyclicCat C]

/-- If chains with the same composition are comparable, there is a lexicographically least one. -/
theorem IsLexTotal.exists_isLexLeast [Preorder Λ] (h : IsLexTotal ℓ) (m : x ⟶ z) :
    ∃ c : ArrowChain x z, c.IsSaturated ∧ c.comp = m ∧ IsLexLeast ℓ c := by
  obtain ⟨n, e, he⟩ := exists_equiv_fin_lexPrec
    fun c : {c : ArrowChain x z // c.IsSaturated ∧ c.comp = m} => c.1.labels ℓ
  obtain ⟨c₀, h₀, h₀'⟩ := exists_isSaturated m
  have hn : 0 < n := Fin.pos (e.symm ⟨c₀, h₀, h₀'⟩)
  refine ⟨(e ⟨0, hn⟩).1, (e ⟨0, hn⟩).2.1, (e ⟨0, hn⟩).2.2, fun d hd hd' hne => ?_⟩
  refine (h _ d (e ⟨0, hn⟩).2.1 hd hd'.symm hne.symm).resolve_right fun h' => ?_
  obtain ⟨i, hi⟩ := e.surjective ⟨d, hd, hd'.trans (e ⟨0, hn⟩).2.2⟩
  have := he i ⟨0, hn⟩ (by rw [hi]; exact h')
  exact absurd this (Nat.not_lt_zero _)

/-- **A criterion for LEX-labelings.** Let `ℓ` be an EL-labeling, and let `ℓ'` be a labeling such
that chains with the same composition are comparable. If for every lexicographically least chain of
two arrows with respect to `ℓ'` the two labels with respect to `ℓ` increase, then `ℓ'` is a
LEX-labeling, and the least chains are those with increasing labels with respect to `ℓ`. -/
theorem IsELLabeling.isLexLabeling_of_pairs [Preorder Λ] [Preorder Λ'] (h : IsELLabeling ℓ)
    {ℓ' : ArrowLabeling C Λ'} (hT : IsLexTotal ℓ')
    (hp : ∀ ⦃x y z : C⦄ (f : x ⟶ y) (hf : x ≠ y) (g : y ⟶ z) (hg : y ≠ z), Indecomposable f →
      Indecomposable g → IsLexLeast ℓ' (cons f hf (single g hg)) → ℓ f < ℓ g) :
    IsLexLabeling ℓ' ∧ ∀ ⦃x z : C⦄ (c : ArrowChain x z), c.IsSaturated →
      (IsLexLeast ℓ' c ↔ IsIncreasing ℓ c) := by
  -- a chain in which all pairs of successive arrows are least is the least chain
  have key : ∀ ⦃x z : C⦄ (c : ArrowChain x z), c.IsSaturated →
      (∀ ⦃u y v : C⦄ (a : ArrowChain x u) (f : u ⟶ y) (hf : u ≠ y) (g : y ⟶ v) (hg : y ≠ v)
        (b : ArrowChain v z), c = a ++ cons f hf (cons g hg b) →
          IsLexLeast ℓ' (cons f hf (single g hg))) → IsIncreasing ℓ c := by
    intro x z c hc hc'
    rw [IsIncreasing, isChain_labels_iff]
    rintro u y v a f hf g hg b rfl
    have hs := (isSaturated_append.mp hc).2
    exact hp f hf g hg hs.1 hs.2.1 (hc' a f hf g hg b rfl)
  have key' : ∀ ⦃x z : C⦄ (c : ArrowChain x z), c.IsSaturated → IsLexLeast ℓ' c →
      IsIncreasing ℓ c := by
    refine fun x z c hc hl => key c hc fun u y v a f hf g hg b e => ?_
    subst e
    exact IsLexLeast.of_append hT.prefixCondition (a := a) (c := cons f hf (single g hg)) (b := b)
      hc hl
  have huniq : ∀ ⦃x z : C⦄ (c d : ArrowChain x z), c.IsSaturated → d.IsSaturated →
      c.comp = d.comp → IsIncreasing ℓ c → IsIncreasing ℓ d → c = d := by
    intro x z c d hc hd hcd hc' hd'
    by_contra hne
    exact (((h.isLexLeast_iff hc).mpr hc') d hd hcd.symm (Ne.symm hne)).asymm
      (((h.isLexLeast_iff hd).mpr hd') c hc hcd hne)
  have hiff : ∀ ⦃x z : C⦄ (c : ArrowChain x z), c.IsSaturated →
      (IsLexLeast ℓ' c ↔ IsIncreasing ℓ c) := by
    refine fun x z c hc => ⟨key' c hc, fun hi => ?_⟩
    obtain ⟨d, hd, hd', hl⟩ := hT.exists_isLexLeast c.comp
    rwa [huniq c d hc hd hd'.symm hi (key' d hd hl)]
  refine ⟨hT.isLexLabeling_iff.mpr (hT.hasImprovements_iff.mpr fun x t c hc hl => ?_), hiff⟩
  by_contra hcon
  push Not at hcon
  exact hl ((hiff c hc).mpr (key c hc fun u y v a f hf g hg b e => hcon u y v a f hf g hg b e))

end Finite

/-! ### EL-labelings and LEX-labelings -/

section EL

variable [IsAcyclicCat C]

/-- Two different chains with the same ends have a first place where the arrows are different. -/
theorem ArrowChain.exists_first_arrow {c d : ArrowChain x z} (h : c ≠ d) :
    ∃ (u y y' : C) (a : ArrowChain x u) (f : u ⟶ y) (hf : u ≠ y) (c' : ArrowChain y z)
      (g : u ⟶ y') (hg : u ≠ y') (d' : ArrowChain y' z), c = a ++ cons f hf c' ∧
        d = a ++ cons g hg d' ∧ (⟨y, f⟩ : Σ y, u ⟶ y) ≠ ⟨y', g⟩ := by
  induction c with
  | nil => exact (h d.eq_nil.symm).elim
  | cons f hf c ih =>
    cases d with
    | nil => exact (h (cons f hf c).eq_nil).elim
    | cons g hg d =>
      by_cases e : (⟨_, f⟩ : Σ y, _ ⟶ y) = ⟨_, g⟩
      · obtain ⟨rfl, e⟩ := Sigma.mk.inj e
        obtain rfl := eq_of_heq e
        obtain ⟨u, y, y', a, f', hf', c', g', hg', d', rfl, rfl, h'⟩ := ih fun e => h (e ▸ rfl)
        exact ⟨u, y, y', cons f hf a, f', hf', c', g', hg', d', rfl, rfl, h'⟩
      · exact ⟨_, _, _, .nil _, f, hf, c, g, hg, d, rfl, rfl, e⟩

variable [Preorder Λ]

/-- Let `ℓ` be an EL-labeling. If the increasing chain and another chain with the same composition
first differ in the arrows `f` and `g`, then the label of `f` is smaller than that of `g`. -/
theorem IsELLabeling.lt_of_first_arrow (h : IsELLabeling ℓ) {u y' : C} {a : ArrowChain x u}
    {f : u ⟶ y} {hf : u ≠ y} {c : ArrowChain y z} {g : u ⟶ y'} {hg : u ≠ y'} {d : ArrowChain y' z}
    (hc : (a ++ cons f hf c).IsSaturated) (hd : (a ++ cons g hg d).IsSaturated)
    (hcd : (a ++ cons f hf c).comp = (a ++ cons g hg d).comp)
    (hi : IsIncreasing ℓ (a ++ cons f hf c)) (hne : (⟨y, f⟩ : Σ y, u ⟶ y) ≠ ⟨y', g⟩) :
    ℓ f < ℓ g := by
  obtain ⟨d', ⟨hd', hdd'⟩, hi', -⟩ := h d.comp
  have hs := isSaturated_append.mp hd
  have hsat : (a ++ cons g hg d').IsSaturated :=
    isSaturated_append.mpr ⟨hs.1, hs.2.1, hd'⟩
  have hcomp : (a ++ cons g hg d').comp = (a ++ cons f hf c).comp := by
    rw [hcd, comp_append, comp_append, comp_cons, comp_cons, hdd']
  have hne' : a ++ cons g hg d' ≠ a ++ cons f hf c := by
    intro e
    have e := (append_inj e).2
    obtain ⟨rfl, e⟩ := cons.inj e
    exact hne (Sigma.ext rfl e.1.symm)
  have hlt := (h.isLexLeast_iff hc).mpr hi _ hsat hcomp hne'
  rw [labels_append, labels_append, lexPrec_append_left_iff, labels_cons, labels_cons,
    lexPrec_cons_cons] at hlt
  refine hlt.resolve_right fun ⟨e, hlt⟩ => ?_
  -- otherwise the chain through `g` that continues with increasing labels would increase as well
  refine hne' ?_
  have hi'' : IsIncreasing ℓ (a ++ cons g hg d') := by
    rw [IsIncreasing, labels_append, labels_cons, List.isChain_append] at hi ⊢
    refine ⟨hi.1, ?_, fun p hp q hq => hi.2.2 p hp q ?_⟩
    · have hc' := hi.2.1
      cases hl : c.labels ℓ with
      | nil => rw [hl] at hlt; exact (not_lexPrec_nil_left _ hlt).elim
      | cons k l =>
        rw [hl] at hlt hc'
        have hk := (List.isChain_cons_cons.mp hc').1
        rw [IsIncreasing] at hi'
        cases hl' : d'.labels ℓ with
        | nil => rw [hl'] at hlt; exact (not_lexPrec_nil_right _ hlt).elim
        | cons k' l' =>
          rw [hl'] at hlt hi'
          refine List.isChain_cons_cons.mpr ⟨?_, hi'⟩
          rw [← e]
          rcases lexPrec_cons_cons.mp hlt with hlt | ⟨rfl, -⟩
          · exact hk.trans hlt
          · exact hk
    · rw [List.head?_cons] at hq ⊢
      rwa [e]
  by_contra hne''
  exact (((h.isLexLeast_iff hc).mpr hi) _ hsat hcomp hne'').asymm
    (((h.isLexLeast_iff hsat).mpr hi'') _ hc hcomp.symm (Ne.symm hne''))

omit [Preorder Λ] in
/-- If different arrows have different labels, no label sequence of a chain is a prefix of the label
sequence of another chain with the same ends. -/
theorem eq_of_labels_isPrefix (hℓ : Function.Injective fun f : Σ x y : C, x ⟶ y => ℓ f.2.2)
    {c d : ArrowChain x z} (h : c.labels ℓ <+: d.labels ℓ) : c = d := by
  by_contra hne
  obtain ⟨u, y, y', a, f, hf, c', g, hg, d', rfl, rfl, h'⟩ := exists_first_arrow hne
  rw [labels_append, labels_append, List.prefix_append_right_inj, labels_cons, labels_cons,
    List.cons_prefix_cons] at h
  exact h' (eq_of_heq (Sigma.mk.inj (hℓ (a₁ := ⟨_, _, f⟩) (a₂ := ⟨_, _, g⟩) h.1)).2)

/-- **EL-labelings give LEX-labelings.** If a finite acyclic category has an EL-labeling, with
labels in any poset and possibly with chains that have the same labels, then it has a LEX-labeling
with integers as labels, and the lexicographically least chains are the same. -/
theorem IsELLabeling.exists_isLexLabeling_int [Finite C] [∀ x y : C, Finite (x ⟶ y)]
    (h : IsELLabeling ℓ) : ∃ ℓ' : ArrowLabeling C ℤ, IsLexLabeling ℓ' ∧
      ∀ ⦃x z : C⦄ (c : ArrowChain x z), c.IsSaturated → (IsLexLeast ℓ' c ↔ IsLexLeast ℓ c) := by
  obtain ⟨φ, hφ, -⟩ := exists_lexRefines_int ℓ
  obtain ⟨n, ⟨pos⟩⟩ := Finite.exists_equiv_fin (Σ x y : C, x ⟶ y)
  -- the new label consists of a number for the given label and a number for the arrow
  let ℓ₁ : ArrowLabeling C (ℤ ×ₗ ℕ) := fun x y f => toLex (φ (ℓ f), (pos ⟨x, y, f⟩ : ℕ))
  have hinj : Function.Injective fun f : Σ x y : C, x ⟶ y => ℓ₁ f.2.2 := fun f g hfg =>
    pos.injective (Fin.ext (congrArg (fun p => (ofLex p).2) hfg))
  have hT : IsLexTotal ℓ₁ := isLexTotal_iff_prefixCondition.mpr fun _ _ c d _ _ _ hne hp =>
    hne (eq_of_labels_isPrefix hinj hp)
  obtain ⟨h₁, h₂⟩ := h.isLexLabeling_of_pairs hT fun x y z f hf g hg hf' hg' hl => by
    by_contra hlt
    have hs := isSaturated_pair hf' hg' hf hg
    obtain ⟨c, ⟨hc, hc'⟩, hi, -⟩ := h (cons f hf (single g hg)).comp
    have hne : c ≠ cons f hf (single g hg) := by
      rintro rfl
      exact hlt (List.isChain_cons_cons.mp hi).1
    have hlt' := hl c hc hc' hne
    obtain ⟨u, y, y', a, f₁, hf₁, c₁, g₁, hg₁, d₁, rfl, e, h'⟩ := exists_first_arrow hne
    refine hlt'.asymm ?_
    rw [e, labels_append, labels_append, lexPrec_append_left_iff, labels_cons, labels_cons,
      lexPrec_cons_cons]
    rw [e] at hs hc'
    exact Or.inl (Prod.Lex.toLex_lt_toLex.mpr (Or.inl
      (hφ _ _ (h.lt_of_first_arrow hc hs hc' hi h'))))
  obtain ⟨ℓ', h', hr⟩ := h₁.exists_int
  refine ⟨ℓ', h', fun x z c hc => ?_⟩
  rw [hr.isLexLeast_iff hT hc, h₂ c hc, h.isLexLeast_iff hc]

end EL

end AcyclicCat

end TopComb
