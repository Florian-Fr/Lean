module

public import TopComb.Shelling.ArrowChain
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Infix

/-!
# Edge labelings of acyclic categories and lexicographic conditions

The indecomposable arrows of an acyclic category are labelled by elements of a partially ordered
set. A saturated chain has a sequence of labels, and the saturated chains with a given composition
are compared lexicographically. For a poset the indecomposable arrows are the covering relations,
the arrows are the closed intervals, and the saturated chains with a given composition are the
maximal chains of an interval.

A sequence *lexicographically precedes* another one if at the first place where they differ it has
the smaller entry; this place has to exist in both sequences, so that a sequence does not precede
its extensions (`TopComb.LexPrec`).

## Main definitions

* `ArrowLabeling C Λ`: a map `ℓ` that gives labels in `Λ` to the arrows of `C`. Only the labels of
  indecomposable arrows are used.
* `IsELLabeling ℓ`: in every interval there is exactly one chain with strictly increasing labels,
  and it precedes all others.
* `IsLexLeast ℓ c`: the chain `c` precedes all other saturated chains with the same composition.
* `PrefixCondition ℓ`, `IsLexTotal ℓ`: no label sequence of a chain is a prefix of that of another
  chain with the same composition; any two of these chains are comparable. Both conditions are
  equivalent if the labels are in a linear order (`isLexTotal_iff_prefixCondition`).
* `LexCondition ℓ`, `ShortLexCondition ℓ`, `BadSubchainCondition ℓ`,
  `ShortBadSubchainCondition ℓ`; `IsLexLabeling ℓ` means `IsLexTotal ℓ` and `LexCondition ℓ`.
* `IsMediocre ℓ c`: no two successive arrows of `c` form a lexicographically least chain.
* `HasImprovements ℓ`: a chain that is not lexicographically least contains two successive arrows
  that can be replaced by a preceding chain. Both EL-labelings, also with equal or incomparable
  label sequences, and LEX-labelings have this property, and it is all that is used for shellings.

## Main results

* `lexCondition_tfae`: the four conditions are equivalent.
* `IsELLabeling.lexCondition`, `IsELLabeling.isMediocre_iff`: every EL-labeling satisfies the
  LEX-condition, and its mediocre chains are those with weakly decreasing labels.
* `HasImprovements.exists_exchange`: the exchange property that gives the shelling.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 12.2, pp. 216–224.
* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
-/

@[expose] public section

open CategoryTheory

universe v u w

namespace TopComb

/-! ### The lexicographic relation -/

section LexPrec

variable {Λ : Type w}

/-- The sequence `l` **lexicographically precedes** `m`: there is a place that exists in both
sequences such that all entries before it are equal, and at this place `l` has the smaller entry. A
sequence does not precede its extensions. -/
def LexPrec [LT Λ] : List Λ → List Λ → Prop
  | a :: l, b :: m => a < b ∨ a = b ∧ LexPrec l m
  | [], _ => False
  | _ :: _, [] => False

@[simp] theorem not_lexPrec_nil_left [LT Λ] (l : List Λ) : ¬ LexPrec [] l := by simp [LexPrec]

@[simp] theorem not_lexPrec_nil_right [LT Λ] (l : List Λ) : ¬ LexPrec l [] := by
  cases l <;> simp [LexPrec]

@[simp] theorem lexPrec_cons_cons [LT Λ] {a b : Λ} {l m : List Λ} :
    LexPrec (a :: l) (b :: m) ↔ a < b ∨ a = b ∧ LexPrec l m := by rw [LexPrec]

/-- The definition with an explicit place: `l = u, a, …` and `m = u, b, …` with `a < b`. -/
theorem lexPrec_iff_exists [LT Λ] {l m : List Λ} : LexPrec l m ↔
    ∃ (u : List Λ) (a b : Λ) (l' m' : List Λ), a < b ∧ l = u ++ a :: l' ∧ m = u ++ b :: m' := by
  constructor
  · intro h
    induction l generalizing m with
    | nil => exact (not_lexPrec_nil_left _ h).elim
    | cons a l ih =>
      cases m with
      | nil => exact (not_lexPrec_nil_right _ h).elim
      | cons b m =>
        rcases lexPrec_cons_cons.mp h with h₁ | ⟨rfl, h₁⟩
        · exact ⟨[], a, b, l, m, h₁, rfl, rfl⟩
        · obtain ⟨u, a', b', l', m', h₂, rfl, rfl⟩ := ih h₁
          exact ⟨a :: u, a', b', l', m', h₂, rfl, rfl⟩
  · rintro ⟨u, a, b, l', m', h, rfl, rfl⟩
    induction u with
    | nil => exact lexPrec_cons_cons.mpr (Or.inl h)
    | cons c u ih => exact lexPrec_cons_cons.mpr (Or.inr ⟨rfl, ih⟩)

/-- Common beginnings do not matter. -/
theorem lexPrec_append_left_iff [Preorder Λ] {u l m : List Λ} :
    LexPrec (u ++ l) (u ++ m) ↔ LexPrec l m := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append, List.cons_append, lexPrec_cons_cons, ih]
    simp

theorem LexPrec.append_right [LT Λ] {l m : List Λ} (h : LexPrec l m) (l' m' : List Λ) :
    LexPrec (l ++ l') (m ++ m') := by
  obtain ⟨u, a, b, l₁, m₁, hab, rfl, rfl⟩ := lexPrec_iff_exists.mp h
  exact lexPrec_iff_exists.mpr ⟨u, a, b, l₁ ++ l', m₁ ++ m', hab, by simp, by simp⟩

theorem not_lexPrec_self [Preorder Λ] (l : List Λ) : ¬ LexPrec l l := by
  induction l with
  | nil => exact not_lexPrec_nil_left _
  | cons a l ih => simpa using ih

theorem LexPrec.trans [Preorder Λ] {l m k : List Λ} (h : LexPrec l m) (h' : LexPrec m k) :
    LexPrec l k := by
  induction l generalizing m k with
  | nil => exact (not_lexPrec_nil_left _ h).elim
  | cons a l ih =>
    cases m with
    | nil => exact (not_lexPrec_nil_right _ h).elim
    | cons b m =>
      cases k with
      | nil => exact (not_lexPrec_nil_right _ h').elim
      | cons c k =>
        rw [lexPrec_cons_cons] at h h' ⊢
        rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
        · exact Or.inl (h.trans h')
        · exact Or.inl h
        · exact Or.inl h'
        · exact Or.inr ⟨rfl, ih h h'⟩

theorem LexPrec.asymm [Preorder Λ] {l m : List Λ} (h : LexPrec l m) : ¬ LexPrec m l := fun h' =>
  not_lexPrec_self l (h.trans h')

/-- If one sequence precedes the other, neither is a prefix of the other one. -/
theorem LexPrec.not_isPrefix [Preorder Λ] {l m : List Λ} (h : LexPrec l m) :
    ¬ l <+: m ∧ ¬ m <+: l := by
  constructor
  · rintro ⟨k, rfl⟩
    have h' : LexPrec (l ++ []) (l ++ k) := by rwa [List.append_nil]
    exact not_lexPrec_nil_left _ (lexPrec_append_left_iff.mp h')
  · rintro ⟨k, rfl⟩
    have h' : LexPrec (m ++ k) (m ++ []) := by rwa [List.append_nil]
    exact not_lexPrec_nil_right _ (lexPrec_append_left_iff.mp h')

/-- If the sequences `l` and `m` are not prefixes of each other, the comparison of extensions of `l`
and `m` is that of `l` and `m`. -/
theorem lexPrec_of_append [Preorder Λ] {l m l' m' : List Λ} (h₁ : ¬ l <+: m) (h₂ : ¬ m <+: l)
    (h : LexPrec (l ++ l') (m ++ m')) : LexPrec l m := by
  induction l generalizing m with
  | nil => exact (h₁ (List.nil_prefix)).elim
  | cons a l ih =>
    cases m with
    | nil => exact (h₂ (List.nil_prefix)).elim
    | cons b m =>
      rw [List.cons_append, List.cons_append, lexPrec_cons_cons] at h
      refine lexPrec_cons_cons.mpr (h.imp_right ?_)
      rintro ⟨rfl, h'⟩
      rw [List.prefix_cons_inj] at h₁ h₂
      exact ⟨rfl, ih h₁ h₂ h'⟩

/-- For labels in a linear order, two sequences are comparable unless one is a prefix of the other
one. -/
theorem lexPrec_or_lexPrec [LinearOrder Λ] {l m : List Λ} (h₁ : ¬ l <+: m) (h₂ : ¬ m <+: l) :
    LexPrec l m ∨ LexPrec m l := by
  induction l generalizing m with
  | nil => exact (h₁ (List.nil_prefix)).elim
  | cons a l ih =>
    cases m with
    | nil => exact (h₂ (List.nil_prefix)).elim
    | cons b m =>
      rcases lt_trichotomy a b with h | rfl | h
      · exact Or.inl (lexPrec_cons_cons.mpr (Or.inl h))
      · rw [List.prefix_cons_inj] at h₁ h₂
        exact (ih h₁ h₂).imp (fun h => lexPrec_cons_cons.mpr (Or.inr ⟨rfl, h⟩))
          fun h => lexPrec_cons_cons.mpr (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (lexPrec_cons_cons.mpr (Or.inl h))

/-- For labels in a linear order, the dictionary order of sequences, in which a sequence comes
before its extensions, refines the relation `LexPrec`. -/
theorem LexPrec.lt [LinearOrder Λ] {l m : List Λ} (h : LexPrec l m) : l < m := by
  induction l generalizing m with
  | nil => exact (not_lexPrec_nil_left _ h).elim
  | cons a l ih =>
    cases m with
    | nil => exact (not_lexPrec_nil_right _ h).elim
    | cons b m =>
      rw [List.cons_lt_cons_iff]
      exact (lexPrec_cons_cons.mp h).imp_right fun h => ⟨h.1, ih h.2⟩

theorem lexPrec_iff_lt [LinearOrder Λ] {l m : List Λ} (h : ¬ l <+: m) :
    LexPrec l m ↔ l < m := by
  refine ⟨LexPrec.lt, fun hlt => ?_⟩
  by_cases h' : m <+: l
  · obtain ⟨k, rfl⟩ := h'
    refine absurd hlt (not_lt_of_ge ?_)
    clear h hlt
    induction m with
    | nil => exact not_lt.mp (List.not_lt_nil k)
    | cons a m ih => exact List.cons_le_cons a ih
  · exact (lexPrec_or_lexPrec h h').resolve_right fun h'' => hlt.not_gt h''.lt

theorem LexPrec.map [Preorder Λ] {Λ' : Type*} [Preorder Λ'] {φ : Λ → Λ'} (hφ : StrictMono φ)
    {l m : List Λ} (h : LexPrec l m) : LexPrec (l.map φ) (m.map φ) := by
  obtain ⟨u, a, b, l₁, m₁, hab, rfl, rfl⟩ := lexPrec_iff_exists.mp h
  exact lexPrec_iff_exists.mpr ⟨u.map φ, φ a, φ b, l₁.map φ, m₁.map φ, hφ hab, by simp, by simp⟩

end LexPrec

namespace AcyclicCat

open ArrowChain

variable {C : Type u} [Category.{v} C] {Λ : Type w}

/-- A labeling of the arrows of `C` by elements of `Λ`. The conditions below only involve the labels
of the indecomposable arrows. -/
abbrev ArrowLabeling (C : Type u) [Category.{v} C] (Λ : Type w) : Type (max u v w) :=
  ∀ ⦃x y : C⦄, (x ⟶ y) → Λ

variable (ℓ : ArrowLabeling C Λ)

/-- The sequence of the labels of a chain. -/
def ArrowChain.labels : {x z : C} → ArrowChain x z → List Λ
  | _, _, .nil _ => []
  | _, _, .cons f _ c => ℓ f :: c.labels

section Labels

variable {x y z : C}

@[simp] theorem ArrowChain.labels_nil : (ArrowChain.nil x).labels ℓ = [] := rfl
@[simp] theorem ArrowChain.labels_cons (f : x ⟶ y) (hf : x ≠ y) (c : ArrowChain y z) :
    (cons f hf c).labels ℓ = ℓ f :: c.labels ℓ := rfl
@[simp] theorem ArrowChain.labels_single (f : x ⟶ y) (hf : x ≠ y) :
    (single f hf).labels ℓ = [ℓ f] := rfl

@[simp]
theorem ArrowChain.labels_append (c : ArrowChain x y) (d : ArrowChain y z) :
    (c ++ d).labels ℓ = c.labels ℓ ++ d.labels ℓ := by
  induction c with
  | nil => rfl
  | cons f hf c ih => rw [cons_append, labels_cons, labels_cons, ih, List.cons_append]

@[simp]
theorem ArrowChain.length_labels (c : ArrowChain x y) : (c.labels ℓ).length = c.length := by
  induction c with
  | nil => rfl
  | cons f hf c ih => rw [labels_cons, List.length_cons, ih, length_cons]

/-- A condition on all pairs of successive labels, in terms of the arrows of the chain. -/
theorem ArrowChain.isChain_labels_iff {R : Λ → Λ → Prop} {c : ArrowChain x z} :
    (c.labels ℓ).IsChain R ↔ ∀ ⦃u y v : C⦄ (a : ArrowChain x u) (f : u ⟶ y) (hf : u ≠ y)
      (g : y ⟶ v) (hg : y ≠ v) (b : ArrowChain v z), c = a ++ cons f hf (cons g hg b) →
        R (ℓ f) (ℓ g) := by
  constructor
  · rintro h u y v a f hf g hg b rfl
    rw [labels_append, labels_cons, labels_cons] at h
    exact (List.isChain_cons_cons.mp (List.isChain_append.mp h).2.1).1
  · intro h
    induction c with
    | nil => exact List.isChain_nil
    | cons f hf c ih =>
      cases c with
      | nil => exact List.isChain_singleton _
      | cons g hg b =>
        refine List.isChain_cons_cons.mpr ⟨h (.nil _) f hf g hg b rfl, ih ?_⟩
        intro u y v a f' hf' g' hg' b' e
        exact h (cons f hf a) f' hf' g' hg' b' (congrArg (cons f hf) e)

end Labels

/-! ### The conditions -/

section Conditions

variable {x y z : C}

/-- The labels of the chain are strictly increasing. -/
def IsIncreasing [LT Λ] (c : ArrowChain x z) : Prop := (c.labels ℓ).IsChain (· < ·)

/-- The labels of the chain are weakly decreasing: no label is smaller than the next one. If the
labels are in a poset, successive labels may be incomparable. -/
def IsWeaklyDecreasing [LT Λ] (c : ArrowChain x z) : Prop :=
  (c.labels ℓ).IsChain fun a b => ¬ a < b

/-- The saturated chain `c` is **lexicographically least**: its label sequence precedes those of all
other saturated chains with the same composition. In a poset these are the other maximal chains of
the interval between the ends of `c`. -/
def IsLexLeast [LT Λ] (c : ArrowChain x z) : Prop :=
  ∀ d : ArrowChain x z, d.IsSaturated → d.comp = c.comp → d ≠ c →
    LexPrec (c.labels ℓ) (d.labels ℓ)

/-- The **prefix condition**: the label sequences of two different saturated chains with the same
composition are not prefixes of each other. -/
def PrefixCondition : Prop :=
  ∀ ⦃x z : C⦄ (c d : ArrowChain x z), c.IsSaturated → d.IsSaturated → c.comp = d.comp → c ≠ d →
    ¬ c.labels ℓ <+: d.labels ℓ

/-- The lexicographic relation is a total order on the saturated chains with a given composition. -/
def IsLexTotal [LT Λ] : Prop :=
  ∀ ⦃x z : C⦄ (c d : ArrowChain x z), c.IsSaturated → d.IsSaturated → c.comp = d.comp → c ≠ d →
    LexPrec (c.labels ℓ) (d.labels ℓ) ∨ LexPrec (d.labels ℓ) (c.labels ℓ)

/-- **EL-labelings.** For each arrow `m` there is exactly one saturated chain with composition `m`
and strictly increasing labels, and it lexicographically precedes all other saturated chains with
composition `m`. In a poset, `m` stands for an interval. -/
def IsELLabeling [LT Λ] : Prop :=
  ∀ ⦃x z : C⦄ (m : x ⟶ z), ∃ c : ArrowChain x z, (c.IsSaturated ∧ c.comp = m) ∧ IsIncreasing ℓ c ∧
    ∀ d : ArrowChain x z, d.IsSaturated → d.comp = m → d ≠ c →
      ¬ IsIncreasing ℓ d ∧ LexPrec (c.labels ℓ) (d.labels ℓ)

/-- The **LEX-condition**: if a saturated chain consists of three nonempty parts `p, q, r` such that
`p, q` and `q, r` are lexicographically least, then `p, q, r` is lexicographically least. -/
def LexCondition [LT Λ] : Prop :=
  ∀ ⦃x y z t : C⦄ (p : ArrowChain x y) (q : ArrowChain y z) (r : ArrowChain z t), x ≠ y → y ≠ z →
    z ≠ t → p.IsSaturated → q.IsSaturated → r.IsSaturated → IsLexLeast ℓ (p ++ q) →
      IsLexLeast ℓ (q ++ r) → IsLexLeast ℓ (p ++ (q ++ r))

/-- The **SLEX-condition**: the LEX-condition for `p` and `q` that consist of one arrow. -/
def ShortLexCondition [LT Λ] : Prop :=
  ∀ ⦃x y z t : C⦄ (f : x ⟶ y) (hf : x ≠ y) (g : y ⟶ z) (hg : y ≠ z) (r : ArrowChain z t),
    Indecomposable f → Indecomposable g → r.IsSaturated → IsLexLeast ℓ (cons f hf (single g hg)) →
      IsLexLeast ℓ (cons g hg r) → IsLexLeast ℓ (cons f hf (cons g hg r))

/-- The **BS-condition**: a saturated chain with at least two inner objects that is not
lexicographically least has a proper part that is not lexicographically least. -/
def BadSubchainCondition [LT Λ] : Prop :=
  ∀ ⦃x t : C⦄ (c : ArrowChain x t), c.IsSaturated → ¬ IsLexLeast ℓ c → 3 ≤ c.length →
    ∃ (y z : C) (a : ArrowChain x y) (b : ArrowChain y z) (r : ArrowChain z t),
      c = a ++ (b ++ r) ∧ (x ≠ y ∨ z ≠ t) ∧ ¬ IsLexLeast ℓ b

/-- The **SBS-condition**: a saturated chain that is not lexicographically least contains two
successive arrows that do not form a lexicographically least chain. -/
def ShortBadSubchainCondition [LT Λ] : Prop :=
  ∀ ⦃x t : C⦄ (c : ArrowChain x t), c.IsSaturated → ¬ IsLexLeast ℓ c →
    ∃ (y q z : C) (a : ArrowChain x y) (f : y ⟶ q) (hf : y ≠ q) (g : q ⟶ z) (hg : q ≠ z)
      (r : ArrowChain z t), c = a ++ cons f hf (cons g hg r) ∧
        ¬ IsLexLeast ℓ (cons f hf (single g hg))

/-- **LEX-labelings.** The LEX-condition holds, and any two saturated chains with the same
composition are lexicographically comparable. For labels in a linear order the second condition is
the prefix condition, see `isLexTotal_iff_prefixCondition`. -/
def IsLexLabeling [LT Λ] : Prop := IsLexTotal ℓ ∧ LexCondition ℓ

/-- A chain is **mediocre** if no two successive arrows of it form a lexicographically least chain.
-/
def IsMediocre [LT Λ] (c : ArrowChain x z) : Prop :=
  ∀ ⦃u y v : C⦄ (a : ArrowChain x u) (f : u ⟶ y) (hf : u ≠ y) (g : y ⟶ v) (hg : y ≠ v)
    (b : ArrowChain v z), c = a ++ cons f hf (cons g hg b) →
      ¬ IsLexLeast ℓ (cons f hf (single g hg))

/-- The successive arrows `f` and `g` can be replaced by a saturated chain with the same composition
that lexicographically precedes `f, g`. -/
def IsImprovable [LT Λ] (f : x ⟶ y) (g : y ⟶ z) : Prop :=
  ∃ c : ArrowChain x z, c.IsSaturated ∧ c.comp = f ≫ g ∧ LexPrec (c.labels ℓ) [ℓ f, ℓ g]

/-- Every saturated chain that is not lexicographically least contains two successive arrows that
can be replaced by a preceding chain. -/
def HasImprovements [LT Λ] : Prop :=
  ∀ ⦃x t : C⦄ (c : ArrowChain x t), c.IsSaturated → ¬ IsLexLeast ℓ c →
    ∃ (y q z : C) (a : ArrowChain x y) (f : y ⟶ q) (hf : y ≠ q) (g : q ⟶ z) (hg : q ≠ z)
      (r : ArrowChain z t), c = a ++ cons f hf (cons g hg r) ∧ IsImprovable ℓ f g

end Conditions

variable {ℓ} {x y z t : C}

theorem isSaturated_pair {f : x ⟶ y} {g : y ⟶ z} (hf : Indecomposable f) (hg : Indecomposable g)
    (hf' : x ≠ y) (hg' : y ≠ z) : (cons f hf' (single g hg')).IsSaturated := ⟨hf, hg, trivial⟩

theorem comp_pair (f : x ⟶ y) (g : y ⟶ z) (hf : x ≠ y) (hg : y ≠ z) :
    (cons f hf (single g hg)).comp = f ≫ g := by
  rw [comp_cons, single, comp_cons, comp_nil, Category.comp_id]

/-- If two successive arrows can be improved, they do not form a lexicographically least chain. -/
theorem IsImprovable.not_isLexLeast [Preorder Λ] {f : x ⟶ y} {g : y ⟶ z} (h : IsImprovable ℓ f g)
    (hf : x ≠ y) (hg : y ≠ z) : ¬ IsLexLeast ℓ (cons f hf (single g hg)) := fun h' => by
  obtain ⟨c, hc, hc', hlt⟩ := h
  refine (h' c hc (hc'.trans (comp_pair f g hf hg).symm) ?_).asymm hlt
  rintro rfl
  exact not_lexPrec_self _ hlt

theorem IsImprovable.exists_isSaturated [Preorder Λ] {f : x ⟶ y} {g : y ⟶ z}
    (h : IsImprovable ℓ f g) (hf : x ≠ y) (hg : y ≠ z) :
    ∃ c : ArrowChain x z, c.IsSaturated ∧ c.comp = f ≫ g ∧ c ≠ cons f hf (single g hg) :=
  let ⟨c, hc, hc', hlt⟩ := h
  ⟨c, hc, hc', by rintro rfl; exact not_lexPrec_self _ hlt⟩

/-! ### The prefix condition -/

/-- If any two chains with the same composition are comparable, the prefix condition holds. -/
theorem IsLexTotal.prefixCondition [Preorder Λ] (h : IsLexTotal ℓ) : PrefixCondition ℓ :=
  fun _ _ c d hc hd hcd hne =>
    (h c d hc hd hcd hne).elim (fun h => h.not_isPrefix.1) fun h => h.not_isPrefix.2

/-- For labels in a linear order, the prefix condition says that any two saturated chains with the
same composition are lexicographically comparable. -/
theorem isLexTotal_iff_prefixCondition [LinearOrder Λ] : IsLexTotal ℓ ↔ PrefixCondition ℓ :=
  ⟨IsLexTotal.prefixCondition, fun h _ _ c d hc hd hcd hne =>
    lexPrec_or_lexPrec (h c d hc hd hcd hne) (h d c hd hc hcd.symm hne.symm)⟩

/-- Under the prefix condition, the comparison of two chains that differ only in one part is the
comparison of these parts. -/
theorem PrefixCondition.lexPrec_append_iff [Preorder Λ] (h : PrefixCondition ℓ)
    {a : ArrowChain x y} {c d : ArrowChain y z} {b b' : ArrowChain z t} (hc : c.IsSaturated)
    (hd : d.IsSaturated) (hcd : c.comp = d.comp) (hne : c ≠ d) :
    LexPrec ((a ++ (c ++ b)).labels ℓ) ((a ++ (d ++ b')).labels ℓ) ↔
      LexPrec (c.labels ℓ) (d.labels ℓ) := by
  rw [labels_append, labels_append, labels_append, labels_append, lexPrec_append_left_iff]
  exact ⟨lexPrec_of_append (h c d hc hd hcd hne) (h d c hd hc hcd.symm hne.symm),
    fun h => h.append_right _ _⟩

/-- Under the prefix condition, the parts of a lexicographically least chain are lexicographically
least. -/
theorem IsLexLeast.of_append [Preorder Λ] (h : PrefixCondition ℓ) {a : ArrowChain x y}
    {c : ArrowChain y z} {b : ArrowChain z t} (hs : (a ++ (c ++ b)).IsSaturated)
    (hl : IsLexLeast ℓ (a ++ (c ++ b))) : IsLexLeast ℓ c := by
  intro d hd hdc hne
  have hs' := isSaturated_append.mp hs
  have hs'' := isSaturated_append.mp hs'.2
  refine (h.lexPrec_append_iff (a := a) (b := b) (b' := b) hs''.1 hd hdc.symm hne.symm).mp
    (hl _ ?_ ?_ ?_)
  · exact isSaturated_append.mpr ⟨hs'.1, isSaturated_append.mpr ⟨hd, hs''.2⟩⟩
  · rw [comp_append, comp_append, comp_append, comp_append, hdc]
  · intro e
    have e' := congrArg (fun p => (p.labels ℓ)) e
    simp only [labels_append, List.append_cancel_left_eq, List.append_cancel_right_eq] at e'
    exact h d c hd hs''.1 hdc hne (e' ▸ List.prefix_refl _)

/-! ### The equivalent forms of the LEX-condition -/

section Equivalence

variable [IsAcyclicCat C]

theorem isLexLeast_nil [LT Λ] : IsLexLeast ℓ (ArrowChain.nil x) := fun d _ _ hne =>
  (hne d.eq_nil).elim

theorem isLexLeast_single [LT Λ] {f : x ⟶ y} (hf : Indecomposable f) (h : x ≠ y) :
    IsLexLeast ℓ (single f h) := fun _ _ hd hne =>
  (hne (eq_single_of_indecomposable hf h (hd.trans (Category.comp_id f)))).elim

theorem LexCondition.shortLexCondition [LT Λ] (h : LexCondition ℓ) : ShortLexCondition ℓ := by
  intro x y z t f hf g hg r hf' hg' hr h₁ h₂
  by_cases hzt : z = t
  · subst hzt
    obtain rfl := r.eq_nil
    exact h₁
  · exact h (single f hf) (single g hg) r hf hg hzt ⟨hf', trivial⟩ ⟨hg', trivial⟩ hr h₁ h₂

theorem ShortLexCondition.shortBadSubchainCondition [LT Λ] (h : ShortLexCondition ℓ) :
    ShortBadSubchainCondition ℓ := by
  intro x t c hc hl
  induction c with
  | nil => exact (hl isLexLeast_nil).elim
  | cons f hf c ih =>
    cases c with
    | nil => exact (hl (isLexLeast_single hc.1 hf)).elim
    | cons g hg r =>
      by_cases h₁ : IsLexLeast ℓ (cons f hf (single g hg))
      · obtain ⟨y, q, z, a, f', hf', g', hg', r', e, h'⟩ := ih hc.2 fun h₂ =>
          hl (h f hf g hg r hc.1 hc.2.1 hc.2.2 h₁ h₂)
        exact ⟨y, q, z, cons f hf a, f', hf', g', hg', r', congrArg (cons f hf) e, h'⟩
      · exact ⟨_, _, _, .nil _, f, hf, g, hg, r, rfl, h₁⟩

theorem ShortBadSubchainCondition.badSubchainCondition [LT Λ] (h : ShortBadSubchainCondition ℓ) :
    BadSubchainCondition ℓ := by
  intro x t c hc hl hlen
  obtain ⟨y, q, z, a, f, hf, g, hg, r, rfl, h'⟩ := h c hc hl
  refine ⟨y, z, a, cons f hf (single g hg), r, rfl, ?_, h'⟩
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨rfl, rfl⟩ := hcon
  rw [a.eq_nil, r.eq_nil] at hlen
  simp at hlen

theorem BadSubchainCondition.shortBadSubchainCondition [LT Λ] (h : BadSubchainCondition ℓ) :
    ShortBadSubchainCondition ℓ := by
  suffices H : ∀ (n : ℕ) ⦃x t : C⦄ (c : ArrowChain x t), c.length = n → c.IsSaturated →
      ¬ IsLexLeast ℓ c → ∃ (y q z : C) (a : ArrowChain x y) (f : y ⟶ q) (hf : y ≠ q) (g : q ⟶ z)
        (hg : q ≠ z) (r : ArrowChain z t), c = a ++ cons f hf (cons g hg r) ∧
          ¬ IsLexLeast ℓ (cons f hf (single g hg)) from fun x t c => H _ c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x t c hn hc hl
    by_cases hlen : 3 ≤ c.length
    · obtain ⟨y, z, a, b, r, rfl, hne, hb⟩ := h c hc hl hlen
      have hb' := (isSaturated_append.mp (isSaturated_append.mp hc).2).1
      obtain ⟨y', q, z', a', f, hf, g, hg, r', rfl, h'⟩ := ih b.length (by
        rw [← hn, length_append, length_append]
        rcases hne with hne | hne
        · have := length_eq_zero hne a
          omega
        · have := length_eq_zero hne r
          omega) b rfl hb' hb
      exact ⟨y', q, z', a ++ a', f, hf, g, hg, r' ++ r, by
        rw [append_assoc, append_assoc]; rfl, h'⟩
    · cases c with
      | nil => exact (hl isLexLeast_nil).elim
      | cons f hf c =>
        cases c with
        | nil => exact (hl (isLexLeast_single hc.1 hf)).elim
        | cons g hg r =>
          cases r with
          | nil => exact ⟨_, _, _, .nil _, f, hf, g, hg, .nil _, rfl, hl⟩
          | cons k hk r => simp at hlen

omit [IsAcyclicCat C] in
theorem ShortBadSubchainCondition.lexCondition [Preorder Λ] (h : ShortBadSubchainCondition ℓ)
    (hp : PrefixCondition ℓ) : LexCondition ℓ := by
  intro x y z t p q r hxy hyz hzt hps hqs hrs h₁ h₂
  by_contra hl
  have hs : (p ++ (q ++ r)).IsSaturated :=
    isSaturated_append.mpr ⟨hps, isSaturated_append.mpr ⟨hqs, hrs⟩⟩
  obtain ⟨u, v, w, a, f, hf, g, hg, b, e, h'⟩ := h _ hs hl
  have hpq : (p ++ q).IsSaturated := isSaturated_append.mpr ⟨hps, hqs⟩
  have hqr : (q ++ r).IsSaturated := isSaturated_append.mpr ⟨hqs, hrs⟩
  -- the arrows `f, g` lie in `q, r` or in `p, q`
  rcases append_eq_append e with ⟨e₁, rfl, he⟩ | ⟨e₁, rfl, he⟩
  · refine h' (IsLexLeast.of_append hp (a := e₁) (b := b) ?_ ?_)
    · change (e₁ ++ cons f hf (cons g hg b)).IsSaturated
      rwa [← he]
    · change IsLexLeast ℓ (e₁ ++ cons f hf (cons g hg b))
      rwa [← he]
  · -- `p = a, e₁`, and `f, g` begins inside `p` or at its end
    cases e₁ with
    | nil =>
      refine h' (IsLexLeast.of_append hp (a := .nil _) (b := b) ?_ ?_)
      · change (cons f hf (cons g hg b)).IsSaturated
        rwa [he]
      · change IsLexLeast ℓ (cons f hf (cons g hg b))
        rwa [he]
    | cons f' hf' e₁ =>
      obtain ⟨rfl, hh⟩ := cons.inj he
      obtain rfl := eq_of_heq hh.1
      have he := eq_of_heq hh.2
      cases e₁ with
      | nil =>
        cases q with
        | nil => exact hyz rfl
        | cons g' hg' q =>
          obtain ⟨rfl, hh⟩ := cons.inj he
          obtain rfl := eq_of_heq hh.1
          refine h' (IsLexLeast.of_append hp (a := a) (b := q) ?_ ?_)
          · rw [append_assoc] at hpq
            exact hpq
          · rw [append_assoc] at h₁
            exact h₁
      | cons g' hg' e₁ =>
        obtain ⟨rfl, hh⟩ := cons.inj he
        obtain rfl := eq_of_heq hh.1
        refine h' (IsLexLeast.of_append hp (a := a) (b := e₁ ++ q) ?_ ?_)
        · rw [append_assoc] at hpq
          exact hpq
        · rw [append_assoc] at h₁
          exact h₁

/-- **The equivalent forms of the LEX-condition.** Under the prefix condition, the conditions LEX,
SLEX, BS and SBS are equivalent. The labels may lie in any partially ordered set. Only the step from
SBS to LEX uses the prefix condition. -/
theorem lexCondition_tfae [Preorder Λ] (hp : PrefixCondition ℓ) :
    [LexCondition ℓ, ShortLexCondition ℓ, BadSubchainCondition ℓ,
      ShortBadSubchainCondition ℓ].TFAE := by
  tfae_have 1 → 2 := LexCondition.shortLexCondition
  tfae_have 2 → 4 := ShortLexCondition.shortBadSubchainCondition
  tfae_have 4 → 3 := ShortBadSubchainCondition.badSubchainCondition
  tfae_have 3 → 4 := BadSubchainCondition.shortBadSubchainCondition
  tfae_have 4 → 1 := fun h => h.lexCondition hp
  tfae_finish

end Equivalence

/-! ### EL-labelings -/

section EL

variable [Preorder Λ] [IsAcyclicCat C]

omit [IsAcyclicCat C] in
/-- In an EL-labeling the lexicographically least chains are the increasing ones. -/
theorem IsELLabeling.isLexLeast_iff (h : IsELLabeling ℓ) {c : ArrowChain x z} (hc : c.IsSaturated) :
    IsLexLeast ℓ c ↔ IsIncreasing ℓ c := by
  obtain ⟨c₀, ⟨h₀, h₀'⟩, hi, hu⟩ := h c.comp
  by_cases e : c = c₀
  · subst e
    exact iff_of_true (fun d hd hd' hne => (hu d hd hd' hne).2) hi
  · obtain ⟨h₁, h₂⟩ := hu c hc rfl e
    exact iff_of_false (fun h' => (h' c₀ h₀ h₀' (Ne.symm e)).asymm h₂) h₁

/-- In an EL-labeling, two successive arrows can be improved if and only if the first label is not
smaller than the second one. -/
theorem IsELLabeling.isImprovable_iff (h : IsELLabeling ℓ) {f : x ⟶ y} {g : y ⟶ z}
    (hf : Indecomposable f) (hg : Indecomposable g) : IsImprovable ℓ f g ↔ ¬ ℓ f < ℓ g := by
  have hs : (cons f hf.ne (single g hg.ne)).IsSaturated := ⟨hf, hg, trivial⟩
  have hinc : IsIncreasing ℓ (cons f hf.ne (single g hg.ne)) ↔ ℓ f < ℓ g :=
    List.isChain_cons_cons.trans (and_iff_left (List.isChain_singleton _))
  constructor
  · intro h' h''
    exact h'.not_isLexLeast hf.ne hg.ne ((h.isLexLeast_iff hs).mpr (hinc.mpr h''))
  · intro h'
    obtain ⟨c₀, ⟨h₀, h₀'⟩, hi, hu⟩ := h (f ≫ g)
    refine ⟨c₀, h₀, h₀', (hu _ hs (comp_pair _ _ _ _) ?_).2⟩
    rintro rfl
    exact h' (hinc.mp hi)

omit [IsAcyclicCat C] in
/-- In an EL-labeling the mediocre chains are the chains with weakly decreasing labels. -/
theorem IsELLabeling.isMediocre_iff (h : IsELLabeling ℓ) {c : ArrowChain x z}
    (hc : c.IsSaturated) : IsMediocre ℓ c ↔ IsWeaklyDecreasing ℓ c := by
  rw [IsWeaklyDecreasing, isChain_labels_iff]
  refine forall₃_congr fun u y v => forall₃_congr fun a f hf => forall₃_congr fun g hg b =>
    forall_congr' fun e => not_congr ?_
  subst e
  have hs := (isSaturated_append.mp hc).2
  refine (h.isLexLeast_iff (isSaturated_pair hs.1 hs.2.1 _ _)).trans ?_
  exact List.isChain_cons_cons.trans (and_iff_left (List.isChain_singleton _))

/-- Every EL-labeling has improvements, also if different chains have the same or incomparable label
sequences. -/
theorem IsELLabeling.hasImprovements (h : IsELLabeling ℓ) : HasImprovements ℓ := by
  intro x t c hc hl
  rw [h.isLexLeast_iff hc, IsIncreasing, isChain_labels_iff] at hl
  push Not at hl
  obtain ⟨u, y, v, a, f, hf, g, hg, b, rfl, hlt⟩ := hl
  have hs := (isSaturated_append.mp hc).2
  exact ⟨u, y, v, a, f, hf, g, hg, b, rfl, (h.isImprovable_iff hs.1 hs.2.1).mpr hlt⟩

omit [IsAcyclicCat C] in
/-- **Every EL-labeling satisfies the LEX-condition.** -/
theorem IsELLabeling.lexCondition (h : IsELLabeling ℓ) : LexCondition ℓ := by
  intro x y z t p q r _ hyz _ hp hq hr h₁ h₂
  rw [h.isLexLeast_iff (isSaturated_append.mpr ⟨hp, hq⟩), IsIncreasing, labels_append] at h₁
  rw [h.isLexLeast_iff (isSaturated_append.mpr ⟨hq, hr⟩), IsIncreasing, labels_append] at h₂
  rw [h.isLexLeast_iff (isSaturated_append.mpr ⟨hp, isSaturated_append.mpr ⟨hq, hr⟩⟩),
    IsIncreasing, labels_append, labels_append]
  cases q with
  | nil => exact (hyz rfl).elim
  | cons g hg q =>
    rw [labels_cons] at h₁ h₂ ⊢
    rw [List.isChain_append] at h₁ ⊢
    exact ⟨h₁.1, h₂, fun a ha b hb => h₁.2.2 a ha b (by simpa using hb)⟩

end EL

/-! ### LEX-labelings -/

section LEX

variable [Preorder Λ] [IsAcyclicCat C]

/-- If chains with the same composition are comparable, two successive arrows can be improved unless
they form a lexicographically least chain. -/
theorem IsLexTotal.isImprovable_iff (h : IsLexTotal ℓ) {f : x ⟶ y} {g : y ⟶ z}
    (hf : Indecomposable f) (hg : Indecomposable g) :
    IsImprovable ℓ f g ↔ ¬ IsLexLeast ℓ (cons f hf.ne (single g hg.ne)) := by
  refine ⟨fun h' => h'.not_isLexLeast _ _, fun h' => ?_⟩
  simp only [IsLexLeast, not_forall] at h'
  obtain ⟨d, hd, hd', hne, hlt⟩ := h'
  exact ⟨d, hd, hd'.trans (comp_pair _ _ _ _),
    (h d _ hd (isSaturated_pair hf hg _ _) hd' hne).resolve_right hlt⟩

theorem IsLexTotal.hasImprovements_iff (h : IsLexTotal ℓ) :
    HasImprovements ℓ ↔ ShortBadSubchainCondition ℓ := by
  refine forall₂_congr fun x t => forall₃_congr fun c hc _ => ?_
  refine exists₃_congr fun y q z => exists₃_congr fun a f hf => exists₃_congr fun g hg r =>
    and_congr_right fun e => ?_
  subst e
  have hs := (isSaturated_append.mp hc).2
  exact h.isImprovable_iff hs.1 hs.2.1

/-- Every LEX-labeling has improvements. -/
theorem IsLexLabeling.hasImprovements (h : IsLexLabeling ℓ) : HasImprovements ℓ :=
  h.1.hasImprovements_iff.mpr h.2.shortLexCondition.shortBadSubchainCondition

/-- If chains with the same composition are comparable, a labeling is a LEX-labeling if and only if
it has improvements. -/
theorem IsLexTotal.isLexLabeling_iff (h : IsLexTotal ℓ) : IsLexLabeling ℓ ↔ HasImprovements ℓ :=
  ⟨IsLexLabeling.hasImprovements, fun h' => ⟨h, (h.hasImprovements_iff.mp h').lexCondition
    h.prefixCondition⟩⟩

omit [IsAcyclicCat C] in
/-- If a labeling has improvements, two successive arrows can be improved unless they form a
lexicographically least chain. -/
theorem HasImprovements.isImprovable_iff (h : HasImprovements ℓ) {f : x ⟶ y} {g : y ⟶ z}
    (hf : Indecomposable f) (hg : Indecomposable g) (hf' : x ≠ y) (hg' : y ≠ z) :
    IsImprovable ℓ f g ↔ ¬ IsLexLeast ℓ (cons f hf' (single g hg')) := by
  refine ⟨fun h' => h'.not_isLexLeast hf' hg', fun h' => ?_⟩
  obtain ⟨u', y', v', a', f', hf', g', hg', b', e, hi⟩ := h _ (isSaturated_pair hf hg _ _) h'
  cases a' with
  | nil =>
    obtain ⟨rfl, hh⟩ := cons.inj e
    obtain rfl := eq_of_heq hh.1
    obtain ⟨rfl, hh⟩ := cons.inj (eq_of_heq hh.2)
    obtain rfl := eq_of_heq hh.1
    exact hi
  | cons k hk a' =>
    have hlen := congrArg length e
    simp [single] at hlen
    omega

omit [IsAcyclicCat C] in
/-- If a labeling has improvements, a chain is mediocre if and only if every two successive arrows
of it can be improved. -/
theorem HasImprovements.isMediocre_iff (h : HasImprovements ℓ) {c : ArrowChain x z}
    (hc : c.IsSaturated) : IsMediocre ℓ c ↔ ∀ ⦃u y v : C⦄ (a : ArrowChain x u) (f : u ⟶ y)
      (hf : u ≠ y) (g : y ⟶ v) (hg : y ≠ v) (b : ArrowChain v z),
        c = a ++ cons f hf (cons g hg b) → IsImprovable ℓ f g := by
  refine forall₃_congr fun u y v => forall₃_congr fun a f hf => forall₃_congr fun g hg b =>
    forall_congr' fun e => ?_
  subst e
  have hs := (isSaturated_append.mp hc).2
  exact (h.isImprovable_iff hs.1 hs.2.1 hf hg).symm

/-- **The exchange property.** Let `ℓ` be a labeling with improvements, and let `c ≠ d` be saturated
chains that refine the chain `p`, where `d` does not precede `c`. Then `d` has two successive arrows
`f, g`, with a common object `y` that is not an object of `p`, and `f, g` can be replaced by a
preceding saturated chain. -/
theorem HasImprovements.exists_exchange (h : HasImprovements ℓ) {c d p : ArrowChain x z}
    (hc : c.IsSaturated) (hd : d.IsSaturated) (hcp : c.Refines p) (hdp : d.Refines p) (hne : c ≠ d)
    (hdc : ¬ LexPrec (d.labels ℓ) (c.labels ℓ)) :
    ∃ (u y v : C) (a : ArrowChain x u) (f : u ⟶ y) (hf : u ≠ y) (g : y ⟶ v) (hg : y ≠ v)
      (b : ArrowChain v z), d = a ++ cons f hf (cons g hg b) ∧ y ∉ p.objs ∧ IsImprovable ℓ f g := by
  obtain ⟨u, v, a, α, β, r, r', rfl, rfl, h₁, h₂, h₃⟩ := exists_first_difference hcp hdp hne
  have hα := (isSaturated_append.mp (isSaturated_append.mp hc).2).1
  have hβ := (isSaturated_append.mp (isSaturated_append.mp hd).2).1
  obtain ⟨u', y, v', a', f, hf, g, hg, b, rfl, hi⟩ := h β hβ fun hl => hdc (by
    rw [labels_append, labels_append, labels_append, labels_append, lexPrec_append_left_iff]
    exact (hl α hα h₁ h₂).append_right _ _)
  refine ⟨u', y, v', a ++ a', f, hf, g, hg, b ++ r', ?_, h₃ y ?_ ?_, hi⟩
  · rw [append_assoc, append_assoc]
    rfl
  · simp
  · rintro rfl
    exact hg (IsAcyclicCat.obj_eq g b.comp)

end LEX

end AcyclicCat

end TopComb
