module

public import TopComb.Shelling.LabelingTransfer

/-!
# Chapter 12, Section 2: lexicographic shellability

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 12.2.1–12.2.3, pp. 216–222, for posets.
The examples are in `Chapter12.Section2Examples`, the results for acyclic categories in
`Chapter12.Section2Categories`.

`Hat P` is the poset `P` with a least element `⊥` and a greatest element `⊤` added. A labeling of
the edges of the Hasse diagram of `Hat P` is a function `ℓ : Hat P → Hat P → Λ`, of which only the
values `ℓ x y` for covering relations `x ⋖ y` are used. A maximal chain of an interval `[x, z]` is a
`c : TopComb.AcyclicCat.ArrowChain x z` with `c.IsSaturated`: a list of successive covering
relations from `x` to `z`. Its label sequence is `c.labels (edgeLabeling ℓ)`. Since `P` is a
category with at most one morphism between two objects, the composition of a chain, `c.comp`, only
depends on `x` and `z`.

`TopComb.LexPrec l m` is the relation `l ≺ m` of p. 217: at the first place where the sequences
differ, both have an entry, and the entry of `l` is smaller. If one sequence is a prefix of the
other one, neither of them precedes the other one.
-/

@[expose] public section

open TopComb TopComb.AcyclicCat TopComb.AcyclicCat.ArrowChain TopComb.FaceLabeling TauCeti.SetLike
  TauCeti.AbstractSimplicialComplex CategoryTheory SSet
open scoped ContinuousMap Simplicial

namespace CombinatorialAlgebraicTopology

universe w v u

/-! ### 12.2.1 Labeling edges as a way to order chains -/

/-- The poset `P̂` (p. 216): `P` with a least element `⊥` and a greatest element `⊤` added. -/
abbrev Hat (P : Type u) : Type u := WithBot (WithTop P)

instance {P : Type u} [Finite P] : Finite (Hat P) :=
  inferInstanceAs (Finite (Option (Option P)))

section Posets

variable {P : Type u} [PartialOrder P] {Λ : Type w} {ℓ : Hat P → Hat P → Λ}

/-- The inclusion of `P` into `P̂`. -/
abbrev hatEmbedding (P : Type u) [PartialOrder P] : P ↪o Hat P :=
  WithTop.coeOrderHom.trans WithBot.coeOrderHom

/-- The maximal chains of `P̂`. -/
abbrev MaximalChain (P : Type u) [PartialOrder P] : Type u := SaturatedChain (⊥ : Hat P) ⊤

/-- The simplex of `Δ(P)` that corresponds to a maximal chain of `P̂` (p. 216, (2)): the set of the
elements of `P` in the chain. -/
noncomputable def simplexOfChain [Nonempty P] (c : MaximalChain P) :
    Face (orderComplex P).toPreAbstractSimplicialComplex :=
  chainFace (ι := hatEmbedding P) exists_eq_coe_withBot_withTop_iff c

/-- Page 216, (2). The maximal simplices of the order complex of `P` correspond to the maximal
chains of `P̂`; the vertices of the simplex of a chain are its elements other than `⊥` and `⊤`, so
their number is the number of the steps of the chain minus one. -/
theorem section_12_2_maximal_chains [Finite P] [Nonempty P] :
    Function.Injective (simplexOfChain (P := P)) ∧
      (∀ σ, IsMax σ ↔ ∃ c, simplexOfChain (P := P) c = σ) ∧
      (∀ (c : MaximalChain P) (p : P), p ∈ (simplexOfChain c).1 ↔ hatEmbedding P p ∈ c.1.objs) ∧
      ∀ c : MaximalChain P, (simplexOfChain c).1.card + 1 = c.1.length :=
  ⟨chainFace_injective exists_eq_coe_withBot_withTop_iff,
    fun _ => isMax_iff_exists_chainFace exists_eq_coe_withBot_withTop_iff,
    fun _ _ => mem_chainFace exists_eq_coe_withBot_withTop_iff,
    card_chainFace exists_eq_coe_withBot_withTop_iff⟩

/-- The list `e` of the maximal chains of `P̂` **follows the lexicographic order**: a chain that
lexicographically precedes another one comes first. Chains that are not comparable, for instance
chains with the same labels, may be listed in any order. -/
def FollowsLexOrder [LT Λ] (ℓ : Hat P → Hat P → Λ) {t : ℕ} (e : Fin t ≃ MaximalChain P) : Prop :=
  ∀ i j, LexPrec ((e i).1.labels (edgeLabeling ℓ)) ((e j).1.labels (edgeLabeling ℓ)) → i < j

/-- Such a list exists for every labeling of a finite poset. -/
theorem section_12_2_exists_list [Finite P] [Preorder Λ] (ℓ : Hat P → Hat P → Λ) :
    ∃ (t : ℕ) (e : Fin t ≃ MaximalChain P), FollowsLexOrder ℓ e :=
  exists_equiv_fin_lexPrec fun c : MaximalChain P => c.1.labels (edgeLabeling ℓ)

/-- The **prefix condition** (p. 216): in no interval of `P̂` the label sequence of a maximal chain
is a prefix of the label sequence of another one. For labels in a linear order this holds if and
only if any two maximal chains of an interval are lexicographically comparable. -/
theorem section_12_2_prefix [LinearOrder Λ] : PrefixCondition (edgeLabeling ℓ) ↔
    ∀ ⦃x z : Hat P⦄ (c d : ArrowChain x z), c.IsSaturated → d.IsSaturated → c ≠ d →
      LexPrec (c.labels (edgeLabeling ℓ)) (d.labels (edgeLabeling ℓ)) ∨
        LexPrec (d.labels (edgeLabeling ℓ)) (c.labels (edgeLabeling ℓ)) :=
  isLexTotal_iff_prefixCondition.symm.trans
    ⟨fun h _ _ c d hc hd hne => h c d hc hd (Subsingleton.elim _ _) hne,
      fun h _ _ c d hc hd _ hne => h c d hc hd hne⟩

/-- **Remark 12.7** (p. 216). If the prefix condition holds, two chains `a, c, b` and `a, d, b'`
that first differ in an interval `[y, z]`, where the parts `c` and `d` are maximal chains, are
compared as `c` and `d`. The example in Figure 12.1, where this does not hold, is
`remark_12_7_figure`. -/
theorem remark_12_7 [Preorder Λ] (h : PrefixCondition (edgeLabeling ℓ)) {x y z t : Hat P}
    {a : ArrowChain x y} {c d : ArrowChain y z} {b b' : ArrowChain z t} (hc : c.IsSaturated)
    (hd : d.IsSaturated) (hne : c ≠ d) :
    LexPrec ((a ++ (c ++ b)).labels (edgeLabeling ℓ)) ((a ++ (d ++ b')).labels (edgeLabeling ℓ)) ↔
      LexPrec (c.labels (edgeLabeling ℓ)) (d.labels (edgeLabeling ℓ)) :=
  h.lexPrec_append_iff hc hd (Subsingleton.elim _ _) hne

/-! ### 12.2.2 EL-labeling -/

/-- The relation `≺` in **Definition 12.8** (p. 217): the sequence `l` precedes `m` if there is a
common beginning `u` after which `l` has the entry `a` and `m` has the entry `b` with `a < b`. -/
theorem definition_12_8_precedes [LT Λ] {l m : List Λ} : LexPrec l m ↔
    ∃ (u : List Λ) (a b : Λ) (l' m' : List Λ), a < b ∧ l = u ++ a :: l' ∧ m = u ++ b :: m' :=
  lexPrec_iff_exists

/-- **Definition 12.8** (p. 217), the EL-conditions: every interval `[x, z]` of `P̂` has exactly one
maximal chain with strictly increasing labels, and this chain precedes all other maximal chains of
the interval. -/
theorem definition_12_8 [LT Λ] : IsELLabeling (edgeLabeling ℓ) ↔ ∀ ⦃x z : Hat P⦄, x ≤ z →
    ∃ c : ArrowChain x z, (c.IsSaturated ∧ (c.labels (edgeLabeling ℓ)).IsChain (· < ·)) ∧
      ∀ d : ArrowChain x z, d.IsSaturated → d ≠ c →
        ¬ (d.labels (edgeLabeling ℓ)).IsChain (· < ·) ∧
          LexPrec (c.labels (edgeLabeling ℓ)) (d.labels (edgeLabeling ℓ)) := by
  constructor
  · intro h x z hxz
    obtain ⟨c, ⟨hc, -⟩, hi, hu⟩ := h (homOfLE hxz)
    exact ⟨c, ⟨hc, hi⟩, fun d hd hne => hu d hd (Subsingleton.elim _ _) hne⟩
  · intro h x z m
    obtain ⟨c, ⟨hc, hi⟩, hu⟩ := h (leOfHom m)
    exact ⟨c, ⟨hc, Subsingleton.elim _ _⟩, hi, fun d hd _ hne => hu d hd hne⟩

/-- **Definition 12.8** (p. 217). The poset `P` is **EL-shellable** if there is an EL-labeling of
`P̂` with labels in some poset. -/
def IsELShellable (P : Type u) [PartialOrder P] : Prop :=
  ∃ (Λ : Type) (_ : PartialOrder Λ) (ℓ : Hat P → Hat P → Λ), IsELLabeling (edgeLabeling ℓ)

/-- A labeling as a function on the arrows is a labeling as a function on pairs. -/
theorem exists_edgeLabeling_eq {Q : Type u} [PartialOrder Q] {Λ : Type w}
    (ℓ : ArrowLabeling Q Λ) (x₀ : Q) : ∃ ℓ' : Q → Q → Λ, edgeLabeling ℓ' = ℓ := by
  classical
  refine ⟨fun x y => if h : x ≤ y then ℓ (homOfLE h) else ℓ (𝟙 x₀), ?_⟩
  funext x y f
  exact dite_eq_left (leOfHom f)

/-- For **Definition 12.8** (p. 217): the poset of the labels may be of any size, i.e. in any
universe. -/
theorem definition_12_8_isELShellable [Finite P] [PartialOrder Λ]
    (h : IsELLabeling (edgeLabeling ℓ)) : IsELShellable P := by
  obtain ⟨Λ', _, ℓ', h'⟩ := exists_isELLabeling_small h
  obtain ⟨ℓ'', rfl⟩ := exists_edgeLabeling_eq ℓ' ⊥
  exact ⟨Λ', _, ℓ'', h'⟩

/-- For **Definition 12.8** (p. 217): if `Q` is a finite poset with a least and a greatest element,
and `P` consists of the other elements, an EL-labeling of `Q` shows that `P` is EL-shellable. -/
theorem definition_12_8_bounded {Q : Type u} [PartialOrder Q] [BoundedOrder Q] [Nontrivial Q]
    [Finite Q] [PartialOrder Λ] {ℓ : Q → Q → Λ} (h : IsELLabeling (edgeLabeling ℓ)) :
    IsELShellable {x : Q // x ≠ ⊥ ∧ x ≠ ⊤} := by
  obtain ⟨e, -⟩ := exists_orderIso_withBot_withTop
    (OrderEmbedding.subtype fun x : Q => x ≠ ⊥ ∧ x ≠ ⊤) exists_eq_subtype_iff
  exact definition_12_8_isELShellable (isELLabeling_orderIso e h)

/-- **Weakly decreasing** maximal chains (p. 217): no label is smaller than the next one, so two
successive labels are incomparable, or the second one is less than or equal to the first one. -/
theorem definition_12_8_weaklyDecreasing [PartialOrder Λ] {x z : Hat P} (c : ArrowChain x z) :
    IsWeaklyDecreasing (edgeLabeling ℓ) c ↔ (c.labels (edgeLabeling ℓ)).IsChain
      fun a b => ¬ (a ≤ b ∨ b ≤ a) ∨ b ≤ a := by
  have h : (fun a b : Λ => ¬ a < b) = fun a b => ¬ (a ≤ b ∨ b ≤ a) ∨ b ≤ a := by
    funext a b
    rw [lt_iff_le_not_ge]
    exact propext (by tauto)
  rw [IsWeaklyDecreasing, h]

section Shelling

variable [Finite P] [Nonempty P]

/-- **Proposition 12.9** (p. 218). Let `ℓ` be an EL-labeling of `P̂` with labels in a poset. Every
list of the maximal chains that follows the lexicographic order is a shelling order of `Δ(P)`, and
its spanning simplices are those of the weakly decreasing chains. Several maximal chains may have
the same labels; then the order of these chains is arbitrary. -/
theorem proposition_12_9 [Preorder Λ] (h : IsELLabeling (edgeLabeling ℓ)) {t : ℕ}
    {e : Fin t ≃ MaximalChain P} (he : FollowsLexOrder ℓ e) :
    (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).IsShelling
        (fun i => simplexOfChain (e i)) ∧
      ∀ j, (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).IsSpanning
        (fun i => simplexOfChain (e i)) j ↔ IsWeaklyDecreasing (edgeLabeling ℓ) (e j).1 :=
  ⟨isShelling_chainFace _ h.hasImprovements he, fun j =>
    (isSpanning_chainFace_iff _ h.hasImprovements he).trans (h.isMediocre_iff (e j).2)⟩

/-- **Proposition 12.9** (p. 218), first sentence. The order complex of a finite nonempty
EL-shellable poset is shellable. -/
theorem proposition_12_9_shellable (h : IsELShellable P) :
    IsNonpureShellable (orderComplex P).toPreAbstractSimplicialComplex :=
  let ⟨_, _, _, h⟩ := h
  isNonpureShellable_orderComplex_of_hasImprovements (ι := hatEmbedding P)
    exists_eq_coe_withBot_withTop_iff h.hasImprovements

/-- **Proposition 12.9** (p. 218) with Theorem 12.3(2). If `ℓ` is an EL-labeling, the space of the
order complex `Δ(P)` is homotopy equivalent to a wedge of spheres, one of dimension `|c| - 2` for
each weakly decreasing maximal chain `c` of `P̂` with `|c|` steps. -/
theorem proposition_12_9_spheres [Preorder Λ] (h : IsELLabeling (edgeLabeling ℓ)) :
    Nonempty (Nerve.Poly (orderComplex P).toPreAbstractSimplicialComplex ≃ₕ TopCat.sphereWedge.{u}
      fun c : {c : MaximalChain P // IsWeaklyDecreasing (edgeLabeling ℓ) c.1} =>
        c.1.1.length - 2) := by
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_sphereWedge_orderComplex (ι := hatEmbedding P)
    exists_eq_coe_withBot_withTop_iff h.hasImprovements
  obtain ⟨ψ⟩ := nonempty_sphereWedge_homeomorph
    (Equiv.subtypeEquivRight fun c : MaximalChain P => h.isMediocre_iff c.2)
      fun c => c.1.1.length - 2
  exact ⟨φ.trans ψ.toHomotopyEquiv⟩

/-- **Proposition 12.9** (p. 218) with the remarks after Theorem 12.3. If `ℓ` is an EL-labeling, the
value of the Möbius function of `P̂` at `(⊥, ⊤)` is the number of the weakly decreasing maximal
chains of even length minus the number of those of odd length. -/
theorem proposition_12_9_moebius [LocallyFiniteOrder (Hat P)] [DecidableEq (Hat P)] [Preorder Λ]
    (h : IsELLabeling (edgeLabeling ℓ)) : IncidenceAlgebra.mu ℤ (⊥ : Hat P) ⊤ =
      ∑ᶠ c : {c : MaximalChain P // IsWeaklyDecreasing (edgeLabeling ℓ) c.1},
        (-1 : ℤ) ^ c.1.1.length := by
  obtain ⟨p⟩ := ‹Nonempty P›
  rw [mu_bot_top_eq_finsum_mediocre
    ⟨hatEmbedding P p, (exists_eq_coe_withBot_withTop_iff _).mp ⟨p, rfl⟩⟩ h.hasImprovements]
  exact finsum_comp_equiv
    (Equiv.subtypeEquivRight fun c : MaximalChain P => h.isMediocre_iff c.2)
      (f := fun c => (-1 : ℤ) ^ c.1.1.length)

end Shelling

/-! ### 12.2.3 General lexicographic shellability -/

/-- A maximal chain `c` of an interval is **lexicographically least** if it precedes all other
maximal chains of the interval. -/
theorem definition_12_11_least [LT Λ] {x z : Hat P} (c : ArrowChain x z) :
    IsLexLeast (edgeLabeling ℓ) c ↔ ∀ d : ArrowChain x z, d.IsSaturated → d ≠ c →
      LexPrec (c.labels (edgeLabeling ℓ)) (d.labels (edgeLabeling ℓ)) :=
  ⟨fun h d hd hne => h d hd (Subsingleton.elim _ _) hne, fun h d hd _ hne => h d hd hne⟩

/-- **Definition 12.11** (p. 219). A labeling is a **LEX-labeling** if

* any two maximal chains of an interval are lexicographically comparable, and
* the **LEX-condition** holds: if a maximal chain of `[x, t]` consists of the parts `p` from `x` to
  `y`, `q` from `y` to `z` and `r` from `z` to `t`, where `x < y < z < t`, and if `p, q` and `q, r`
  are lexicographically least in `[x, z]` and `[y, t]`, then `p, q, r` is lexicographically least in
  `[x, t]`.

For labels in a linear order the first condition is the prefix condition (`section_12_2_prefix`). -/
theorem definition_12_11 [LT Λ] : IsLexLabeling (edgeLabeling ℓ) ↔
    (∀ ⦃x z : Hat P⦄ (c d : ArrowChain x z), c.IsSaturated → d.IsSaturated → c ≠ d →
      LexPrec (c.labels (edgeLabeling ℓ)) (d.labels (edgeLabeling ℓ)) ∨
        LexPrec (d.labels (edgeLabeling ℓ)) (c.labels (edgeLabeling ℓ))) ∧
    ∀ ⦃x y z t : Hat P⦄ (p : ArrowChain x y) (q : ArrowChain y z) (r : ArrowChain z t), x ≠ y →
      y ≠ z → z ≠ t → p.IsSaturated → q.IsSaturated → r.IsSaturated →
        IsLexLeast (edgeLabeling ℓ) (p ++ q) → IsLexLeast (edgeLabeling ℓ) (q ++ r) →
          IsLexLeast (edgeLabeling ℓ) (p ++ (q ++ r)) :=
  and_congr_left' ⟨fun h _ _ c d hc hd hne => h c d hc hd (Subsingleton.elim _ _) hne,
    fun h _ _ c d hc hd _ hne => h c d hc hd hne⟩

/-- For **Definition 12.11** (p. 219): if the prefix condition holds, it is sufficient for the first
condition that any two maximal chains of `P̂` are comparable. -/
theorem definition_12_11_comparable [Finite P] [Preorder Λ]
    (h : PrefixCondition (edgeLabeling ℓ)) (hT : ∀ c d : MaximalChain P, c ≠ d →
      LexPrec (c.1.labels (edgeLabeling ℓ)) (d.1.labels (edgeLabeling ℓ)) ∨
        LexPrec (d.1.labels (edgeLabeling ℓ)) (c.1.labels (edgeLabeling ℓ))) :
    IsLexTotal (edgeLabeling ℓ) :=
  h.isLexTotal Limits.isInitialBot Limits.isTerminalTop fun c d hc hd hne =>
    hT ⟨c, hc⟩ ⟨d, hd⟩ fun h => hne (congrArg Subtype.val h)

/-- **Definition 12.11** (p. 219). The poset `P` is **lexshellable** if there is a LEX-labeling of
`P̂` with labels in some poset. -/
def IsLexshellable (P : Type u) [PartialOrder P] : Prop :=
  ∃ (Λ : Type) (_ : PartialOrder Λ) (ℓ : Hat P → Hat P → Λ), IsLexLabeling (edgeLabeling ℓ)

section Finite

variable [Finite P]

/-- **Remark 12.12** (p. 219), first sentence. If a finite poset has a LEX-labeling with labels in
any poset, it has one with integers as labels, and the lexicographic order on the maximal chains of
each interval can be preserved. By Definition 12.11, as it is read here, any two of these chains are
comparable; `remark_12_12_example` shows a use of this condition. -/
theorem remark_12_12 [Preorder Λ] (h : IsLexLabeling (edgeLabeling ℓ)) :
    ∃ ℓ' : Hat P → Hat P → ℤ, IsLexLabeling (edgeLabeling ℓ') ∧
      ∀ ⦃x z : Hat P⦄ (c d : ArrowChain x z), c.IsSaturated → d.IsSaturated →
        (LexPrec (c.labels (edgeLabeling ℓ')) (d.labels (edgeLabeling ℓ')) ↔
          LexPrec (c.labels (edgeLabeling ℓ)) (d.labels (edgeLabeling ℓ))) := by
  obtain ⟨ℓ₁, h₁, h₂⟩ := h.exists_int
  obtain ⟨ℓ', rfl⟩ := exists_edgeLabeling_eq ℓ₁ ⊥
  exact ⟨ℓ', h₁, fun _ _ _ _ hc hd => h₂.lexPrec_iff h.1 hc hd (Subsingleton.elim _ _)⟩

omit [Finite P] in
/-- **Remark 12.12** (p. 219), the reason given there: if `φ` is a strictly monotone map from the
poset of the labels to another poset, for instance to a linear extension, the labels `φ (ℓ x y)`
form a LEX-labeling again. -/
theorem remark_12_12_extension [Preorder Λ] {Λ' : Type*} [Preorder Λ']
    (h : IsLexLabeling (edgeLabeling ℓ)) {φ : Λ → Λ'} (hφ : StrictMono φ) :
    IsLexLabeling (edgeLabeling fun x y => φ (ℓ x y)) :=
  h.map hφ

/-- For **Definition 12.11** and **Remark 12.12** (p. 219): the poset `P` is lexshellable if and
only if there is a LEX-labeling with integers as labels, and each LEX-labeling with labels in a
poset in any universe shows that `P` is lexshellable. -/
theorem remark_12_12_isLexshellable :
    (IsLexshellable P ↔ ∃ ℓ : Hat P → Hat P → ℤ, IsLexLabeling (edgeLabeling ℓ)) ∧
      ∀ (Λ : Type w) [Preorder Λ] (ℓ : Hat P → Hat P → Λ), IsLexLabeling (edgeLabeling ℓ) →
        IsLexshellable P :=
  ⟨⟨fun ⟨_, _, _, h⟩ => let ⟨ℓ, h, _⟩ := remark_12_12 h; ⟨ℓ, h⟩, fun ⟨ℓ, h⟩ => ⟨ℤ, _, ℓ, h⟩⟩,
    fun _ _ _ h => let ⟨ℓ, h, _⟩ := remark_12_12 h; ⟨ℤ, _, ℓ, h⟩⟩

omit [Finite P] in
/-- After **Definition 12.11** (p. 219). An EL-labeling satisfies the LEX-condition; the
lexicographically least chains are the chains with increasing labels. -/
theorem definition_12_11_EL [Preorder Λ] (h : IsELLabeling (edgeLabeling ℓ)) :
    LexCondition (edgeLabeling ℓ) ∧ ∀ ⦃x z : Hat P⦄ (c : ArrowChain x z), c.IsSaturated →
      (IsLexLeast (edgeLabeling ℓ) c ↔ IsIncreasing (edgeLabeling ℓ) c) :=
  ⟨h.lexCondition, fun _ _ _ hc => h.isLexLeast_iff hc⟩

/-- After **Definition 12.11** (p. 219). Every finite EL-shellable poset is lexshellable. In an
EL-labeling different chains may have the same labels, or may be incomparable; the LEX-labeling is
another one, with the same lexicographically least chains. -/
theorem definition_12_11_EL_lexshellable (h : IsELShellable P) : IsLexshellable P := by
  obtain ⟨Λ, _, ℓ, h⟩ := h
  obtain ⟨ℓ₁, h₁, -⟩ := h.exists_isLexLabeling_int
  obtain ⟨ℓ', rfl⟩ := exists_edgeLabeling_eq ℓ₁ ⊥
  exact ⟨ℤ, _, ℓ', h₁⟩

end Finite

/-- **Proposition 12.13** (p. 220). For each labeling of the edges of `P̂` that satisfies the prefix
condition the following conditions are equivalent:

* the LEX-condition;
* the SLEX-condition: the LEX-condition for `x ⋖ y ⋖ z`;
* the BS-condition: every maximal chain of an interval that is not lexicographically least and has
  at least two inner elements has a proper part, between two of its elements, that is not
  lexicographically least;
* the SBS-condition: every maximal chain of an interval that is not lexicographically least contains
  elements `y ⋖ q ⋖ z` such that the part from `y` to `z` is not lexicographically least. -/
theorem proposition_12_13 [Preorder Λ] (hp : PrefixCondition (edgeLabeling ℓ)) :
    [LexCondition (edgeLabeling ℓ), ShortLexCondition (edgeLabeling ℓ),
      BadSubchainCondition (edgeLabeling ℓ), ShortBadSubchainCondition (edgeLabeling ℓ)].TFAE :=
  lexCondition_tfae hp

/-- **Proposition 12.13** (p. 220): the SLEX-condition in terms of covering relations. -/
theorem proposition_12_13_slex [LT Λ] : ShortLexCondition (edgeLabeling ℓ) ↔
    ∀ ⦃x y z t : Hat P⦄ (h : x ⋖ y) (h' : y ⋖ z) (r : ArrowChain z t), r.IsSaturated →
      IsLexLeast (edgeLabeling ℓ) (covCons h (covCons h' (.nil z))) →
        IsLexLeast (edgeLabeling ℓ) (covCons h' r) →
          IsLexLeast (edgeLabeling ℓ) (covCons h (covCons h' r)) :=
  ⟨fun H _ _ _ _ h h' r => H _ _ _ _ r ((indecomposable_iff_covBy _).mpr h)
      ((indecomposable_iff_covBy _).mpr h'),
    fun H _ _ _ _ f _ g _ r hf hg => H ((indecomposable_iff_covBy f).mp hf)
      ((indecomposable_iff_covBy g).mp hg) r⟩

/-- **Proposition 12.13** (p. 220): the SBS-condition in terms of covering relations. -/
theorem proposition_12_13_sbs [LT Λ] : ShortBadSubchainCondition (edgeLabeling ℓ) ↔
    ∀ ⦃x t : Hat P⦄ (c : ArrowChain x t), c.IsSaturated → ¬ IsLexLeast (edgeLabeling ℓ) c →
      ∃ (y q z : Hat P) (a : ArrowChain x y) (h : y ⋖ q) (h' : q ⋖ z) (r : ArrowChain z t),
        c = a ++ covCons h (covCons h' r) ∧
          ¬ IsLexLeast (edgeLabeling ℓ) (covCons h (covCons h' (.nil z))) := by
  refine forall₄_congr fun x t c hc => forall_congr' fun _ => ⟨?_, ?_⟩
  · rintro ⟨y, q, z, a, f, hf, g, hg, r, rfl, h⟩
    have hs := (isSaturated_append.mp hc).2
    exact ⟨y, q, z, a, (indecomposable_iff_covBy f).mp hs.1,
      (indecomposable_iff_covBy g).mp hs.2.1, r, rfl, h⟩
  · rintro ⟨y, q, z, a, h, h', r, rfl, hl⟩
    exact ⟨y, q, z, a, _, h.ne, _, h'.ne, r, rfl, hl⟩

/-- **Definition 12.14** (p. 221). A maximal chain `c` of an interval is **mediocre** if for any
elements `x ⋖ y ⋖ z` of `c` the part of `c` between `x` and `z` is not lexicographically least. -/
theorem definition_12_14 [LT Λ] {s t : Hat P} {c : ArrowChain s t} (hc : c.IsSaturated) :
    IsMediocre (edgeLabeling ℓ) c ↔ ∀ ⦃x y z : Hat P⦄ (a : ArrowChain s x) (h : x ⋖ y) (h' : y ⋖ z)
      (b : ArrowChain z t), c = a ++ covCons h (covCons h' b) →
        ¬ IsLexLeast (edgeLabeling ℓ) (covCons h (covCons h' (.nil z))) := by
  refine ⟨fun H x y z a h h' b e => H a _ h.ne _ h'.ne b e, ?_⟩
  rintro H x y z a f hf g hg b rfl
  have hs := (isSaturated_append.mp hc).2
  exact H a ((indecomposable_iff_covBy f).mp hs.1) ((indecomposable_iff_covBy g).mp hs.2.1) b rfl

/-- After **Definition 12.14** (p. 221). In an EL-labeling the mediocre chains are the weakly
decreasing chains. -/
theorem definition_12_14_EL [Preorder Λ] (h : IsELLabeling (edgeLabeling ℓ)) {x z : Hat P}
    {c : ArrowChain x z} (hc : c.IsSaturated) :
    IsMediocre (edgeLabeling ℓ) c ↔ IsWeaklyDecreasing (edgeLabeling ℓ) c :=
  h.isMediocre_iff hc

section Shelling

variable [Finite P] [Nonempty P]

/-- **Theorem 12.15(1)** (p. 221) for a given labeling. Let any two maximal chains of an interval of
`P̂` be lexicographically comparable. Then the lexicographic order on the maximal chains is a
shelling order of `Δ(P)` if and only if the labeling is a LEX-labeling. -/
theorem theorem_12_15_1 [Preorder Λ] (hT : IsLexTotal (edgeLabeling ℓ)) {t : ℕ}
    {e : Fin t ≃ MaximalChain P} (he : FollowsLexOrder ℓ e) :
    (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).IsShelling
      (fun i => simplexOfChain (e i)) ↔ IsLexLabeling (edgeLabeling ℓ) :=
  (isLexLabeling_iff_isShelling_chainFace _ hT he).symm

/-- **Theorem 12.15(1)** (p. 221). The poset `P` is lexshellable if and only if the edges of `P̂`
can be labelled with elements of some poset such that any two maximal chains of an interval are
comparable and the lexicographic order on the maximal chains of `P̂` is a shelling order. In
particular `Δ(P)` is shellable then. -/
theorem theorem_12_15_1_exists :
    ((∃ (Λ : Type) (_ : PartialOrder Λ) (ℓ : Hat P → Hat P → Λ), IsLexTotal (edgeLabeling ℓ) ∧
      ∃ (t : ℕ) (e : Fin t ≃ MaximalChain P), FollowsLexOrder ℓ e ∧
        (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).IsShelling
          fun i => simplexOfChain (e i)) ↔ IsLexshellable P) ∧
    (IsLexshellable P → IsNonpureShellable (orderComplex P).toPreAbstractSimplicialComplex) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨Λ, _, ℓ, hT, t, e, he, hF⟩
    exact ⟨Λ, _, ℓ, (theorem_12_15_1 hT he).mp hF⟩
  · rintro ⟨Λ, _, ℓ, h⟩
    obtain ⟨t, e, he⟩ := section_12_2_exists_list ℓ
    exact ⟨Λ, _, ℓ, h.1, t, e, he, (theorem_12_15_1 h.1 he).mpr h⟩
  · rintro ⟨Λ, _, ℓ, h⟩
    exact isNonpureShellable_orderComplex_of_hasImprovements (ι := hatEmbedding P)
      exists_eq_coe_withBot_withTop_iff h.hasImprovements

/-- **Theorem 12.15(2)** (p. 221). In the shelling order of a LEX-labeling the spanning simplices
are those of the mediocre maximal chains. -/
theorem theorem_12_15_2 [Preorder Λ] (h : IsLexLabeling (edgeLabeling ℓ)) {t : ℕ}
    {e : Fin t ≃ MaximalChain P} (he : FollowsLexOrder ℓ e) (j : Fin t) :
    (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).IsSpanning
      (fun i => simplexOfChain (e i)) j ↔ IsMediocre (edgeLabeling ℓ) (e j).1 :=
  isSpanning_chainFace_iff _ h.hasImprovements he

/-- **Theorem 12.15(2)** (p. 221), the basis of the cohomology. Let `ℓ` be a LEX-labeling. The
classes of the elementary cochains `σ*`, for the simplices `σ` of the mediocre maximal chains with
`n + 2` steps, which have dimension `n`, are a basis of the reduced simplicial cohomology of `Δ(P)`
in degree `n`. The cohomology is that of the nerve of `P`, whose nondegenerate simplices are the
simplices of `Δ(P)`; the coefficients are in a ring `R`, for instance `ℤ`. -/
theorem theorem_12_15_2_cohomology [Preorder Λ] (h : IsLexLabeling (edgeLabeling ℓ))
    (R : Type v) [Ring R] (n : ℕ) : ∃ b : Module.Basis
        {c : MaximalChain P // IsMediocre (edgeLabeling ℓ) c.1 ∧ c.1.length = n + 2} R
        (reducedCellCohomology R R (nerve P) n),
      ∀ c, ∀ σ : (nerve P).nonDegenerate n,
        nerveNOrderIsoFace P (N.mk σ.1 σ.2) = simplexOfChain c.1 → ∃ h', b c =
          (pointClasses R R (nerve P) n).mkQ
            (cellClass R R (nerve P) n ⟨elementaryCochain R σ.1, h'⟩) := by
  obtain ⟨b, hb⟩ := h.hasImprovements.exists_cohomologyBasis_interior
    (isInterior_embeddingFunctor (ι := hatEmbedding P) exists_eq_coe_withBot_withTop_iff)
      Limits.isInitialBot Limits.isTerminalTop R n
  exact ⟨b, fun c σ hσ => hb c σ ((nerveNOrderIsoFace P).injective hσ)⟩

/-- **Theorem 12.15(2)** (p. 221) with Theorem 12.3(2). For a LEX-labeling the space of the order
complex `Δ(P)` is homotopy equivalent to a wedge of spheres, one of dimension `|c| - 2` for each
mediocre maximal chain `c` of `P̂` with `|c|` steps. -/
theorem theorem_12_15_2_spheres [Preorder Λ] (h : IsLexLabeling (edgeLabeling ℓ)) :
    Nonempty (Nerve.Poly (orderComplex P).toPreAbstractSimplicialComplex ≃ₕ TopCat.sphereWedge.{u}
      fun c : {c : MaximalChain P // IsMediocre (edgeLabeling ℓ) c.1} => c.1.1.length - 2) :=
  nonempty_homotopyEquiv_sphereWedge_orderComplex (ι := hatEmbedding P)
    exists_eq_coe_withBot_withTop_iff h.hasImprovements

/-- **Theorem 12.15(2)** (p. 221) with the remarks after Theorem 12.3. For a LEX-labeling the value
of the Möbius function of `P̂` at `(⊥, ⊤)` is the number of the mediocre maximal chains of even
length minus the number of those of odd length. -/
theorem theorem_12_15_2_moebius [LocallyFiniteOrder (Hat P)] [DecidableEq (Hat P)] [Preorder Λ]
    (h : IsLexLabeling (edgeLabeling ℓ)) : IncidenceAlgebra.mu ℤ (⊥ : Hat P) ⊤ =
      ∑ᶠ c : {c : MaximalChain P // IsMediocre (edgeLabeling ℓ) c.1}, (-1 : ℤ) ^ c.1.1.length := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact mu_bot_top_eq_finsum_mediocre
    ⟨hatEmbedding P p, (exists_eq_coe_withBot_withTop_iff _).mp ⟨p, rfl⟩⟩ h.hasImprovements

end Shelling

end Posets

end CombinatorialAlgebraicTopology
