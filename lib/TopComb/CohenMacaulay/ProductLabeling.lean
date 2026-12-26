module

public import TopComb.CohenMacaulay.Shellable
public import TopComb.Shelling.PosetLabeling

/-!
# Products of posets with EL-labelings

Let `P` and `Q` be posets with EL-labelings `ℓ₁` and `ℓ₂` of their covering relations, with labels in
`Λ₁` and `Λ₂`. A covering relation of `P × Q` moves one of the two coordinates; its label is the
label in `P` or in `Q`. The labels are in `Λ₁ ⊕ₗ Λ₂`, where all labels of `P` are smaller than those
of `Q`.

* `TopComb.isELLabeling_prodLabel`: **this is an EL-labeling of `P × Q`.**
* `TopComb.isNonpureShellable_orderComplex_prod`: for finite bounded posets `P` and `Q` with
  EL-labelings, the order complex of the proper part of `P × Q` is shellable.
* `TopComb.isHomotopyCohenMacaulay_orderComplex_prod`: if in addition the maximal chains of the
  proper part have the same length, it is homotopy Cohen–Macaulay.

The product of the order complexes of two Cohen–Macaulay posets, which is the order complex of
`P × Q`, need not be Cohen–Macaulay: an example is a torus. The statements here are about the proper
part of a product of bounded posets.

## References

* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* A. Björner, M. L. Wachs, *Shellable nonpure complexes and posets. II*, Trans. Amer. Math. Soc. 349
  (1997), 3945–3975.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

open TauCeti.AbstractSimplicialComplex CategoryTheory

universe u u' w w'

namespace TopComb

open AcyclicCat ArrowChain

-- The order of `P × Q` gives the category on `P × Q`, not the product of the categories.
attribute [-instance] CategoryTheory.prod' CategoryTheory.prod

variable {P : Type u} {Q : Type u'} [PartialOrder P] [PartialOrder Q] {Λ₁ : Type w} {Λ₂ : Type w'}

/-! ### Chains in one factor -/

/-- The chain `(x₀, q), (x₁, q), …` for a chain `x₀, x₁, …` in `P`. -/
def chainLeft (q : Q) : {x z : P} → ArrowChain x z → ArrowChain (x, q) (z, q)
  | _, _, .nil x => .nil (x, q)
  | x, _, .cons (y := y) f hf c => .cons (y := (y, q))
      (homOfLE (show (x, q) ≤ (y, q) from ⟨leOfHom f, le_rfl⟩))
      (fun h => hf (congrArg Prod.fst h)) (chainLeft q c)

/-- The chain `(p, y₀), (p, y₁), …` for a chain `y₀, y₁, …` in `Q`. -/
def chainRight (p : P) : {x z : Q} → ArrowChain x z → ArrowChain (p, x) (p, z)
  | _, _, .nil x => .nil (p, x)
  | x, _, .cons (y := y) f hf c => .cons (y := (p, y))
      (homOfLE (show (p, x) ≤ (p, y) from ⟨le_rfl, leOfHom f⟩))
      (fun h => hf (congrArg Prod.snd h)) (chainRight p c)

theorem isSaturated_chainLeft {q : Q} {x z : P} {c : ArrowChain x z} :
    (chainLeft q c).IsSaturated ↔ c.IsSaturated := by
  induction c with
  | nil => exact Iff.rfl
  | cons f hf c ih =>
    refine and_congr ?_ ih
    rw [indecomposable_iff_covBy, indecomposable_iff_covBy, Prod.mk_covBy_mk_iff_left]

theorem isSaturated_chainRight {p : P} {x z : Q} {c : ArrowChain x z} :
    (chainRight p c).IsSaturated ↔ c.IsSaturated := by
  induction c with
  | nil => exact Iff.rfl
  | cons f hf c ih =>
    refine and_congr ?_ ih
    rw [indecomposable_iff_covBy, indecomposable_iff_covBy, Prod.mk_covBy_mk_iff_right]

/-! ### The labeling of the product -/

open scoped Classical in
/-- The labeling of the product: a step in the first coordinate has its label in `P`, and a step in
the second coordinate has its label in `Q`. -/
noncomputable def prodLabel (ℓ₁ : P → P → Λ₁) (ℓ₂ : Q → Q → Λ₂) (a b : P × Q) : Λ₁ ⊕ₗ Λ₂ :=
  if a.2 = b.2 then Sum.inlₗ (ℓ₁ a.1 b.1) else Sum.inrₗ (ℓ₂ a.2 b.2)

variable {ℓ₁ : P → P → Λ₁} {ℓ₂ : Q → Q → Λ₂}

omit [PartialOrder P] [PartialOrder Q] in
theorem prodLabel_left {q : Q} {x y : P} :
    prodLabel ℓ₁ ℓ₂ (x, q) (y, q) = Sum.inlₗ (ℓ₁ x y) := ite_eq_left rfl

omit [PartialOrder P] [PartialOrder Q] in
theorem prodLabel_right {p p' : P} {x y : Q} (h : x ≠ y) :
    prodLabel ℓ₁ ℓ₂ (p, x) (p', y) = Sum.inrₗ (ℓ₂ x y) := ite_eq_right h

theorem labels_chainLeft {q : Q} {x z : P} (c : ArrowChain x z) :
    (chainLeft q c).labels (edgeLabeling (prodLabel ℓ₁ ℓ₂)) =
      (c.labels (edgeLabeling ℓ₁)).map Sum.inlₗ := by
  induction c with
  | nil => rfl
  | cons f hf c ih => exact congrArg₂ List.cons prodLabel_left ih

theorem labels_chainRight {p : P} {x z : Q} (c : ArrowChain x z) :
    (chainRight p c).labels (edgeLabeling (prodLabel ℓ₁ ℓ₂)) =
      (c.labels (edgeLabeling ℓ₂)).map Sum.inrₗ := by
  induction c with
  | nil => rfl
  | cons f hf c ih => exact congrArg₂ List.cons (prodLabel_right hf) ih

section Preorder

variable [Preorder Λ₁] [Preorder Λ₂]

theorem strictMono_inlₗ : StrictMono (Sum.inlₗ : Λ₁ → Λ₁ ⊕ₗ Λ₂) := fun _ _ h =>
  Sum.Lex.inl_lt_inl_iff.2 h

theorem strictMono_inrₗ : StrictMono (Sum.inrₗ : Λ₂ → Λ₁ ⊕ₗ Λ₂) := fun _ _ h =>
  Sum.Lex.inr_lt_inr_iff.2 h

/-- The labels of a chain in the first factor followed by a chain in the second factor are
increasing if and only if this holds for both chains. -/
theorem isIncreasing_append_iff {x z : P} {x' z' : Q} (c : ArrowChain x z) (d : ArrowChain x' z') :
    IsIncreasing (edgeLabeling (prodLabel ℓ₁ ℓ₂)) (chainLeft x' c ++ chainRight z d) ↔
      IsIncreasing (edgeLabeling ℓ₁) c ∧ IsIncreasing (edgeLabeling ℓ₂) d := by
  rw [IsIncreasing, labels_append, labels_chainLeft, labels_chainRight, List.isChain_append,
    List.isChain_map, List.isChain_map]
  simp only [Sum.inlₗ, Sum.inrₗ, Sum.Lex.inl_lt_inl_iff, Sum.Lex.inr_lt_inr_iff]
  refine and_congr_right fun _ => and_iff_left_of_imp fun _ a ha b hb => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_getLast? ha)
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? hb)
  exact Sum.Lex.inl_lt_inr a b

/-- A maximal chain of an interval of `P × Q` with increasing labels moves first in `P` and then
in `Q`. -/
theorem exists_eq_append_of_isIncreasing {a b : P × Q} (d : ArrowChain a b) (hd : d.IsSaturated)
    (hinc : IsIncreasing (edgeLabeling (prodLabel ℓ₁ ℓ₂)) d) :
    ∃ (d₁ : ArrowChain a.1 b.1) (d₂ : ArrowChain a.2 b.2), d₁.IsSaturated ∧ d₂.IsSaturated ∧
      d = chainLeft a.2 d₁ ++ chainRight b.1 d₂ := by
  induction d with
  | nil a => exact ⟨.nil _, .nil _, trivial, trivial, rfl⟩
  | @cons a a' b f hf d ih =>
    obtain ⟨hc, hd⟩ := hd
    rw [indecomposable_iff_covBy] at hc
    rw [IsIncreasing, labels_cons, List.isChain_cons] at hinc
    obtain ⟨d₁, d₂, h₁, h₂, rfl⟩ := ih hd hinc.2
    obtain ⟨x, x'⟩ := a
    obtain ⟨y, y'⟩ := a'
    obtain ⟨z, z'⟩ := b
    rcases Prod.mk_covBy_mk_iff.1 hc with ⟨hxy, rfl⟩ | ⟨hxy, rfl⟩
    · refine ⟨covCons hxy d₁, d₂, (isSaturated_covCons _ _).2 h₁, h₂, rfl⟩
    · cases d₁ with
      | nil => exact ⟨.nil _, covCons hxy d₂, trivial, (isSaturated_covCons _ _).2 h₂, rfl⟩
      | @cons _ w _ g hg d₁ =>
        have h := hinc.1 _ rfl
        rw [edgeLabeling_apply, prodLabel_right hxy.ne] at h
        exact absurd h (by
          rw [edgeLabeling_apply, prodLabel_left]
          exact Sum.Lex.not_inr_lt_inl)

/-- Let `c₁` and `c₂` select a maximal chain in each interval of `P` and `Q` whose labels
lexicographically precede those of all other maximal chains. Then the chains that move first in `P`
and then in `Q` have this property for the product. -/
theorem eq_or_lexPrec_prod {c₁ : ∀ x z : P, x ≤ z → ArrowChain x z}
    {c₂ : ∀ x z : Q, x ≤ z → ArrowChain x z} (hs₁ : ∀ x z h, (c₁ x z h).IsSaturated)
    (hs₂ : ∀ x z h, (c₂ x z h).IsSaturated)
    (hl₁ : ∀ x z h (d : ArrowChain x z), d.IsSaturated → d ≠ c₁ x z h →
      LexPrec ((c₁ x z h).labels (edgeLabeling ℓ₁)) (d.labels (edgeLabeling ℓ₁)))
    (hl₂ : ∀ x z h (d : ArrowChain x z), d.IsSaturated → d ≠ c₂ x z h →
      LexPrec ((c₂ x z h).labels (edgeLabeling ℓ₂)) (d.labels (edgeLabeling ℓ₂)))
    {a b : P × Q} (d : ArrowChain a b) (hd : d.IsSaturated) (h : a ≤ b) :
    d = chainLeft a.2 (c₁ a.1 b.1 h.1) ++ chainRight b.1 (c₂ a.2 b.2 h.2) ∨
      LexPrec (((c₁ a.1 b.1 h.1).labels (edgeLabeling ℓ₁)).map Sum.inlₗ ++
        ((c₂ a.2 b.2 h.2).labels (edgeLabeling ℓ₂)).map Sum.inrₗ)
        (d.labels (edgeLabeling (prodLabel ℓ₁ ℓ₂))) := by
  induction d with
  | nil a =>
    left
    rw [eq_nil (c₁ _ _ _), eq_nil (c₂ _ _ _)]
    rfl
  | @cons a a' b f hf d ih =>
    obtain ⟨hc, hd⟩ := hd
    rw [indecomposable_iff_covBy] at hc
    have hle := d.le
    have ih := ih hd hle
    obtain ⟨x, x'⟩ := a
    obtain ⟨y, y'⟩ := a'
    obtain ⟨z, z'⟩ := b
    rcases Prod.mk_covBy_mk_iff.1 hc with ⟨hxy, rfl⟩ | ⟨hxy, rfl⟩
    · -- a step in the first factor
      have hyz : y ≤ z := hle.1
      let e := covCons hxy (c₁ y z hyz)
      have he : e.IsSaturated := (isSaturated_covCons _ _).2 (hs₁ _ _ _)
      -- the chain that begins with this step and continues with the selected chains
      have h₁ : (e = c₁ x z h.1) ∨
          LexPrec (((c₁ x z h.1).labels (edgeLabeling ℓ₁)).map Sum.inlₗ ++
            ((c₂ x' z' h.2).labels (edgeLabeling ℓ₂)).map Sum.inrₗ)
            ((e.labels (edgeLabeling ℓ₁)).map Sum.inlₗ ++
              ((c₂ x' z' h.2).labels (edgeLabeling ℓ₂)).map Sum.inrₗ) := by
        by_cases hee : e = c₁ x z h.1
        · exact .inl hee
        · exact .inr (((hl₁ x z h.1 e he hee).map strictMono_inlₗ).append_right _ _)
      rcases ih with ih | ih
      · subst ih
        rcases h₁ with h₁ | h₁
        · left
          rw [← h₁]
          rfl
        · right
          convert h₁ using 1
          rw [labels_cons, labels_append, labels_chainLeft, labels_chainRight, edgeLabeling_apply,
            prodLabel_left]
          rfl
      · right
        have h₂ : LexPrec ((e.labels (edgeLabeling ℓ₁)).map Sum.inlₗ ++
            ((c₂ x' z' h.2).labels (edgeLabeling ℓ₂)).map Sum.inrₗ)
            ((cons f hf d).labels (edgeLabeling (prodLabel ℓ₁ ℓ₂))) := by
          rw [labels_cons, edgeLabeling_apply, prodLabel_left]
          exact lexPrec_cons_cons.2 (.inr ⟨rfl, ih⟩)
        rcases h₁ with h₁ | h₁
        · rwa [h₁] at h₂
        · exact h₁.trans h₂
    · -- a step in the second factor
      have hyz : y' ≤ z' := hle.2
      rcases eq_or_ne x z with rfl | hxz
      · let e := covCons hxy (c₂ y' z' hyz)
        have he : e.IsSaturated := (isSaturated_covCons _ _).2 (hs₂ _ _ _)
        have hn : c₁ x x h.1 = .nil x := eq_nil _
        change d = chainLeft y' (c₁ x x h.1) ++ _ ∨ LexPrec (((c₁ x x h.1).labels _).map _ ++ _) _
          at ih
        change cons f hf d = chainLeft x' (c₁ x x h.1) ++ _ ∨
          LexPrec (((c₁ x x h.1).labels _).map _ ++ _) _
        rw [hn] at ih ⊢
        have h₁ : (e = c₂ x' z' h.2) ∨
            LexPrec (((c₂ x' z' h.2).labels (edgeLabeling ℓ₂)).map (Sum.inrₗ : Λ₂ → Λ₁ ⊕ₗ Λ₂))
              ((e.labels (edgeLabeling ℓ₂)).map Sum.inrₗ) := by
          by_cases hee : e = c₂ x' z' h.2
          · exact .inl hee
          · exact .inr ((hl₂ x' z' h.2 e he hee).map strictMono_inrₗ)
        rcases ih with ih | ih
        · subst ih
          rcases h₁ with h₁ | h₁
          · left
            rw [← h₁]
            rfl
          · right
            convert h₁ using 1
            · rfl
            · rw [labels_cons, labels_append, labels_chainRight, edgeLabeling_apply,
                prodLabel_right hxy.ne]
              rfl
        · right
          have h₂ : LexPrec ((e.labels (edgeLabeling ℓ₂)).map Sum.inrₗ)
              ((cons f hf d).labels (edgeLabeling (prodLabel ℓ₁ ℓ₂))) := by
            rw [labels_cons, edgeLabeling_apply, prodLabel_right hxy.ne]
            exact lexPrec_cons_cons.2 (.inr ⟨rfl, ih⟩)
          rcases h₁ with h₁ | h₁
          · rwa [h₁] at h₂
          · exact h₁.trans h₂
      · right
        obtain ⟨w, hw, c, hc', -⟩ := exists_eq_covCons (hs₁ x z h.1) hxz
        change LexPrec (((c₁ x z h.1).labels _).map _ ++ _) _
        rw [hc', labels_covCons, labels_cons, edgeLabeling_apply, prodLabel_right hxy.ne]
        exact lexPrec_cons_cons.2 (.inl (Sum.Lex.inl_lt_inr _ _))

/-- **Products of posets with EL-labelings.** If `ℓ₁` and `ℓ₂` are EL-labelings of `P` and `Q`, then
`prodLabel ℓ₁ ℓ₂` is an EL-labeling of `P × Q`. -/
theorem isELLabeling_prodLabel (h₁ : IsELLabeling (edgeLabeling ℓ₁))
    (h₂ : IsELLabeling (edgeLabeling ℓ₂)) : IsELLabeling (edgeLabeling (prodLabel ℓ₁ ℓ₂)) := by
  choose c₁ hs₁ hi₁ hu₁ using fun (x z : P) (h : x ≤ z) => h₁ (homOfLE h)
  choose c₂ hs₂ hi₂ hu₂ using fun (x z : Q) (h : x ≤ z) => h₂ (homOfLE h)
  intro a b m
  have h : a ≤ b := leOfHom m
  refine ⟨chainLeft a.2 (c₁ a.1 b.1 h.1) ++ chainRight b.1 (c₂ a.2 b.2 h.2),
    ⟨isSaturated_append.2 ⟨isSaturated_chainLeft.2 (hs₁ _ _ _).1,
      isSaturated_chainRight.2 (hs₂ _ _ _).1⟩, Subsingleton.elim _ _⟩,
    (isIncreasing_append_iff _ _).2 ⟨hi₁ _ _ _, hi₂ _ _ _⟩, fun d hd _ hne => ⟨fun hinc => ?_, ?_⟩⟩
  · obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := exists_eq_append_of_isIncreasing d hd hinc
    obtain ⟨hinc₁, hinc₂⟩ := (isIncreasing_append_iff d₁ d₂).1 hinc
    have e₁ : d₁ = c₁ a.1 b.1 h.1 := by
      by_contra hne
      exact (hu₁ _ _ h.1 d₁ hd₁ (Subsingleton.elim _ _) hne).1 hinc₁
    have e₂ : d₂ = c₂ a.2 b.2 h.2 := by
      by_contra hne
      exact (hu₂ _ _ h.2 d₂ hd₂ (Subsingleton.elim _ _) hne).1 hinc₂
    exact hne (by rw [e₁, e₂])
  · have key := (eq_or_lexPrec_prod (fun x z h => (hs₁ x z h).1) (fun x z h => (hs₂ x z h).1)
      (fun x z h d hd hne => (hu₁ x z h d hd (Subsingleton.elim _ _) hne).2)
      (fun x z h d hd hne => (hu₂ x z h d hd (Subsingleton.elim _ _) hne).2) d hd h).resolve_left
        hne
    rwa [labels_append, labels_chainLeft, labels_chainRight]

end Preorder

/-! ### The proper part of the product -/

section ProperPart

variable [PartialOrder Λ₁] [PartialOrder Λ₂] [BoundedOrder P] [BoundedOrder Q] [Finite P] [Finite Q]

/-- **Products and shellability.** Let `P` and `Q` be finite bounded posets with EL-labelings. The
order complex of the proper part of `P × Q` is shellable. -/
theorem isNonpureShellable_orderComplex_prod (h₁ : IsELLabeling (edgeLabeling ℓ₁))
    (h₂ : IsELLabeling (edgeLabeling ℓ₂)) [Nonempty {x : P × Q // x ≠ ⊥ ∧ x ≠ ⊤}] :
    IsNonpureShellable
      (orderComplex {x : P × Q // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex :=
  isNonpureShellable_orderComplex_of_hasImprovements exists_eq_subtype_iff
    (isELLabeling_prodLabel h₁ h₂).hasImprovements

/-- Let `P` and `Q` be finite bounded posets with EL-labelings. If the order complex of the proper
part of `P × Q` is pure, it is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex_prod [DecidableEq (P × Q)]
    (h₁ : IsELLabeling (edgeLabeling ℓ₁)) (h₂ : IsELLabeling (edgeLabeling ℓ₂)) {d : ℕ}
    [Nonempty {x : P × Q // x ≠ ⊥ ∧ x ≠ ⊤}]
    (hd : (orderComplex {x : P × Q // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex.IsPure d) :
    IsHomotopyCohenMacaulay
      (orderComplex {x : P × Q // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex :=
  isHomotopyCohenMacaulay_of_isShellable
    (isShellable_iff_isNonpureShellable.2 ⟨isNonpureShellable_orderComplex_prod h₁ h₂, hd⟩)

end ProperPart

end TopComb
