module

public import TopComb.Shelling.PosetLabeling
public import TopComb.Shelling.ChangeOfLabels
import Mathlib.Basic.Finite.Prod

/-!
# Transfer of labelings

* `TopComb.isELLabeling_orderIso`: EL-labelings of a poset are carried over by an isomorphism.
* `TopComb.exists_orderIso_withBot_withTop`: a poset with a least and a greatest element is the
  poset of its other elements with `⊥` and `⊤` added.
* `TopComb.isELLabeling_comp_iff`, `TopComb.exists_isELLabeling_small`: whether a labeling is an
  EL-labeling depends only on the order on the set of the labels that occur; so for finite posets
  finite sets of labels are sufficient.
* `TopComb.AcyclicCat.PrefixCondition.isLexTotal`: if the prefix condition holds, it is sufficient
  to compare the maximal chains from the least to the greatest element.
* `TopComb.lexPrec_iff_of_same_vertex`, `TopComb.isLexLabeling_iff_of_same_vertex`: if covering
  relations with the same lower element have different labels, only the labels of such covering
  relations have to be compared.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 12.2.3, p. 223.
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace TopComb

open AcyclicCat ArrowChain

/-! ### Isomorphisms of posets -/

section OrderIso

variable {Q Q' : Type u} [PartialOrder Q] [PartialOrder Q'] {Λ : Type w} {ℓ : Q' → Q' → Λ}

/-- The image of a chain under an isomorphism of posets. -/
def mapOrderIso (e : Q ≃o Q') : {x z : Q} → ArrowChain x z → ArrowChain (e x) (e z)
  | _, _, .nil x => .nil (e x)
  | _, _, .cons f hf c =>
    .cons (homOfLE (e.monotone (leOfHom f))) (e.injective.ne hf) (mapOrderIso e c)

theorem labels_mapOrderIso (e : Q ≃o Q') {x z : Q} (c : ArrowChain x z) :
    (mapOrderIso e c).labels (edgeLabeling ℓ) =
      c.labels (edgeLabeling fun x y => ℓ (e x) (e y)) := by
  induction c with
  | nil => rfl
  | cons f hf c ih => rw [mapOrderIso, labels_cons, labels_cons, ih]; rfl

theorem isSaturated_mapOrderIso (e : Q ≃o Q') {x z : Q} (c : ArrowChain x z) :
    (mapOrderIso e c).IsSaturated ↔ c.IsSaturated := by
  induction c with
  | nil => exact Iff.rfl
  | cons f hf c ih =>
    refine and_congr ?_ ih
    rw [indecomposable_iff_covBy, indecomposable_iff_covBy, apply_covBy_apply_iff]

theorem mapOrderIso_surjective (e : Q ≃o Q') {x z : Q} :
    Function.Surjective (mapOrderIso e : ArrowChain x z → _) := by
  have key : ∀ {u v : Q'} (d : ArrowChain u v) {x z : Q} (hx : u = e x) (hz : v = e z),
      ∃ c : ArrowChain x z, HEq (mapOrderIso e c) d := by
    intro u v d
    induction d with
    | nil u =>
      intro x z hx hz
      obtain rfl := e.injective (hx.symm.trans hz)
      subst hx
      exact ⟨.nil _, HEq.rfl⟩
    | @cons u w v f hf d ih =>
      intro x z hx hz
      subst hx hz
      obtain ⟨y, rfl⟩ := e.surjective w
      obtain ⟨c, hc⟩ := ih rfl rfl
      obtain rfl := eq_of_heq hc
      exact ⟨.cons (homOfLE (e.le_iff_le.mp (leOfHom f))) (fun h => hf (congrArg e h)) c, HEq.rfl⟩
  intro d
  obtain ⟨c, hc⟩ := key d rfl rfl
  exact ⟨c, eq_of_heq hc⟩

theorem mapOrderIso_injective (e : Q ≃o Q') {x z : Q} :
    Function.Injective (mapOrderIso e : ArrowChain x z → _) := by
  intro c d h
  induction c with
  | nil => exact d.eq_nil.symm
  | @cons x y z f hf c ih =>
    cases d with
    | nil => exact absurd (congrArg length h) (by simp [mapOrderIso])
    | @cons _ y' _ g hg d =>
      obtain ⟨hy, hh⟩ := cons.inj h
      obtain rfl := e.injective hy
      obtain rfl : f = g := Subsingleton.elim _ _
      rw [ih (eq_of_heq hh.2)]

/-- **Isomorphic posets have the same EL-labelings.** -/
theorem isELLabeling_orderIso [LT Λ] (e : Q ≃o Q') (h : IsELLabeling (edgeLabeling ℓ)) :
    IsELLabeling (edgeLabeling fun x y => ℓ (e x) (e y)) := by
  intro x z m
  obtain ⟨d, ⟨hd, -⟩, hi, hu⟩ := h (homOfLE (e.monotone (leOfHom m)))
  obtain ⟨c, rfl⟩ := mapOrderIso_surjective e d
  refine ⟨c, ⟨(isSaturated_mapOrderIso e c).mp hd, Subsingleton.elim _ _⟩, ?_,
    fun c' hc' _ hne => ?_⟩
  · rwa [IsIncreasing, labels_mapOrderIso] at hi
  · have hne' : mapOrderIso e c' ≠ mapOrderIso e c := fun h' => hne (mapOrderIso_injective e h')
    have := hu _ ((isSaturated_mapOrderIso e c').mpr hc') (Subsingleton.elim _ _) hne'
    rwa [IsIncreasing, labels_mapOrderIso, labels_mapOrderIso] at this

end OrderIso

/-- If a poset `Q` consists of the elements of `P`, a least element and a greatest element different
from it, then `Q` is isomorphic to `P` with `⊥` and `⊤` added. -/
theorem exists_orderIso_withBot_withTop {P : Type*} {Q : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder Q] [Nontrivial Q] (ι : P ↪o Q) (hι : ∀ x, (∃ p, ι p = x) ↔ x ≠ ⊥ ∧ x ≠ ⊤) :
    ∃ e : WithBot (WithTop P) ≃o Q, e ⊥ = ⊥ ∧ e ⊤ = ⊤ ∧
      ∀ p : P, e ((p : WithTop P) : WithBot (WithTop P)) = ι p := by
  have h₁ : ∀ p, ι p ≠ ⊥ := fun p => ((hι _).mp ⟨p, rfl⟩).1
  have h₂ : ∀ p, ι p ≠ ⊤ := fun p => ((hι _).mp ⟨p, rfl⟩).2
  let f : WithBot (WithTop P) → Q := fun x =>
    WithBot.recBotCoe ⊥ (fun x => WithTop.recTopCoe ⊤ (fun p => ι p) x) x
  have hle : ∀ x y, f x ≤ f y ↔ x ≤ y := by
    intro x y
    induction x using WithBot.recBotCoe with
    | bot => exact iff_of_true bot_le bot_le
    | coe x =>
      induction y using WithBot.recBotCoe with
      | bot =>
        refine iff_of_false (fun h => ?_) (WithBot.not_coe_le_bot x)
        induction x using WithTop.recTopCoe with
        | top => exact top_ne_bot (le_bot_iff.mp h)
        | coe x => exact h₁ x (le_bot_iff.mp h)
      | coe y =>
        rw [WithBot.coe_le_coe]
        induction y using WithTop.recTopCoe with
        | top => exact iff_of_true le_top le_top
        | coe y =>
          induction x using WithTop.recTopCoe with
          | top => exact iff_of_false (fun h => h₂ y (top_le_iff.mp h)) (WithTop.not_top_le_coe y)
          | coe x => exact ι.le_iff_le.trans WithTop.coe_le_coe.symm
  refine ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff f hle) fun x => ?_, rfl, rfl, fun _ => rfl⟩
  by_cases hb : x = ⊥
  · exact ⟨⊥, hb.symm⟩
  by_cases ht : x = ⊤
  · exact ⟨⊤, ht.symm⟩
  obtain ⟨p, hp⟩ := (hι x).mpr ⟨hb, ht⟩
  exact ⟨((p : WithTop P) : WithBot (WithTop P)), hp⟩

/-! ### The labels that occur -/

section Small

variable {C : Type u} [Category.{v} C] {Λ : Type w} {Λ' : Type*} [Preorder Λ] [Preorder Λ']

theorem lexPrec_map_iff (φ : Λ ↪o Λ') {l m : List Λ} :
    LexPrec (l.map φ) (m.map φ) ↔ LexPrec l m := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    cases m with
    | nil => simp
    | cons b m => simp [ih]

/-- An EL-labeling remains one if the poset of the labels is embedded into another poset, and
conversely. -/
theorem isELLabeling_comp_iff {ℓ : ArrowLabeling C Λ} (φ : Λ ↪o Λ') :
    IsELLabeling (ℓ.map φ) ↔ IsELLabeling ℓ := by
  have h : ∀ {x z : C} (c : ArrowChain x z), IsIncreasing (ℓ.map φ) c ↔ IsIncreasing ℓ c := by
    intro x z c
    rw [IsIncreasing, IsIncreasing, labels_map, List.isChain_map]
    simp only [φ.lt_iff_lt]
  simp only [IsELLabeling, h, labels_map, lexPrec_map_iff]

/-- An EL-labeling of a finite category with labels in any poset gives one with labels in a poset
with elements `0, …, n - 1`. -/
theorem exists_isELLabeling_small [Finite C] [∀ x y : C, Finite (x ⟶ y)] {Λ : Type w}
    [PartialOrder Λ] {ℓ : ArrowLabeling C Λ} (h : IsELLabeling ℓ) :
    ∃ (Λ' : Type) (_ : PartialOrder Λ') (ℓ' : ArrowLabeling C Λ'), IsELLabeling ℓ' := by
  let S : Set Λ := Set.range fun f : Σ x y : C, x ⟶ y => ℓ f.2.2
  have : Finite S := Set.finite_range _
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  -- the set `Fin n` has the order of the labels, not the order of the numbers
  suffices H : ∀ (T : Type) (e : S ≃ T), ∃ (Λ' : Type) (_ : PartialOrder Λ')
      (ℓ' : ArrowLabeling C Λ'), IsELLabeling ℓ' from H _ e
  intro T e
  let _ : PartialOrder T := PartialOrder.lift e.symm e.symm.injective
  let φ : T ↪o Λ := ⟨⟨fun i => (e.symm i).1, Subtype.val_injective.comp e.symm.injective⟩,
    Iff.rfl⟩
  let ℓ' : ArrowLabeling C T := fun x y f => e ⟨ℓ f, ⟨x, y, f⟩, rfl⟩
  refine ⟨T, inferInstance, ℓ', (isELLabeling_comp_iff φ).mp ?_⟩
  have : ℓ'.map φ = ℓ := by
    funext x y f
    exact congrArg Subtype.val (e.symm_apply_apply _)
  rwa [this]

end Small

/-! ### Comparison of the maximal chains -/

/-- If the prefix condition holds and any two saturated chains from an initial object `s` to a
terminal object `t` are comparable, any two saturated chains with the same composition are
comparable. -/
theorem AcyclicCat.PrefixCondition.isLexTotal {C : Type u} [Category.{v} C] [IsAcyclicCat C]
    [Finite C] {Λ : Type w} [Preorder Λ] {ℓ : ArrowLabeling C Λ} (h : PrefixCondition ℓ) {s t : C}
    (hs : Limits.IsInitial s) (ht : Limits.IsTerminal t)
    (hT : ∀ c d : ArrowChain s t, c.IsSaturated → d.IsSaturated → c ≠ d →
      LexPrec (c.labels ℓ) (d.labels ℓ) ∨ LexPrec (d.labels ℓ) (c.labels ℓ)) : IsLexTotal ℓ := by
  intro x z c d hc hd hcd hne
  obtain ⟨a, ha, -⟩ := exists_isSaturated (hs.to x)
  obtain ⟨b, hb, -⟩ := exists_isSaturated (ht.from z)
  have hsat : ∀ {c : ArrowChain x z}, c.IsSaturated → (a ++ (c ++ b)).IsSaturated := fun hc =>
    isSaturated_append.mpr ⟨ha, isSaturated_append.mpr ⟨hc, hb⟩⟩
  refine (hT _ _ (hsat hc) (hsat hd) fun e => hne ?_).imp
    (h.lexPrec_append_iff hc hd hcd hne).mp (h.lexPrec_append_iff hd hc hcd.symm hne.symm).mp
  exact (append_inj (append_inj e).2).1

/-! ### Labels of covering relations with the same lower element -/

section SameVertex

variable {Q : Type u} [PartialOrder Q] {Λ : Type w} {Λ' : Type*} [Preorder Λ] [Preorder Λ']
  {ℓ : Q → Q → Λ} {ℓ' : Q → Q → Λ'}

/-- Let covering relations `x ⋖ y` and `x ⋖ y'` with `y ≠ y'` have different labels in `ℓ` and in
`ℓ'`, and let the comparison of these labels be the same for `ℓ` and `ℓ'`. Then the lexicographic
comparison of the maximal chains of an interval is the same. -/
theorem lexPrec_iff_of_same_vertex
    (h : ∀ ⦃x y y' : Q⦄, x ⋖ y → x ⋖ y' → y ≠ y' → ℓ x y ≠ ℓ x y' ∧ ℓ' x y ≠ ℓ' x y' ∧
      (ℓ x y < ℓ x y' ↔ ℓ' x y < ℓ' x y')) {x z z' : Q} {c : ArrowChain x z} {d : ArrowChain x z'}
    (hc : c.IsSaturated) (hd : d.IsSaturated) :
    LexPrec (c.labels (edgeLabeling ℓ)) (d.labels (edgeLabeling ℓ)) ↔
      LexPrec (c.labels (edgeLabeling ℓ')) (d.labels (edgeLabeling ℓ')) := by
  induction c with
  | nil => simp
  | @cons x y z f hf c ih =>
    cases d with
    | nil => simp
    | @cons _ y' _ g hg d =>
      rw [labels_cons, labels_cons, labels_cons, labels_cons, lexPrec_cons_cons, lexPrec_cons_cons,
        edgeLabeling_apply, edgeLabeling_apply, edgeLabeling_apply, edgeLabeling_apply]
      by_cases hy : y = y'
      · subst hy
        simpa using ih hc.2 hd.2
      · obtain ⟨h₁, h₂, h₃⟩ := h ((indecomposable_iff_covBy f).mp hc.1)
          ((indecomposable_iff_covBy g).mp hd.1) hy
        rw [h₃, or_iff_left fun h => h₁ h.1, or_iff_left fun h => h₂ h.1]

/-- **Only labels of covering relations with the same lower element are compared.** In the situation
of `lexPrec_iff_of_same_vertex` one of the labelings is a LEX-labeling if and only if the other one
is. -/
theorem isLexLabeling_iff_of_same_vertex
    (h : ∀ ⦃x y y' : Q⦄, x ⋖ y → x ⋖ y' → y ≠ y' → ℓ x y ≠ ℓ x y' ∧ ℓ' x y ≠ ℓ' x y' ∧
      (ℓ x y < ℓ x y' ↔ ℓ' x y < ℓ' x y')) :
    IsLexLabeling (edgeLabeling ℓ) ↔ IsLexLabeling (edgeLabeling ℓ') :=
  ⟨LexRefines.isLexLabeling fun _ _ _ _ hc hd _ => (lexPrec_iff_of_same_vertex h hc hd).mp,
    LexRefines.isLexLabeling fun _ _ _ _ hc hd _ => (lexPrec_iff_of_same_vertex h hc hd).mpr⟩

end SameVertex

end TopComb
