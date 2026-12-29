module

public import TopComb.Evasive.MonotoneMap
public import Mathlib.Order.Hom.Basic

/-!
# Collapsing along monotone poset maps

D. N. Kozlov, *Collapsing along monotone poset maps*, arXiv:math/0503416.

An order-preserving map `φ : P → P` is monotone in the sense of the paper if `φ x` is comparable to
`x` for all `x`; it is decreasing if `φ x ≤ x` for all `x`, and increasing if `x ≤ φ x` for all `x`.
The order complex `Δ(Q)` of a subset `Q` of `P` is the full subcomplex of `Δ(P)` on `Q`.

* `TopComb.Nerve.neReducesTo_orderComplex_of_monotoneMap` (Theorem 3.1): if `Q` contains the fixed
  points of a monotone map, then `Δ(P)` NE-reduces to `Δ(Q)`, under finiteness conditions that hold
  for finite `P`; `TopComb.Nerve.collapsesTo_orderComplex_of_monotoneMap` is the consequence that
  `Δ(P)` collapses onto `Δ(Q)`.
* `TopComb.Nerve.neReducesTo_orderComplex_range` (Corollary 3.2): the case of the image of `φ`.
* `TopComb.Nerve.isNonevasive_join_of_monotoneMap`, `TopComb.Nerve.isNonevasive_Iio_of_lt`,
  `TopComb.Nerve.isNonevasive_Ioi_of_lt` (Proposition 3.3): the points below and above a point that
  is moved.
* `TopComb.Nerve.existsUnique_increasing_comp_decreasing` (Proposition 2.2): the canonical
  decomposition of a monotone map into an increasing and a decreasing map.

The generalization of Crapo's closure theorem (Corollary 3.4) is in
`TopComb.PosetHomology.ClosureMoebius`.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex Function

namespace TopComb.Nerve

variable {P : Type*} [PartialOrder P] {φ : P →o P}

/-! ### The canonical decomposition -/

/-- **The canonical decomposition of a monotone map**: D. N. Kozlov, *Collapsing along monotone
poset maps*, Proposition 2.2 (arXiv:math/0503416). If `φ` is an order-preserving map such that `φ x`
is comparable to `x` for all `x`, there are unique maps `α`, `β`, such that `α` is increasing, `β`
is decreasing, `φ = α ∘ β = β ∘ α`, and every point is fixed by `α` or by `β`. The equation
`φ = β ∘ α` is part of the condition, see
`not_existsUnique_increasing_comp_decreasing_of_comp_eq`. -/
theorem existsUnique_increasing_comp_decreasing (hφ : ∀ x, φ x ≤ x ∨ x ≤ φ x) :
    ∃! p : (P →o P) × (P →o P), p.1.comp p.2 = φ ∧ p.2.comp p.1 = φ ∧ (∀ x, x ≤ p.1 x) ∧
      (∀ x, p.2 x ≤ x) ∧ fixedPoints p.1 ∪ fixedPoints p.2 = Set.univ := by
  have hmono : MonotoneOn φ Set.univ := φ.monotone.monotoneOn _
  have hφ' : ∀ x ∈ Set.univ, φ x ≤ x ∨ x ≤ φ x := fun x _ => hφ x
  have hnn : ∀ x, ¬ φ x < x → ¬ x < φ x → φ x = x := fun x h h' =>
    (hφ x).elim (fun h₁ => h₁.lt_or_eq.resolve_left h) fun h₁ => (h₁.lt_or_eq.resolve_left h').symm
  refine ⟨(⟨increasingPart φ, monotoneOn_univ.1 (monotoneOn_increasingPart hmono hφ')⟩,
    ⟨decreasingPart φ, monotoneOn_univ.1 (monotoneOn_decreasingPart hmono hφ')⟩),
    ⟨?_, ?_, fun _ => le_increasingPart, fun _ => decreasingPart_le, ?_⟩, ?_⟩
  · ext x
    change increasingPart φ (decreasingPart φ x) = φ x
    by_cases hx : φ x < x
    · rw [decreasingPart_of_lt hx, increasingPart_of_not_lt (φ.monotone hx.le).not_gt]
    · rw [decreasingPart_of_not_lt hx]
      by_cases hx' : x < φ x
      · exact increasingPart_of_lt hx'
      · rw [increasingPart_of_not_lt hx', hnn x hx hx']
  · ext x
    change decreasingPart φ (increasingPart φ x) = φ x
    by_cases hx : x < φ x
    · rw [increasingPart_of_lt hx, decreasingPart_of_not_lt (φ.monotone hx.le).not_gt]
    · rw [increasingPart_of_not_lt hx]
      by_cases hx' : φ x < x
      · exact decreasingPart_of_lt hx'
      · rw [decreasingPart_of_not_lt hx', hnn x hx' hx]
  · refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : x < φ x
    · exact Or.inr (decreasingPart_of_not_lt hx.not_gt)
    · exact Or.inl (increasingPart_of_not_lt hx)
  · rintro ⟨α, β⟩ ⟨hαβ, hβα, hα, hβ, hfix⟩
    -- a point fixed by one of the two maps is sent to `φ x` by the other one
    have hα' : ∀ x, α x = x → β x = φ x := fun x hx => by
      rw [← hβα]
      exact congrArg β hx.symm
    have hβ' : ∀ x, β x = x → α x = φ x := fun x hx => by
      rw [← hαβ]
      exact congrArg α hx.symm
    have key : ∀ x, α x = x ∨ β x = x := fun x => by
      have hx := Set.mem_univ x
      rwa [← hfix] at hx
    refine Prod.ext (OrderHom.ext _ _ (funext fun x => ?_)) (OrderHom.ext _ _ (funext fun x => ?_))
    · change α x = increasingPart φ x
      by_cases hlt : x < φ x
      · rw [increasingPart_of_lt hlt]
        exact hβ' x ((key x).resolve_left fun hx => ((hα' x hx).symm.trans_le (hβ x)).not_gt hlt)
      · rw [increasingPart_of_not_lt hlt]
        exact (key x).elim id fun hx =>
          (hβ' x hx).trans (((hα x).trans_eq (hβ' x hx)).lt_or_eq.resolve_left hlt).symm
    · change β x = decreasingPart φ x
      by_cases hlt : φ x < x
      · rw [decreasingPart_of_lt hlt]
        exact hα' x ((key x).resolve_right fun hx => ((hα x).trans_eq (hβ' x hx)).not_gt hlt)
      · rw [decreasingPart_of_not_lt hlt]
        exact (key x).elim (fun hx =>
          (hα' x hx).trans (((hα' x hx).symm.trans_le (hβ x)).lt_or_eq.resolve_left hlt)) id

/-- The equation `φ = β ∘ α` cannot be omitted in `existsUnique_increasing_comp_decreasing`: on the
chain `0 < 1` the constant map `φ` with value `1` is `φ ∘ id`, and also the constant map with value
`1` after the constant map with value `0`; in both cases every point is fixed by one of the two
maps. -/
theorem not_existsUnique_increasing_comp_decreasing_of_comp_eq :
    ¬ ∃! p : (Fin 2 →o Fin 2) × (Fin 2 →o Fin 2), p.1.comp p.2 = OrderHom.const _ 1 ∧
      (∀ x, x ≤ p.1 x) ∧ (∀ x, p.2 x ≤ x) ∧
        fixedPoints p.1 ∪ fixedPoints p.2 = Set.univ := by
  intro h
  have h₁ := h.unique (y₁ := (OrderHom.const _ 1, OrderHom.id))
    (y₂ := (OrderHom.const _ 1, OrderHom.const _ 0))
    ⟨rfl, fun x => Fin.le_last x, fun x => le_rfl, Set.eq_univ_of_forall fun x => Or.inr rfl⟩
    ⟨rfl, fun x => Fin.le_last x, fun x => Fin.zero_le x, Set.eq_univ_of_forall fun x => by
      rcases Fin.exists_fin_two.1 ⟨x, rfl⟩ with h | h
      exacts [Or.inr h.symm, Or.inl h.symm]⟩
  exact absurd (DFunLike.congr_fun (congrArg Prod.snd h₁) 1) (by decide)

/-! ### The points below and above a point that is moved -/

/-- D. N. Kozlov, *Collapsing along monotone poset maps*, Proposition 3.3 (arXiv:math/0503416), the
case `φ x < x`: the order complex of `P_{<x}` is nonevasive. -/
theorem isNonevasive_Iio_of_lt (hφ : ∀ x, φ x ≤ x ∨ x ≤ φ x) {x : P} (hx : φ x < x)
    (hfin : (Set.Iio x).Finite) :
    IsNonevasive (orderComplex (Set.Iio x)).toPreAbstractSimplicialComplex := by
  rw [isNonevasive_orderComplex_coe_iff]
  have hmono := monotoneOn_decreasingPart (φ.monotone.monotoneOn Set.univ) fun y _ => hφ y
  refine isNonevasive_fullSub_of_decreasing hfin (ψ := decreasingPart φ)
    (hmono.mono (Set.subset_univ _)) (fun y hy => decreasingPart_le.trans_lt hy)
    (fun y _ => decreasingPart_le) (c := φ x) hx fun y hy => ?_
  have hyx : φ y ≤ φ x := φ.monotone (le_of_lt hy)
  by_cases h : φ y < y
  · exact (decreasingPart_of_lt h).trans_le hyx
  · rw [decreasingPart_of_not_lt h]
    exact ((hφ y).elim (fun h' => (h'.lt_or_eq.resolve_left h).ge) id).trans hyx

/-- D. N. Kozlov, *Collapsing along monotone poset maps*, Proposition 3.3 (arXiv:math/0503416), the
case `x < φ x`: the order complex of `P_{>x}` is nonevasive. -/
theorem isNonevasive_Ioi_of_lt (hφ : ∀ x, φ x ≤ x ∨ x ≤ φ x) {x : P} (hx : x < φ x)
    (hfin : (Set.Ioi x).Finite) :
    IsNonevasive (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex := by
  rw [isNonevasive_orderComplex_coe_iff]
  have hmono := monotoneOn_increasingPart (φ.monotone.monotoneOn Set.univ) fun y _ => hφ y
  refine isNonevasive_fullSub_of_increasing hfin (ψ := increasingPart φ)
    (hmono.mono (Set.subset_univ _)) (fun y hy => lt_of_lt_of_le hy le_increasingPart)
    (fun y _ => le_increasingPart) (c := φ x) hx fun y hy => ?_
  have hyx : φ x ≤ φ y := φ.monotone (le_of_lt hy)
  by_cases h : y < φ y
  · exact hyx.trans_eq (increasingPart_of_lt h).symm
  · rw [increasingPart_of_not_lt h]
    exact hyx.trans ((hφ y).elim id fun h' => (h'.lt_or_eq.resolve_left h).ge)

/-- D. N. Kozlov, *Collapsing along monotone poset maps*, Proposition 3.3 (arXiv:math/0503416). Let
`φ` be an order-preserving map such that `φ y` is comparable to `y` for all `y`. If `φ x ≠ x` and
`P_{<x} ∪ P_{>x}` is finite, the join of the order complexes of `P_{<x}` and `P_{>x}` is
nonevasive. -/
theorem isNonevasive_join_of_monotoneMap (hφ : ∀ x, φ x ≤ x ∨ x ≤ φ x) {x : P} (hx : φ x ≠ x)
    (hfin : (Set.Iio x ∪ Set.Ioi x).Finite) :
    IsNonevasive (PreAbstractSimplicialComplex.join
      (orderComplex (Set.Iio x)).toPreAbstractSimplicialComplex
      (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex) := by
  rw [isNonevasive_join_orderComplex_iff fun a ha b hb => Or.inl (lt_trans ha hb)]
  have h := isNonevasive_fullSub_of_monotoneMap (S := Set.univ) (φ.monotone.monotoneOn _)
    (Set.mapsTo_univ _ _) (fun y _ => hφ y) (Set.mem_univ x) hx (hfin.subset fun y hy => hy.2)
  convert h using 2
  ext y
  exact ⟨fun h => ⟨Set.mem_univ y, h⟩, fun h => h.2⟩

/-! ### NE-reductions and collapses -/

variable {Q : Set P}

/-- **Collapsing along a monotone poset map**: D. N. Kozlov, *Collapsing along monotone poset maps*,
Theorem 3.1 (arXiv:math/0503416). Let `φ` be an order-preserving map of the poset `P` to itself such
that `φ x` is comparable to `x` for all `x`, and let `Q` contain the fixed points of `φ`. If
`P ∖ Q` is finite and `P_{<x} ∪ P_{>x}` is finite for every `x` in `P ∖ Q`, then `Δ(P)` NE-reduces
to `Δ(Q)`. -/
theorem neReducesTo_orderComplex_of_monotoneMap (hφ : ∀ x, φ x ≤ x ∨ x ≤ φ x)
    (hQ : fixedPoints φ ⊆ Q) (hfin : Qᶜ.Finite)
    (hcomp : ∀ x ∉ Q, (Set.Iio x ∪ Set.Ioi x).Finite) :
    NEReducesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex Q) := by
  have h := neReducesTo_fullSub_of_monotoneMap (S := Set.univ) (T := Q) (Set.subset_univ Q)
    (hfin.subset fun x hx => hx.2) (fun x hx => (hcomp x hx.2).subset fun y hy => hy.2)
    (φ.monotone.monotoneOn _) (Set.mapsTo_univ _ _) (fun x _ => hφ x) fun x _ hx => hQ hx
  rwa [fullSub_univ] at h

/-- **Collapsing along a monotone poset map**: D. N. Kozlov, *Collapsing along monotone poset maps*,
Theorem 3.1, last clause (arXiv:math/0503416): `Δ(P)` collapses onto `Δ(Q)`. -/
theorem collapsesTo_orderComplex_of_monotoneMap (hφ : ∀ x, φ x ≤ x ∨ x ≤ φ x)
    (hQ : fixedPoints φ ⊆ Q) (hfin : Qᶜ.Finite)
    (hcomp : ∀ x ∉ Q, (Set.Iio x ∪ Set.Ioi x).Finite) :
    CollapsesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex Q) :=
  (neReducesTo_orderComplex_of_monotoneMap hφ hQ hfin hcomp).collapsesTo

/-- D. N. Kozlov, *Collapsing along monotone poset maps*, Corollary 3.2 (arXiv:math/0503416): under
the finiteness conditions of `neReducesTo_orderComplex_of_monotoneMap` for the image of `φ`, the
complex `Δ(P)` NE-reduces to `Δ(φ(P))`. -/
theorem neReducesTo_orderComplex_range (hφ : ∀ x, φ x ≤ x ∨ x ≤ φ x)
    (hfin : (Set.range φ)ᶜ.Finite) (hcomp : ∀ x ∉ Set.range φ, (Set.Iio x ∪ Set.Ioi x).Finite) :
    NEReducesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range φ)) :=
  neReducesTo_orderComplex_of_monotoneMap hφ (fun x hx => ⟨x, hx⟩) hfin hcomp

/-- **Increasing maps of finite posets**: D. N. Kozlov, *Collapsing along monotone poset maps*
(arXiv:math/0503416), abstract. If `P` is finite and `x ≤ φ x` for all `x`, the complex `Δ(P)`
collapses onto `Δ(φ(P))`. -/
theorem collapsesTo_orderComplex_range_of_le [Finite P] (hφ : ∀ x, x ≤ φ x) :
    CollapsesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range φ)) :=
  (neReducesTo_orderComplex_range (fun x => Or.inr (hφ x)) (Set.toFinite _)
    fun _ _ => Set.toFinite _).collapsesTo

end TopComb.Nerve
