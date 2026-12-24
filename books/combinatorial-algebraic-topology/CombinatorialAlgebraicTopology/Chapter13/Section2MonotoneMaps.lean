module

public import TopComb.Evasive.MonotoneMap
public import CombinatorialAlgebraicTopology.Chapter13.Section2

/-!
# Chapter 13, Section 2: monotone poset maps and the reduction theorem

D. N. Kozlov, *Combinatorial Algebraic Topology*, Sections 13.2.3 and 13.2.4, pp. 236–238.

The order complex `Δ(P)` is `orderComplex P`; its simplices are the nonempty finite chains. For
`Q ⊆ P` the complex `Δ(Q)` is the subcomplex `fullSub (orderComplex P) Q` of the chains in `Q`.
-/

@[expose] public section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopComb TopComb.Nerve

namespace CombinatorialAlgebraicTopology

variable {P : Type*} [PartialOrder P]

/-! ### Monotone maps -/

/-- **Definition 13.20** (p. 236). An order-preserving map `φ : P → P` is a monotone map if for
every `x` either `x ≥ φ(x)` or `x ≤ φ(x)`. -/
def IsMonotoneMap (φ : P →o P) : Prop :=
  ∀ x, φ x ≤ x ∨ x ≤ φ x

/-- **Definition 13.20** (p. 236). An order-preserving map `φ : P → P` is a decreasing map if
`x ≥ φ(x)` for all `x`. -/
def IsDecreasingMap (φ : P →o P) : Prop :=
  ∀ x, φ x ≤ x

/-- **Definition 13.20** (p. 236). An order-preserving map `φ : P → P` is an increasing map if
`x ≤ φ(x)` for all `x`. -/
def IsIncreasingMap (φ : P →o P) : Prop :=
  ∀ x, x ≤ φ x

/-- The text after **Definition 13.20** (p. 236): the composition of two decreasing maps is a
decreasing map. -/
theorem definition_13_20_comp_decreasing {φ ψ : P →o P} (hφ : IsDecreasingMap φ)
    (hψ : IsDecreasingMap ψ) : IsDecreasingMap (φ.comp ψ) :=
  fun x => (hφ (ψ x)).trans (hψ x)

/-- The text after **Definition 13.20** (p. 236): the composition of two increasing maps is an
increasing map. -/
theorem definition_13_20_comp_increasing {φ ψ : P →o P} (hφ : IsIncreasingMap φ)
    (hψ : IsIncreasingMap ψ) : IsIncreasingMap (φ.comp ψ) :=
  fun x => (hψ x).trans (hφ (ψ x))

/-- The example after **Definition 13.20** (p. 236): for the subsets of `{1, 2}`, written here as
the subsets of `Fin 2 = {0, 1}`, the maps `S ↦ S ∪ {2}` and `T ↦ T ∖ {1}` are monotone, but the
second after the first maps every subset to `{2}` and is not a monotone map. -/
theorem definition_13_20_example :
    ∃ φ γ : Finset (Fin 2) →o Finset (Fin 2), (∀ S, φ S = S ∪ {1}) ∧ (∀ T, γ T = T \ {0}) ∧
      IsMonotoneMap φ ∧ IsMonotoneMap γ ∧ (∀ S, γ.comp φ S = {1}) ∧
        ¬ IsMonotoneMap (γ.comp φ) := by
  have h : ∀ S : Finset (Fin 2), (S ∪ {1}) \ {0} = {1} := by decide
  refine ⟨⟨fun S => S ∪ {1}, fun _ _ h => Finset.union_subset_union_left h⟩,
    ⟨fun T => T \ {0}, fun _ _ h => Finset.sdiff_subset_sdiff h le_rfl⟩, fun _ => rfl,
    fun _ => rfl, fun S => Or.inr Finset.subset_union_left, fun T => Or.inl Finset.sdiff_subset,
    h, fun hcomp => ?_⟩
  have h₀ := hcomp {0}
  change (({0} ∪ {1}) \ {0} : Finset (Fin 2)) ⊆ {0} ∨
    ({0} : Finset (Fin 2)) ⊆ ({0} ∪ {1}) \ {0} at h₀
  rw [h {0}] at h₀
  exact absurd h₀ (by decide)

/-- The text after **Definition 13.20** (p. 236): every power of a monotone map is monotone. -/
theorem definition_13_20_pow {φ : P →o P} (h : IsMonotoneMap φ) (N : ℕ) :
    IsMonotoneMap ⟨φ^[N], φ.monotone.iterate N⟩ := by
  intro x
  refine (h x).imp (fun hx => ?_) fun hx => ?_
  · exact φ.monotone.antitone_iterate_of_map_le hx (Nat.zero_le N)
  · exact φ.monotone.monotone_iterate_of_le_map hx (Nat.zero_le N)

/-- **Proposition 13.21** (p. 236). Every monotone map `φ` is a composition `φ = α ∘ β`, where `α`
is an increasing map, `β` is a decreasing map, `β ∘ α = φ`, and every point is fixed by `α` or by
`β`; and `α` and `β` are uniquely determined by these conditions. The condition `β ∘ α = φ` holds
for the maps of the book and is needed for the uniqueness, see `proposition_13_21_example`. -/
theorem proposition_13_21 {φ : P →o P} (h : IsMonotoneMap φ) :
    ∃! p : (P →o P) × (P →o P), p.1.comp p.2 = φ ∧ p.2.comp p.1 = φ ∧ IsIncreasingMap p.1 ∧
      IsDecreasingMap p.2 ∧ Function.fixedPoints p.1 ∪ Function.fixedPoints p.2 = Set.univ := by
  have hmono : MonotoneOn φ Set.univ := φ.monotone.monotoneOn _
  have hφ : ∀ x ∈ Set.univ, φ x ≤ x ∨ x ≤ φ x := fun x _ => h x
  refine ⟨(⟨increasingPart φ, monotoneOn_univ.1 (monotoneOn_increasingPart hmono hφ)⟩,
    ⟨decreasingPart φ, monotoneOn_univ.1 (monotoneOn_decreasingPart hmono hφ)⟩),
    ⟨?_, ?_, fun _ => le_increasingPart, fun _ => decreasingPart_le, ?_⟩, ?_⟩
  · ext x
    change increasingPart φ (decreasingPart φ x) = φ x
    by_cases hx : φ x < x
    · rw [decreasingPart_of_lt hx, increasingPart_of_not_lt (φ.monotone hx.le).not_gt]
    · rw [decreasingPart_of_not_lt hx]
      by_cases hx' : x < φ x
      · exact increasingPart_of_lt hx'
      · rw [increasingPart_of_not_lt hx']
        rcases h x with h | h
        exacts [(h.lt_or_eq.resolve_left hx).symm, h.lt_or_eq.resolve_left hx']
  · ext x
    change decreasingPart φ (increasingPart φ x) = φ x
    by_cases hx : x < φ x
    · rw [increasingPart_of_lt hx, decreasingPart_of_not_lt (φ.monotone hx.le).not_gt]
    · rw [increasingPart_of_not_lt hx]
      by_cases hx' : φ x < x
      · exact decreasingPart_of_lt hx'
      · rw [decreasingPart_of_not_lt hx']
        rcases h x with h | h
        exacts [(h.lt_or_eq.resolve_left hx').symm, h.lt_or_eq.resolve_left hx]
  · refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : x < φ x
    · exact Or.inr (decreasingPart_of_not_lt hx.not_gt)
    · exact Or.inl (increasingPart_of_not_lt hx)
  · rintro ⟨α, β⟩ ⟨hαβ, hβα, hα, hβ, hfix⟩
    have h₁ : ∀ x, α (β x) = φ x := fun x => DFunLike.congr_fun hαβ x
    have h₂ : ∀ x, β (α x) = φ x := fun x => DFunLike.congr_fun hβα x
    have hα' : ∀ x, α x = x → β x = φ x := fun x hx => by rw [← h₂ x, hx]
    have hβ' : ∀ x, β x = x → α x = φ x := fun x hx => by rw [← h₁ x, hx]
    have key : ∀ x, α x = x ∨ β x = x := fun x => by
      have hx := Set.mem_univ x
      rwa [← hfix] at hx
    refine Prod.ext (OrderHom.ext _ _ (funext fun x => ?_)) (OrderHom.ext _ _ (funext fun x => ?_))
    · change α x = increasingPart φ x
      rcases key x with hx | hx
      · rw [increasingPart_of_not_lt (hα' x hx ▸ hβ x).not_gt, hx]
      · rw [hβ' x hx]
        by_cases hlt : x < φ x
        · exact (increasingPart_of_lt hlt).symm
        · rw [increasingPart_of_not_lt hlt]
          exact ((hβ' x hx ▸ hα x : x ≤ φ x).lt_or_eq.resolve_left hlt).symm
    · change β x = decreasingPart φ x
      rcases key x with hx | hx
      · rw [hα' x hx]
        by_cases hlt : φ x < x
        · exact (decreasingPart_of_lt hlt).symm
        · rw [decreasingPart_of_not_lt hlt]
          exact (hα' x hx ▸ hβ x : φ x ≤ x).lt_or_eq.resolve_left hlt
      · rw [decreasingPart_of_not_lt (hβ' x hx ▸ hα x).not_gt, hx]

/-- The maps in the proof of **Proposition 13.21** (p. 237): for a monotone map `φ`, the map
`α(x) = φ(x)` if `φ(x) > x` and `α(x) = x` otherwise, and the map `β(x) = φ(x)` if `φ(x) < x` and
`β(x) = x` otherwise, are order-preserving. -/
theorem proposition_13_21_formula {φ : P →o P} (h : IsMonotoneMap φ) :
    ∃ α β : P →o P, (∀ x, x < φ x → α x = φ x) ∧ (∀ x, ¬ x < φ x → α x = x) ∧
      (∀ x, φ x < x → β x = φ x) ∧ (∀ x, ¬ φ x < x → β x = x) := by
  have hmono : MonotoneOn φ Set.univ := φ.monotone.monotoneOn _
  have hφ : ∀ x ∈ Set.univ, φ x ≤ x ∨ x ≤ φ x := fun x _ => h x
  exact ⟨⟨increasingPart φ, monotoneOn_univ.1 (monotoneOn_increasingPart hmono hφ)⟩,
    ⟨decreasingPart φ, monotoneOn_univ.1 (monotoneOn_decreasingPart hmono hφ)⟩,
    fun _ => increasingPart_of_lt, fun _ => increasingPart_of_not_lt,
    fun _ => decreasingPart_of_lt, fun _ => decreasingPart_of_not_lt⟩

/-- The condition `β ∘ α = φ` in **Proposition 13.21** (p. 236) is needed for the uniqueness. On the
chain `0 < 1` the constant map `φ` with value `1` is `φ ∘ id` and also the composition of the
constant maps with values `1` and `0`; in both cases the first map is increasing, the second is
decreasing, and each point is fixed by one of them. -/
theorem proposition_13_21_example :
    ∃ φ α β α' β' : Fin 2 →o Fin 2, IsMonotoneMap φ ∧
      (α.comp β = φ ∧ IsIncreasingMap α ∧ IsDecreasingMap β ∧
        Function.fixedPoints α ∪ Function.fixedPoints β = Set.univ) ∧
      (α'.comp β' = φ ∧ IsIncreasingMap α' ∧ IsDecreasingMap β' ∧
        Function.fixedPoints α' ∪ Function.fixedPoints β' = Set.univ) ∧ β ≠ β' := by
  refine ⟨OrderHom.const _ 1, OrderHom.const _ 1, OrderHom.id, OrderHom.const _ 1,
    OrderHom.const _ 0, fun x => Or.inr (Fin.le_last x), ⟨rfl, fun x => Fin.le_last x,
    fun x => le_rfl, ?_⟩, ⟨rfl, fun x => Fin.le_last x, fun x => Fin.zero_le x, ?_⟩, fun h => ?_⟩
  · exact Set.eq_univ_of_forall fun x => Or.inr rfl
  · refine Set.eq_univ_of_forall fun x => ?_
    rcases Fin.exists_fin_two.1 ⟨x, rfl⟩ with h | h
    exacts [Or.inr h.symm, Or.inl h.symm]
  · exact absurd (DFunLike.congr_fun h 1) (by decide)

/-! ### The reduction theorem -/

variable {φ : P →o P}

/-- **Theorem 13.22 (a)** (p. 237). Let `φ` be a monotone map and `x` a point with `φ(x) ≠ x` such
that `P_{<x} ∪ P_{>x}` is finite. Then the join `Δ(P_{<x}) * Δ(P_{>x})` is nonevasive. -/
theorem theorem_13_22_a (hφ : IsMonotoneMap φ) {x : P} (hx : φ x ≠ x)
    (hfin : (Set.Iio x ∪ Set.Ioi x).Finite) :
    IsNonevasive (PreAbstractSimplicialComplex.join
      (orderComplex (Set.Iio x)).toPreAbstractSimplicialComplex
      (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex) := by
  rw [isNonevasive_join_orderComplex_iff fun a ha b hb => Or.inl (lt_trans ha hb)]
  have h := isNonevasive_fullSub_of_monotoneMap (S := Set.univ) (φ.monotone.monotoneOn _)
    (Set.mapsTo_univ _ _) (fun y _ => hφ y) (Set.mem_univ x) hx
    (hfin.subset fun y hy => hy.2)
  convert h using 2
  ext y
  exact ⟨fun h => ⟨Set.mem_univ y, h⟩, fun h => h.2⟩

/-- **Theorem 13.22 (a)** (p. 237) for the link: the link of `x` in `Δ(P)` is nonevasive. -/
theorem theorem_13_22_a_link [DecidableEq P] (hφ : IsMonotoneMap φ) {x : P} (hx : φ x ≠ x)
    (hfin : (Set.Iio x ∪ Set.Ioi x).Finite) :
    IsNonevasive (link (orderComplex P).toPreAbstractSimplicialComplex {x}) := by
  have h := isNonevasive_fullSub_of_monotoneMap (S := Set.univ) (φ.monotone.monotoneOn _)
    (Set.mapsTo_univ _ _) (fun y _ => hφ y) (Set.mem_univ x) hx
    (hfin.subset fun y hy => hy.2)
  rwa [← link_fullSub_orderComplex (Set.mem_univ x), fullSub_univ] at h

/-- **Theorem 13.22 (b)** (p. 237). Let `φ` be a monotone map and `Q ⊆ P` a subset that contains the
fixed points of `φ`, such that `P ∖ Q` is finite and `P_{<x} ∪ P_{>x}` is finite for every `x` in
`P ∖ Q`. Then `Δ(P)` NE-reduces to `Δ(Q)`. -/
theorem theorem_13_22_b (hφ : IsMonotoneMap φ) {Q : Set P} (hQ : Function.fixedPoints φ ⊆ Q)
    (hfin : Qᶜ.Finite) (hcomp : ∀ x ∉ Q, (Set.Iio x ∪ Set.Ioi x).Finite) :
    NEReducesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex Q) := by
  have h := neReducesTo_fullSub_of_monotoneMap (S := Set.univ) (T := Q) (Set.subset_univ Q)
    (hfin.subset fun x hx => hx.2) (fun x hx => (hcomp x hx.2).subset fun y hy => hy.2)
    (φ.monotone.monotoneOn _) (Set.mapsTo_univ _ _) (fun x _ => hφ x) fun x _ hx => hQ hx
  rwa [fullSub_univ] at h

/-- **Theorem 13.22 (b)** (p. 237), the last clause: `Δ(P)` collapses onto `Δ(Q)`. -/
theorem theorem_13_22_b_collapse (hφ : IsMonotoneMap φ) {Q : Set P}
    (hQ : Function.fixedPoints φ ⊆ Q) (hfin : Qᶜ.Finite)
    (hcomp : ∀ x ∉ Q, (Set.Iio x ∪ Set.Ioi x).Finite) :
    CollapsesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex Q) :=
  (theorem_13_22_b hφ hQ hfin hcomp).collapsesTo

/-- An example for the proof of **Theorem 13.22 (b)** (p. 238). For the chain `0 < 1 < 2 < 3`, the
monotone map `φ` with `0 ↦ 1 ↦ 2 ↦ 3 ↦ 3` and `Q = {1, 3}`, the power `φ^N` with `N = |P ∖ Q| = 2`
sends `0` to `2`, which is not in `Q`. A power that maps `P` into `Q` has in general a larger
exponent; the proof used here does not need such a power. -/
theorem theorem_13_22_b_example :
    ∃ (φ : Fin 4 →o Fin 4) (Q : Finset (Fin 4)), IsMonotoneMap φ ∧
      Function.fixedPoints φ ⊆ (Q : Set (Fin 4)) ∧ Qᶜ.card = 2 ∧ φ^[2] 0 ∉ Q := by
  refine ⟨⟨![1, 2, 3, 3], by decide⟩, {1, 3}, ?_, ?_, by decide, by decide⟩
  · intro x
    refine Or.inr ?_
    change x ≤ (![1, 2, 3, 3] : Fin 4 → Fin 4) x
    decide +revert
  · intro x hx
    have hx' : (![1, 2, 3, 3] : Fin 4 → Fin 4) x = x := hx
    rw [Finset.mem_coe]
    decide +revert

/-- **Remark 13.23 (1)** (p. 237). For a finite poset `P` it suffices that `Q` contains the fixed
points of `φ`. -/
theorem remark_13_23_1 [Finite P] (hφ : IsMonotoneMap φ) {Q : Set P}
    (hQ : Function.fixedPoints φ ⊆ Q) :
    NEReducesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex Q) :=
  theorem_13_22_b hφ hQ (Set.toFinite _) fun _ _ => Set.toFinite _

/-- **Remark 13.23 (2)** (p. 237). Theorem 13.12 is a special case of Theorem 13.22: descending and
ascending closure operators are monotone maps, and their fixed points are the points of the image.
The conclusion is that `Δ(P)` NE-reduces to `Δ(φ(P))`. -/
theorem remark_13_23_2_closure [Finite P]
    (h : IsDescendingClosureOperator φ ∨ IsAscendingClosureOperator φ) :
    IsMonotoneMap φ ∧ Function.fixedPoints φ = Set.range φ ∧
      NEReducesTo (orderComplex P).toPreAbstractSimplicialComplex
        (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range φ)) := by
  have hφ : IsMonotoneMap φ := fun x => h.imp (fun h => h.le x) fun h => h.le x
  have hidem : ∀ x, φ (φ x) = φ x := h.elim (fun h => h.idem) fun h => h.idem
  have hrange : Function.fixedPoints φ = Set.range φ := by
    refine Set.Subset.antisymm (fun x hx => ⟨x, hx⟩) ?_
    rintro _ ⟨x, rfl⟩
    exact hidem x
  exact ⟨hφ, hrange, remark_13_23_1 hφ hrange.subset⟩

/-- **Remark 13.23 (2)** (p. 237), the last sentence. Under the conditions of Theorem 13.22 (b) a
formal deformation leads from `Δ(P)` to `Δ(Q)`. -/
theorem remark_13_23_2 (hφ : IsMonotoneMap φ) {Q : Set P} (hQ : Function.fixedPoints φ ⊆ Q)
    (hfin : Qᶜ.Finite) (hcomp : ∀ x ∉ Q, (Set.Iio x ∪ Set.Ioi x).Finite) :
    FormalDeformation (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex Q) :=
  .of_collapsesTo (theorem_13_22_b_collapse hφ hQ hfin hcomp)

/-- **Remark 13.23 (2)** (p. 237), the last sentence, for a finite poset: `Δ(P)` and `Δ(Q)` have the
same simple homotopy type. -/
theorem remark_13_23_2_finite [Finite P] (hφ : IsMonotoneMap φ) {Q : Set P}
    (hQ : Function.fixedPoints φ ⊆ Q) :
    SameSimpleHomotopyType (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex Q) :=
  .of_collapsesTo finite_faces_orderComplex (remark_13_23_1 hφ hQ).collapsesTo

/-- **Remark 13.23 (3)** (p. 237). Under the conditions of Theorem 13.22 (b), the subspace `Δ(Q)` of
the points supported on chains in `Q` is a strong deformation retract of the space `Δ(P)`. -/
theorem remark_13_23_3 (hφ : IsMonotoneMap φ) {Q : Set P} (hQ : Function.fixedPoints φ ⊆ Q)
    (hfin : Qᶜ.Finite) (hcomp : ∀ x ∉ Q, (Set.Iio x ∪ Set.Ioi x).Finite) :
    let Y : Set (Realization (orderComplex P)) :=
      {x | x.1.support ∈ fullSub (orderComplex P).toPreAbstractSimplicialComplex Q}
    ∃ r : C(Realization (orderComplex P), Y), (∀ y : Y, r y = y) ∧
      (ContinuousMap.id _).HomotopicRel (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ r)
        Y :=
  exists_retraction_realization_of_collapsesTo (theorem_13_22_b_collapse hφ hQ hfin hcomp)

/-- **Remark 13.23 (4)** (p. 237). A subset `Q` that contains the image of `φ` contains the fixed
points of `φ`, so Theorem 13.22 applies. -/
theorem remark_13_23_4 (hφ : IsMonotoneMap φ) {Q : Set P} (hQ : Set.range φ ⊆ Q)
    (hfin : Qᶜ.Finite) (hcomp : ∀ x ∉ Q, (Set.Iio x ∪ Set.Ioi x).Finite) :
    NEReducesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex Q) :=
  theorem_13_22_b hφ (fun x hx => hQ ⟨x, hx⟩) hfin hcomp

/-- **Remark 13.23 (4)** (p. 237), the last sentence: for a monotone map `φ` of a finite poset `P`,
the complex `Δ(P)` NE-reduces to `Δ(φ(P))`. -/
theorem remark_13_23_4_finite [Finite P] (hφ : IsMonotoneMap φ) :
    NEReducesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range φ)) :=
  remark_13_23_1 hφ fun x hx => ⟨x, hx⟩

end CombinatorialAlgebraicTopology
