module

public import TopComb.Evasive.Nonevasive

/-!
# Monotone self-maps of a poset and NE-reductions of order complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Sections 13.2.3 and 13.2.4, pp. 236–238.

The order complex of a subset `S` of a poset `X` is the full subcomplex `fullSub (orderComplex X) S`
on the vertices in `S`. An order-preserving map `φ : S → S` is monotone in the sense of the book if
`φ x` is comparable to `x` for all `x`.

* `TopComb.Nerve.map_join_fullSub_orderComplex`: if all points of `A` are comparable to and
  different from all points of `B`, the order complex of `A ∪ B` is the join of those of `A`
  and `B`.
* `TopComb.Nerve.neReducesTo_fullSub_of_isNonevasive_lt`: the points of `S ∖ T` can be removed in
  decreasing order if the points of `S` below each of them have a nonevasive order complex.
  In increasing order (`neReducesTo_fullSub_of_isNonevasive_lt_target`) the condition is on the
  points of `T` below each of them.
* `TopComb.Nerve.neReducesTo_fullSub_of_decreasing`, `neReducesTo_fullSub_of_increasing`: the order
  complex of `S` NE-reduces to that of `T` if `T` contains the fixed points of a decreasing, or
  increasing, order-preserving map `S → S`.
* `TopComb.Nerve.neReducesTo_fullSub_of_monotoneMap`: the same for a monotone map, which is the
  composition of a decreasing and an increasing map. The points of `S ∖ T` that are moved down are
  removed first, from the largest to the smallest, then the points that are moved up, from the
  smallest to the largest.
* `TopComb.Nerve.isNonevasive_fullSub_of_monotoneMap`: if a monotone map moves `x`, the points
  comparable to and different from `x` have a nonevasive order complex.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb

namespace TopComb.Nerve

variable {X : Type*} [PartialOrder X]

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-! ### Cones and joins -/

/-- The order complex of a finite set with a point comparable to all others is nonevasive. -/
theorem isNonevasive_fullSub_of_comparable {S : Set X} (hS : S.Finite) {c : X} (hc : c ∈ S)
    (h : ∀ y ∈ S, y ≤ c ∨ c ≤ y) : IsNonevasive Δ[S] := by
  classical
  exact .of_isCone (isCone_fullSub_orderComplex hc h) (finite_faces_fullSub _ hS)

/-- If every point of `A` is comparable to and different from every point of `B`, the order complex
of `A ∪ B` is the join of the order complexes of `A` and `B`. -/
theorem map_join_fullSub_orderComplex [DecidableEq X] {A B : Set X}
    (h : ∀ a ∈ A, ∀ b ∈ B, a < b ∨ b < a) :
    (PreAbstractSimplicialComplex.join Δ[A] Δ[B]).map (Sum.elim id id) = Δ[A ∪ B] := by
  classical
  refine SetLike.ext fun τ => ?_
  rw [mem_map_iff, mem_fullSub_orderComplex]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hne, hl, hr⟩ := mem_join_iff.1 hσ
    have hl' : ∀ a, Sum.inl a ∈ σ → a ∈ A ∧ ∀ a', Sum.inl a' ∈ σ → a ≤ a' ∨ a' ≤ a := by
      intro a ha
      have ha' := Finset.mem_toLeft.2 ha
      rcases hl with hl | hl
      · simp [hl] at ha'
      · obtain ⟨-, h₁, h₂⟩ := mem_fullSub_orderComplex.1 hl
        exact ⟨h₂ a ha', fun b hb => h₁ a ha' b (Finset.mem_toLeft.2 hb)⟩
    have hr' : ∀ a, Sum.inr a ∈ σ → a ∈ B ∧ ∀ a', Sum.inr a' ∈ σ → a ≤ a' ∨ a' ≤ a := by
      intro a ha
      have ha' := Finset.mem_toRight.2 ha
      rcases hr with hr | hr
      · simp [hr] at ha'
      · obtain ⟨-, h₁, h₂⟩ := mem_fullSub_orderComplex.1 hr
        exact ⟨h₂ a ha', fun b hb => h₁ a ha' b (Finset.mem_toRight.2 hb)⟩
    refine ⟨hne.image _, ?_, ?_⟩
    · simp only [Finset.forall_mem_image]
      rintro (a | a) ha (b | b) hb
      · exact (hl' a ha).2 b hb
      · exact (h a (hl' a ha).1 b (hr' b hb).1).imp le_of_lt le_of_lt
      · exact (h b (hl' b hb).1 a (hr' a ha).1).symm.imp le_of_lt le_of_lt
      · exact (hr' a ha).2 b hb
    · simp only [Finset.forall_mem_image]
      rintro (a | a) ha
      · exact Or.inl (hl' a ha).1
      · exact Or.inr (hr' a ha).1
  · rintro ⟨hne, hch, hS⟩
    refine ⟨(τ.filter (· ∈ A)).disjSum (τ.filter (· ∈ B)), ?_, ?_⟩
    · have key : ∀ C : Set X, τ.filter (· ∈ C) = ∅ ∨ τ.filter (· ∈ C) ∈ Δ[C] := fun C => by
        refine (Finset.eq_empty_or_nonempty _).imp_right fun hne =>
          mem_fullSub_orderComplex.2 ⟨hne, fun p hp q hq => ?_, fun p hp => ?_⟩
        · exact hch p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1
        · exact (Finset.mem_filter.1 hp).2
      refine disjSum_mem_join_iff.2 ⟨?_, key A, key B⟩
      obtain ⟨p, hp⟩ := hne
      exact (hS p hp).imp (fun h => ⟨p, Finset.mem_filter.2 ⟨hp, h⟩⟩)
        fun h => ⟨p, Finset.mem_filter.2 ⟨hp, h⟩⟩
    · ext p
      simp only [Finset.mem_image, Finset.mem_disjSum, Finset.mem_filter]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩
        exacts [ha.1, ha.1]
      · intro hp
        rcases hS p hp with h | h
        exacts [⟨_, Or.inl ⟨p, ⟨hp, h⟩, rfl⟩, rfl⟩, ⟨_, Or.inr ⟨p, ⟨hp, h⟩, rfl⟩, rfl⟩]

/-- **Joins with a nonevasive factor.** If the order complex of `A` is nonevasive, `B` is finite,
and every point of `A` is comparable to and different from every point of `B`, then the order
complex of `A ∪ B` is nonevasive. -/
theorem isNonevasive_fullSub_union {A B : Set X} (hB : B.Finite)
    (h : ∀ a ∈ A, ∀ b ∈ B, a < b ∨ b < a) (hA : IsNonevasive Δ[A]) : IsNonevasive Δ[A ∪ B] := by
  classical
  rw [← map_join_fullSub_orderComplex h, IsNonevasive.map_iff_of_injOn]
  · exact hA.join (finite_faces_fullSub _ hB)
  · have hmem : ∀ u : X ⊕ X, ({u} : Finset (X ⊕ X)) ∈ PreAbstractSimplicialComplex.join Δ[A] Δ[B] →
        (∀ a, u = Sum.inl a → a ∈ A) ∧ ∀ b, u = Sum.inr b → b ∈ B := by
      intro u hu
      obtain ⟨-, hl, hr⟩ := mem_join_iff.1 hu
      constructor
      · rintro a rfl
        have ha : a ∈ ({Sum.inl a} : Finset (X ⊕ X)).toLeft := by simp
        rcases hl with hl | hl
        · simp [hl] at ha
        · exact hl.2 ha
      · rintro a rfl
        have ha : a ∈ ({Sum.inr a} : Finset (X ⊕ X)).toRight := by simp
        rcases hr with hr | hr
        · simp [hr] at ha
        · exact hr.2 ha
    rintro (a | a) ha (b | b) hb hab
    · exact congrArg _ hab
    · obtain rfl : a = b := hab
      exact ((h a ((hmem _ ha).1 a rfl) a ((hmem _ hb).2 a rfl)).elim (lt_irrefl a)
        (lt_irrefl a)).elim
    · obtain rfl : a = b := hab
      exact ((h a ((hmem _ hb).1 a rfl) a ((hmem _ ha).2 a rfl)).elim (lt_irrefl a)
        (lt_irrefl a)).elim
    · exact congrArg _ hab

/-! ### The dual order -/

/-- The order complex of a subset does not change when the order is reversed. -/
theorem map_toDual_fullSub_orderComplex [DecidableEq Xᵒᵈ] (S : Set X) :
    (Δ[S] : PreAbstractSimplicialComplex X).map OrderDual.toDual =
      Δ[OrderDual.ofDual ⁻¹' S] := by
  classical
  refine SetLike.ext fun σ => ?_
  rw [mem_fullSub, ← map_toDual_orderComplex, mem_map_iff, mem_map_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨⟨τ, hτ.1, rfl⟩, fun p hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    exact hτ.2 hq
  · rintro ⟨⟨τ, hτ, rfl⟩, hS⟩
    exact ⟨τ, ⟨hτ, fun p hp => hS (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp))⟩, rfl⟩

theorem isNonevasive_fullSub_orderDual_iff {S : Set X} :
    IsNonevasive (Δ[OrderDual.ofDual ⁻¹' S] : PreAbstractSimplicialComplex Xᵒᵈ) ↔
      IsNonevasive Δ[S] := by
  classical
  rw [← map_toDual_fullSub_orderComplex, IsNonevasive.map_iff_of_injective
    OrderDual.toDual.injective]

theorem neReducesTo_fullSub_orderDual_iff {S T : Set X} :
    NEReducesTo (Δ[OrderDual.ofDual ⁻¹' S] : PreAbstractSimplicialComplex Xᵒᵈ)
      Δ[OrderDual.ofDual ⁻¹' T] ↔ NEReducesTo Δ[S] Δ[T] := by
  classical
  rw [← map_toDual_fullSub_orderComplex, ← map_toDual_fullSub_orderComplex,
    NEReducesTo.map_iff_of_injective OrderDual.toDual.injective]

/-! ### Removing points in decreasing order -/

/-- **Removing a point with nonevasive link.** If the points of `S` that are comparable to and
different from `x` have a nonevasive order complex, the order complex of `S` NE-reduces to that of
`S ∖ {x}`. -/
theorem neReducesTo_fullSub_diff_singleton {S : Set X} {x : X} (hx : x ∈ S)
    (h : IsNonevasive Δ[{y | y ∈ S ∧ (y < x ∨ x < y)}]) : NEReducesTo Δ[S] Δ[S \ {x}] := by
  classical
  rw [← link_fullSub_orderComplex hx] at h
  rw [← deletion_fullSub]
  exact .deletion h

/-- If the points of `S` below `x` have a nonevasive order complex and there are finitely many
points of `S` above `x`, the points of `S` comparable to and different from `x` have a nonevasive
order complex. -/
theorem isNonevasive_fullSub_of_isNonevasive_lt {S : Set X} {x : X}
    (hfin : {y | y ∈ S ∧ x < y}.Finite) (h : IsNonevasive Δ[{y | y ∈ S ∧ y < x}]) :
    IsNonevasive Δ[{y | y ∈ S ∧ (y < x ∨ x < y)}] := by
  have hset : {y | y ∈ S ∧ (y < x ∨ x < y)} = {y | y ∈ S ∧ y < x} ∪ {y | y ∈ S ∧ x < y} := by
    ext y
    exact and_or_left
  rw [hset]
  exact isNonevasive_fullSub_union hfin (fun a ha b hb => Or.inl (ha.2.trans hb.2)) h

/-- **Removing points in decreasing order.** Let `T ⊆ S` with `S ∖ T` finite. If for every `x` in
`S ∖ T` the points of `S` below `x` have a nonevasive order complex, and there are finitely many
points of `S` above `x`, then the order complex of `S` NE-reduces to that of `T`. -/
theorem neReducesTo_fullSub_of_isNonevasive_lt {S T : Set X} (hTS : T ⊆ S) (hfin : (S \ T).Finite)
    (hgt : ∀ x ∈ S \ T, {y | y ∈ S ∧ x < y}.Finite)
    (hlt : ∀ x ∈ S \ T, IsNonevasive Δ[{y | y ∈ S ∧ y < x}]) : NEReducesTo Δ[S] Δ[T] := by
  induction hn : (S \ T).ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hne : (S \ T).Nonempty
    · obtain ⟨x, hx, hmax⟩ := hfin.exists_maximal hne
      refine (neReducesTo_fullSub_diff_singleton hx.1
        (isNonevasive_fullSub_of_isNonevasive_lt (hgt x hx) (hlt x hx))).trans ?_
      have hss : (S \ {x}) \ T ⊂ S \ T :=
        ⟨fun y hy => ⟨hy.1.1, hy.2⟩, fun hle => (hle hx).1.2 rfl⟩
      refine ih _ (hn ▸ Set.ncard_lt_ncard hss hfin)
        (fun y hy => ⟨hTS hy, fun e => hx.2 ((e : y = x) ▸ hy)⟩) (hfin.subset hss.subset)
        (fun y hy => (hgt y (hss.subset hy)).subset fun z hz => ⟨hz.1.1, hz.2⟩)
        (fun y hy => ?_) rfl
      have hset : {z | z ∈ S \ {x} ∧ z < y} = {z | z ∈ S ∧ z < y} := by
        ext z
        refine ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, fun e => ?_⟩, hz.2⟩⟩
        obtain rfl : z = x := e
        exact (hmax (hss.subset hy) hz.2.le).not_gt hz.2
      exact hset ▸ hlt y (hss.subset hy)
    · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
      rw [Set.Subset.antisymm hne hTS]

/-- **Removing points in increasing order.** Let `T ⊆ S` with `S ∖ T` finite. If for every `x` in
`S ∖ T` the points of `T` below `x` have a nonevasive order complex, and there are finitely many
points of `S` above `x`, then the order complex of `S` NE-reduces to that of `T`. -/
theorem neReducesTo_fullSub_of_isNonevasive_lt_target {S T : Set X} (hTS : T ⊆ S)
    (hfin : (S \ T).Finite) (hgt : ∀ x ∈ S \ T, {y | y ∈ S ∧ x < y}.Finite)
    (hlt : ∀ x ∈ S \ T, IsNonevasive Δ[{y | y ∈ T ∧ y < x}]) : NEReducesTo Δ[S] Δ[T] := by
  classical
  refine neReducesTo_fullSub_of_exists _ hTS hfin fun S' hS' hTS' hne => ?_
  have hsub : S' \ T ⊆ S \ T := fun y hy => ⟨hS' hy.1, hy.2⟩
  obtain ⟨x, hx, hmin⟩ := (hfin.subset hsub).exists_minimal hne
  refine ⟨x, hx, ?_⟩
  rw [link_fullSub_orderComplex hx.1]
  refine isNonevasive_fullSub_of_isNonevasive_lt
    ((hgt x (hsub hx)).subset fun y hy => ⟨hS' hy.1, hy.2⟩) ?_
  have hset : {y | y ∈ S' ∧ y < x} = {y | y ∈ T ∧ y < x} := by
    ext y
    refine ⟨fun hy => ⟨?_, hy.2⟩, fun hy => ⟨hTS' hy.1, hy.2⟩⟩
    by_contra hyT
    exact (hmin ⟨hy.1, hyT⟩ hy.2.le).not_gt hy.2
  exact hset ▸ hlt x (hsub hx)

/-! ### Decreasing and increasing maps -/

/-- If `ψ` is an order-preserving map of the finite set `S` to itself with `ψ x ≤ x`, and all its
values lie below the point `c` of `S`, then the order complex of `S` is nonevasive. -/
theorem isNonevasive_fullSub_of_decreasing {S : Set X} (hS : S.Finite) {ψ : X → X}
    (hmono : MonotoneOn ψ S) (hmaps : Set.MapsTo ψ S S) (hle : ∀ x ∈ S, ψ x ≤ x) {c : X}
    (hc : c ∈ S) (hψc : ∀ x ∈ S, ψ x ≤ c) : IsNonevasive Δ[S] := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S c with
  | _ n ih =>
    have hred : NEReducesTo Δ[S] Δ[{y | y ∈ S ∧ y ≤ c}] := by
      refine neReducesTo_fullSub_of_isNonevasive_lt (fun y hy => hy.1) (hS.subset Set.sdiff_subset)
        (fun x _ => hS.subset fun y hy => hy.1) fun x hx => ?_
      have hψx : ψ x < x := lt_of_le_of_ne (hle x hx.1) fun e =>
        hx.2 ⟨hx.1, e ▸ hψc x hx.1⟩
      have hsub : {y | y ∈ S ∧ y < x} ⊆ S := fun y hy => hy.1
      refine ih _ (hn ▸ Set.ncard_lt_ncard ⟨hsub, fun h => lt_irrefl x (h hx.1).2⟩ hS)
        (hS.subset hsub) (hmono.mono hsub) (fun y hy => ⟨hmaps hy.1, (hle y hy.1).trans_lt hy.2⟩)
        (fun y hy => hle y hy.1) ⟨hmaps hx.1, hψx⟩ (fun y hy => hmono hy.1 hx.1 hy.2.le) rfl
    exact hred.isNonevasive (isNonevasive_fullSub_of_comparable (hS.subset fun y hy => hy.1)
      ⟨hc, le_rfl⟩ fun y hy => Or.inl hy.2)

/-- If `ψ` is an order-preserving map of the finite set `S` to itself with `x ≤ ψ x`, and all its
values lie above the point `c` of `S`, then the order complex of `S` is nonevasive. -/
theorem isNonevasive_fullSub_of_increasing {S : Set X} (hS : S.Finite) {ψ : X → X}
    (hmono : MonotoneOn ψ S) (hmaps : Set.MapsTo ψ S S) (hle : ∀ x ∈ S, x ≤ ψ x) {c : X}
    (hc : c ∈ S) (hψc : ∀ x ∈ S, c ≤ ψ x) : IsNonevasive Δ[S] :=
  isNonevasive_fullSub_orderDual_iff.1 <|
    isNonevasive_fullSub_of_decreasing (X := Xᵒᵈ) (S := OrderDual.ofDual ⁻¹' S)
      (ψ := fun x => OrderDual.toDual (ψ (OrderDual.ofDual x)))
      (hS.preimage OrderDual.ofDual.injective.injOn) (fun _ hx _ hy h => hmono hy hx h) hmaps hle
      (c := OrderDual.toDual c) hc hψc

/-- **Decreasing maps.** Let `ψ` be an order-preserving map of `S` to itself with `ψ x ≤ x`, and let
`T ⊆ S` contain the fixed points of `ψ`. If `S ∖ T` is finite and every point of `S ∖ T` is
comparable to finitely many points of `S`, then the order complex of `S` NE-reduces to that of
`T`. -/
theorem neReducesTo_fullSub_of_decreasing {S T : Set X} (hTS : T ⊆ S) (hfin : (S \ T).Finite)
    (hcomp : ∀ x ∈ S \ T, {y | y ∈ S ∧ (y < x ∨ x < y)}.Finite) {ψ : X → X}
    (hmono : MonotoneOn ψ S) (hmaps : Set.MapsTo ψ S S) (hle : ∀ x ∈ S, ψ x ≤ x)
    (hfix : ∀ x ∈ S, ψ x = x → x ∈ T) : NEReducesTo Δ[S] Δ[T] := by
  refine neReducesTo_fullSub_of_isNonevasive_lt hTS hfin
    (fun x hx => (hcomp x hx).subset fun y hy => ⟨hy.1, Or.inr hy.2⟩) fun x hx => ?_
  have hsub : {y | y ∈ S ∧ y < x} ⊆ S := fun y hy => hy.1
  exact isNonevasive_fullSub_of_decreasing ((hcomp x hx).subset fun y hy => ⟨hy.1, Or.inl hy.2⟩)
    (hmono.mono hsub) (fun y hy => ⟨hmaps hy.1, (hle y hy.1).trans_lt hy.2⟩)
    (fun y hy => hle y hy.1)
    ⟨hmaps hx.1, lt_of_le_of_ne (hle x hx.1) fun e => hx.2 (hfix x hx.1 e)⟩
    fun y hy => hmono hy.1 hx.1 hy.2.le

/-- **Increasing maps.** Let `ψ` be an order-preserving map of `S` to itself with `x ≤ ψ x`, and let
`T ⊆ S` contain the fixed points of `ψ`. If `S ∖ T` is finite and every point of `S ∖ T` is
comparable to finitely many points of `S`, then the order complex of `S` NE-reduces to that of
`T`. -/
theorem neReducesTo_fullSub_of_increasing {S T : Set X} (hTS : T ⊆ S) (hfin : (S \ T).Finite)
    (hcomp : ∀ x ∈ S \ T, {y | y ∈ S ∧ (y < x ∨ x < y)}.Finite) {ψ : X → X}
    (hmono : MonotoneOn ψ S) (hmaps : Set.MapsTo ψ S S) (hle : ∀ x ∈ S, x ≤ ψ x)
    (hfix : ∀ x ∈ S, ψ x = x → x ∈ T) : NEReducesTo Δ[S] Δ[T] :=
  neReducesTo_fullSub_orderDual_iff.1 <|
    neReducesTo_fullSub_of_decreasing (X := Xᵒᵈ) (S := OrderDual.ofDual ⁻¹' S)
      (T := OrderDual.ofDual ⁻¹' T) (ψ := fun x => OrderDual.toDual (ψ (OrderDual.ofDual x)))
      hTS (hfin.preimage OrderDual.ofDual.injective.injOn)
      (fun x hx => ((hcomp x hx).preimage OrderDual.ofDual.injective.injOn).subset
        fun _ hy => ⟨hy.1, hy.2.symm⟩)
      (fun _ hx _ hy h => hmono hy hx h) hmaps hle hfix

/-! ### Monotone maps -/

section Monotone

open Classical in
/-- The decreasing part of a self-map: `φ x` if `φ x < x`, and `x` otherwise. -/
noncomputable def decreasingPart (φ : X → X) (x : X) : X := if φ x < x then φ x else x

open Classical in
/-- The increasing part of a self-map: `φ x` if `x < φ x`, and `x` otherwise. -/
noncomputable def increasingPart (φ : X → X) (x : X) : X := if x < φ x then φ x else x

variable {φ : X → X} {x : X}

theorem decreasingPart_of_lt (h : φ x < x) : decreasingPart φ x = φ x := ite_eq_left h

theorem decreasingPart_of_not_lt (h : ¬ φ x < x) : decreasingPart φ x = x := ite_eq_right h

theorem increasingPart_of_lt (h : x < φ x) : increasingPart φ x = φ x := ite_eq_left h

theorem increasingPart_of_not_lt (h : ¬ x < φ x) : increasingPart φ x = x := ite_eq_right h

theorem decreasingPart_le : decreasingPart φ x ≤ x := by
  by_cases h : φ x < x
  · exact (decreasingPart_of_lt h).le.trans h.le
  · exact (decreasingPart_of_not_lt h).le

theorem le_increasingPart : x ≤ increasingPart φ x := by
  by_cases h : x < φ x
  · exact h.le.trans (increasingPart_of_lt h).ge
  · exact (increasingPart_of_not_lt h).ge

variable {S : Set X}

private theorem le_of_not_lt (hφ : ∀ x ∈ S, φ x ≤ x ∨ x ≤ φ x) (hx : x ∈ S) (h : ¬ φ x < x) :
    x ≤ φ x :=
  (hφ x hx).elim (fun h' => (h'.lt_or_eq.resolve_left h).ge) id

private theorem le_of_not_gt (hφ : ∀ x ∈ S, φ x ≤ x ∨ x ≤ φ x) (hx : x ∈ S) (h : ¬ x < φ x) :
    φ x ≤ x :=
  (hφ x hx).elim id fun h' => (h'.lt_or_eq.resolve_left h).ge

/-- The decreasing part of a monotone map preserves the order. -/
theorem monotoneOn_decreasingPart (hmono : MonotoneOn φ S) (hφ : ∀ x ∈ S, φ x ≤ x ∨ x ≤ φ x) :
    MonotoneOn (decreasingPart φ) S := by
  intro x hx y hy hxy
  by_cases h' : φ y < y
  · rw [decreasingPart_of_lt h']
    by_cases h : φ x < x
    · exact (decreasingPart_of_lt h).le.trans (hmono hx hy hxy)
    · exact decreasingPart_le.trans ((le_of_not_lt hφ hx h).trans (hmono hx hy hxy))
  · rw [decreasingPart_of_not_lt h']
    exact decreasingPart_le.trans hxy

/-- The increasing part of a monotone map preserves the order. -/
theorem monotoneOn_increasingPart (hmono : MonotoneOn φ S) (hφ : ∀ x ∈ S, φ x ≤ x ∨ x ≤ φ x) :
    MonotoneOn (increasingPart φ) S := by
  intro x hx y hy hxy
  by_cases h : x < φ x
  · rw [increasingPart_of_lt h]
    by_cases h' : y < φ y
    · exact (hmono hx hy hxy).trans (increasingPart_of_lt h').ge
    · exact (hmono hx hy hxy).trans ((le_of_not_gt hφ hy h').trans le_increasingPart)
  · rw [increasingPart_of_not_lt h]
    exact hxy.trans le_increasingPart

/-- **Points moved by a monotone map.** Let `φ` be an order-preserving map of `S` to itself such
that `φ y` is comparable to `y` for all `y`. If `φ x ≠ x` and `x` is comparable to finitely many
points of `S`, then the points of `S` comparable to and different from `x` have a nonevasive order
complex. -/
theorem isNonevasive_fullSub_of_monotoneMap (hmono : MonotoneOn φ S) (hmaps : Set.MapsTo φ S S)
    (hφ : ∀ x ∈ S, φ x ≤ x ∨ x ≤ φ x) (hx : x ∈ S) (hne : φ x ≠ x)
    (hfin : {y | y ∈ S ∧ (y < x ∨ x < y)}.Finite) :
    IsNonevasive Δ[{y | y ∈ S ∧ (y < x ∨ x < y)}] := by
  have hlt : {y | y ∈ S ∧ y < x}.Finite := hfin.subset fun y hy => ⟨hy.1, Or.inl hy.2⟩
  have hgt : {y | y ∈ S ∧ x < y}.Finite := hfin.subset fun y hy => ⟨hy.1, Or.inr hy.2⟩
  rcases hφ x hx with h | h
  · refine isNonevasive_fullSub_of_isNonevasive_lt hgt ?_
    refine isNonevasive_fullSub_of_decreasing hlt (ψ := decreasingPart φ)
      ((monotoneOn_decreasingPart hmono hφ).mono fun y hy => hy.1) (fun y hy => ⟨?_, ?_⟩)
      (fun y _ => decreasingPart_le) ⟨hmaps hx, lt_of_le_of_ne h hne⟩ fun y hy => ?_
    · by_cases h' : φ y < y
      · exact decreasingPart_of_lt h' ▸ hmaps hy.1
      · exact (decreasingPart_of_not_lt h').symm ▸ hy.1
    · exact decreasingPart_le.trans_lt hy.2
    · by_cases h' : φ y < y
      · exact (decreasingPart_of_lt h').le.trans (hmono hy.1 hx hy.2.le)
      · exact decreasingPart_le.trans ((le_of_not_lt hφ hy.1 h').trans (hmono hy.1 hx hy.2.le))
  · have hset : {y | y ∈ S ∧ (y < x ∨ x < y)} = {y | y ∈ S ∧ x < y} ∪ {y | y ∈ S ∧ y < x} := by
      ext y
      exact (and_congr_right' or_comm).trans and_or_left
    rw [hset]
    refine isNonevasive_fullSub_union hlt (fun a ha b hb => Or.inr (hb.2.trans ha.2)) ?_
    refine isNonevasive_fullSub_of_increasing hgt (ψ := increasingPart φ)
      ((monotoneOn_increasingPart hmono hφ).mono fun y hy => hy.1) (fun y hy => ⟨?_, ?_⟩)
      (fun y _ => le_increasingPart) ⟨hmaps hx, lt_of_le_of_ne h hne.symm⟩ fun y hy => ?_
    · by_cases h' : y < φ y
      · exact increasingPart_of_lt h' ▸ hmaps hy.1
      · exact (increasingPart_of_not_lt h').symm ▸ hy.1
    · exact hy.2.trans_le le_increasingPart
    · by_cases h' : y < φ y
      · exact (hmono hx hy.1 hy.2.le).trans (increasingPart_of_lt h').ge
      · exact (hmono hx hy.1 hy.2.le).trans ((le_of_not_gt hφ hy.1 h').trans le_increasingPart)

/-- **Monotone maps give NE-reductions.** Let `φ` be an order-preserving map of `S` to itself such
that `φ x` is comparable to `x` for all `x`, and let `T ⊆ S` contain the fixed points of `φ`. If
`S ∖ T` is finite and every point of `S ∖ T` is comparable to finitely many points of `S`, then the
order complex of `S` NE-reduces to that of `T`. -/
theorem neReducesTo_fullSub_of_monotoneMap {T : Set X} (hTS : T ⊆ S) (hfin : (S \ T).Finite)
    (hcomp : ∀ x ∈ S \ T, {y | y ∈ S ∧ (y < x ∨ x < y)}.Finite) (hmono : MonotoneOn φ S)
    (hmaps : Set.MapsTo φ S S) (hφ : ∀ x ∈ S, φ x ≤ x ∨ x ≤ φ x)
    (hfix : ∀ x ∈ S, φ x = x → x ∈ T) : NEReducesTo Δ[S] Δ[T] := by
  -- the points that remain after the removal of the points of `S ∖ T` that are moved down
  let R : Set X := {x | x ∈ S ∧ (x ∈ T ∨ ¬ φ x < x)}
  have hRS : R ⊆ S := fun x hx => hx.1
  have hTR : T ⊆ R := fun x hx => ⟨hTS hx, Or.inl hx⟩
  have hSR : S \ R ⊆ S \ T := fun x hx => ⟨hx.1, fun h => hx.2 (hTR h)⟩
  have hRT : R \ T ⊆ S \ T := fun x hx => ⟨hRS hx.1, hx.2⟩
  have h₁ : NEReducesTo Δ[S] Δ[R] := by
    refine neReducesTo_fullSub_of_decreasing hRS (hfin.subset hSR) (fun x hx => hcomp x (hSR hx))
      (monotoneOn_decreasingPart hmono hφ) (fun x hx => ?_) (fun x _ => decreasingPart_le)
      fun x hx h => ⟨hx, Or.inr fun hlt => ?_⟩
    · by_cases h : φ x < x
      · exact decreasingPart_of_lt h ▸ hmaps hx
      · exact (decreasingPart_of_not_lt h).symm ▸ hx
    · exact hlt.ne ((decreasingPart_of_lt hlt).symm.trans h)
  refine h₁.trans (neReducesTo_fullSub_of_increasing hTR (hfin.subset hRT)
    (fun x hx => (hcomp x (hRT hx)).subset fun y hy => ⟨hRS hy.1, hy.2⟩)
    ((monotoneOn_increasingPart hmono hφ).mono hRS) (fun x hx => ?_)
    (fun x _ => le_increasingPart) fun x hx h => ?_)
  · by_cases h : x < φ x
    · rw [increasingPart_of_lt h]
      exact ⟨hmaps hx.1, Or.inr (hmono hx.1 (hmaps hx.1) h.le).not_gt⟩
    · exact (increasingPart_of_not_lt h).symm ▸ hx
  · refine hx.2.elim id fun hnlt => hfix x hx.1 (le_antisymm ?_ (le_of_not_lt hφ hx.1 hnlt))
    exact le_of_not_gt hφ hx.1 fun hlt => hlt.ne' ((increasingPart_of_lt hlt).symm.trans h)

end Monotone

/-! ### Order complexes on subtypes -/

/-- The order complex of a subset is nonevasive on the subset if and only if it is on the whole
poset. -/
theorem isNonevasive_orderComplex_coe_iff {S : Set X} :
    IsNonevasive (orderComplex S).toPreAbstractSimplicialComplex ↔ IsNonevasive Δ[S] := by
  classical
  have hmap := map_orderComplex_eq_fullSub (OrderEmbedding.subtype (· ∈ S))
  rw [OrderEmbedding.coe_subtype, Subtype.range_coe] at hmap
  rw [← hmap]
  exact (IsNonevasive.map_iff_of_injective Subtype.val_injective).symm

/-- If every point of `A` is comparable to and different from every point of `B`, the join of the
order complexes of the posets `A` and `B` is nonevasive if and only if the order complex of `A ∪ B`
is. -/
theorem isNonevasive_join_orderComplex_iff {A B : Set X} (h : ∀ a ∈ A, ∀ b ∈ B, a < b ∨ b < a) :
    IsNonevasive (PreAbstractSimplicialComplex.join (orderComplex A).toPreAbstractSimplicialComplex
      (orderComplex B).toPreAbstractSimplicialComplex) ↔ IsNonevasive Δ[A ∪ B] := by
  classical
  have hmap : ∀ C : Set X, (orderComplex C).toPreAbstractSimplicialComplex.map
      (Subtype.val : C → X) = Δ[C] := fun C => by
    have hmap := map_orderComplex_eq_fullSub (OrderEmbedding.subtype (· ∈ C))
    rwa [OrderEmbedding.coe_subtype, Subtype.range_coe] at hmap
  rw [← map_join_fullSub_orderComplex h, ← hmap A, ← hmap B, ← map_join, map_map]
  refine (IsNonevasive.map_iff_of_injective ?_).symm
  rintro (a | a) (b | b) hab
  · exact congrArg _ (Subtype.ext hab)
  · exact ((h a a.2 b b.2).elim (fun h => h.ne hab) fun h => h.ne' hab).elim
  · exact ((h b b.2 a a.2).elim (fun h => h.ne' hab) fun h => h.ne hab).elim
  · exact congrArg _ (Subtype.ext hab)

end TopComb.Nerve
