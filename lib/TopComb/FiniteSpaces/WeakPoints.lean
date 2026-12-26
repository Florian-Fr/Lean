module

public import TopComb.FiniteSpaces.BeatPoints
public import TopComb.Evasive.MonotoneMap
public import Mathlib.Data.Finset.Grade

/-!
# Weak points and collapses of finite spaces

A point `x` of a finite `T₀` space `X` is a *weak point* if one of the subspaces of the points below
`x` and of the points above `x`, without `x`, is contractible. The removal of a weak point is an
*elementary collapse* of finite spaces.

As in `TopComb.FiniteSpaces.BeatPoints`, the notions are defined for a subset `S` of a partially
ordered set `X`. They are stated for the order alone; a finite subset is contractible if and only if
beat points can be removed until one point is left, and this is the definition of `IsDismantlable`.

* `TopComb.FiniteSpaces.IsDismantlable`,
  `TopComb.FiniteSpaces.isDismantlable_iff_contractibleSpace`.
* `TopComb.FiniteSpaces.IsWeakPoint`, `TopComb.FiniteSpaces.isWeakPoint_iff_contractibleSpace`,
  `TopComb.FiniteSpaces.WeakCollapsesTo`: weak points and collapses of finite spaces.
* `TopComb.FiniteSpaces.WeakCollapsesTo.collapsesTo`: **a collapse `X ↘ Y` of finite spaces induces
  a collapse of the order complexes.** The collapse is even an NE-reduction
  (`TopComb.FiniteSpaces.WeakCollapsesTo.neReducesTo`).
* `TopComb.FiniteSpaces.weakCollapsesTo_faces_of_collapsesTo`: **a collapse `K ↘ L` of simplicial
  complexes induces a collapse of the finite spaces of faces.**
* `TopComb.FiniteSpaces.IsDismantlable.isNonevasive`: the order complex of a contractible finite
  `T₀` space is nonevasive.

## References

* J. A. Barmak and E. G. Minian, *Simple homotopy types and finite spaces*, arXiv:math/0611158,
  Section 3.
-/

@[expose] public section

open Set TauCeti.PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
  AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Nerve

namespace TopComb.FiniteSpaces

variable {X Y : Type*} [PartialOrder X] [PartialOrder Y] {S T U : Set X} {x c : X}

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-! ### Dismantlable subsets -/

/-- A subset `S` of a poset is *dismantlable* if beat points can be removed from it, one after the
other, until one point is left. A finite subset is dismantlable if and only if it is a contractible
space, see `isDismantlable_iff_contractibleSpace`. -/
def IsDismantlable (S : Set X) : Prop := ∃ x, StrongCollapsesTo S {x}

theorem isDismantlable_iff_contractibleSpace [TopologicalSpace X] [Topology.IsLowerSet X]
    (hS : S.Finite) : IsDismantlable S ↔ ContractibleSpace S :=
  (contractibleSpace_iff_strongCollapsesTo_point hS).symm

theorem IsDismantlable.nonempty (h : IsDismantlable S) : S.Nonempty :=
  let ⟨x, hx⟩ := h
  ⟨x, hx.subset rfl⟩

/-- Strong collapses of the image of an embedding come from strong collapses. -/
theorem exists_strongCollapsesTo_of_image (e : X ↪o Y) {B : Set Y}
    (h : StrongCollapsesTo (e '' S) B) : ∃ T, B = e '' T ∧ StrongCollapsesTo S T := by
  induction h with
  | refl => exact ⟨S, rfl, .refl S⟩
  | tail _ hstep ih =>
    obtain ⟨T, rfl, hT⟩ := ih
    obtain ⟨y, hy, rfl⟩ := hstep
    obtain ⟨x, -, rfl⟩ := hy.mem
    refine ⟨T \ {x}, ?_, hT.trans (.single ((isBeatPoint_image e).1 hy))⟩
    rw [image_sdiff e.injective, image_singleton]

/-- Dismantlability is invariant under order embeddings. -/
theorem isDismantlable_image (e : X ↪o Y) : IsDismantlable (e '' S) ↔ IsDismantlable S := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨T, hT, h⟩ := exists_strongCollapsesTo_of_image e hy
    obtain ⟨x, hx, rfl⟩ : y ∈ e '' T := hT ▸ rfl
    rw [← image_singleton] at hT
    exact ⟨x, by rwa [e.injective.image_injective hT]⟩
  · rintro ⟨x, hx⟩
    exact ⟨e x, by simpa using hx.image e⟩

/-- A strong collapse of a dismantlable finite set is dismantlable, and conversely. -/
theorem StrongCollapsesTo.isDismantlable_iff (h : StrongCollapsesTo S T) (hS : S.Finite) :
    IsDismantlable S ↔ IsDismantlable T := by
  let _ : TopologicalSpace X := Topology.lowerSet X
  have : Topology.IsLowerSet X := ⟨rfl⟩
  rw [isDismantlable_iff_contractibleSpace hS,
    isDismantlable_iff_contractibleSpace (hS.subset h.subset)]
  obtain ⟨e⟩ := h.nonempty_homotopyEquiv
  exact ⟨fun _ => e.symm.contractibleSpace, fun _ => e.contractibleSpace⟩

/-- A finite set with a point comparable to all its points is dismantlable. -/
theorem isDismantlable_of_comparable (hS : S.Finite) (hc : c ∈ S) (h : ∀ y ∈ S, y ≤ c ∨ c ≤ y) :
    IsDismantlable S := by
  let _ : TopologicalSpace X := Topology.lowerSet X
  have : Topology.IsLowerSet X := ⟨rfl⟩
  exact (isDismantlable_iff_contractibleSpace hS).2
    (contractibleSpace_of_comparable ⟨c, hc⟩ fun y => h y y.2)

/-- Let `ψ` be an order-preserving map of a finite set `S` to itself such that `x ≤ ψ x` and
`c ≤ ψ x` for all `x`. Then `S` is dismantlable. -/
theorem isDismantlable_of_increasing (hS : S.Finite) {ψ : X → X} (hmono : MonotoneOn ψ S)
    (hmaps : MapsTo ψ S S) (hle : ∀ x ∈ S, x ≤ ψ x) (hc : c ∈ S) (hψc : ∀ x ∈ S, c ≤ ψ x) :
    IsDismantlable S := by
  let _ : TopologicalSpace X := Topology.lowerSet X
  have : Topology.IsLowerSet X := ⟨rfl⟩
  refine (isDismantlable_iff_contractibleSpace hS).2
    ((contractible_iff_id_nullhomotopic S).2 ⟨⟨c, hc⟩, ?_⟩)
  let g : C(S, S) := ⟨fun x => ⟨ψ x, hmaps x.2⟩, Topology.IsLowerSet.monotone_iff_continuous.1
    fun a b hab => hmono a.2 b.2 hab⟩
  exact (homotopic_of_le (g := g) fun x => hle x x.2).trans
    (homotopic_of_le (f := ContinuousMap.const S (⟨c, hc⟩ : S)) (g := g) fun x => hψc x x.2).symm

/-- The dual order has the same strong collapses. -/
theorem strongCollapsesTo_orderDual (h : StrongCollapsesTo S T) :
    StrongCollapsesTo (OrderDual.ofDual ⁻¹' S) (OrderDual.ofDual ⁻¹' T) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih =>
    obtain ⟨x, hx, rfl⟩ := hstep
    exact ih.trans (.single (x := OrderDual.toDual x) (isBeatPoint_ofDual_preimage.2 hx))

theorem isDismantlable_orderDual_iff :
    IsDismantlable (OrderDual.ofDual ⁻¹' S) ↔ IsDismantlable S :=
  ⟨fun ⟨x, h⟩ => ⟨OrderDual.ofDual x, strongCollapsesTo_orderDual h⟩,
    fun ⟨x, h⟩ => ⟨OrderDual.toDual x, strongCollapsesTo_orderDual h⟩⟩

/-! ### Weak points -/

/-- `x` is a *down weak point* of `S`: the set of the points of `S` below `x` is contractible. -/
def IsDownWeakPoint (S : Set X) (x : X) : Prop := x ∈ S ∧ IsDismantlable {y | y ∈ S ∧ y < x}

/-- `x` is an *up weak point* of `S`: the set of the points of `S` above `x` is contractible. -/
def IsUpWeakPoint (S : Set X) (x : X) : Prop := x ∈ S ∧ IsDismantlable {y | y ∈ S ∧ x < y}

/-- `x` is a *weak point* of `S` (arXiv:math/0611158, Definition 3.1). -/
def IsWeakPoint (S : Set X) (x : X) : Prop := IsDownWeakPoint S x ∨ IsUpWeakPoint S x

/-- An *elementary collapse* of finite spaces is the removal of a weak point, and a *collapse* is a
finite sequence of elementary collapses (arXiv:math/0611158, Definition 3.4). -/
def WeakCollapsesTo : Set X → Set X → Prop :=
  Relation.ReflTransGen fun A B => ∃ x, IsWeakPoint A x ∧ B = A \ {x}

theorem IsWeakPoint.mem (h : IsWeakPoint S x) : x ∈ S := h.elim (·.1) (·.1)

/-- The definition of weak points in terms of contractible subspaces. -/
theorem isWeakPoint_iff_contractibleSpace [TopologicalSpace X] [Topology.IsLowerSet X]
    (hS : S.Finite) : IsWeakPoint S x ↔ x ∈ S ∧ (ContractibleSpace {y | y ∈ S ∧ y < x} ∨
      ContractibleSpace {y | y ∈ S ∧ x < y}) := by
  have hlt : {y | y ∈ S ∧ y < x}.Finite := hS.subset fun y hy => hy.1
  have hgt : {y | y ∈ S ∧ x < y}.Finite := hS.subset fun y hy => hy.1
  rw [← isDismantlable_iff_contractibleSpace hlt, ← isDismantlable_iff_contractibleSpace hgt,
    and_or_left]
  rfl

theorem isWeakPoint_ofDual_preimage {x : Xᵒᵈ} :
    IsWeakPoint (OrderDual.ofDual ⁻¹' S) x ↔ IsWeakPoint S (OrderDual.ofDual x) := by
  refine or_comm.trans (or_congr (and_congr_right' ?_) (and_congr_right' ?_))
  · exact isDismantlable_orderDual_iff (S := {y | y ∈ S ∧ y < OrderDual.ofDual x})
  · exact isDismantlable_orderDual_iff (S := {y | y ∈ S ∧ OrderDual.ofDual x < y})

/-- An embedding of orders carries weak points to weak points. -/
theorem isWeakPoint_image (e : X ↪o Y) : IsWeakPoint (e '' S) (e x) ↔ IsWeakPoint S x := by
  have h1 : {y | y ∈ e '' S ∧ y < e x} = e '' {y | y ∈ S ∧ y < x} := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      exact ⟨z, ⟨hz, e.lt_iff_lt.1 h⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, e.lt_iff_lt.2 h⟩
  have h2 : {y | y ∈ e '' S ∧ e x < y} = e '' {y | y ∈ S ∧ x < y} := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      exact ⟨z, ⟨hz, e.lt_iff_lt.1 h⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, e.lt_iff_lt.2 h⟩
  rw [IsWeakPoint, IsDownWeakPoint, IsUpWeakPoint, h1, h2, isDismantlable_image,
    isDismantlable_image, e.injective.mem_set_image]
  rfl

/-- The weak points of a subset, as a poset of its own. -/
theorem isWeakPoint_subtype {x : S} : IsWeakPoint (univ : Set S) x ↔ IsWeakPoint S (x : X) := by
  rw [← isWeakPoint_image (OrderEmbedding.subtype (· ∈ S))]
  simp

/-- Beat points of finite sets are weak points. -/
theorem IsBeatPoint.isWeakPoint (h : IsBeatPoint S x) (hS : S.Finite) : IsWeakPoint S x := by
  rcases h with ⟨hx, a, ha, hle⟩ | ⟨hx, a, ha, hle⟩
  · exact Or.inl ⟨hx, isDismantlable_of_comparable (hS.subset fun y hy => hy.1) ha
      fun y hy => Or.inl (hle hy)⟩
  · exact Or.inr ⟨hx, isDismantlable_of_comparable (hS.subset fun y hy => hy.1) ha
      fun y hy => Or.inr (hle hy)⟩

/-- A point with exactly one point below it, or exactly one point above it, is a beat point. -/
theorem isBeatPoint_of_singleton (hx : x ∈ S)
    (h : (∃ a, {y | y ∈ S ∧ y < x} = {a}) ∨ ∃ a, {y | y ∈ S ∧ x < y} = {a}) : IsBeatPoint S x :=
  h.imp (fun ⟨a, ha⟩ => ⟨hx, a, ha ▸ isGreatest_singleton⟩)
    fun ⟨a, ha⟩ => ⟨hx, a, ha ▸ isLeast_singleton⟩

namespace WeakCollapsesTo

@[refl]
theorem refl (S : Set X) : WeakCollapsesTo S S := Relation.ReflTransGen.refl

@[trans]
theorem trans (h : WeakCollapsesTo S T) (h' : WeakCollapsesTo T U) : WeakCollapsesTo S U :=
  Relation.ReflTransGen.trans h h'

theorem single (h : IsWeakPoint S x) : WeakCollapsesTo S (S \ {x}) :=
  Relation.ReflTransGen.single ⟨x, h, rfl⟩

theorem subset (h : WeakCollapsesTo S T) : T ⊆ S := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ hstep ih =>
    obtain ⟨x, -, rfl⟩ := hstep
    exact sdiff_subset.trans ih

/-- An embedding of orders carries collapses to collapses. -/
theorem image (h : WeakCollapsesTo S T) (e : X ↪o Y) : WeakCollapsesTo (e '' S) (e '' T) := by
  induction h with
  | refl => exact refl _
  | tail _ hstep ih =>
    obtain ⟨x, hx, rfl⟩ := hstep
    rw [image_sdiff e.injective, image_singleton]
    exact ih.trans (single ((isWeakPoint_image e).2 hx))

end WeakCollapsesTo

/-- Strong collapses of finite spaces are collapses. -/
theorem StrongCollapsesTo.weakCollapsesTo (h : StrongCollapsesTo S T) (hS : S.Finite) :
    WeakCollapsesTo S T := by
  induction h with
  | refl => exact .refl _
  | tail h' hstep ih =>
    obtain ⟨x, hx, rfl⟩ := hstep
    exact ih.trans (.single (hx.isWeakPoint (hS.subset (StrongCollapsesTo.subset h'))))

/-! ### From spaces to complexes -/

/-- The removal of a beat point is an NE-reduction of the order complexes. -/
theorem IsBeatPoint.neReducesTo (h : IsBeatPoint S x) (hS : S.Finite) :
    NEReducesTo Δ[S] Δ[S \ {x}] := by
  refine neReducesTo_fullSub_diff_singleton h.mem ?_
  have hfin : {y | y ∈ S ∧ (y < x ∨ x < y)}.Finite := hS.subset fun y hy => hy.1
  rcases h with ⟨hx, a, ⟨haS, hax⟩, ha⟩ | ⟨hx, a, ⟨haS, hxa⟩, ha⟩
  · refine isNonevasive_fullSub_of_comparable hfin ⟨haS, Or.inl hax⟩ ?_
    rintro y ⟨hyS, hy | hy⟩
    · exact Or.inl (ha ⟨hyS, hy⟩)
    · exact Or.inr (hax.trans hy).le
  · refine isNonevasive_fullSub_of_comparable hfin ⟨haS, Or.inr hxa⟩ ?_
    rintro y ⟨hyS, hy | hy⟩
    · exact Or.inl (hy.trans hxa).le
    · exact Or.inr (ha ⟨hyS, hy⟩)

/-- A strong collapse of finite spaces is an NE-reduction of the order complexes. -/
theorem StrongCollapsesTo.neReducesTo (h : StrongCollapsesTo S T) (hS : S.Finite) :
    NEReducesTo Δ[S] Δ[T] := by
  induction h with
  | refl => exact .refl _
  | tail h' hstep ih =>
    obtain ⟨x, hx, rfl⟩ := hstep
    exact ih.trans (hx.neReducesTo (hS.subset (StrongCollapsesTo.subset h')))

/-- **The order complex of a contractible finite `T₀` space is nonevasive**, in particular
collapsible. -/
theorem IsDismantlable.isNonevasive (h : IsDismantlable S) (hS : S.Finite) :
    IsNonevasive Δ[S] := by
  obtain ⟨x, hx⟩ := h
  exact (hx.neReducesTo hS).isNonevasive
    (isNonevasive_fullSub_of_comparable (finite_singleton x) (mem_singleton x)
      fun y hy => Or.inl (mem_singleton_iff.1 hy).le)

/-- The removal of a weak point is an NE-reduction of the order complexes. -/
theorem IsWeakPoint.neReducesTo (h : IsWeakPoint S x) (hS : S.Finite) :
    NEReducesTo Δ[S] Δ[S \ {x}] := by
  refine neReducesTo_fullSub_diff_singleton h.mem ?_
  have hset : {y | y ∈ S ∧ (y < x ∨ x < y)} = {y | y ∈ S ∧ y < x} ∪ {y | y ∈ S ∧ x < y} := by
    ext y
    exact and_or_left
  have hlt : {y | y ∈ S ∧ y < x}.Finite := hS.subset fun y hy => hy.1
  have hgt : {y | y ∈ S ∧ x < y}.Finite := hS.subset fun y hy => hy.1
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact isNonevasive_fullSub_of_isNonevasive_lt hgt (h.isNonevasive hlt)
  · rw [hset, union_comm]
    exact isNonevasive_fullSub_union hlt (fun a ha b hb => Or.inr (hb.2.trans ha.2))
      (h.isNonevasive hgt)

/-- **A collapse of finite spaces induces an NE-reduction of the order complexes.** -/
theorem WeakCollapsesTo.neReducesTo (h : WeakCollapsesTo S T) (hS : S.Finite) :
    NEReducesTo Δ[S] Δ[T] := by
  induction h with
  | refl => exact .refl _
  | tail h' hstep ih =>
    obtain ⟨x, hx, rfl⟩ := hstep
    exact ih.trans (hx.neReducesTo (hS.subset (WeakCollapsesTo.subset h')))

/-- **A collapse `X ↘ Y` of finite spaces induces a collapse `K(X) ↘ K(Y)` of the order complexes**
(arXiv:math/0611158, Theorem 3.9 (a)). -/
theorem WeakCollapsesTo.collapsesTo (h : WeakCollapsesTo S T) (hS : S.Finite) :
    CollapsesTo Δ[S] Δ[T] := by
  classical
  exact (h.neReducesTo hS).collapsesTo

/-! ### From complexes to spaces -/

section Faces

variable {ι : Type*} {K L : PreAbstractSimplicialComplex ι}

/-- An elementary collapse of complexes is a collapse of the spaces of faces, in two steps: the
lower face of the free pair is an up beat point, and then the upper face is a down weak point. -/
theorem weakCollapsesTo_faces_of_elementaryCollapsesTo (h : ElementaryCollapsesTo K L) :
    WeakCollapsesTo K.faces L.faces := by
  classical
  obtain ⟨σ, τ, hfree, hcov, hL⟩ := h.exists_pair
  obtain ⟨a, haσ, rfl⟩ := Finset.covBy_iff_exists_insert.1 hcov
  set τ := insert a σ with hτ
  have hσ : IsUpWeakPoint K.faces σ := by
    refine ⟨hfree.lower_mem, ?_⟩
    have : {ρ | ρ ∈ K.faces ∧ σ < ρ} = {τ} := by
      ext ρ
      constructor
      · rintro ⟨hρ, hσρ⟩
        exact (hfree.eq_lower_or_eq_upper hρ hσρ.le).resolve_left hσρ.ne'
      · rintro rfl
        exact ⟨hfree.upper_mem, hfree.lower_ssubset_upper⟩
    rw [this]
    exact ⟨τ, .refl _⟩
  have hne : ({a} : Finset ι) ≠ σ := fun e => haσ (e ▸ Finset.mem_singleton_self a)
  have haτ : ({a} : Finset ι) ⊂ τ := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨by simp [hτ], fun e => ?_⟩
    obtain ⟨b, hb⟩ := (K.isRelLowerSet_faces hfree.lower_mem).1
    have : b ∈ ({a} : Finset ι) := e ▸ Finset.mem_insert_of_mem hb
    exact haσ (Finset.mem_singleton.1 this ▸ hb)
  have hτ' : IsDownWeakPoint (K.faces \ {σ}) τ := by
    refine ⟨⟨hfree.upper_mem, hfree.lower_ssubset_upper.ne'⟩, ?_⟩
    refine isDismantlable_of_increasing (ψ := fun ρ => insert a ρ) (c := {a})
      ((τ.powerset.finite_toSet).subset fun ρ hρ => Finset.mem_coe.2
        (Finset.mem_powerset.2 hρ.2.le))
      (fun ρ _ ρ' _ hρ => Finset.insert_subset_insert a hρ) (fun ρ hρ => ?_)
      (fun ρ _ => Finset.subset_insert a ρ)
      ⟨⟨(K.isRelLowerSet_faces hfree.upper_mem).2 haτ.subset (Finset.singleton_nonempty a), hne⟩,
        haτ⟩ fun ρ _ => Finset.singleton_subset_iff.2 (Finset.mem_insert_self a ρ)
    have hsub : insert a ρ ⊆ τ :=
      Finset.insert_subset (Finset.mem_insert_self a σ) hρ.2.le
    refine ⟨⟨(K.isRelLowerSet_faces hfree.upper_mem).2 hsub (Finset.insert_nonempty a ρ),
      fun e => haσ (mem_singleton_iff.1 e ▸ Finset.mem_insert_self a ρ)⟩,
      Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => ?_⟩⟩
    have hσρ : σ ⊆ ρ := fun b hb => by
      have : b ∈ insert a ρ := (show insert a ρ = τ from e) ▸ Finset.mem_insert_of_mem hb
      exact (Finset.mem_insert.1 this).resolve_left fun h => haσ (h ▸ hb)
    rcases hfree.eq_lower_or_eq_upper hρ.1.1 hσρ with h | h
    · exact hρ.1.2 h
    · exact hρ.2.ne h
  have hfaces : L.faces = (K.faces \ {σ}) \ {τ} := by
    ext ω
    refine (hL ω).trans ?_
    simp only [mem_sdiff, mem_singleton_iff, and_assoc]
    rfl
  rw [hfaces]
  exact (WeakCollapsesTo.single (Or.inr hσ)).trans (.single (Or.inl hτ'))

/-- **A collapse `K ↘ L` of simplicial complexes induces a collapse `𝒳(K) ↘ 𝒳(L)` of the finite
spaces of faces** (arXiv:math/0611158, Theorem 3.9 (b)). -/
theorem weakCollapsesTo_faces_of_collapsesTo (h : CollapsesTo K L) :
    WeakCollapsesTo K.faces L.faces := by
  induction h using CollapsesTo.trans_induction_on with
  | refl K => exact .refl _
  | single h => exact weakCollapsesTo_faces_of_elementaryCollapsesTo h
  | trans _ _ ih ih' => exact ih.trans ih'

end Faces

end TopComb.FiniteSpaces
