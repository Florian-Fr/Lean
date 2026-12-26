module

public import TopComb.FiniteSpaces.Fences
public import TopComb.Morse.FreePair

/-!
# Beat points and cores of finite spaces

Let `X` be a finite `T₀` space, that is, a finite partially ordered set whose open sets are the
lower sets. A point `x` is a *beat point* if the points below `x` have a largest element, or the
points above `x` have a smallest element. All notions here are stated for subsets `S` of `X`, so
that points can be removed one after the other; the whole space is `S = univ`.

* `TopComb.FiniteSpaces.IsBeatPoint S x`: `x` is a beat point of the subspace `S`.
* `TopComb.FiniteSpaces.StrongCollapsesTo S T`: `T` arises from `S` by removing beat points one
  after the other (a *strong collapse* of finite spaces).
* `TopComb.FiniteSpaces.IsBeatPoint.deformsOnto`, `StrongCollapsesTo.deformsOnto`: the smaller space
  is a strong deformation retract of the larger one.
* `TopComb.FiniteSpaces.deformsOnto_iff_strongCollapsesTo`: conversely, a finite space strongly
  collapses to each of its strong deformation retracts.
* `TopComb.FiniteSpaces.eq_id_of_homotopic`: **Stong's theorem.** A map from a finite space without
  beat points to itself that is homotopic to the identity is the identity.
* `TopComb.FiniteSpaces.exists_homeomorph_of_homotopyEquiv`: a homotopy equivalence between finite
  spaces without beat points is a homeomorphism.
* `TopComb.FiniteSpaces.IsCore S T`: `T` is a core of `S`: a strong collapse of `S` that has no beat
  points. Every finite space has a core (`exists_isCore`), and
  `nonempty_homotopyEquiv_iff_orderIso_core`: **finite spaces are homotopy equivalent if and only if
  their cores are homeomorphic**.
* `TopComb.FiniteSpaces.contractibleSpace_iff_strongCollapsesTo_point`: a finite space is
  contractible if and only if it strongly collapses to a point.

## References

* R. E. Stong, *Finite topological spaces*, Trans. Amer. Math. Soc. 123 (1966).
* J. A. Barmak and E. G. Minian, *Strong homotopy types, nerves and collapses*, arXiv:0907.2954,
  Section 4.
-/

@[expose] public section

open Set Topology unitInterval ContinuousMap
open scoped ContinuousMap

namespace TopComb.FiniteSpaces

/-! ### Beat points -/

section Order

variable {X Y : Type*} [PartialOrder X] [PartialOrder Y] {S T U : Set X} {x : X}

/-- `x` is a *down beat point* of `S`: the points of `S` below `x` have a largest element. -/
def IsDownBeatPoint (S : Set X) (x : X) : Prop := x ∈ S ∧ ∃ a, IsGreatest {y | y ∈ S ∧ y < x} a

/-- `x` is an *up beat point* of `S`: the points of `S` above `x` have a smallest element. -/
def IsUpBeatPoint (S : Set X) (x : X) : Prop := x ∈ S ∧ ∃ a, IsLeast {y | y ∈ S ∧ x < y} a

/-- `x` is a *beat point* of the subspace `S`. -/
def IsBeatPoint (S : Set X) (x : X) : Prop := IsDownBeatPoint S x ∨ IsUpBeatPoint S x

/-- A strong collapse of finite spaces: beat points are removed one after the other. -/
def StrongCollapsesTo : Set X → Set X → Prop :=
  Relation.ReflTransGen fun A B => ∃ x, IsBeatPoint A x ∧ B = A \ {x}

theorem IsBeatPoint.mem (h : IsBeatPoint S x) : x ∈ S := h.elim (·.1) (·.1)

theorem isUpBeatPoint_ofDual_preimage {x : Xᵒᵈ} :
    IsUpBeatPoint (OrderDual.ofDual ⁻¹' S) x ↔ IsDownBeatPoint S (OrderDual.ofDual x) := Iff.rfl

theorem isDownBeatPoint_ofDual_preimage {x : Xᵒᵈ} :
    IsDownBeatPoint (OrderDual.ofDual ⁻¹' S) x ↔ IsUpBeatPoint S (OrderDual.ofDual x) := Iff.rfl

/-- The beat points of the dual order are the same. -/
theorem isBeatPoint_ofDual_preimage {x : Xᵒᵈ} :
    IsBeatPoint (OrderDual.ofDual ⁻¹' S) x ↔ IsBeatPoint S (OrderDual.ofDual x) := or_comm

/-- An embedding of orders carries down beat points to down beat points. -/
theorem isDownBeatPoint_image (e : X ↪o Y) :
    IsDownBeatPoint (e '' S) (e x) ↔ IsDownBeatPoint S x := by
  have hset : {y | y ∈ e '' S ∧ y < e x} = e '' {y | y ∈ S ∧ y < x} := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      exact ⟨z, ⟨hz, e.lt_iff_lt.1 h⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, e.lt_iff_lt.2 h⟩
  refine and_congr (e.injective.mem_set_image) ?_
  rw [hset]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ha, fun b hb => e.le_iff_le.1 (h ⟨b, hb, rfl⟩)⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, forall_mem_image.2 fun b hb => e.le_iff_le.2 (h hb)⟩

/-- An embedding of orders carries up beat points to up beat points. -/
theorem isUpBeatPoint_image (e : X ↪o Y) :
    IsUpBeatPoint (e '' S) (e x) ↔ IsUpBeatPoint S x :=
  isDownBeatPoint_image (S := OrderDual.ofDual ⁻¹' S) (x := OrderDual.toDual x) e.dual

/-- An embedding of orders carries beat points to beat points. -/
theorem isBeatPoint_image (e : X ↪o Y) : IsBeatPoint (e '' S) (e x) ↔ IsBeatPoint S x :=
  or_congr (isDownBeatPoint_image e) (isUpBeatPoint_image e)

/-- The beat points of a subset, as a poset of its own. -/
theorem isBeatPoint_subtype {x : S} : IsBeatPoint (univ : Set S) x ↔ IsBeatPoint S (x : X) := by
  rw [← isBeatPoint_image (OrderEmbedding.subtype (· ∈ S))]
  simp

/-- **The retraction at a beat point.** There is an order-preserving map from `S` to `S ∖ {x}` that
is the identity on `S ∖ {x}`, and that is below, or above, the identity of `S`. -/
theorem IsBeatPoint.exists_retraction (h : IsBeatPoint S x) : ∃ r : X → X, MonotoneOn r S ∧
    MapsTo r S (S \ {x}) ∧ (∀ y ∈ S \ {x}, r y = y) ∧
      ((∀ y ∈ S, r y ≤ y) ∨ ∀ y ∈ S, y ≤ r y) := by
  classical
  have key : ∀ {X : Type _} [PartialOrder X] {S : Set X} {x : X}, IsDownBeatPoint S x →
      ∃ r : X → X, MonotoneOn r S ∧ MapsTo r S (S \ {x}) ∧ (∀ y ∈ S \ {x}, r y = y) ∧
        ∀ y ∈ S, r y ≤ y := by
    rintro X _ S x ⟨hx, a, ⟨haS, hax⟩, ha⟩
    refine ⟨fun y => if y = x then a else y, fun y hy z hz hyz => ?_, fun y hy => ?_,
      fun y hy => ite_eq_right hy.2, fun y hy => ?_⟩
    · by_cases h1 : y = x <;> by_cases h2 : z = x <;> simp only [h1, h2, ite_true, ite_false]
      · exact le_rfl
      · exact hax.le.trans (h1 ▸ hyz)
      · exact ha ⟨hy, lt_of_le_of_ne (h2 ▸ hyz) h1⟩
      · exact hyz
    · by_cases h1 : y = x <;> simp only [h1, ite_true, ite_false]
      · exact ⟨haS, hax.ne⟩
      · exact ⟨hy, h1⟩
    · by_cases h1 : y = x <;> simp only [h1, ite_true, ite_false]
      · exact hax.le
      · exact le_rfl
  rcases h with h | h
  · obtain ⟨r, h1, h2, h3, h4⟩ := key h
    exact ⟨r, h1, h2, h3, Or.inl h4⟩
  · obtain ⟨r, h1, h2, h3, h4⟩ := key (isDownBeatPoint_ofDual_preimage.2 h)
    exact ⟨r, fun y hy z hz hyz => h1 hz hy hyz, h2, h3, Or.inr h4⟩

namespace StrongCollapsesTo

@[refl]
theorem refl (S : Set X) : StrongCollapsesTo S S := Relation.ReflTransGen.refl

@[trans]
theorem trans (h : StrongCollapsesTo S T) (h' : StrongCollapsesTo T U) : StrongCollapsesTo S U :=
  Relation.ReflTransGen.trans h h'

theorem single (h : IsBeatPoint S x) : StrongCollapsesTo S (S \ {x}) :=
  Relation.ReflTransGen.single ⟨x, h, rfl⟩

theorem subset (h : StrongCollapsesTo S T) : T ⊆ S := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ hstep ih =>
    obtain ⟨x, -, rfl⟩ := hstep
    exact sdiff_subset.trans ih

/-- A strong collapse of a nonempty set is nonempty. -/
theorem nonempty (h : StrongCollapsesTo S T) (hS : S.Nonempty) : T.Nonempty := by
  induction h with
  | refl => exact hS
  | tail _ hstep ih =>
    obtain ⟨x, hx, rfl⟩ := hstep
    obtain ⟨r, -, hr, -⟩ := hx.exists_retraction
    exact ⟨_, hr ih.some_mem⟩

/-- An embedding of orders carries strong collapses to strong collapses. -/
theorem image (h : StrongCollapsesTo S T) (e : X ↪o Y) :
    StrongCollapsesTo (e '' S) (e '' T) := by
  induction h with
  | refl => exact refl _
  | tail _ hstep ih =>
    obtain ⟨x, hx, rfl⟩ := hstep
    rw [image_sdiff e.injective, image_singleton]
    exact ih.trans (single ((isBeatPoint_image e).2 hx))

/-- A strong collapse of the poset `S` gives a strong collapse of the subset `S`. -/
theorem of_univ_subtype {T : Set S} (h : StrongCollapsesTo (univ : Set S) T) :
    StrongCollapsesTo S (Subtype.val '' T) := by
  have := h.image (OrderEmbedding.subtype (· ∈ S))
  simpa using this

end StrongCollapsesTo

end Order

/-! ### Strong deformation retracts -/

section Deform

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [Topology.IsLowerSet X]
  {S T A : Set X} {x : X}

/-- A retraction `r` of a space `S` onto a subset `T` that is homotopic to the identity relative to
`T` gives a strong deformation retraction. -/
theorem deformsOnto_of_homotopicRel {X : Type*} [TopologicalSpace X] {S T : Set X} (hTS : T ⊆ S)
    (r : C(S, S)) (hr : ∀ z, (r z : X) ∈ T)
    (h : (ContinuousMap.id S).HomotopicRel r (Subtype.val ⁻¹' T)) : DeformsOnto S T := by
  obtain ⟨H⟩ := h
  exact ⟨hTS, H.toContinuousMap, H.apply_zero, fun z => by
    rw [show H.toContinuousMap (1, z) = r z from H.apply_one z]
    exact hr z, fun t z hz => H.eq_fst t hz⟩

/-- **Removing a beat point is a strong deformation retraction** (Stong). -/
theorem IsBeatPoint.deformsOnto (h : IsBeatPoint S x) : DeformsOnto S (S \ {x}) := by
  obtain ⟨r, hmono, hmaps, hfix, hle⟩ := h.exists_retraction
  let r' : C(S, S) := ⟨fun z => ⟨r z, (hmaps z.2).1⟩, IsLowerSet.monotone_iff_continuous.1
    fun a b hab => hmono a.2 b.2 hab⟩
  refine deformsOnto_of_homotopicRel sdiff_subset r' (fun z => hmaps z.2) ?_
  have hS : ∀ z ∈ (Subtype.val ⁻¹' (S \ {x}) : Set S), r' z = ContinuousMap.id S z :=
    fun z hz => Subtype.ext (hfix z hz)
  rcases hle with hle | hle
  · exact (homotopicRel_of_le (f := r') (fun z => hle z z.2) hS).symm
  · exact homotopicRel_of_le (g := r') (fun z => hle z z.2) fun z hz => (hS z hz).symm

/-- A strong collapse is a strong deformation retraction. -/
theorem StrongCollapsesTo.deformsOnto (h : StrongCollapsesTo S T) : DeformsOnto S T := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih =>
    obtain ⟨x, hx, rfl⟩ := hstep
    exact ih.trans hx.deformsOnto

/-- A strong collapse does not change the homotopy type. -/
theorem StrongCollapsesTo.nonempty_homotopyEquiv (h : StrongCollapsesTo S T) :
    Nonempty (S ≃ₕ T) := h.deformsOnto.nonempty_homotopyEquiv

/-- **Stong's theorem, relative form** (arXiv:0907.2954, Proposition 4.7). Let `X` be a finite `T₀`
space all of whose beat points lie in `A`. A map `f : X → X` that is homotopic to the identity
relative to `A` is the identity. -/
theorem eq_id_of_homotopicRel [Finite X] (hA : ∀ x, IsBeatPoint (univ : Set X) x → x ∈ A)
    {f : C(X, X)} (h : (ContinuousMap.id X).HomotopicRel f A) : f = ContinuousMap.id X := by
  have hstep : ∀ g : C(X, X), ((∀ x, x ≤ g x) ∨ ∀ x, g x ≤ x) → (∀ x ∈ A, g x = x) →
      g = ContinuousMap.id X := by
    intro g hle hfix
    have hmono := IsLowerSet.monotone_iff_continuous.2 g.continuous
    refine ContinuousMap.ext fun x => ?_
    rcases hle with hle | hle
    · induction x using WellFoundedGT.induction with
      | ind x ih =>
        by_contra hne
        have hlt : x < g x := lt_of_le_of_ne (hle x) fun e => hne e.symm
        refine hne (hfix x (hA x (Or.inr ⟨mem_univ x, g x, ⟨mem_univ _, hlt⟩, fun y hy => ?_⟩)))
        exact (hmono hy.2.le).trans (ih y hy.2).le
    · induction x using WellFoundedLT.induction with
      | ind x ih =>
        by_contra hne
        have hlt : g x < x := lt_of_le_of_ne (hle x) hne
        refine hne (hfix x (hA x (Or.inl ⟨mem_univ x, g x, ⟨mem_univ _, hlt⟩, fun y hy => ?_⟩)))
        exact (ih y hy.2).ge.trans (hmono hy.2.le)
  have hf := fenceRel_of_homotopicRel h
  clear h
  induction hf with
  | refl => rfl
  | tail _ hstep' ih =>
    subst ih
    exact hstep _ hstep'.1 fun x hx => (hstep'.2 x hx).symm

/-- **Stong's theorem** (arXiv:0907.2954, Theorem 4.4). Let `X` be a finite `T₀` space without beat
points. A map `f : X → X` that is homotopic to the identity is the identity. -/
theorem eq_id_of_homotopic [Finite X] (hX : ∀ x : X, ¬ IsBeatPoint univ x) {f : C(X, X)}
    (h : f.Homotopic (ContinuousMap.id X)) : f = ContinuousMap.id X :=
  eq_id_of_homotopicRel (A := ∅) (fun x hx => (hX x hx).elim)
    (homotopicRel_iff_fenceRel.2 (fenceRel_empty_iff.2 (homotopic_iff_fence.1 h.symm)))

/-- A finite `T₀` space has no beat points if and only if the identity is the only map homotopic to
the identity. -/
theorem forall_not_isBeatPoint_iff [Finite X] : (∀ x : X, ¬ IsBeatPoint univ x) ↔
    ∀ f : C(X, X), f.Homotopic (ContinuousMap.id X) → f = ContinuousMap.id X := by
  refine ⟨fun hX f => eq_id_of_homotopic hX, fun h x hx => ?_⟩
  obtain ⟨r, hmono, hmaps, -, hle⟩ := hx.exists_retraction
  let r' : C(X, X) := ⟨r, IsLowerSet.monotone_iff_continuous.1
    fun a b hab => hmono (mem_univ a) (mem_univ b) hab⟩
  have hr : r' = ContinuousMap.id X := h r' <| hle.elim
    (fun hle => homotopic_of_le fun y => hle y (mem_univ y))
    fun hle => (homotopic_of_le fun y => hle y (mem_univ y)).symm
  exact (hmaps (mem_univ x)).2 (DFunLike.congr_fun hr x)

/-- **Homotopy equivalences between finite spaces without beat points are homeomorphisms**
(Stong). -/
theorem exists_homeomorph_of_homotopyEquiv [Finite X] {Y : Type*} [PartialOrder Y]
    [TopologicalSpace Y] [Topology.IsLowerSet Y] [Finite Y] (hX : ∀ x : X, ¬ IsBeatPoint univ x)
    (hY : ∀ y : Y, ¬ IsBeatPoint univ y) (e : X ≃ₕ Y) : ∃ h : X ≃ₜ Y, ⇑h = e.toFun := by
  have h1 := eq_id_of_homotopic hX e.left_inv
  have h2 := eq_id_of_homotopic hY e.right_inv
  exact ⟨⟨⟨e.toFun, e.invFun, DFunLike.congr_fun h1, DFunLike.congr_fun h2⟩,
    e.toFun.continuous, e.invFun.continuous⟩, rfl⟩

end Deform

/-! ### Cores -/

section Core

/-- `T` is a *core* of `S`: `S` strongly collapses to `T`, and `T` has no beat points. -/
structure IsCore {X : Type*} [PartialOrder X] (S T : Set X) : Prop where
  strongCollapsesTo : StrongCollapsesTo S T
  not_isBeatPoint : ∀ x, ¬ IsBeatPoint T x

/-- A finite set strongly collapses to a set whose beat points lie in a given subset `A`. -/
theorem exists_strongCollapsesTo_forall_isBeatPoint_mem {X : Type*} [PartialOrder X] {S A : Set X}
    (hS : S.Finite) (hA : A ⊆ S) :
    ∃ T, A ⊆ T ∧ StrongCollapsesTo S T ∧ ∀ x, IsBeatPoint T x → x ∈ A := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases h : ∀ x, IsBeatPoint S x → x ∈ A
    · exact ⟨S, hA, .refl S, h⟩
    · push Not at h
      obtain ⟨x, hx, hxA⟩ := h
      obtain ⟨T, hAT, hT, hT'⟩ := ih _ (hn ▸ ncard_sdiff_singleton_lt_of_mem hx.mem hS)
        (hS.subset sdiff_subset)
        (fun a ha => ⟨hA ha, fun e => hxA (by rwa [← mem_singleton_iff.1 e])⟩) rfl
      exact ⟨T, hAT, (StrongCollapsesTo.single hx).trans hT, hT'⟩

/-- **Every finite `T₀` space has a core.** -/
theorem exists_isCore {X : Type*} [PartialOrder X] {S : Set X} (hS : S.Finite) :
    ∃ T, IsCore S T := by
  obtain ⟨T, -, h, h'⟩ := exists_strongCollapsesTo_forall_isBeatPoint_mem hS (empty_subset S)
  exact ⟨T, h, fun x hx => h' x hx⟩

variable {X Y : Type*} [PartialOrder X] [TopologicalSpace X] [Topology.IsLowerSet X]
  [PartialOrder Y] [TopologicalSpace Y] [Topology.IsLowerSet Y] {S A : Set X} {T B : Set Y}

/-- **Finite spaces are homotopy equivalent if and only if their cores are homeomorphic** (Stong),
for subsets `S` and `T` of posets with cores `A` and `B`. -/
theorem nonempty_homotopyEquiv_iff_homeomorph_core (hS : S.Finite) (hT : T.Finite)
    (hA : IsCore S A) (hB : IsCore T B) : Nonempty (S ≃ₕ T) ↔ Nonempty (A ≃ₜ B) := by
  obtain ⟨a⟩ := hA.strongCollapsesTo.nonempty_homotopyEquiv
  obtain ⟨b⟩ := hB.strongCollapsesTo.nonempty_homotopyEquiv
  have : Finite A := hS.subset hA.strongCollapsesTo.subset
  have : Finite B := hT.subset hB.strongCollapsesTo.subset
  constructor
  · rintro ⟨e⟩
    obtain ⟨h, -⟩ := exists_homeomorph_of_homotopyEquiv (X := A) (Y := B)
      (fun x hx => hA.not_isBeatPoint x (isBeatPoint_subtype.1 hx))
      (fun x hx => hB.not_isBeatPoint x (isBeatPoint_subtype.1 hx)) ((a.symm.trans e).trans b)
    exact ⟨h⟩
  · rintro ⟨h⟩
    exact ⟨(a.trans h.toHomotopyEquiv).trans b.symm⟩

/-- **Finite spaces are homotopy equivalent if and only if their cores are isomorphic** as partially
ordered sets (Stong). -/
theorem nonempty_homotopyEquiv_iff_orderIso_core [Finite X] [Finite Y] (hA : IsCore univ A)
    (hB : IsCore univ B) : Nonempty (X ≃ₕ Y) ↔ Nonempty (A ≃o B) := by
  rw [← nonempty_homeomorph_iff_orderIso,
    ← nonempty_homotopyEquiv_iff_homeomorph_core (toFinite _) (toFinite _) hA hB]
  exact ⟨fun ⟨e⟩ => ⟨((Homeomorph.Set.univ X).toHomotopyEquiv.trans e).trans
      (Homeomorph.Set.univ Y).symm.toHomotopyEquiv⟩,
    fun ⟨e⟩ => ⟨((Homeomorph.Set.univ X).symm.toHomotopyEquiv.trans e).trans
      (Homeomorph.Set.univ Y).toHomotopyEquiv⟩⟩

/-- The core of a finite set is unique up to isomorphism. -/
theorem IsCore.nonempty_orderIso {X : Type*} [PartialOrder X] {S A B : Set X} (hS : S.Finite)
    (hA : IsCore S A) (hB : IsCore S B) : Nonempty (A ≃o B) := by
  let _ : TopologicalSpace X := Topology.lowerSet X
  have : Topology.IsLowerSet X := ⟨rfl⟩
  exact nonempty_homeomorph_iff_orderIso.1
    ((nonempty_homotopyEquiv_iff_homeomorph_core hS hS hA hB).1 ⟨.refl _⟩)

/-- **Strong deformation retracts of finite spaces are strong collapses** (arXiv:0907.2954,
Corollary 4.9). -/
theorem deformsOnto_iff_strongCollapsesTo (hS : S.Finite) :
    DeformsOnto S A ↔ StrongCollapsesTo S A := by
  refine ⟨fun h => ?_, StrongCollapsesTo.deformsOnto⟩
  obtain ⟨T, hAT, hT, hTA⟩ := exists_strongCollapsesTo_forall_isBeatPoint_mem hS h.subset
  suffices T = A from this ▸ hT
  refine Subset.antisymm (fun x hx => ?_) hAT
  have : Finite T := hS.subset hT.subset
  obtain ⟨r, hr, ⟨H⟩⟩ := h.exists_retraction
  obtain ⟨s, hs, -⟩ := hT.deformsOnto.exists_retraction
  let i : C(T, S) := ContinuousMap.inclusion hT.subset
  let f : C(T, T) := s.comp ((ContinuousMap.inclusion h.subset).comp (r.comp i))
  have hf : ∀ z, (f z : X) ∈ A := fun z => by
    have hz : ((ContinuousMap.inclusion h.subset (r (i z)) : S) : X) ∈ A := (r (i z)).2
    change (s (ContinuousMap.inclusion h.subset (r (i z))) : X) ∈ A
    rw [hs _ (hAT hz)]
    exact hz
  have hhom : (ContinuousMap.id T).HomotopicRel f (Subtype.val ⁻¹' A) := by
    refine ⟨⟨⟨⟨fun p => s (H (p.1, i p.2)), by fun_prop⟩, fun z => ?_, fun z => ?_⟩, ?_⟩⟩
    · exact Subtype.ext (by
        change (s (H (0, i z)) : X) = z
        rw [H.apply_zero]
        exact hs _ z.2)
    · change s (H (1, i z)) = f z
      rw [H.apply_one]
      rfl
    · intro t z hz
      refine Subtype.ext ?_
      change (s (H (t, i z)) : X) = z
      rw [H.eq_fst t (show i z ∈ Subtype.val ⁻¹' A from hz)]
      exact hs _ z.2
  have hid := eq_id_of_homotopicRel (X := T) (fun z hz => hTA z (isBeatPoint_subtype.1 hz)) hhom
  have := hf ⟨x, hx⟩
  rwa [hid] at this

/-- **A finite space is contractible if and only if it strongly collapses to a point.** -/
theorem contractibleSpace_iff_strongCollapsesTo_point (hS : S.Finite) :
    ContractibleSpace S ↔ ∃ x, StrongCollapsesTo S {x} := by
  constructor
  · intro hc
    obtain ⟨T, hT⟩ := exists_isCore hS
    have : Finite T := hS.subset hT.strongCollapsesTo.subset
    obtain ⟨e⟩ := hT.strongCollapsesTo.nonempty_homotopyEquiv
    obtain ⟨u⟩ := hc.hequiv_unit
    have hU : Topology.IsLowerSet Unit := ⟨Subsingleton.elim _ _⟩
    obtain ⟨h, -⟩ := exists_homeomorph_of_homotopyEquiv (X := T) (Y := Unit)
      (fun x hx => hT.not_isBeatPoint x (isBeatPoint_subtype.1 hx))
      (fun y hy => by
        obtain ⟨r, -, hr, -⟩ := hy.exists_retraction
        exact (hr (mem_univ y)).2 rfl) (e.symm.trans u)
    refine ⟨h.symm (), ?_⟩
    convert hT.strongCollapsesTo using 1
    refine Subset.antisymm (singleton_subset_iff.2 (h.symm ()).2) fun x hx => ?_
    exact congrArg Subtype.val (h.symm_apply_apply ⟨x, hx⟩).symm
  · rintro ⟨x, h⟩
    obtain ⟨e⟩ := h.nonempty_homotopyEquiv
    exact e.contractibleSpace

/-- A contractible finite space with more than one point has a beat point. -/
theorem exists_isBeatPoint_of_contractibleSpace (hS : S.Finite) (hc : ContractibleSpace S)
    (hn : S.Nontrivial) : ∃ x, IsBeatPoint S x := by
  obtain ⟨x, h⟩ := (contractibleSpace_iff_strongCollapsesTo_point hS).1 hc
  rcases Relation.ReflTransGen.cases_head h with h | ⟨_, ⟨y, hy, -⟩, -⟩
  · exact (hn.not_subset_singleton (x := x) h.subset).elim
  · exact ⟨y, hy⟩

/-- A finite space without beat points has the smallest number of points among the finite `T₀`
spaces of its homotopy type. -/
theorem natCard_le_of_homotopyEquiv [Finite X] [Finite Y] (hX : ∀ x : X, ¬ IsBeatPoint univ x)
    (e : X ≃ₕ Y) : Nat.card X ≤ Nat.card Y := by
  obtain ⟨B, hB⟩ := exists_isCore (toFinite (univ : Set Y))
  obtain ⟨h⟩ := (nonempty_homotopyEquiv_iff_orderIso_core ⟨.refl _, hX⟩ hB).1 ⟨e⟩
  rw [← Nat.card_univ (α := X), Nat.card_congr h.toEquiv]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

end Core

end TopComb.FiniteSpaces
