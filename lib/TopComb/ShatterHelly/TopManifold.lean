module

public import TopComb.ShatterHelly.Main
public import TopComb.ShatterHelly.TopClopen
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Fractional Helly theorems for subsets of manifolds

Let `X` be a manifold of dimension `d ≥ 1`, possibly with boundary, noncompact or disconnected, and
let `A` be a finite family of arbitrary subsets of `X`. The components of `X` that are compact and
have no boundary lead to an additional term in the bound for the number `f_d` of the intersecting
`(d + 1)`-element subfamilies:

`f_d ≤ ∑_{r=1}^d t.choose r * B_{r-1}(d+1-r) + ∑_C t * (n_C - 1).choose d`,

where the last sum is over these components `C` as far as they meet a member of the family, and
`n_C` is the number of the members that meet `C`. For the proof one point is removed from each of
these components. This leaves a `d`-thin space. A member that contains the point of a component is
replaced by its part outside of this component.

## Main results

* `TopComb.ShatterHelly.finite_closedMeeting`: only finitely many components occur in the last sum.
* `TopComb.ShatterHelly.intersectingCount_le_of_manifold`: the bound for `f_d`.
* `TopComb.ShatterHelly.fractional_helly_of_manifold`: the fractional Helly theorem for subsets of
  manifolds, with the constant `(4 e)^(d+1)`.
* `TopComb.ShatterHelly.intersectingCount_le_of_chartedSpace` and
  `TopComb.ShatterHelly.fractional_helly_of_chartedSpace`: the versions for manifolds that are
  modelled on a normed space.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module TopologicalSpace Set
open TopComb

universe u

namespace TopComb.ShatterHelly

variable {X : Type u} [TopologicalSpace X] {n k : ℕ}

section Components

variable (X k) in
/-- The connected components of a manifold of dimension `k + 1` that are compact and contain no
boundary point. -/
def closedComponents : Set (Set X) :=
  {C | (∃ x, connectedComponent x = C) ∧ IsCompact C ∧ C ∩ manifoldBoundary X k = ∅}

variable (k) in
/-- The components that are compact, have no boundary, and meet a member of the family. -/
def closedMeeting (A : Fin n → Set X) : Set (Set X) :=
  {C ∈ closedComponents X k | ∃ i, (A i ∩ C).Nonempty}

open Classical in
/-- The indices of the members of the family that meet the set `C`. -/
def meeting (A : Fin n → Set X) (C : Set X) : Finset (Fin n) :=
  Finset.univ.filter fun i => (A i ∩ C).Nonempty

omit [TopologicalSpace X] in
theorem mem_meeting {A : Fin n → Set X} {C : Set X} {i : Fin n} :
    i ∈ meeting A C ↔ (A i ∩ C).Nonempty := by
  simp [meeting]

/-- The path components of a space are finite in number if `H_0` has finite dimension. -/
theorem finite_zerothHomotopy (K : Type u) [Field K] (Y : Type u) [TopologicalSpace Y]
    [Module.Finite K (fieldHomology K Y 0)] : Finite (ZerothHomotopy Y) := by
  classical
  let e := (TopCat.singularHomology₀Iso (TopCat.of Y) (ModuleCat.of K K) ≪≫
    ModuleCat.coprodIsoDirectSum _).toLinearEquiv ≪≫ₗ (finsuppLEquivDirectSum K K _).symm
  have : Module.Finite K (ZerothHomotopy (TopCat.of Y) →₀ K) := Module.Finite.equiv e
  exact Module.Finite.finite_basis (Finsupp.basisSingleOne (R := K))

/-- **The components that meet a set.** Their number is finite and at most the number `b_0` of the
set, if this number is finite. -/
theorem components_meeting (K : Type u) [Field K] (B : Set X)
    [Module.Finite K (fieldHomology K B 0)] :
    {C : Set X | (∃ x, connectedComponent x = C) ∧ (B ∩ C).Nonempty}.Finite ∧
      {C : Set X | (∃ x, connectedComponent x = C) ∧ (B ∩ C).Nonempty}.ncard ≤ betti K B 0 := by
  have hf := finite_zerothHomotopy K B
  let f : ZerothHomotopy B → Set X := Quotient.lift (fun b => connectedComponent b.1) fun a b h =>
    connectedComponent_eq (((pathComponent_subset_component a.1)
      (h.map (f := Subtype.val) continuous_subtype_val)))
  have hr : {C : Set X | (∃ x, connectedComponent x = C) ∧ (B ∩ C).Nonempty} ⊆ range f := by
    rintro _ ⟨⟨x, rfl⟩, b, hb, hbx⟩
    exact ⟨Quotient.mk _ ⟨b, hb⟩, (connectedComponent_eq hbx).symm⟩
  refine ⟨(finite_range f).subset hr, (ncard_le_ncard hr (finite_range f)).trans ?_⟩
  have h1 : betti K B 0 = Nat.card (ZerothHomotopy B) :=
    (TauCeti.bettiNumber_def K B 0).symm.trans (TauCeti.bettiNumber_zero K B)
  rw [h1, ← image_univ, ← ncard_univ]
  exact ncard_image_le

/-- **Finitely many components occur.** -/
theorem finite_closedMeeting (F : Type u) [Field F] (A : Fin n → Set X) {d : ℕ} (hd : 1 ≤ d)
    (hA : FiniteLowBetti F A d) : (closedMeeting k A).Finite := by
  have h : closedMeeting k A ⊆
      ⋃ i, {C : Set X | (∃ x, connectedComponent x = C) ∧ (A i ∩ C).Nonempty} := by
    rintro C ⟨hC, i, hi⟩
    exact mem_iUnion.2 ⟨i, hC.1, hi⟩
  refine (finite_iUnion fun i => ?_).subset h
  have h1 : ∀ B : Set X, B = inter A {i} → Module.Finite F (fieldHomology F B 0) := by
    rintro _ rfl
    exact hA {i} (Finset.singleton_nonempty i) 0 (by simpa using hd)
  have := h1 (A i) (by simp [inter])
  exact (components_meeting F (A i)).1

/-- A set that contains with each point the component of the point is open and closed. -/
theorem isClopen_of_connectedComponent [LocallyConnectedSpace X] {Z : Set X}
    (h : ∀ x y, connectedComponent x = connectedComponent y → x ∈ Z → y ∈ Z) : IsClopen Z := by
  have h1 : ∀ W : Set X, (∀ x y, connectedComponent x = connectedComponent y → x ∈ W → y ∈ W) →
      IsOpen W := fun W hW => isOpen_iff_forall_mem_open.2 fun x hx =>
    ⟨connectedComponent x, fun y hy => hW x y (connectedComponent_eq hy) hx,
      isOpen_connectedComponent, mem_connectedComponent⟩
  exact ⟨isOpen_compl_iff.1 (h1 _ fun x y hxy hx hy => hx (h y x hxy.symm hy)), h1 Z h⟩

end Components

section Punctured

variable (p : Set X → X)

variable (k) in
/-- The chosen points of the compact components without boundary. -/
def chosenPoints : Set X := p '' closedComponents X k

variable (k) in
/-- The members of the family with the components removed whose chosen points they contain. -/
def puncture (A : Fin n → Set X) (i : Fin n) : Set X :=
  {x ∈ A i | connectedComponent x ∈ closedComponents X k → p (connectedComponent x) ∉ A i}

variable {p}

theorem connectedComponent_of_mem {C : Set X} (hC : ∃ x, connectedComponent x = C) {y : X}
    (hy : y ∈ C) : connectedComponent y = C := by
  obtain ⟨x, rfl⟩ := hC
  exact (connectedComponent_eq hy).symm

theorem isClosed_chosenPoints [T1Space X] [LocallyConnectedSpace X]
    (hp : ∀ C ∈ closedComponents X k, p C ∈ C) : IsClosed (chosenPoints k p) := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_)
  have h : (chosenPoints k p ∩ connectedComponent x).Subsingleton := by
    have h1 : ∀ y ∈ chosenPoints k p ∩ connectedComponent x, y = p (connectedComponent x) := by
      rintro _ ⟨⟨C, hC, rfl⟩, hy⟩
      rw [(connectedComponent_eq hy).trans (connectedComponent_of_mem hC.1 (hp C hC))]
    exact fun y hy z hz => (h1 y hy).trans (h1 z hz).symm
  refine ⟨connectedComponent x \ (chosenPoints k p ∩ connectedComponent x),
    fun y hy hy' => hy.2 ⟨hy', hy.1⟩, isOpen_connectedComponent.sdiff h.finite.isClosed,
    mem_connectedComponent, fun h' => hx h'.1⟩

theorem puncture_subset (hp : ∀ C ∈ closedComponents X k, p C ∈ C) (A : Fin n → Set X)
    (i : Fin n) : puncture k p A i ⊆ (chosenPoints k p)ᶜ := by
  rintro _ ⟨hx, hx'⟩ ⟨C, hC, rfl⟩
  rw [connectedComponent_of_mem hC.1 (hp C hC)] at hx'
  exact hx' hC hx

theorem isClopen_puncture [LocallyConnectedSpace X] (A : Fin n → Set X) (S : Finset (Fin n)) :
    IsClopen (Subtype.val ⁻¹' inter (puncture k p A) S : Set (inter A S)) := by
  let Z : Set X := {x | ∀ i ∈ S, connectedComponent x ∈ closedComponents X k →
    p (connectedComponent x) ∉ A i}
  have hZ : IsClopen Z := isClopen_of_connectedComponent fun x y hxy hx i hi => by
    rw [← hxy]
    exact hx i hi
  convert hZ.preimage (continuous_subtype_val (p := (· ∈ inter A S))) using 1
  ext x
  have hx := mem_inter.1 x.2
  simp only [mem_preimage, mem_inter]
  exact ⟨fun h i hi => (h i hi).2, fun h i hi => ⟨hx i hi, h i hi⟩⟩

theorem inter_puncture_subset (A : Fin n → Set X) (S : Finset (Fin n)) :
    inter (puncture k p A) S ⊆ inter A S :=
  fun _ hx => mem_inter.2 fun i hi => (mem_inter.1 hx i hi).1

variable (k p) in
/-- The changed family as a family of subsets of the complement of the chosen points. -/
def punctured (A : Fin n → Set X) (i : Fin n) : Set ↥(chosenPoints k p)ᶜ :=
  Subtype.val ⁻¹' puncture k p A i

theorem image_inter_punctured (hp : ∀ C ∈ closedComponents X k, p C ∈ C) (A : Fin n → Set X)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    Subtype.val '' inter (punctured k p A) S = inter (puncture k p A) S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mem_inter.2 fun i hi => mem_inter.1 hy i hi
  · intro hx
    obtain ⟨i, hi⟩ := hS
    exact ⟨⟨x, puncture_subset hp A i (mem_inter.1 hx i hi)⟩,
      mem_inter.2 fun i hi => mem_inter.1 hx i hi, rfl⟩

/-- The changed family has no larger Betti numbers. -/
theorem betti_punctured_le (F : Type u) [Field F] [LocallyConnectedSpace X]
    (hp : ∀ C ∈ closedComponents X k, p C ∈ C) (A : Fin n → Set X) {S : Finset (Fin n)}
    (hS : S.Nonempty) (q : ℕ) [Module.Finite F (fieldHomology F (inter A S) q)] :
    Module.Finite F (fieldHomology F (inter (punctured k p A) S) q) ∧
      bettiInter F (punctured k p A) S q ≤ bettiInter F A S q := by
  have h1 := finite_of_isClopen_preimage F (inter_puncture_subset (p := p) A S)
    (isClopen_puncture (k := k) A S) q
  have h2 := betti_le_of_isClopen_preimage F (inter_puncture_subset (p := p) A S)
    (isClopen_puncture (k := k) A S) q
  have h3 : ∀ B : Set X, B = inter (puncture k p A) S →
      Module.Finite F (fieldHomology F B q) ∧ betti F B q ≤ bettiInter F A S q := by
    rintro _ rfl
    exact ⟨h1, h2⟩
  obtain ⟨h4, h5⟩ := h3 _ (image_inter_punctured hp A hS)
  let e := (fieldHomologyIsoOfHomeomorph (K := F) (Topology.IsEmbedding.subtypeVal.homeomorphImage
    (inter (punctured k p A) S)) q).toLinearEquiv
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans_le h5⟩

theorem inter_nonempty_of_punctured {A : Fin n → Set X} {S : Finset (Fin n)}
    (h : (inter (punctured k p A) S).Nonempty) : (inter A S).Nonempty := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x.1, mem_inter.2 fun i hi => (mem_inter.1 hx i hi).1⟩

theorem maxIntersecting_punctured_le (A : Fin n → Set X) :
    maxIntersecting (punctured k p A) ≤ maxIntersecting A :=
  Finset.sup_le fun _ hS =>
    card_le_maxIntersecting (inter_nonempty_of_punctured (mem_intersectingSets.1 hS).2)

/-- The number of the intersecting subfamilies that do not intersect after the change. -/
theorem intersectingCount_le_punctured (hp : ∀ C ∈ closedComponents X k, p C ∈ C)
    (A : Fin n → Set X) (d : ℕ) (hf : (closedMeeting k A).Finite) :
    intersectingCount A d ≤ intersectingCount (punctured k p A) d +
      ∑ᶠ C ∈ closedMeeting k A, maxIntersecting A * ((meeting A C).card - 1).choose d := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  let T : Set X → Finset (Fin n) := fun C => Finset.univ.filter fun i => p C ∈ A i
  let R : Finset (Finset (Fin n)) := hf.toFinset.biUnion fun C => (T C).biUnion fun i =>
    (Finset.powersetCard d ((meeting A C).erase i)).image (insert i)
  have hT : ∀ C, (T C).card ≤ maxIntersecting A := fun C =>
    card_le_maxIntersecting ⟨p C, mem_inter.2 fun i hi => (Finset.mem_filter.1 hi).2⟩
  have hR : R.card ≤ ∑ C ∈ hf.toFinset,
      maxIntersecting A * ((meeting A C).card - 1).choose d := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun C hC => ?_)
    have hC' := (hf.mem_toFinset.1 hC).1
    refine (Finset.card_biUnion_le_card_mul _ _ (((meeting A C).card - 1).choose d)
      fun i hi => ?_).trans (Nat.mul_le_mul_right _ (hT C))
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem]
    exact mem_meeting.2 ⟨p C, (Finset.mem_filter.1 hi).2, hp C hC'⟩
  refine le_trans ?_ (Nat.add_le_add_left hR _)
  refine (Finset.card_le_card (t := (Finset.univ.filter fun S : Finset (Fin n) =>
    S.card = d + 1 ∧ (inter (punctured k p A) S).Nonempty) ∪ R) fun S hS => ?_).trans
    (Finset.card_union_le _ _)
  obtain ⟨hc, x, hx⟩ := (Finset.mem_filter.1 hS).2
  by_cases hS' : (inter (punctured k p A) S).Nonempty
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, hS'⟩)
  refine Finset.mem_union_right _ ?_
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have h1 : x ∉ inter (puncture k p A) S := fun h => hS' (by
    rw [← image_inter_punctured hp A hne] at h
    exact h.imp fun _ h => h.1)
  rw [mem_inter] at h1
  push Not at h1
  obtain ⟨i, hi, hi'⟩ := h1
  have h2 : connectedComponent x ∈ closedComponents X k ∧ p (connectedComponent x) ∈ A i := by
    by_contra h
    exact hi' ⟨mem_inter.1 hx i hi, fun h3 h4 => h ⟨h3, h4⟩⟩
  refine Finset.mem_biUnion.2 ⟨connectedComponent x, hf.mem_toFinset.2
    ⟨h2.1, i, x, mem_inter.1 hx i hi, mem_connectedComponent⟩, Finset.mem_biUnion.2
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.2⟩, Finset.mem_image.2
      ⟨S.erase i, Finset.mem_powersetCard.2 ⟨fun j hj => ?_, ?_⟩, Finset.insert_erase hi⟩⟩⟩
  · obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
    exact Finset.mem_erase.2 ⟨hji, mem_meeting.2 ⟨x, mem_inter.1 hx j hj, mem_connectedComponent⟩⟩
  · rw [Finset.card_erase_of_mem hi, hc]
    rfl

end Punctured

section Main

variable (F : Type u) [Field F]

/-- The weighted sums depend monotonically on the Betti numbers that occur in them. -/
theorem weightedSum_mono {b b' : Finset (Fin n) → ℕ → ℕ} {q m : ℕ}
    (h : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ m → b S q ≤ b' S q) :
    weightedSum b q m ≤ weightedSum b' q m := by
  refine Finset.sum_le_sum fun s hs => Nat.mul_le_mul_left _ (Finset.sum_le_sum fun S hS => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hs
  have h3 := (Finset.mem_powersetCard.1 hS).2
  exact h S (Finset.card_pos.1 (by omega)) (by omega)

/-- The bound for the number of intersecting `(d + 1)`-element subfamilies for metrizable manifolds
of dimension `d = k + 1`, which need not be second countable. -/
theorem intersectingCount_le_of_metrizable_manifold [MetrizableSpace X]
    (hX : IsManifoldWithBoundaryOfDim X k) (A : Fin n → Set X) (hA : FiniteLowBetti F A (k + 1)) :
    intersectingCount A (k + 1) ≤ ∑ r ∈ Finset.Icc 1 (k + 1), (maxIntersecting A).choose r *
        weightedSum (bettiInter F A) (r - 1) (k + 1 + 1 - r) +
      ∑ᶠ C ∈ closedMeeting k A, maxIntersecting A * ((meeting A C).card - 1).choose (k + 1) := by
  classical
  rcases isEmpty_or_nonempty X with h0 | h0
  · refine (Nat.le_zero.2 ?_).trans (Nat.zero_le _)
    exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun S _ hS =>
      hS.2.elim fun x _ => h0.elim x)
  have : LocallyConnectedSpace X :=
    let := hX.chartedSpace
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (k + 1)) X
  have hex : ∀ C ∈ closedComponents X k, ∃ x, x ∈ C := by
    rintro _ ⟨⟨x, rfl⟩, -⟩
    exact ⟨x, mem_connectedComponent⟩
  obtain ⟨p, hp⟩ : ∃ p : Set X → X, ∀ C ∈ closedComponents X k, p C ∈ C := by
    choose! p hp using hex
    exact ⟨p, hp⟩
  have hthin : IsThin F (k + 1) ↥(chosenPoints k p)ᶜ :=
    isThin_compl_of_manifoldWithBoundary F hX (isClosed_chosenPoints hp) fun x hx hx' =>
      have hC : connectedComponent x ∈ closedComponents X k := ⟨⟨x, rfl⟩, hx, hx'⟩
      ⟨p (connectedComponent x), hp _ hC, _, hC, rfl⟩
  refine (intersectingCount_le_punctured hp A (k + 1)
    (finite_closedMeeting F A (by omega) hA)).trans (Nat.add_le_add_right ?_ _)
  have hA' : FiniteLowBetti F (punctured k p A) (k + 1) := fun S hS q hq =>
    have := hA S hS q hq
    (betti_punctured_le F hp A hS q).1
  refine (intersectingCount_le F (by omega) hthin (punctured k p A) hA').trans
    (Finset.sum_le_sum fun r hr => ?_)
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.1 hr
  refine Nat.mul_le_mul (Nat.choose_le_choose _ (maxIntersecting_punctured_le A))
    (weightedSum_mono fun S hS hSr => ?_)
  have := hA S hS (r - 1) (by omega)
  exact (betti_punctured_le F hp A hS (r - 1)).2

/-- The additional term is at most `(d + 1) B t n^d / (d + 1)!`. -/
theorem sum_closedMeeting_le (A : Fin n → Set X) (hA : FiniteLowBetti F A (k + 1)) {B : ℝ}
    (hAB : ∀ i, (bettiInter F A {i} 0 : ℝ) ≤ B) :
    ((∑ᶠ C ∈ closedMeeting k A,
      maxIntersecting A * ((meeting A C).card - 1).choose (k + 1) : ℕ) : ℝ) ≤
      B * (k + 1 + 1 : ℕ) / (k + 1 + 1).factorial * maxIntersecting A * n ^ (k + 1) := by
  classical
  have hf := finite_closedMeeting (k := k) F A (by omega) hA
  have h1 : ∑ C ∈ hf.toFinset, (meeting A C).card =
      ∑ i, (hf.toFinset.filter fun C => (A i ∩ C).Nonempty).card := by
    simp only [meeting, Finset.card_filter]
    exact Finset.sum_comm
  have h2 : ∀ i, ((hf.toFinset.filter fun C => (A i ∩ C).Nonempty).card : ℝ) ≤ B := by
    intro i
    refine le_trans ?_ (hAB i)
    have h3 : ∀ D : Set X, D = inter A {i} → Module.Finite F (fieldHomology F D 0) ∧
        betti F D 0 = bettiInter F A {i} 0 := by
      rintro _ rfl
      exact ⟨hA {i} (Finset.singleton_nonempty i) 0 (by simp), rfl⟩
    obtain ⟨h4, h5⟩ := h3 (A i) (by simp [inter])
    obtain ⟨h6, h7⟩ := components_meeting F (A i)
    rw [← h5, ← ncard_coe_finset]
    refine Nat.cast_le.2 ((ncard_le_ncard (fun C hC => ?_) h6).trans h7)
    obtain ⟨h8, h9⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hC)
    exact ⟨(hf.mem_toFinset.1 h8).1.1, h9⟩
  have h3 : (∑ C ∈ hf.toFinset, ((meeting A C).card : ℝ)) ≤ B * n := by
    rw [← Nat.cast_sum, h1, Nat.cast_sum]
    refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have h4 : ∀ C, (((meeting A C).card - 1).choose (k + 1) : ℝ) ≤
      (meeting A C).card * (n ^ k / (k + 1).factorial) := by
    intro C
    have h5 : (meeting A C).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    refine (Nat.choose_le_pow_div (k + 1) _).trans ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [_root_.pow_succ']
    have h6 : (((meeting A C).card - 1 : ℕ) : ℝ) ≤ (meeting A C).card := by
      exact_mod_cast Nat.sub_le _ _
    have h7 : (((meeting A C).card - 1 : ℕ) : ℝ) ≤ n := h6.trans (by exact_mod_cast h5)
    gcongr
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, Nat.cast_sum]
  calc ∑ C ∈ hf.toFinset, ((maxIntersecting A * ((meeting A C).card - 1).choose (k + 1) : ℕ) : ℝ)
      ≤ ∑ C ∈ hf.toFinset, (meeting A C).card *
          (maxIntersecting A * (n ^ k / (k + 1).factorial) : ℝ) := by
        refine Finset.sum_le_sum fun C _ => ?_
        rw [Nat.cast_mul]
        refine (mul_le_mul_of_nonneg_left (h4 C) (Nat.cast_nonneg _)).trans_eq (by ring)
    _ ≤ B * n * (maxIntersecting A * (n ^ k / (k + 1).factorial)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by
        rw [Nat.factorial_succ (k + 1)]
        have h8 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
        have h9 : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast at h9 ⊢
        field_simp
        ring

/-- A Hausdorff and second countable manifold is metrizable. -/
theorem metrizableSpace_of_manifold [T2Space X] [SecondCountableTopology X]
    (hX : IsManifoldWithBoundaryOfDim X k) : MetrizableSpace X := by
  let := hX.chartedSpace
  have := (modelWithCornersEuclideanHalfSpace (k + 1)).locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (k + 1)) X
  infer_instance

/-- **The counting inequality for subsets of manifolds.** Let `X` be a manifold of dimension
`d = k + 1 ≥ 1`, possibly with boundary, noncompact or disconnected, and let `A` be a finite family
of arbitrary subsets of `X` with finite numbers `b_q(S)` for `|S| + q ≤ d`. Then the number of
intersecting `(d + 1)`-element subfamilies is at most

`∑_{r=1}^d t.choose r B_{r-1}(d+1-r) + ∑_C t (n_C - 1).choose d`,

where the last sum is over the components `C` of `X` that are compact, have no boundary, and meet
some member of the family, and `n_C` is the number of members that meet `C`. The last sum is
finite by `finite_closedMeeting`. -/
theorem intersectingCount_le_of_manifold [T2Space X] [SecondCountableTopology X]
    (hX : IsManifoldWithBoundaryOfDim X k) (A : Fin n → Set X) (hA : FiniteLowBetti F A (k + 1)) :
    intersectingCount A (k + 1) ≤ ∑ r ∈ Finset.Icc 1 (k + 1), (maxIntersecting A).choose r *
        weightedSum (bettiInter F A) (r - 1) (k + 1 + 1 - r) +
      ∑ᶠ C ∈ closedMeeting k A, maxIntersecting A * ((meeting A C).card - 1).choose (k + 1) :=
  have := metrizableSpace_of_manifold hX
  intersectingCount_le_of_metrizable_manifold F hX A hA

/-- **The fractional Helly theorem for subsets of manifolds.** Let `X` be a manifold of dimension
`d = k + 1 ≥ 1`, possibly with boundary, noncompact or disconnected, and let `A` be a family of
`n ≥ d + 1` subsets of `X` with `b_q(S) ≤ B` for all `S ≠ ∅` and `q` with `|S| + q ≤ d`. If at least
`α n.choose (d+1)` of its `(d + 1)`-element subfamilies intersect, then it has an intersecting
subfamily with at least `α n / (B (4 e)^(d+1))` members. -/
theorem fractional_helly_of_manifold [T2Space X] [SecondCountableTopology X]
    (hX : IsManifoldWithBoundaryOfDim X k) (A : Fin n → Set X) (hn : k + 1 + 1 ≤ n)
    (hA : FiniteLowBetti F A (k + 1)) {B α : ℝ} (hB : 1 ≤ B)
    (hAB : ∀ S : Finset (Fin n), S.Nonempty → ∀ q, S.card + q ≤ k + 1 →
      (bettiInter F A S q : ℝ) ≤ B)
    (hα : 0 < α) (h : α * n.choose (k + 1 + 1) ≤ intersectingCount A (k + 1)) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (inter A S).Nonempty ∧
      α / (B * (4 * Real.exp 1) ^ (k + 1 + 1)) * n ≤ S.card := by
  refine exists_intersecting_of_le hα hn h (fractional_of_upper hn (by linarith) (by norm_num)
    hα.le h ?_)
  refine (Nat.cast_le.2 (intersectingCount_le_of_manifold F hX A hA)).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add (sum_le_three_pow (by omega) (maxIntersecting_le A) (by linarith) hAB)
    (sum_closedMeeting_le F A hA fun i =>
      hAB {i} (Finset.singleton_nonempty i) 0 (by simp))).trans ?_
  have h1 : ∀ m : ℕ, (3 : ℝ) ^ m + m ≤ 4 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h2 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [_root_.pow_succ, _root_.pow_succ]
      push_cast
      linarith
  calc B * 3 ^ (k + 1 + 1) / (k + 1 + 1).factorial * maxIntersecting A * n ^ (k + 1) +
        B * (k + 1 + 1 : ℕ) / (k + 1 + 1).factorial * maxIntersecting A * n ^ (k + 1)
      = (3 ^ (k + 1 + 1) + (k + 1 + 1 : ℕ)) *
          (B / (k + 1 + 1).factorial * maxIntersecting A * n ^ (k + 1)) := by ring
    _ ≤ 4 ^ (k + 1 + 1) * (B / (k + 1 + 1).factorial * maxIntersecting A * n ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right (h1 _) (by positivity)
    _ = _ := by ring

end Main

section WithoutBoundary

variable (F : Type u) [Field F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E X]

variable (X) in
/-- For a manifold without boundary the set `closedComponents` consists of the compact
components. -/
theorem closedComponents_of_chartedSpace (hE : finrank ℝ E = k + 1) :
    closedComponents X k = {C | (∃ x, connectedComponent x = C) ∧ IsCompact C} := by
  ext C
  simp [closedComponents, manifoldBoundary_eq_empty_of_normedSpace X hE]

/-- **The counting inequality for subsets of manifolds without boundary.** The last sum is over the
compact components of `X` that meet a member of the family. -/
theorem intersectingCount_le_of_chartedSpace [T2Space X] [SecondCountableTopology X]
    (hE : finrank ℝ E = k + 1) (A : Fin n → Set X) (hA : FiniteLowBetti F A (k + 1)) :
    intersectingCount A (k + 1) ≤ ∑ r ∈ Finset.Icc 1 (k + 1), (maxIntersecting A).choose r *
        weightedSum (bettiInter F A) (r - 1) (k + 1 + 1 - r) +
      ∑ᶠ C ∈ {C : Set X | ((∃ x, connectedComponent x = C) ∧ IsCompact C) ∧
          ∃ i, (A i ∩ C).Nonempty},
        maxIntersecting A * ((meeting A C).card - 1).choose (k + 1) := by
  have h := intersectingCount_le_of_manifold F (isManifoldWithBoundaryOfDim_of_normedSpace X hE)
    A hA
  rw [closedMeeting, closedComponents_of_chartedSpace X hE] at h
  exact h

/-- **The fractional Helly theorem for subsets of manifolds without boundary.** -/
theorem fractional_helly_of_chartedSpace [T2Space X] [SecondCountableTopology X]
    (hE : finrank ℝ E = k + 1) (A : Fin n → Set X) (hn : k + 1 + 1 ≤ n)
    (hA : FiniteLowBetti F A (k + 1)) {B α : ℝ} (hB : 1 ≤ B)
    (hAB : ∀ S : Finset (Fin n), S.Nonempty → ∀ q, S.card + q ≤ k + 1 →
      (bettiInter F A S q : ℝ) ≤ B)
    (hα : 0 < α) (h : α * n.choose (k + 1 + 1) ≤ intersectingCount A (k + 1)) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (inter A S).Nonempty ∧
      α / (B * (4 * Real.exp 1) ^ (k + 1 + 1)) * n ≤ S.card :=
  fractional_helly_of_manifold F (isManifoldWithBoundaryOfDim_of_normedSpace X hE) A hn hA hB hAB
    hα h

end WithoutBoundary

end TopComb.ShatterHelly
