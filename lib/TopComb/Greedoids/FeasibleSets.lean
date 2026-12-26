module

public import TopComb.Carriers.Crosscut
public import TopComb.Carriers.OrderHomotopy
public import TopComb.CohenMacaulay.Matroid
public import TopComb.Greedoids.Basic
public import TopComb.InducedSubcomplexes.Posets

/-!
# The poset of feasible sets of a greedoid

* `TopComb.Greedoids.FeasiblePoset F`: the poset of the nonempty feasible sets, ordered by
  inclusion.
* `TopComb.Greedoids.singletonMatroid`: for an interval greedoid, the feasible sets all of whose
  one-element subsets are feasible are the independent sets of a matroid.
* `TopComb.Greedoids.nonempty_homotopyEquiv_matroidComplex`: the poset of the nonempty feasible sets
  of an interval greedoid is homotopy equivalent to the complex of this matroid.
* `TopComb.Greedoids.isConnBelow_feasiblePoset`: **if an interval greedoid of rank `r ≥ 1` is
  `k`-connected, `k ≥ 1`, the poset of its nonempty feasible sets is `(min k r - 2)`-connected**
  (Björner, Korte and Lovász).
* `TopComb.Greedoids.isCrosscut_minimal`, `TopComb.Greedoids.mem_boundedSubsets_minimal_iff`: the
  minimal nonempty feasible sets are a crosscut, and the crosscut complex is the complex of the
  matroid. If the greedoid is `k`-connected of rank at least `k`, the matroid has rank at least `k`
  (`TopComb.Greedoids.le_eRank_singletonMatroid`).
* `TopComb.Greedoids.isConnBelow_upperLevels`: if the rank `r` is at least `k`, also the poset of
  the feasible sets with at least `r - (k - 1)` elements is `(k - 2)`-connected.

`IsConnBelow n X` says that `X` is `(n - 1)`-connected.

## References

* A. Björner, B. Korte, L. Lovász, *Homotopy properties of greedoids*, Adv. in Appl. Math. 6 (1985),
  447–494.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Proposition 6.2.
-/

@[expose] public section

noncomputable section

open Finset TauCeti.AbstractSimplicialComplex TopologicalSpace TopComb.Carriers
open scoped ContinuousMap

namespace TopComb.Greedoids

open Greedoid

variable {E : Type*} [DecidableEq E]

/-- **The poset of the nonempty feasible sets** of a greedoid, ordered by inclusion. -/
abbrev FeasiblePoset (F : Greedoid E) : Type _ := {A : Finset E // F.Feasible A ∧ A.Nonempty}

variable {F : Greedoid E} {k : ℕ}

/-! ### The matroid of the feasible singletons -/

/-- **The matroid of an interval greedoid** whose independent sets are the feasible sets all of
whose one-element subsets are feasible. -/
def singletonMatroid (h : F.IsInterval) : Matroid E :=
  (IndepMatroid.ofFinset Set.univ (fun A => F.Feasible A ∧ ∀ x ∈ A, F.Feasible {x})
    ⟨F.feasible_empty, by simp⟩
    (fun _ _ hJ hIJ => ⟨h.feasible_of_forall_singleton hJ.1 hIJ fun x hx => hJ.2 x (hIJ hx),
      fun x hx => hJ.2 x (hIJ hx)⟩)
    (fun I J hI hJ hlt => by
      obtain ⟨x, hx, hxI, h'⟩ := F.exists_insert hJ.1 hI.1 hlt
      exact ⟨x, hx, hxI, h', fun y hy => (mem_insert.1 hy).elim (fun h => h ▸ hJ.2 x hx) (hI.2 y)⟩)
    fun _ _ => Set.subset_univ _).matroid

theorem singletonMatroid_indep_iff {h : F.IsInterval} {A : Finset E} :
    (singletonMatroid h).Indep (A : Set E) ↔ F.Feasible A ∧ ∀ x ∈ A, F.Feasible {x} := by
  rw [singletonMatroid, IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]

/-- If the greedoid is `k`-connected, the matroid has an independent set with `min k r` elements. -/
theorem exists_singletonMatroid_indep (h : F.IsInterval) (hk : F.IsKConnected k) :
    ∃ B : Finset E, B.card = min k F.rank ∧ (singletonMatroid h).Indep (B : Set E) := by
  obtain ⟨B, hB, -, hBc, hC⟩ := hk F.feasible_empty
  rw [sdiff_empty, card_empty, Nat.sub_zero] at hBc
  exact ⟨B, hBc, singletonMatroid_indep_iff.2 ⟨hB, fun x hx => hC _ (empty_subset _)
    (singleton_subset_iff.2 hx)⟩⟩

/-- If the greedoid is `k`-connected and has rank at least `k`, the matroid has rank at least
`k`. -/
theorem le_eRank_singletonMatroid (h : F.IsInterval) (hk : F.IsKConnected k) (hr : k ≤ F.rank) :
    k ≤ (singletonMatroid h).eRank := by
  obtain ⟨B, hB, hI⟩ := exists_singletonMatroid_indep h hk
  rw [min_eq_left hr] at hB
  simpa [hB] using hI.encard_le_eRank

open Classical in
/-- The elements of a feasible set whose singletons are feasible. -/
def singletonPart (h : F.IsInterval) : FeasiblePoset F →o FeasiblePoset F where
  toFun A := ⟨A.1.filter fun x => F.Feasible {x},
    h.feasible_of_forall_singleton A.2.1 (filter_subset _ _) fun _ hx => (mem_filter.1 hx).2, by
      obtain ⟨x, hx, hx'⟩ := exists_singleton A.2.1 A.2.2
      exact ⟨x, mem_filter.2 ⟨hx, hx'⟩⟩⟩
  monotone' _ _ hAB := filter_subset_filter _ hAB

open Classical in
/-- The image of `singletonPart` is the face poset of the complex of the matroid. -/
def rangeSingletonPartIso (h : F.IsInterval) :
    Set.range (singletonPart h) ≃o
      TauCeti.SetLike.Face (matroidComplex (singletonMatroid h)) where
  toFun A := ⟨A.1.1, A.1.2.2, singletonMatroid_indep_iff.2 ⟨A.1.2.1, by
    obtain ⟨_, B, rfl⟩ := A
    exact fun x hx => (mem_filter.1 hx).2⟩⟩
  invFun A := ⟨⟨A.1, (singletonMatroid_indep_iff.1 A.2.2).1, A.2.1⟩,
    ⟨A.1, (singletonMatroid_indep_iff.1 A.2.2).1, A.2.1⟩,
      Subtype.ext (filter_true_of_mem (singletonMatroid_indep_iff.1 A.2.2).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The poset of the nonempty feasible sets of an interval greedoid is homotopy equivalent to the
complex of the matroid of the feasible singletons. -/
theorem nonempty_homotopyEquiv_matroidComplex (h : F.IsInterval) :
    Nonempty ((orderComplex (FeasiblePoset F)).Realization ≃ₕ
      Nerve.Poly (matroidComplex (singletonMatroid h))) := by
  classical
  obtain ⟨e, -⟩ := exists_homotopyEquiv_rangeFactorization (singletonPart h)
    fun A => .inr (filter_subset _ _)
  exact ⟨e.trans ((Nerve.orderComplexHomeomorphOfOrderIso (rangeSingletonPartIso h)).trans
    (Nerve.orderComplexFaceHomeomorph _)).toHomotopyEquiv⟩

/-- **The connectivity of the poset of feasible sets** (A. Björner, B. Korte and L. Lovász,
*Homotopy properties of greedoids*, 1985; A. Björner, *Topological methods*, 1995, Proposition 6.2).
If an interval greedoid of rank `r ≥ 1` is `k`-connected, `k ≥ 1`, the poset of its nonempty
feasible sets is `(min k r - 2)`-connected. -/
theorem isConnBelow_feasiblePoset [Finite E] (h : F.IsInterval) (hk : F.IsKConnected k)
    (hk1 : 1 ≤ k) (hr1 : 1 ≤ F.rank) :
    IsConnBelow (min k F.rank - 1) (orderComplex (FeasiblePoset F)).Realization := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_matroidComplex h
  rw [IsConnBelow.homotopyEquiv_iff e]
  obtain ⟨B, hBc, hB⟩ := exists_singletonMatroid_indep h hk
  rcases B.eq_empty_or_nonempty with rfl | hne
  · rw [card_empty] at hBc
    omega
  · have : (singletonMatroid h).Finite := ⟨Set.toFinite _⟩
    rw [← hBc]
    exact (isHomotopyCohenMacaulay_matroidComplex _).isConnBelow ⟨hne, hB⟩

/-! ### The crosscut of the minimal feasible sets -/

/-- The minimal nonempty feasible sets are the feasible sets with one element. -/
theorem isMin_feasiblePoset_iff {A : FeasiblePoset F} : IsMin A ↔ A.1.card = 1 := by
  constructor
  · intro hA
    obtain ⟨x, hx, hx'⟩ := exists_singleton A.2.1 A.2.2
    have h1 : A.1 ⊆ {x} := hA (b := ⟨{x}, hx', singleton_nonempty x⟩) (singleton_subset_iff.2 hx)
    exact le_antisymm (card_le_card h1) A.2.2.card_pos
  · intro hA B hB
    exact (eq_of_subset_of_card_le hB (hA ▸ B.2.2.card_pos)).ge

/-- **The minimal nonempty feasible sets of an interval greedoid are a crosscut** of the poset of
the nonempty feasible sets. -/
theorem isCrosscut_minimal (h : F.IsInterval) : IsCrosscut {A : FeasiblePoset F | IsMin A} := by
  refine ⟨fun A hA B hB hne hle => hne (le_antisymm hle (hB hle)), fun σ hσ => ?_,
    fun S hS hSC hbd => .inl ?_⟩
  · obtain ⟨hne, hc⟩ := mem_orderComplex_iff'.1 hσ
    obtain ⟨A, hA, hmin⟩ := σ.exists_minimal hne
    obtain ⟨x, hx, hx'⟩ := exists_singleton A.2.1 A.2.2
    refine ⟨⟨{x}, hx', singleton_nonempty x⟩, isMin_feasiblePoset_iff.2 (card_singleton x),
      fun B hB => .inr ?_⟩
    have hAB : A ≤ B := (hc A hA B hB).elim id fun h => hmin hB h
    exact (singleton_subset_iff.2 hx).trans hAB
  · obtain ⟨A₀, hA₀⟩ := hS
    have hbd' : ∃ D : FeasiblePoset F, ∀ A ∈ S, A ≤ D := by
      rcases hbd with ⟨D, hD⟩ | ⟨D, hD⟩
      · exact ⟨D, fun A hA => hD hA⟩
      · exact ⟨D, fun A hA => hSC hA (hD hA)⟩
    obtain ⟨D, hD⟩ := hbd'
    have h1 : F.Feasible (S.biUnion Subtype.val) := by
      refine h.feasible_of_forall_singleton D.2.1 (biUnion_subset.2 hD) fun x hx => ?_
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.1 hx
      obtain ⟨y, hy⟩ := card_eq_one.1 (isMin_feasiblePoset_iff.1 (hSC hA))
      have h2 := A.2.1
      rw [hy] at hxA h2
      rwa [mem_singleton.1 hxA]
    refine ⟨⟨S.biUnion Subtype.val, h1, A₀.2.2.mono (subset_biUnion_of_mem _ hA₀)⟩,
      fun A hA => subset_biUnion_of_mem Subtype.val hA, fun B hB => ?_⟩
    exact biUnion_subset.2 fun A hA => hB hA

/-- **The crosscut complex of the minimal nonempty feasible sets** is the complex of the matroid of
the feasible singletons: a set of feasible singletons is a face if and only if the union is an
independent set of the matroid. -/
theorem mem_boundedSubsets_minimal_iff (h : F.IsInterval)
    {σ : Finset {A : FeasiblePoset F | IsMin A}} :
    σ ∈ boundedSubsets {A : FeasiblePoset F | IsMin A} ↔
      σ.Nonempty ∧ (singletonMatroid h).Indep (σ.biUnion fun A => A.1.1 : Finset E) := by
  rw [mem_boundedSubsets]
  refine and_congr_right fun ⟨A₀, hA₀⟩ => ?_
  constructor
  · rintro ⟨D, hD⟩
    have hD' : ∀ A ∈ σ, A.1 ≤ D := hD.elim id fun h A hA => A.2 (h A hA)
    have hs : ∀ x ∈ σ.biUnion (fun A => A.1.1), F.Feasible {x} := by
      intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.1 hx
      obtain ⟨y, hy⟩ := card_eq_one.1 (isMin_feasiblePoset_iff.1 A.2)
      have h2 := A.1.2.1
      rw [hy] at hxA h2
      rwa [mem_singleton.1 hxA]
    exact singletonMatroid_indep_iff.2
      ⟨h.feasible_of_forall_singleton D.2.1 (biUnion_subset.2 hD') hs, hs⟩
  · intro h'
    exact ⟨⟨_, (singletonMatroid_indep_iff.1 h').1, A₀.1.2.2.mono
      (subset_biUnion_of_mem (fun A : {A : FeasiblePoset F | IsMin A} => A.1.1) hA₀)⟩,
      .inl fun A hA => subset_biUnion_of_mem (fun A : {A : FeasiblePoset F | IsMin A} => A.1.1) hA⟩

/-! ### Upper levels -/

/-- The feasible sets that contain `A` properly are the nonempty feasible sets of the contraction of
`A`. -/
def ioiIso (A : FeasiblePoset F) : Set.Ioi A ≃o FeasiblePoset (F.contract A.1 A.2.1) where
  toFun B := ⟨B.1.1 \ A.1, contract_feasible_sdiff A.2.1 B.1.2.1 (Set.mem_Ioi.1 B.2).le,
    sdiff_nonempty.2 (Set.mem_Ioi.1 B.2).not_ge⟩
  invFun X := ⟨⟨A.1 ∪ X.1, X.2.1.2, A.2.2.mono subset_union_left⟩, lt_of_le_not_ge
    (show A.1 ⊆ A.1 ∪ X.1 from subset_union_left) fun h => by
      obtain ⟨x, hx⟩ := X.2.2
      exact disjoint_left.1 X.2.1.1 (h (mem_union_right _ hx)) hx⟩
  left_inv B := Subtype.ext (Subtype.ext (union_sdiff_of_subset (Set.mem_Ioi.1 B.2).le))
  right_inv X := Subtype.ext (by
    change (A.1 ∪ X.1) \ A.1 = X.1
    rw [union_sdiff_left, sdiff_eq_self_of_disjoint X.2.1.1.symm])
  map_rel_iff' {B C} := by
    change B.1.1 \ A.1 ⊆ C.1.1 \ A.1 ↔ B.1.1 ⊆ C.1.1
    refine ⟨fun h => ?_, fun h => sdiff_subset_sdiff h Subset.rfl⟩
    rw [← union_sdiff_of_subset (show A.1 ⊆ B.1.1 from (Set.mem_Ioi.1 B.2).le),
      ← union_sdiff_of_subset (show A.1 ⊆ C.1.1 from (Set.mem_Ioi.1 C.2).le)]
    exact union_subset_union_right h

/-- **The upper levels of the poset of feasible sets.** Let an interval greedoid of rank `r ≥ k` be
`k`-connected, `k ≥ 1`. The poset of the nonempty feasible sets with at least `r - (k - 1)` elements
is `(k - 2)`-connected. -/
theorem isConnBelow_upperLevels [Finite E] (h : F.IsInterval) (hk : F.IsKConnected k)
    (hk1 : 1 ≤ k) (hr : k ≤ F.rank) : IsConnBelow (k - 1) (orderComplex
      {A : FeasiblePoset F | F.rank ≤ A.1.card + (k - 1)}).Realization := by
  classical
  refine (InducedSubcomplexes.isConnBelow_orderComplex_iff (n := k - 1) (fun A hA => ?_)
    le_rfl).2 ?_
  · rw [IsConnBelow.homeomorph_iff (Nerve.orderComplexHomeomorphOfOrderIso (ioiIso A))]
    have hA' : k ≤ (F.contract A.1 A.2.1).rank := by
      rw [Set.mem_ofPred_eq] at hA
      rw [rank_contract]
      omega
    have h1 := isConnBelow_feasiblePoset (h.contract A.2.1) (hk.contract A.2.1) hk1
      (hk1.trans hA')
    rwa [min_eq_left hA'] at h1
  · have h1 := isConnBelow_feasiblePoset h hk hk1 (hk1.trans hr)
    rwa [min_eq_left hr] at h1

end TopComb.Greedoids
