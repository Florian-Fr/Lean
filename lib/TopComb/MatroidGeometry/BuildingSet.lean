module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Atoms
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Order.Preorder.Finite

/-!
# Building sets in finite lattices

Let `L` be a finite lattice, or a finite meet-semilattice. For a set `G` of elements and `x : L` the
**factors** of `x` are the maximal elements of `G` below `x` (`TopComb.MatroidGeometry.factors`).
The set `G` is a **building set** of `L` if `⊥` is not in `G` and if for every `x` with factors
`x₁, …, x_k` there is an isomorphism of posets `[⊥, x₁] × ⋯ × [⊥, x_k] ≃ [⊥, x]` that maps
`(⊥, …, x_i, …, ⊥)` to `x_i` (`TopComb.MatroidGeometry.IsLatticeBuildingSet`). The theorems of this
file are for lattices.

* `TopComb.MatroidGeometry.IsJoinDecomposition`: a finite set `D` of elements below `x` such that
  the join is an isomorphism from the product of the intervals `[⊥, d]`, `d ∈ D`, to `[⊥, x]`, in
  the form of two inequalities.
* `TopComb.MatroidGeometry.isLatticeBuildingSet_iff`: `G` is a building set if and only if the
  factors of every element are a decomposition of it.
* `TopComb.MatroidGeometry.IsJoinDecomposition.refine`: a decomposition of a member of a
  decomposition gives a finer decomposition.
* `TopComb.MatroidGeometry.IsLatticeBuildingSet.sdiff_singleton`: if `H ⊆ G` are building sets and
  `x` is a minimal element of `G` outside `H`, then `G` without `x` is a building set.
* `TopComb.MatroidGeometry.isLatticeBuildingSet_ne_bot`: the largest building set.

## References

* C. De Concini and C. Procesi, *Wonderful models of subspace arrangements*, 1995.
* E. M. Feichtner and D. N. Kozlov, *Incidence combinatorics of resolutions*, 2004.
-/

@[expose] public section

namespace TopComb.MatroidGeometry

/-! ### Factors -/

section Factors

variable {L : Type*} [PartialOrder L] [Finite L]

/-- The **factors** of `x` with respect to `G`: the maximal elements of `G` that are at most `x`. -/
noncomputable def factors (G : Set L) (x : L) : Finset L :=
  (Set.toFinite {g | Maximal (fun g => g ∈ G ∧ g ≤ x) g}).toFinset

variable {G H : Set L} {x y g : L}

theorem mem_factors : g ∈ factors G x ↔ (g ∈ G ∧ g ≤ x) ∧ ∀ h ∈ G, h ≤ x → g ≤ h → h = g := by
  rw [factors, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1, fun k hk hkx hgk => (h.eq_of_le ⟨hk, hkx⟩ hgk).symm⟩,
    fun h => ⟨h.1, fun k hk hgk => (h.2 k hk.1 hk.2 hgk).le⟩⟩

theorem mem_of_mem_factors (h : g ∈ factors G x) : g ∈ G := (mem_factors.1 h).1.1

theorem le_of_mem_factors (h : g ∈ factors G x) : g ≤ x := (mem_factors.1 h).1.2

/-- Every element of `G` below `x` lies below a factor of `x`. -/
theorem exists_le_mem_factors (hg : g ∈ G) (hx : g ≤ x) : ∃ d ∈ factors G x, g ≤ d := by
  obtain ⟨d, hd, hd'⟩ := (Set.toFinite {g | g ∈ G ∧ g ≤ x}).exists_le_maximal ⟨hg, hx⟩
  exact ⟨d, (Set.Finite.mem_toFinset _).2 hd', hd⟩

/-- An element of `G` is its only factor. -/
theorem factors_eq_singleton (hx : x ∈ G) : factors G x = {x} := by
  ext g
  rw [mem_factors, Finset.mem_singleton]
  constructor
  · exact fun h => (h.2 x hx le_rfl h.1.2).symm
  · rintro rfl
    exact ⟨⟨hx, le_rfl⟩, fun h _ h₁ h₂ => le_antisymm h₁ h₂⟩

end Factors

/-! ### Decompositions -/

section Decomposition

variable {L : Type*} [Lattice L] [OrderBot L] [DecidableEq L]

/-- **Decompositions of an element.** The elements of the finite set `D` lie below `x`, every
`z ≤ x` is the join of the elements `z ⊓ d`, `d ∈ D`, and for `d ∈ D` and `y ≤ d` the join of `y`
and of the other elements of `D` meets `d` in `y`. By `exists_orderIso_of_isJoinDecomposition` and
`isJoinDecomposition_of_orderIso` this means that the join is an isomorphism of posets from the
product of the intervals `[⊥, d]` to `[⊥, x]`. -/
structure IsJoinDecomposition (D : Finset L) (x : L) : Prop where
  le : ∀ d ∈ D, d ≤ x
  le_sup_inf : ∀ z ≤ x, z ≤ D.sup (z ⊓ ·)
  sup_inf_le : ∀ d ∈ D, ∀ y ≤ d, (y ⊔ (D.erase d).sup id) ⊓ d ≤ y

variable {D E M : Finset L} {x y : L}

theorem isJoinDecomposition_singleton (x : L) : IsJoinDecomposition {x} x where
  le d hd := (Finset.mem_singleton.1 hd).le
  le_sup_inf z hz := by simpa using hz
  sup_inf_le d hd y _ := by
    rw [Finset.mem_singleton.1 hd]
    simp

theorem isJoinDecomposition_empty : IsJoinDecomposition (∅ : Finset L) ⊥ where
  le := by simp
  le_sup_inf z hz := by simpa using hz
  sup_inf_le := by simp

namespace IsJoinDecomposition

theorem sup_eq (h : IsJoinDecomposition D x) : D.sup id = x :=
  le_antisymm (Finset.sup_le h.le)
    ((h.le_sup_inf x le_rfl).trans (Finset.sup_mono_fun fun _ _ => inf_le_right))

theorem disjoint (h : IsJoinDecomposition D x) {d e : L} (hd : d ∈ D) (he : e ∈ D) (hne : d ≠ e) :
    d ⊓ e = ⊥ := by
  refine le_bot_iff.1 (le_trans ?_ (h.sup_inf_le e he ⊥ bot_le))
  exact inf_le_inf_right _ ((Finset.le_sup (f := id) (Finset.mem_erase.2 ⟨hne, hd⟩)).trans
    le_sup_right)

/-- If the members of `M` lie below members of the decomposition, then the join of `M` meets `d ∈ D`
in the join of the members of `M` below `d`. -/
theorem sup_inf_le_sup_filter [DecidableLE L] (h : IsJoinDecomposition D x)
    (hM : ∀ m ∈ M, ∃ d ∈ D, m ≤ d) {d : L} (hd : d ∈ D) :
    M.sup id ⊓ d ≤ (M.filter (· ≤ d)).sup id := by
  refine le_trans (inf_le_inf_right d (Finset.sup_le fun m hm => ?_))
    (h.sup_inf_le d hd _ (Finset.sup_le fun m hm => (Finset.mem_filter.1 hm).2))
  obtain ⟨e, he, hme⟩ := hM m hm
  by_cases hmd : m ≤ d
  · exact (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hm, hmd⟩)).trans le_sup_left
  · refine hme.trans ((Finset.le_sup (f := id) (Finset.mem_erase.2 ⟨?_, he⟩)).trans le_sup_right)
    rintro rfl
    exact hmd hme

/-- **Refinement**: replace a member of a decomposition by the members of a decomposition of it. -/
theorem refine (h : IsJoinDecomposition D y) (hx : x ∈ D) (hE : IsJoinDecomposition E x)
    (hbot : ⊥ ∉ E) : IsJoinDecomposition (D.erase x ∪ E) y := by
  have hEx : E.sup id = x := hE.sup_eq
  have hdisj : ∀ e ∈ E, ∀ d ∈ D, d ≠ x → e ≠ d := by
    rintro e he d hd hne rfl
    have h' := h.disjoint hd hx hne
    rw [inf_eq_left.2 (hE.le e he)] at h'
    exact hbot (h' ▸ he)
  refine ⟨fun d hd => ?_, fun z hz => ?_, fun d hd w hw => ?_⟩
  · rcases Finset.mem_union.1 hd with hd | hd
    · exact h.le d (Finset.mem_of_mem_erase hd)
    · exact (hE.le d hd).trans (h.le x hx)
  · refine (h.le_sup_inf z hz).trans (Finset.sup_le fun d hd => ?_)
    rw [Finset.sup_union]
    by_cases hdx : d = x
    · subst hdx
      refine (hE.le_sup_inf (z ⊓ d) inf_le_right).trans (le_trans ?_ le_sup_right)
      exact Finset.sup_mono_fun fun e _ => inf_le_inf_right _ inf_le_left
    · exact (Finset.le_sup (f := (z ⊓ ·)) (Finset.mem_erase.2 ⟨hdx, hd⟩)).trans le_sup_left
  · rcases Finset.mem_union.1 hd with hd | hd
    · have hd' := Finset.mem_erase.1 hd
      refine le_trans (inf_le_inf_right d (sup_le_sup_left (Finset.sup_le fun e he => ?_) w))
        (h.sup_inf_le d hd'.2 w hw)
      obtain ⟨hed, he⟩ := Finset.mem_erase.1 he
      rcases Finset.mem_union.1 he with he | he
      · exact Finset.le_sup (f := id) (Finset.mem_erase.2 ⟨hed, Finset.mem_of_mem_erase he⟩)
      · exact (hE.le e he).trans (Finset.le_sup (f := id) (Finset.mem_erase.2 ⟨hd'.1.symm, hx⟩))
    · have hu : w ⊔ (E.erase d).sup id ≤ x := sup_le (hw.trans (hE.le d hd))
        (Finset.sup_le fun e he => hE.le e (Finset.mem_of_mem_erase he))
      refine le_trans (le_inf ?_ inf_le_right) (hE.sup_inf_le d hd w hw)
      refine le_trans (le_inf (inf_le_left.trans ?_) (inf_le_right.trans (hE.le d hd)))
        (h.sup_inf_le x hx _ hu)
      refine sup_le (le_sup_left.trans le_sup_left) (Finset.sup_le fun e he => ?_)
      obtain ⟨hed, he⟩ := Finset.mem_erase.1 he
      rcases Finset.mem_union.1 he with he | he
      · exact (Finset.le_sup (f := id) he).trans le_sup_right
      · exact ((Finset.le_sup (f := id) (Finset.mem_erase.2 ⟨hed, he⟩)).trans le_sup_right).trans
          le_sup_left

end IsJoinDecomposition

/-- The isomorphism of posets that belongs to a decomposition: the join of the coordinates. -/
theorem exists_orderIso_of_isJoinDecomposition (h : IsJoinDecomposition D x) :
    ∃ φ : (∀ d : D, Set.Iic (d : L)) ≃o Set.Iic x,
      ∀ y, (φ y : L) = Finset.univ.sup fun d => (y d : L) := by
  have key : ∀ (y : ∀ d : D, Set.Iic (d : L)) (d : D),
      (Finset.univ.sup fun e => (y e : L)) ⊓ d ≤ y d := fun y d => by
    refine le_trans (inf_le_inf_right _ (Finset.sup_le fun e _ => ?_))
      (h.sup_inf_le d d.2 (y d) (y d).2)
    by_cases hed : e = d
    · subst hed
      exact le_sup_left
    · exact (y e).2.trans ((Finset.le_sup (f := id) (Finset.mem_erase.2
        ⟨fun h => hed (Subtype.ext h), e.2⟩)).trans le_sup_right)
  have hle : ∀ y : ∀ d : D, Set.Iic (d : L), (Finset.univ.sup fun d => (y d : L)) ≤ x := fun y =>
    Finset.sup_le fun d _ => (y d).2.trans (h.le d d.2)
  refine ⟨{ toFun := fun y => ⟨_, hle y⟩
            invFun := fun z d => ⟨z ⊓ d, inf_le_right⟩
            left_inv := fun y => ?_
            right_inv := fun z => ?_
            map_rel_iff' := ?_ }, fun y => rfl⟩
  · funext d
    exact Subtype.ext (le_antisymm (key y d) (le_inf
      (Finset.le_sup (f := fun e => (y e : L)) (Finset.mem_univ d)) (y d).2))
  · refine Subtype.ext (le_antisymm (Finset.sup_le fun d _ => inf_le_left) ?_)
    refine (h.le_sup_inf z z.2).trans (Finset.sup_le fun d hd => ?_)
    exact Finset.le_sup (f := fun e : D => (z : L) ⊓ e) (Finset.mem_univ ⟨d, hd⟩)
  · intro y z
    constructor
    · intro hyz d
      refine Subtype.coe_le_coe.1 (le_trans (le_inf ?_ (y d).2) (key z d))
      exact (Finset.le_sup (f := fun e => (y e : L)) (Finset.mem_univ d)).trans hyz
    · intro hyz
      exact Finset.sup_mono_fun fun d _ => hyz d

/-- If an isomorphism of posets from the product of the intervals `[⊥, f i]` to `[⊥, x]` maps
`(⊥, …, f i, …, ⊥)` to `f i`, then the elements `f i` form a decomposition of `x`. -/
theorem isJoinDecomposition_image_of_orderIso {I : Type*} [Fintype I] [DecidableEq I] {f : I → L}
    (φ : (∀ i, Set.Iic (f i)) ≃o Set.Iic x)
    (hφ : ∀ i, (φ (Function.update ⊥ i ⊤) : L) = f i) :
    IsJoinDecomposition (Finset.univ.image f) x := by
  have hsup : ∀ y : ∀ i, Set.Iic (f i),
      y = Finset.univ.sup fun i => Function.update ⊥ i (y i) := fun y => by
    refine le_antisymm (fun i => ?_) (Finset.sup_le fun i _ => ?_)
    · have h := Finset.le_sup (f := fun i => Function.update (⊥ : ∀ i, Set.Iic (f i)) i (y i))
        (Finset.mem_univ i) i
      rwa [Function.update_self] at h
    · exact update_le_iff.2 ⟨le_rfl, fun _ _ => bot_le⟩
  have hle : ∀ y : ∀ i, Set.Iic (f i), ∀ i,
      (φ (Function.update ⊥ i (y i)) : L) ≤ f i := fun y i => by
    rw [← hφ i]
    exact φ.monotone (update_le_update_iff'.2 le_top)
  have hcoe : ∀ s : Finset I, ∀ g : I → ∀ i, Set.Iic (f i),
      (φ (s.sup g) : L) = s.sup fun i => (φ (g i) : L) := fun s g => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, Finset.sup_empty, φ.map_bot]; rfl
    | insert a s _ ih => rw [Finset.sup_insert, Finset.sup_insert, φ.map_sup, ← ih]; rfl
  have hD : ∀ i, f i ≤ x := fun i => by
    have := (φ (Function.update ⊥ i ⊤)).2
    rwa [Set.mem_Iic, hφ] at this
  refine ⟨fun d hd => ?_, fun z hz => ?_, fun d hd y hy => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hd
    exact hD i
  · obtain ⟨w, hw⟩ := φ.surjective ⟨z, hz⟩
    have hz' : z = Finset.univ.sup fun i => (φ (Function.update ⊥ i (w i)) : L) := by
      rw [← hcoe, ← hsup, hw]
    have hzi : ∀ i, (φ (Function.update ⊥ i (w i)) : L) ≤ z := fun i => by
      conv_rhs => rw [hz']
      exact Finset.le_sup (f := fun i => (φ (Function.update ⊥ i (w i)) : L)) (Finset.mem_univ i)
    conv_lhs => rw [hz']
    exact Finset.sup_le fun i _ => (le_inf (hzi i) (hle w i)).trans
      (Finset.le_sup (f := (z ⊓ ·)) (Finset.mem_image_of_mem f (Finset.mem_univ i)))
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨w, hw⟩ := φ.surjective ⟨y, hy.trans (hD i)⟩
    let u : ∀ i, Set.Iic (f i) := Function.update ⊤ i ⊥
    have hu : ((Finset.univ.image f).erase (f i)).sup id ≤ (φ u : L) := Finset.sup_le fun e he => by
      obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
      refine (hφ j).symm.trans_le (Subtype.coe_le_coe.2 ?_)
      refine φ.monotone (update_le_iff.2 ⟨?_, fun _ _ => bot_le⟩)
      rw [show u j = ⊤ from Function.update_of_ne (fun h => hne (congrArg f h)) _ _]
    have h1 : (φ ((w ⊔ u) ⊓ Function.update ⊥ i ⊤) : L) = (y ⊔ (φ u : L)) ⊓ f i := by
      rw [φ.map_inf, φ.map_sup, hw]
      exact congrArg ((y ⊔ (φ u : L)) ⊓ ·) (hφ i)
    have h2 : (w ⊔ u) ⊓ Function.update ⊥ i ⊤ ≤ w := fun e => by
      by_cases hed : e = i
      · subst hed
        change (w e ⊔ u e) ⊓ _ ≤ _
        rw [show u e = ⊥ from Function.update_self _ _ _, sup_bot_eq]
        exact inf_le_left
      · change _ ⊓ Function.update (⊥ : ∀ i, Set.Iic (f i)) i ⊤ e ≤ _
        rw [Function.update_of_ne hed]
        exact inf_le_right.trans bot_le
    calc (y ⊔ ((Finset.univ.image f).erase (f i)).sup id) ⊓ f i ≤ (y ⊔ (φ u : L)) ⊓ f i :=
          inf_le_inf_right _ (sup_le_sup_left hu _)
      _ = φ ((w ⊔ u) ⊓ Function.update ⊥ i ⊤) := h1.symm
      _ ≤ φ w := φ.monotone h2
      _ = y := by rw [hw]

/-- A set `D` for which an isomorphism of the product of the intervals `[⊥, d]` with `[⊥, x]` maps
`(⊥, …, d, …, ⊥)` to `d` is a decomposition of `x`. -/
theorem isJoinDecomposition_of_orderIso (φ : (∀ d : D, Set.Iic (d : L)) ≃o Set.Iic x)
    (hφ : ∀ d, (φ (Function.update ⊥ d ⊤) : L) = d) : IsJoinDecomposition D x := by
  have h := isJoinDecomposition_image_of_orderIso φ hφ
  rwa [Finset.univ_eq_attach, Finset.attach_image_val] at h

end Decomposition

/-! ### Building sets -/

section Building

/-- **Building sets** of a finite lattice, or more generally of a finite meet-semilattice (De
Concini and Procesi; Feichtner and Kozlov): the set `G` does not contain `⊥`, and for every `x`,
with maximal elements `x₁, …, x_k` of `G` below `x`, there is an isomorphism of posets
`[⊥, x₁] × ⋯ × [⊥, x_k] ≃ [⊥, x]` that maps `(⊥, …, x_i, …, ⊥)` to `x_i`. -/
structure IsLatticeBuildingSet {L : Type*} [PartialOrder L] [OrderBot L] [Finite L] [DecidableEq L]
    (G : Set L) : Prop where
  bot_notMem : ⊥ ∉ G
  exists_orderIso : ∀ x, ∃ φ : (∀ g : factors G x, Set.Iic (g : L)) ≃o Set.Iic x,
    ∀ g, (φ (Function.update ⊥ g ⊤) : L) = g

variable {L : Type*} [Lattice L] [OrderBot L] [Finite L] [DecidableEq L]

/-- A set `G` without `⊥` is a building set if and only if the factors of every element form a
decomposition of this element. -/
theorem isLatticeBuildingSet_iff {G : Set L} :
    IsLatticeBuildingSet G ↔ ⊥ ∉ G ∧ ∀ x, IsJoinDecomposition (factors G x) x := by
  refine ⟨fun h => ⟨h.1, fun x => ?_⟩, fun h => ⟨h.1, fun x => ?_⟩⟩
  · obtain ⟨φ, hφ⟩ := h.2 x
    exact isJoinDecomposition_of_orderIso φ hφ
  · obtain ⟨φ, hφ⟩ := exists_orderIso_of_isJoinDecomposition (h.2 x)
    refine ⟨φ, fun g => (hφ _).trans (le_antisymm (Finset.sup_le fun d _ => ?_) ?_)⟩
    · by_cases hd : d = g
      · subst hd
        exact (Function.update (⊥ : ∀ g : factors G x, Set.Iic (g : L)) d ⊤ d).2
      · rw [Function.update_of_ne hd]
        exact bot_le
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun d =>
        (Function.update (⊥ : ∀ g : factors G x, Set.Iic (g : L)) g ⊤ d : L)) (Finset.mem_univ g))
      rw [Function.update_self]
      rfl

namespace IsLatticeBuildingSet

variable {G H : Set L} {x y : L}

theorem isJoinDecomposition (h : IsLatticeBuildingSet G) (x : L) :
    IsJoinDecomposition (factors G x) x :=
  (isLatticeBuildingSet_iff.1 h).2 x

/-- Every element is the join of its factors. -/
theorem sup_factors (h : IsLatticeBuildingSet G) (x : L) : (factors G x).sup id = x :=
  (h.isJoinDecomposition x).sup_eq

theorem bot_notMem_factors (h : IsLatticeBuildingSet G) : ⊥ ∉ factors G x :=
  fun hx => h.bot_notMem (mem_of_mem_factors hx)

/-- Different factors of an element are disjoint. -/
theorem disjoint_factors (h : IsLatticeBuildingSet G) {d e : L} (hd : d ∈ factors G x)
    (he : e ∈ factors G x) (hne : d ≠ e) : d ⊓ e = ⊥ :=
  (h.isJoinDecomposition x).disjoint hd he hne

/-- A building set contains the atoms of the lattice. -/
theorem mem_of_isAtom (h : IsLatticeBuildingSet G) (hx : IsAtom x) : x ∈ G := by
  by_contra hxG
  refine hx.1 ((h.sup_factors x).symm.trans (le_bot_iff.1 (Finset.sup_le fun g hg => ?_)))
  refine (hx.2 g (lt_of_le_of_ne (le_of_mem_factors hg) ?_)).le
  rintro rfl
  exact hxG (mem_of_mem_factors hg)

omit [OrderBot L] [DecidableEq L] in
/-- If `x` is a minimal element of `G` outside `H ⊆ G`, then `x` has the same factors with respect
to `H` and to `G` without `x`. -/
theorem factors_sdiff_singleton_self (hHG : H ⊆ G) (hx : Minimal (· ∈ G \ H) x) :
    factors (G \ {x}) x = factors H x := by
  have key : ∀ g ≤ x, g ∈ G \ {x} ↔ g ∈ H := fun g hg => by
    constructor
    · intro h
      by_contra hgH
      exact h.2 (hx.eq_of_ge ⟨h.1, hgH⟩ hg).symm
    · intro h
      exact ⟨hHG h, fun h' => hx.1.2 (Set.mem_singleton_iff.1 h' ▸ h)⟩
  ext g
  rw [mem_factors, mem_factors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨(key g h2).1 h1, h2⟩, fun k hk hkx => h3 k ((key k hkx).2 hk) hkx⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨(key g h2).2 h1, h2⟩, fun k hk hkx => h3 k ((key k hkx).1 hk) hkx⟩

/-- **Removal of an element**: if `H ⊆ G` are building sets and `x` is a minimal element of `G` that
is not in `H`, then `G` without `x` is a building set. -/
theorem sdiff_singleton (hG : IsLatticeBuildingSet G) (hH : IsLatticeBuildingSet H) (hHG : H ⊆ G)
    (hx : Minimal (· ∈ G \ H) x) : IsLatticeBuildingSet (G \ {x}) := by
  refine isLatticeBuildingSet_iff.2 ⟨fun h => hG.bot_notMem h.1, fun y => ?_⟩
  by_cases hxy : x ∈ factors G y
  · have hE : IsJoinDecomposition (factors (G \ {x}) x) x := by
      rw [factors_sdiff_singleton_self hHG hx]
      exact hH.isJoinDecomposition x
    convert (hG.isJoinDecomposition y).refine hxy hE fun h => hG.bot_notMem (mem_of_mem_factors h).1
      using 1
    ext g
    rw [Finset.mem_union, Finset.mem_erase]
    constructor
    · intro hg
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_factors.1 hg
      obtain ⟨d, hd, hgd⟩ := exists_le_mem_factors h1.1 h2
      by_cases hdx : d = x
      · subst hdx
        exact Or.inr (mem_factors.2 ⟨⟨h1, hgd⟩, fun k hk hkx =>
          h3 k hk (hkx.trans (le_of_mem_factors hd))⟩)
      · have := h3 d ⟨mem_of_mem_factors hd, hdx⟩ (le_of_mem_factors hd) hgd
        subst this
        exact Or.inl ⟨hdx, hd⟩
    · rintro (⟨hgx, hg⟩ | hg)
      · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_factors.1 hg
        exact mem_factors.2 ⟨⟨⟨h1, hgx⟩, h2⟩, fun k hk => h3 k hk.1⟩
      · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_factors.1 hg
        refine mem_factors.2 ⟨⟨h1, h2.trans (le_of_mem_factors hxy)⟩, fun k hk hky hgk => ?_⟩
        obtain ⟨d, hd, hkd⟩ := exists_le_mem_factors hk.1 hky
        by_cases hdx : d = x
        · exact h3 k hk (hdx ▸ hkd) hgk
        · have h' := hG.disjoint_factors hd hxy hdx
          have hg0 : g = ⊥ := le_bot_iff.1 (h' ▸ le_inf (hgk.trans hkd) h2)
          exact absurd (hg0 ▸ h1.1) hG.bot_notMem
  · convert hG.isJoinDecomposition y using 1
    ext g
    constructor
    · intro hg
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_factors.1 hg
      obtain ⟨d, hd, hgd⟩ := exists_le_mem_factors h1.1 h2
      have := h3 d ⟨mem_of_mem_factors hd, fun h => hxy (Set.mem_singleton_iff.1 h ▸ hd)⟩
        (le_of_mem_factors hd) hgd
      exact this ▸ hd
    · intro hg
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_factors.1 hg
      exact mem_factors.2 ⟨⟨⟨h1, fun h => hxy (Set.mem_singleton_iff.1 h ▸ hg)⟩, h2⟩,
        fun k hk => h3 k hk.1⟩

end IsLatticeBuildingSet

/-- **The largest building set** consists of all elements different from `⊥`. -/
theorem isLatticeBuildingSet_ne_bot : IsLatticeBuildingSet {x : L | x ≠ ⊥} := by
  refine isLatticeBuildingSet_iff.2 ⟨fun h => h rfl, fun x => ?_⟩
  by_cases hx : x = ⊥
  · subst hx
    convert isJoinDecomposition_empty (L := L)
    refine Finset.eq_empty_of_forall_notMem fun g hg => ?_
    exact mem_of_mem_factors hg (le_bot_iff.1 (le_of_mem_factors hg))
  · rw [factors_eq_singleton (G := {x : L | x ≠ ⊥}) hx]
    exact isJoinDecomposition_singleton x

theorem IsLatticeBuildingSet.subset_ne_bot {G : Set L} (h : IsLatticeBuildingSet G) :
    G ⊆ {x : L | x ≠ ⊥} := by
  rintro x hx rfl
  exact h.bot_notMem hx

end Building

end TopComb.MatroidGeometry
