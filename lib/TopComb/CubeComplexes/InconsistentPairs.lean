module

public import TopComb.CubeComplexes.FinsetModel
public import Mathlib.Data.Finset.Grade

/-!
# Posets with inconsistent pairs and rooted median graphs

A *poset with inconsistent pairs* is a poset `P` with a symmetric irreflexive relation, the
inconsistent pairs, such that elements above inconsistent elements are inconsistent. A finite lower
set without inconsistent pairs is called a *consistent ideal*.

* `TopComb.CubeComplexes.PosetWithInconsistentPairs`: the class.
* `TopComb.CubeComplexes.ConsistentIdeal P`: the finite consistent lower sets;
  `TopComb.CubeComplexes.idealGraph P`: the graph on these sets, in which two sets are adjacent if
  they differ in one element.
* `TopComb.CubeComplexes.isMedianGraph_idealGraph`: this graph is a median graph.
* `TopComb.CubeComplexes.RootedHalfspace G v`: for a vertex `v` of a median graph `G`, the nonempty
  halfspaces that do not contain `v`, ordered by reverse inclusion; disjoint halfspaces are
  inconsistent. This is a poset with inconsistent pairs.
* `TopComb.CubeComplexes.rootedIso`: **every median graph `G` with a root `v` is the graph of
  consistent ideals of `RootedHalfspace G v`**, and `v` corresponds to the empty ideal.
* `TopComb.CubeComplexes.orderIsoRootedHalfspace`: **a poset with inconsistent pairs `P`, in which
  every element has only finitely many elements below it, is the poset of halfspaces of its graph
  of consistent ideals**, with the empty ideal as root.
* `TopComb.CubeComplexes.exists_iso_iff_exists_orderIso`: two rooted median graphs are isomorphic if
  and only if their posets with inconsistent pairs are.

So rooted median graphs correspond to posets with inconsistent pairs in which all principal ideals
are finite, and finite rooted median graphs to finite posets with inconsistent pairs.

## References

* F. Ardila, M. Owen and S. Sullivant, *Geodesics in CAT(0) cubical complexes*, arXiv:1101.2428,
  Section 2.
* M. Roller, *Poc sets, median algebras and group actions*, arXiv:1607.07747.
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace TopComb.CubeComplexes

universe u

/-- A poset with inconsistent pairs: a poset with a symmetric irreflexive relation such that
elements above the members of an inconsistent pair are inconsistent. -/
class PosetWithInconsistentPairs (P : Type*) extends PartialOrder P where
  /-- The relation of being inconsistent. -/
  Inconsistent : P → P → Prop
  /-- The relation is symmetric. -/
  inconsistent_symm : ∀ {p q}, Inconsistent p q → Inconsistent q p
  /-- No element is inconsistent with itself. -/
  inconsistent_irrefl : ∀ p, ¬ Inconsistent p p
  /-- Elements above inconsistent elements are inconsistent. -/
  inconsistent_mono : ∀ {p q p' q'}, Inconsistent p q → p ≤ p' → q ≤ q' → Inconsistent p' q'

export PosetWithInconsistentPairs (Inconsistent inconsistent_symm inconsistent_irrefl
  inconsistent_mono)

/-- Two inconsistent elements have no common upper bound. -/
theorem not_inconsistent_of_le {P : Type*} [PosetWithInconsistentPairs P] {p q r : P} (hp : p ≤ r)
    (hq : q ≤ r) : ¬ Inconsistent p q := fun h => inconsistent_irrefl r (inconsistent_mono h hp hq)

/-! ### Consistent ideals -/

/-- A consistent ideal: a finite lower set without inconsistent pairs. -/
@[ext] structure ConsistentIdeal (P : Type*) [PosetWithInconsistentPairs P] where
  /-- The elements of the ideal. -/
  elems : Finset P
  /-- An ideal is a lower set. -/
  mem_of_le : ∀ ⦃p q⦄, p ≤ q → q ∈ elems → p ∈ elems
  /-- An ideal has no inconsistent pairs. -/
  consistent : ∀ ⦃p⦄, p ∈ elems → ∀ ⦃q⦄, q ∈ elems → ¬ Inconsistent p q

section Ideals

variable {P : Type*} [PosetWithInconsistentPairs P]

namespace ConsistentIdeal

/-- The empty ideal. -/
instance : Bot (ConsistentIdeal P) := ⟨⟨∅, by simp, by simp⟩⟩

instance : Nonempty (ConsistentIdeal P) := ⟨⊥⟩

@[simp] theorem elems_bot : (⊥ : ConsistentIdeal P).elems = ∅ := rfl

/-- The inclusion order on ideals. -/
instance : PartialOrder (ConsistentIdeal P) :=
  PartialOrder.lift elems fun _ _ => ConsistentIdeal.ext

theorem le_def {S T : ConsistentIdeal P} : S ≤ T ↔ S.elems ⊆ T.elems := Iff.rfl

/-- The ideal of the elements below `p`. -/
noncomputable def principal (p : P) (hp : (Set.Iic p).Finite) : ConsistentIdeal P where
  elems := hp.toFinset
  mem_of_le q r hqr hr := by
    simp only [Set.Finite.mem_toFinset, Set.mem_Iic] at *
    exact hqr.trans hr
  consistent q hq r hr := by
    simp only [Set.Finite.mem_toFinset, Set.mem_Iic] at *
    exact not_inconsistent_of_le hq hr

@[simp] theorem mem_principal {p q : P} (hp : (Set.Iic p).Finite) :
    q ∈ (principal p hp).elems ↔ q ≤ p := by simp [principal]

variable [DecidableEq P]

/-- The union of two ideals is an ideal if it is consistent. -/
def sup (S T : ConsistentIdeal P)
    (h : ∀ ⦃p⦄, p ∈ S.elems → ∀ ⦃q⦄, q ∈ T.elems → ¬ Inconsistent p q) : ConsistentIdeal P where
  elems := S.elems ∪ T.elems
  mem_of_le p q hpq hq := by
    rw [mem_union] at *
    exact hq.imp (S.mem_of_le hpq) (T.mem_of_le hpq)
  consistent p hp q hq := by
    rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
    · exact S.consistent hp hq
    · exact h hp hq
    · exact fun hi => h hq hp (inconsistent_symm hi)
    · exact T.consistent hp hq

/-- The majority of three ideals is an ideal. -/
def majority (S T U : ConsistentIdeal P) : ConsistentIdeal P where
  elems := S.elems ∩ T.elems ∪ T.elems ∩ U.elems ∪ S.elems ∩ U.elems
  mem_of_le p q hpq hq := by
    simp only [mem_union, mem_inter] at *
    have h₁ := S.mem_of_le hpq
    have h₂ := T.mem_of_le hpq
    have h₃ := U.mem_of_le hpq
    tauto
  consistent p hp q hq := by
    simp only [mem_union, mem_inter] at *
    have h₁ := @S.consistent p
    have h₂ := @T.consistent p
    have h₃ := @U.consistent p
    by_cases h₄ : p ∈ S.elems ∧ q ∈ S.elems
    · exact h₁ h₄.1 h₄.2
    by_cases h₅ : p ∈ T.elems ∧ q ∈ T.elems
    · exact h₂ h₅.1 h₅.2
    · exact h₃ (by tauto) (by tauto)

/-- Remove a maximal element from an ideal. -/
def erase (S : ConsistentIdeal P) (p : P) (hp : ∀ q ∈ S.elems, p ≤ q → q = p) :
    ConsistentIdeal P where
  elems := S.elems.erase p
  mem_of_le q r hqr hr := by
    rw [mem_erase] at *
    refine ⟨?_, S.mem_of_le hqr hr.2⟩
    rintro rfl
    exact hr.1 (hp r hr.2 hqr)
  consistent q hq r hr := S.consistent (mem_of_mem_erase hq) (mem_of_mem_erase hr)

/-- Add an element to an ideal. -/
def insert (S : ConsistentIdeal P) (p : P) (hp : ∀ q < p, q ∈ S.elems)
    (hc : ∀ q ∈ S.elems, ¬ Inconsistent p q) : ConsistentIdeal P where
  elems := Insert.insert p S.elems
  mem_of_le q r hqr hr := by
    rw [mem_insert] at *
    rcases hr with rfl | hr
    · exact hqr.eq_or_lt.imp id (hp q)
    · exact Or.inr (S.mem_of_le hqr hr)
  consistent q hq r hr := by
    rcases mem_insert.1 hq with hq | hq <;> rcases mem_insert.1 hr with hr | hr
    · rw [hq, hr]; exact inconsistent_irrefl p
    · rw [hq]; exact hc r hr
    · rw [hr]; exact fun hi => hc q hq (inconsistent_symm hi)
    · exact S.consistent hq hr

end ConsistentIdeal

variable (P) in
/-- The graph of consistent ideals: two ideals are adjacent if they differ in one element. -/
def idealGraph : SimpleGraph (ConsistentIdeal P) where
  Adj S T := S.elems ⋖ T.elems ∨ T.elems ⋖ S.elems
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.lt.ne rfl) fun h => h.lt.ne rfl⟩

theorem idealGraph_adj {S T : ConsistentIdeal P} :
    (idealGraph P).Adj S T ↔ S.elems ⋖ T.elems ∨ T.elems ⋖ S.elems := Iff.rfl

theorem card_symmDiff_le_one [DecidableEq P] (S T : ConsistentIdeal P)
    (h : (idealGraph P).Adj S T) : #(S.elems ∆ T.elems) ≤ 1 := by
  rcases h with h | h
  · obtain ⟨a, ha, h⟩ := Finset.covBy_iff_exists_insert.1 h
    rw [← h, symmDiff_of_le (Finset.subset_insert _ _)]
    simp [ha]
  · obtain ⟨a, ha, h⟩ := Finset.covBy_iff_exists_insert.1 h
    rw [← h, symmDiff_comm, symmDiff_of_le (Finset.subset_insert _ _)]
    simp [ha]

theorem exists_adj_card_symmDiff_lt [DecidableEq P] (S T : ConsistentIdeal P) (h : S ≠ T) :
    ∃ S', (idealGraph P).Adj S S' ∧ #(S'.elems ∆ T.elems) < #(S.elems ∆ T.elems) := by
  by_cases hST : S.elems ⊆ T.elems
  · -- add a minimal element of `T \ S`
    have hne : (T.elems \ S.elems).Nonempty := by
      rw [sdiff_nonempty]
      exact fun hTS => h (ConsistentIdeal.ext (hST.antisymm hTS))
    obtain ⟨p, hp, hmin⟩ := exists_minimal hne
    rw [mem_sdiff] at hp
    refine ⟨S.insert p (fun q hq => by_contra fun hqS => ?_)
      (fun q hq => T.consistent hp.1 (hST hq)), ?_, ?_⟩
    · exact hq.not_ge (hmin (mem_sdiff.2 ⟨T.mem_of_le hq.le hp.1, hqS⟩) hq.le)
    · exact Or.inl (Finset.covBy_insert hp.2)
    · refine card_lt_card ⟨fun q => ?_, fun hs => ?_⟩
      · simp only [ConsistentIdeal.insert, mem_symmDiff, mem_insert]
        rcases eq_or_ne q p with rfl | hqp <;> tauto
      · have := @hs p
        simp only [ConsistentIdeal.insert, mem_symmDiff, mem_insert] at this
        tauto
  · -- remove a maximal element of `S \ T`
    obtain ⟨p, hp, hmax⟩ := exists_maximal (sdiff_nonempty.2 hST)
    rw [mem_sdiff] at hp
    refine ⟨S.erase p fun q hq hpq => ?_, ?_, ?_⟩
    · exact le_antisymm (hmax (mem_sdiff.2 ⟨hq, fun hqT => hp.2 (T.mem_of_le hpq hqT)⟩) hpq) hpq
    · exact Or.inr (Finset.erase_covBy hp.1)
    · refine card_lt_card ⟨fun q => ?_, fun hs => ?_⟩
      · simp only [ConsistentIdeal.erase, mem_symmDiff, mem_erase]
        rcases eq_or_ne q p with rfl | hqp <;> tauto
      · have := @hs p
        simp only [ConsistentIdeal.erase, mem_symmDiff, mem_erase] at this
        tauto

variable (P) in
/-- **The consistent ideals of a poset with inconsistent pairs form a median graph.** -/
theorem isMedianGraph_idealGraph : IsMedianGraph (idealGraph P) := by
  classical
  exact isMedianGraph_of_finset ConsistentIdeal.elems card_symmDiff_le_one
    exists_adj_card_symmDiff_lt fun S T U => ⟨S.majority T U, rfl⟩

/-- The distance of two ideals is the number of elements that lie in exactly one of them. -/
theorem dist_idealGraph [DecidableEq P] (S T : ConsistentIdeal P) :
    (idealGraph P).dist S T = #(S.elems ∆ T.elems) :=
  (connected_and_dist_eq_card_symmDiff ConsistentIdeal.elems card_symmDiff_le_one
    exists_adj_card_symmDiff_lt).2 S T

theorem mem_geodInterval_idealGraph [DecidableEq P] {S T U : ConsistentIdeal P} :
    U ∈ geodInterval (idealGraph P) S T ↔
      S.elems ∩ T.elems ⊆ U.elems ∧ U.elems ⊆ S.elems ∪ T.elems :=
  mem_geodInterval_iff_of_finset ConsistentIdeal.elems card_symmDiff_le_one
    exists_adj_card_symmDiff_lt

/-- The ideals that contain `p` form a halfspace. -/
theorem isHalfspace_mem_elems (p : P) :
    IsHalfspace (idealGraph P) {S : ConsistentIdeal P | p ∈ S.elems} := by
  classical
  constructor <;> intro S hS T hT U hU <;> rw [mem_geodInterval_idealGraph] at hU
  · exact hU.1 (mem_inter.2 ⟨hS, hT⟩)
  · exact fun hp => (mem_union.1 (hU.2 hp)).elim hS hT

end Ideals

/-! ### The halfspaces of a rooted median graph -/

section Rooted

variable {V : Type*} {G : SimpleGraph V} {v : V}

/-- The nonempty halfspaces that do not contain the vertex `v`. -/
def RootedHalfspace (G : SimpleGraph V) (v : V) : Type _ :=
  {H : Set V // IsHalfspace G H ∧ H.Nonempty ∧ v ∉ H}

/-- Halfspaces that do not contain the root are ordered by reverse inclusion, and disjoint
halfspaces are inconsistent. -/
instance : PosetWithInconsistentPairs (RootedHalfspace G v) where
  le H K := K.1 ⊆ H.1
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := Subtype.ext (h₂.antisymm h₁)
  Inconsistent H K := Disjoint H.1 K.1
  inconsistent_symm h := h.symm
  inconsistent_irrefl H h := H.2.2.1.ne_empty (disjoint_self.1 h)
  inconsistent_mono h h₁ h₂ := h.mono h₁ h₂

theorem RootedHalfspace.le_def {H K : RootedHalfspace G v} : H ≤ K ↔ K.1 ⊆ H.1 := Iff.rfl

theorem RootedHalfspace.inconsistent_def {H K : RootedHalfspace G v} :
    Inconsistent H K ↔ Disjoint H.1 K.1 := Iff.rfl

theorem finite_rootedHalfspace_mem (h : IsMedianGraph G) (x : V) :
    {H : RootedHalfspace G v | x ∈ H.1}.Finite :=
  Set.Finite.of_finite_image ((h.finite_separating x v).subset (by
    rintro _ ⟨H, hH, rfl⟩; exact ⟨H.2.1, hH, H.2.2.2⟩)) Subtype.val_injective.injOn

/-- Only finitely many halfspaces lie below a given one. -/
theorem RootedHalfspace.finite_Iic (h : IsMedianGraph G) (H : RootedHalfspace G v) :
    (Set.Iic H).Finite :=
  (finite_rootedHalfspace_mem h H.2.2.1.some).subset fun _ hK => hK H.2.2.1.some_mem

variable (v) in
/-- The ideal of a vertex `x`: the halfspaces that contain `x` and not the root. -/
noncomputable def rootedIdeal (h : IsMedianGraph G) (x : V) :
    ConsistentIdeal (RootedHalfspace G v) where
  elems := (finite_rootedHalfspace_mem h x).toFinset
  mem_of_le H K hHK hK := by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at *; exact hHK hK
  consistent H hH K hK := by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at *
    exact fun hd => Set.disjoint_left.1 hd hH hK

@[simp] theorem mem_rootedIdeal (h : IsMedianGraph G) {x : V} {H : RootedHalfspace G v} :
    H ∈ (rootedIdeal v h x).elems ↔ x ∈ H.1 := by simp [rootedIdeal]

@[simp] theorem rootedIdeal_root (h : IsMedianGraph G) : rootedIdeal v h v = ⊥ := by
  ext H; simpa using H.2.2.2

theorem rootedIdeal_injective (h : IsMedianGraph G) : Function.Injective (rootedIdeal v h) := by
  intro x y hxy
  have key {H : Set V} (hH : IsHalfspace G H) (hv : v ∉ H) : x ∈ H ↔ y ∈ H := by
    rcases H.eq_empty_or_nonempty with rfl | hne
    · simp
    let K : RootedHalfspace G v := ⟨H, hH, hne, hv⟩
    have hK : K ∈ (rootedIdeal v h x).elems ↔ K ∈ (rootedIdeal v h y).elems := by rw [hxy]
    rwa [mem_rootedIdeal, mem_rootedIdeal] at hK
  refine h.eq_of_forall_mem_iff fun H hH => ?_
  by_cases hv : v ∈ H
  · exact not_iff_not.1 (key hH.compl fun h => h hv)
  · exact key hH hv

theorem rootedIdeal_surjective (h : IsMedianGraph G) : Function.Surjective (rootedIdeal v h) := by
  classical
  intro S
  let s : Finset (Set V) := S.elems.image Subtype.val
  have hs {C : Set V} (hC : C ∈ s) : ∃ hC : IsHalfspace G C ∧ C.Nonempty ∧ v ∉ C,
      (⟨C, hC⟩ : RootedHalfspace G v) ∈ S.elems := by
    obtain ⟨H, hH, rfl⟩ := mem_image.1 hC; exact ⟨H.2, hH⟩
  have hpair : ∀ C ∈ s, ∀ D ∈ s, (C ∩ D).Nonempty := by
    intro C hC D hD
    obtain ⟨hC, hC'⟩ := hs hC
    obtain ⟨hD, hD'⟩ := hs hD
    exact Set.not_disjoint_iff_nonempty_inter.1 (S.consistent hC' hD')
  obtain ⟨x₀, hx₀⟩ := h.exists_mem_forall_of_pairwise_inter s id (fun C hC => (hs hC).1.1.1) hpair
  have hconv : IsGeodConvex G (⋂₀ (s : Set (Set V))) :=
    isGeodConvex_sInter fun C hC => (hs hC).1.1.1
  obtain ⟨g, hg, hgate⟩ := h.exists_gate hconv ⟨x₀, hx₀⟩ v
  refine ⟨g, ConsistentIdeal.ext (Finset.ext fun H => ?_)⟩
  rw [mem_rootedIdeal]
  refine ⟨fun hgH => by_contra fun hHS => ?_, fun hH => hg _ (mem_image_of_mem _ hH)⟩
  have hsub := IsMedianGraph.subset_of_mem_gate hgate H.2.1 H.2.2.2 hgH
  -- the halfspaces of `S` and the complement of `H` have a common point
  have hinter {C : Set V} (hC : C ∈ s) : (C ∩ H.1ᶜ).Nonempty := by
    obtain ⟨hC₁, hC₂⟩ := hs hC
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, ← Set.sdiff_eq, Set.sdiff_eq_empty] at hne
    exact hHS (S.mem_of_le (show H ≤ ⟨C, hC₁⟩ from hne) hC₂)
  obtain ⟨x, hx⟩ := h.exists_mem_forall_of_pairwise_inter (Insert.insert H.1ᶜ s) id (fun C hC => by
      rcases mem_insert.1 hC with rfl | hC
      · exact H.2.1.2
      · exact (hs hC).1.1.1) fun C hC D hD => by
      rcases mem_insert.1 hC with rfl | hC <;> rcases mem_insert.1 hD with rfl | hD
      · exact ⟨v, H.2.2.2, H.2.2.2⟩
      · rw [Set.inter_comm]; exact hinter hD
      · exact hinter hC
      · exact hpair C hC D hD
  exact hx _ (mem_insert_self _ _) (hsub fun C hC => hx C (mem_insert_of_mem hC))

theorem rootedIdeal_covBy (h : IsMedianGraph G) {x y : V} (hxy : G.Adj x y)
    (hd : G.dist v y = G.dist v x + 1) :
    (rootedIdeal v h x).elems ⋖ (rootedIdeal v h y).elems := by
  classical
  have hv : v ∉ side G y x := by rw [mem_side]; omega
  let H : RootedHalfspace G v :=
    ⟨side G y x, h.isHalfspace_side hxy.symm, ⟨y, IsMedianGraph.left_mem_side hxy.symm⟩, hv⟩
  refine Finset.covBy_iff_exists_insert.2 ⟨H, ?_, Finset.ext fun K => ?_⟩
  · rw [mem_rootedIdeal]; exact IsMedianGraph.right_notMem_side y x
  · rw [mem_insert, mem_rootedIdeal, mem_rootedIdeal]
    constructor
    · rintro (rfl | hK)
      · exact IsMedianGraph.left_mem_side hxy.symm
      · by_contra hy
        refine K.2.1.2 (show v ∈ K.1ᶜ from K.2.2.2) hy ?_ hK
        rw [mem_geodInterval, SimpleGraph.dist_eq_one_iff_adj.2 hxy, hd]
    · intro hK
      by_cases hx : x ∈ K.1
      · exact Or.inr hx
      · exact Or.inl (Subtype.ext (h.eq_side K.2.1 hxy.symm hK hx))

theorem adj_of_rootedIdeal_covBy (h : IsMedianGraph G) {x y : V}
    (hc : (rootedIdeal v h x).elems ⋖ (rootedIdeal v h y).elems) : G.Adj x y := by
  classical
  obtain ⟨H, hH, hxy⟩ := Finset.covBy_iff_exists_insert.1 hc
  have hK (K : RootedHalfspace G v) : y ∈ K.1 ↔ K = H ∨ x ∈ K.1 := by
    rw [← mem_rootedIdeal h, ← hxy, mem_insert, mem_rootedIdeal]
  rw [← SimpleGraph.dist_eq_one_iff_adj]
  refine le_antisymm ?_ (h.connected.pos_dist_of_ne ?_)
  · rw [← h.ncard_separating, ← Set.ncard_singleton H.1ᶜ]
    refine Set.ncard_le_ncard ?_ (Set.finite_singleton _)
    rintro K ⟨hK₁, hx, hy⟩
    by_cases hv : v ∈ K
    · have := (hK ⟨Kᶜ, hK₁.compl, ⟨y, hy⟩, fun h => h hv⟩).1 hy
      rcases this with h' | h'
      · rw [Set.mem_singleton_iff, ← h', compl_compl]
      · exact absurd hx h'
    · exact absurd ((hK ⟨K, hK₁, ⟨x, hx⟩, hv⟩).2 (Or.inr hx)) hy
  · rintro rfl
    exact hc.lt.ne rfl

variable (v) in
/-- **Rooted median graphs are graphs of consistent ideals.** A median graph `G` with a root `v` is
isomorphic to the graph of consistent ideals of the poset with inconsistent pairs of the halfspaces
that do not contain `v`. This is one half of Theorem 2.5 of F. Ardila, M. Owen and S. Sullivant,
*Geodesics in CAT(0) cubical complexes*, arXiv:1101.2428, in terms of median graphs; the graph may
be infinite. -/
noncomputable def rootedIso (h : IsMedianGraph G) : G ≃g idealGraph (RootedHalfspace G v) where
  toEquiv := Equiv.ofBijective _ ⟨rootedIdeal_injective h, rootedIdeal_surjective h⟩
  map_rel_iff' {x y} := by
    refine ⟨fun hc => hc.elim (adj_of_rootedIdeal_covBy h) fun hc =>
      (adj_of_rootedIdeal_covBy h hc).symm, fun hxy => ?_⟩
    exact (h.dist_eq_or_of_adj hxy v).imp (rootedIdeal_covBy h hxy) (rootedIdeal_covBy h hxy.symm)

@[simp] theorem rootedIso_apply (h : IsMedianGraph G) (x : V) :
    rootedIso v h x = rootedIdeal v h x := rfl

/-- The root corresponds to the empty ideal. -/
theorem rootedIso_root (h : IsMedianGraph G) : rootedIso v h v = ⊥ := rootedIdeal_root h

end Rooted

/-! ### The poset of the graph of consistent ideals -/

section Inverse

variable {P : Type*} [PosetWithInconsistentPairs P]

/-- The halfspace of the ideals that contain `p`. -/
def halfspaceOfElem (hP : ∀ p : P, (Set.Iic p).Finite) (p : P) :
    RootedHalfspace (idealGraph P) ⊥ :=
  ⟨{S | p ∈ S.elems}, isHalfspace_mem_elems p,
    ⟨ConsistentIdeal.principal p (hP p), by simp⟩, by simp⟩

theorem mem_halfspaceOfElem {hP : ∀ p : P, (Set.Iic p).Finite} {p : P} {S : ConsistentIdeal P} :
    S ∈ (halfspaceOfElem hP p).1 ↔ p ∈ S.elems := Iff.rfl

theorem halfspaceOfElem_le_iff (hP : ∀ p : P, (Set.Iic p).Finite) {p q : P} :
    halfspaceOfElem hP p ≤ halfspaceOfElem hP q ↔ p ≤ q := by
  constructor
  · intro h
    have := h (show ConsistentIdeal.principal q (hP q) ∈ (halfspaceOfElem hP q).1 by
      simp [mem_halfspaceOfElem])
    simpa [mem_halfspaceOfElem] using this
  · exact fun h S hS => S.mem_of_le h hS

/-- Elements are inconsistent if and only if their halfspaces are disjoint. -/
theorem inconsistent_halfspaceOfElem_iff (hP : ∀ p : P, (Set.Iic p).Finite) {p q : P} :
    Inconsistent (halfspaceOfElem hP p) (halfspaceOfElem hP q) ↔ Inconsistent p q := by
  classical
  constructor
  · intro h
    by_contra hpq
    let S := (ConsistentIdeal.principal p (hP p)).sup (ConsistentIdeal.principal q (hP q))
      fun a ha b hb hab => by
        rw [ConsistentIdeal.mem_principal] at ha hb
        exact hpq (inconsistent_mono hab ha hb)
    have h₁ : S ∈ (halfspaceOfElem hP p).1 :=
      mem_union_left _ ((ConsistentIdeal.mem_principal _).2 le_rfl)
    have h₂ : S ∈ (halfspaceOfElem hP q).1 :=
      mem_union_right _ ((ConsistentIdeal.mem_principal _).2 le_rfl)
    exact Set.disjoint_left.1 (RootedHalfspace.inconsistent_def.1 h) h₁ h₂
  · exact fun h => Set.disjoint_left.2 fun S hp hq => S.consistent hp hq h

theorem halfspaceOfElem_surjective (hP : ∀ p : P, (Set.Iic p).Finite) :
    Function.Surjective (halfspaceOfElem hP) := by
  classical
  rintro ⟨H, hH, hne, hbot⟩
  have h := isMedianGraph_idealGraph P
  obtain ⟨g, hg, hgate⟩ := h.exists_gate hH.1 hne ⊥
  obtain ⟨w, hwg, hw⟩ := exists_adj_dist_add_one h.connected
    (show (⊥ : ConsistentIdeal P) ≠ g by rintro rfl; exact hbot hg)
  have hwH : w ∉ H := fun hwH => by
    have := hgate w hwH
    rw [mem_geodInterval] at this
    omega
  have hcard : #w.elems + 1 = #g.elems := by
    rw [dist_idealGraph, dist_idealGraph, ConsistentIdeal.elems_bot] at hw
    simpa only [← bot_eq_empty, bot_symmDiff] using hw
  rcases hwg with hc | hc
  · obtain ⟨p, hp, hpg⟩ := Finset.covBy_iff_exists_insert.1 hc
    refine ⟨p, Subtype.ext ?_⟩
    have hadj : (idealGraph P).Adj g w := Or.inr hc
    change {S : ConsistentIdeal P | p ∈ S.elems} = H
    rw [h.eq_side hH hadj hg hwH]
    exact h.eq_side (isHalfspace_mem_elems p) hadj
      (show p ∈ g.elems by rw [← hpg]; exact mem_insert_self _ _) hp
  · have := card_lt_card hc.lt
    omega

/-- **The poset with inconsistent pairs is determined by its graph of consistent ideals.** If all
principal ideals of `P` are finite, `P` is isomorphic to the poset of the halfspaces that do not
contain the empty ideal; by `inconsistent_halfspaceOfElem_iff` inconsistent pairs correspond to
disjoint halfspaces. This is the other half of Theorem 2.5 of F. Ardila, M. Owen and S. Sullivant,
*Geodesics in CAT(0) cubical complexes*, arXiv:1101.2428, in terms of median graphs. -/
noncomputable def orderIsoRootedHalfspace (hP : ∀ p : P, (Set.Iic p).Finite) :
    P ≃o RootedHalfspace (idealGraph P) ⊥ where
  toEquiv := Equiv.ofBijective (halfspaceOfElem hP) ⟨fun _ _ h => le_antisymm
    ((halfspaceOfElem_le_iff hP).1 h.le) ((halfspaceOfElem_le_iff hP).1 h.ge),
    halfspaceOfElem_surjective hP⟩
  map_rel_iff' := halfspaceOfElem_le_iff hP

@[simp] theorem orderIsoRootedHalfspace_apply (hP : ∀ p : P, (Set.Iic p).Finite) (p : P) :
    orderIsoRootedHalfspace hP p = halfspaceOfElem hP p := rfl

end Inverse

/-! ### Isomorphisms -/

section Iso

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

theorem IsHalfspace.image {H : Set V} (h : IsHalfspace G H) (e : G ≃g G') :
    IsHalfspace G' (e.symm ⁻¹' H) := by
  have key {C : Set V} (hC : IsGeodConvex G C) : IsGeodConvex G' (e.symm ⁻¹' C) := by
    intro x hx y hy z hz
    refine hC hx hy ?_
    rw [mem_geodInterval] at *
    rwa [e.symm.dist_eq, e.symm.dist_eq, e.symm.dist_eq]
  exact ⟨key h.1, key h.2⟩

/-- An isomorphism of posets with inconsistent pairs gives an isomorphism of the graphs of
consistent ideals. -/
def idealGraphCongr {P Q : Type*} [PosetWithInconsistentPairs P] [PosetWithInconsistentPairs Q]
    (e : P ≃o Q) (he : ∀ p q, Inconsistent (e p) (e q) ↔ Inconsistent p q) :
    idealGraph P ≃g idealGraph Q where
  toFun S := ⟨S.elems.map e.toEquiv.toEmbedding, fun p q hpq hq => by
      rw [mem_map_equiv] at *
      exact S.mem_of_le (e.symm.monotone hpq) hq, fun p hp q hq hpq => by
      rw [mem_map_equiv] at *
      exact S.consistent hp hq ((he _ _).1 (by
        rw [show e (e.toEquiv.symm p) = p from e.apply_symm_apply p,
          show e (e.toEquiv.symm q) = q from e.apply_symm_apply q]; exact hpq))⟩
  invFun S := ⟨S.elems.map e.symm.toEquiv.toEmbedding, fun p q hpq hq => by
      rw [mem_map_equiv] at *
      exact S.mem_of_le (e.monotone hpq) hq, fun p hp q hq hpq => by
      rw [mem_map_equiv] at *
      exact S.consistent hp hq ((he _ _).2 hpq)⟩
  left_inv S := by ext p; simp
  right_inv S := by ext p; simp
  map_rel_iff' {S T} := by
    have (A B : Finset P) : A.map e.toEquiv.toEmbedding ⋖ B.map e.toEquiv.toEmbedding ↔ A ⋖ B :=
      apply_covBy_apply_iff (⟨e.toEquiv.finsetCongr, Finset.map_subset_map⟩ : Finset P ≃o Finset Q)
    exact or_congr (this _ _) (this _ _)

/-- **Isomorphism classes of rooted median graphs and of posets with inconsistent pairs agree.** Two
median graphs with roots `v` and `v'` are isomorphic, with `v` going to `v'`, if and only if there
is an isomorphism of the posets of halfspaces that preserves and reflects inconsistent pairs. -/
theorem exists_iso_iff_exists_orderIso (h : IsMedianGraph G) (h' : IsMedianGraph G') (v : V)
    (v' : V') : (∃ e : G ≃g G', e v = v') ↔
      ∃ e : RootedHalfspace G v ≃o RootedHalfspace G' v',
        ∀ H K, Inconsistent (e H) (e K) ↔ Inconsistent H K := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨⟨⟨fun H => ⟨e.symm ⁻¹' H.1, H.2.1.image e, ?_, ?_⟩,
      fun H => ⟨e ⁻¹' H.1, ?_, ?_, H.2.2.2⟩,
      fun H => ?_, fun H => ?_⟩, fun {H K} => ?_⟩, fun H K => ?_⟩
    · obtain ⟨x, hx⟩ := H.2.2.1; exact ⟨e x, by simpa using hx⟩
    · simpa using H.2.2.2
    · exact H.2.1.image e.symm
    · obtain ⟨x, hx⟩ := H.2.2.1; exact ⟨e.symm x, by simpa using hx⟩
    · exact Subtype.ext (by ext x; simp)
    · exact Subtype.ext (by ext x; simp)
    · exact Set.preimage_subset_preimage_iff (by simp [e.symm.surjective.range_eq])
    · exact Set.disjoint_preimage_iff e.symm.surjective
  · rintro ⟨e, he⟩
    refine ⟨((rootedIso v h).trans (idealGraphCongr e he)).trans (rootedIso v' h').symm, ?_⟩
    change (rootedIso v' h').symm (idealGraphCongr e he (rootedIso v h v)) = v'
    rw [rootedIso_root, RelIso.symm_apply_eq, rootedIso_root]
    exact ConsistentIdeal.ext (Finset.map_empty _)

end Iso

end TopComb.CubeComplexes
