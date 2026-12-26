module

public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Order.WithBot
public import TopComb.MatroidGeometry.NestedSetComplex
public import TopComb.Nerve.FiberLemma

/-!
# Nested set complexes of meet-semilattices

Let `P` be a finite meet-semilattice with least element `⊥`. A finite subset `N` of a building set
`G` of `P` is nested if every subset of `N` has a join, and this join is a member of the subset or
not in `G` (`TopComb.MatroidGeometry.IsSemilatticeNestedSet`). The semilattice with a new top
element is a lattice `WithTop P`, and `G` with the new element `⊤` is a building set of this lattice
with the same nested sets. So the theorems on lattices give theorems on semilattices.

* `TopComb.MatroidGeometry.isSemilatticeNestedSet_iff`: the definition of Feichtner and Kozlov: the
  join of at least two pairwise incomparable elements of `N` exists and is not in `G`.
* `TopComb.MatroidGeometry.IsLatticeBuildingSet.withTop`: the building set of `WithTop P`.
* `TopComb.MatroidGeometry.nonempty_homeomorph_semilatticeNestedSetComplex`: **the theorem of
  Feichtner and Müller** for semilattices: the homeomorphism type of the nested set complex does not
  depend on the building set.
* `TopComb.MatroidGeometry.nonempty_homeomorph_semilatticeNestedSetComplex_orderComplex`: it is the
  homeomorphism type of the order complex of the elements different from `⊥`.

The last two statements hold for a lattice in place of `P`; then the complexes have the
nested sets with the element `⊤` as faces, too, and they are contractible.

## References

* E. M. Feichtner and D. N. Kozlov, *Incidence combinatorics of resolutions*, 2004.
* E. M. Feichtner and I. Müller, *On the topology of nested set complexes*, 2005.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.MatroidGeometry

/-! ### Nested sets -/

section Defs

variable {P : Type*} [PartialOrder P] {G : Set P} {M N : Finset P}

/-- A finite subset `N` of `G` is **nested** if every subset of `N` has a join, which is a member of
this subset if it is in `G`. -/
def IsSemilatticeNestedSet (G : Set P) (N : Finset P) : Prop :=
  (N : Set P) ⊆ G ∧ ∀ M ⊆ N, ∃ s, IsLUB (M : Set P) s ∧ (s ∈ G → s ∈ M)

theorem IsSemilatticeNestedSet.mono (h : IsSemilatticeNestedSet G N) (hM : M ⊆ N) :
    IsSemilatticeNestedSet G M :=
  ⟨(Finset.coe_subset.2 hM).trans h.1, fun K hK => h.2 K (hK.trans hM)⟩

/-- **The usual description of nested sets**: the join of at least two pairwise incomparable
elements of `N` exists and is not in `G`. -/
theorem isSemilatticeNestedSet_iff [OrderBot P] (hG : ⊥ ∉ G) :
    IsSemilatticeNestedSet G N ↔ (N : Set P) ⊆ G ∧ ∀ M ⊆ N, 2 ≤ M.card →
      IsAntichain (· ≤ ·) (M : Set P) → ∃ s, IsLUB (M : Set P) s ∧ s ∉ G := by
  classical
  refine ⟨fun h => ⟨h.1, fun M hM hc hanti => ?_⟩, fun h => ⟨h.1, fun M hM => ?_⟩⟩
  · obtain ⟨s, hs, hsG⟩ := h.2 M hM
    refine ⟨s, hs, fun h' => ?_⟩
    obtain ⟨m, hm, hne⟩ := Finset.exists_mem_ne (show 1 < M.card by omega) s
    exact hanti hm (hsG h') hne (hs.1 hm)
  · let K := M.filter fun a => ∀ b ∈ M, a ≤ b → b = a
    have hKM : K ⊆ M := Finset.filter_subset _ _
    have hK : ∀ s, IsLUB (K : Set P) s → IsLUB (M : Set P) s := fun s hs => by
      refine ⟨fun a ha => ?_, fun t ht => hs.2 fun a ha => ht (hKM ha)⟩
      obtain ⟨b, hab, hb⟩ := M.finite_toSet.exists_le_maximal ha
      exact hab.trans (hs.1 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hb.1,
        fun c hc hbc => (hb.eq_of_le hc hbc).symm⟩)))
    have hanti : IsAntichain (· ≤ ·) (K : Set P) := fun a ha b hb hne hab =>
      hne ((Finset.mem_filter.1 ha).2 b (hKM hb) hab).symm
    by_cases hc : 2 ≤ K.card
    · obtain ⟨s, hs, hsG⟩ := h.2 K (hKM.trans hM) hc hanti
      exact ⟨s, hK s hs, fun h' => absurd h' hsG⟩
    · rcases K.eq_empty_or_nonempty with h0 | hne
      · refine ⟨⊥, hK ⊥ ?_, fun h' => absurd h' hG⟩
        rw [h0]
        simp
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (by have := hne.card_pos; omega : K.card = 1)
        refine ⟨a, hK a ?_, fun _ => hKM (ha ▸ Finset.mem_singleton_self a)⟩
        rw [ha]
        simp

/-- **The nested set complex** of a set `G` of elements of a poset: its faces are the nonempty
nested sets. -/
def semilatticeNestedSetComplex (G : Set P) : PreAbstractSimplicialComplex P where
  faces := {N | N.Nonempty ∧ IsSemilatticeNestedSet G N}
  isRelLowerSet_faces := by
    rintro N ⟨hN, h⟩
    exact ⟨hN, fun M hMN hM => ⟨hM, h.mono hMN⟩⟩

theorem mem_semilatticeNestedSetComplex :
    N ∈ semilatticeNestedSetComplex G ↔ N.Nonempty ∧ IsSemilatticeNestedSet G N := Iff.rfl

end Defs

/-! ### The lattice with a new top element -/

variable {P : Type*} [SemilatticeInf P] [OrderBot P] [Finite P] [DecidableEq P]

open Classical in
/-- A finite meet-semilattice with a new top element is a lattice. -/
noncomputable abbrev withTopLattice (P : Type*) [SemilatticeInf P] [Finite P] :
    Lattice (WithTop P) :=
  let _ : Fintype P := .ofFinite P
  { (inferInstance : SemilatticeInf (WithTop P)) with
    sup := fun a b => (Finset.univ.filter fun c => a ≤ c ∧ b ≤ c).inf id
    le_sup_left := fun _ _ => Finset.le_inf fun _ hc => (Finset.mem_filter.1 hc).2.1
    le_sup_right := fun _ _ => Finset.le_inf fun _ hc => (Finset.mem_filter.1 hc).2.2
    sup_le := fun _ _ c hac hbc =>
      Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ c, hac, hbc⟩) }

/-- The set `G` with the new top element. -/
def withTopSet (G : Set P) : Set (WithTop P) := insert ⊤ ((fun p : P => (p : WithTop P)) '' G)

variable {G H : Set P} {M N : Finset P}

omit [SemilatticeInf P] [OrderBot P] [Finite P] [DecidableEq P] in
theorem coe_mem_withTopSet {p : P} : (p : WithTop P) ∈ withTopSet G ↔ p ∈ G := by
  simp [withTopSet]

omit [SemilatticeInf P] [OrderBot P] [Finite P] [DecidableEq P] in
theorem top_mem_withTopSet : ⊤ ∈ withTopSet G := Set.mem_insert _ _

private theorem exists_coe_eq {P : Type*} [PartialOrder P] {q : WithTop P} {p : P}
    (h : q ≤ p) : ∃ q' : P, (q' : WithTop P) = q := by
  induction q using WithTop.recTopCoe with
  | top => exact absurd h (WithTop.not_top_le_coe p)
  | coe q => exact ⟨q, rfl⟩

/-- The isomorphism of intervals `[⊥, p]` in `P` and in `WithTop P`. -/
noncomputable def iicCoeOrderIso {P : Type*} [PartialOrder P] (p : P) :
    Set.Iic p ≃o Set.Iic (p : WithTop P) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun q : Set.Iic p => (⟨(q : P), WithTop.coe_le_coe.2 q.2⟩ : Set.Iic (p : WithTop P)))
    fun _ _ => WithTop.coe_le_coe) fun q => by
      obtain ⟨q', hq'⟩ := exists_coe_eq q.2
      exact ⟨⟨q', WithTop.coe_le_coe.1 (hq' ▸ q.2)⟩, Subtype.ext hq'⟩

theorem coe_iicCoeOrderIso {P : Type*} [PartialOrder P] (p : P) (q : Set.Iic p) :
    (iicCoeOrderIso p q : WithTop P) = (q : P) := rfl

omit [OrderBot P] in
theorem factors_withTopSet_coe (G : Set P) (p : P) : factors (withTopSet G) (p : WithTop P) =
    Finset.univ.image fun g : factors G p => ((g : P) : WithTop P) := by
  ext q
  simp only [mem_factors, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨q, rfl⟩ := exists_coe_eq h2
    exact ⟨q, ⟨⟨coe_mem_withTopSet.1 h1, WithTop.coe_le_coe.1 h2⟩, fun h hh hhp hqh =>
      WithTop.coe_injective (h3 h (coe_mem_withTopSet.2 hh) (WithTop.coe_le_coe.2 hhp)
        (WithTop.coe_le_coe.2 hqh))⟩, rfl⟩
  · rintro ⟨q, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    refine ⟨⟨coe_mem_withTopSet.2 h1, WithTop.coe_le_coe.2 h2⟩, fun h hh hhp hqh => ?_⟩
    obtain ⟨h, rfl⟩ := exists_coe_eq hhp
    exact congrArg _ (h3 h (coe_mem_withTopSet.1 hh) (WithTop.coe_le_coe.1 hhp)
      (WithTop.coe_le_coe.1 hqh))

/-- **A building set `G` of a semilattice `P` gives the building set `G ∪ {⊤}` of the lattice
`WithTop P`.** -/
theorem IsLatticeBuildingSet.withTop (h : IsLatticeBuildingSet G) :
    letI := withTopLattice P
    IsLatticeBuildingSet (withTopSet G) := by
  let _ := withTopLattice P
  refine isLatticeBuildingSet_iff.2 ⟨fun h' => h.bot_notMem (coe_mem_withTopSet.1 h'), fun x => ?_⟩
  induction x using WithTop.recTopCoe with
  | top =>
    rw [factors_eq_singleton top_mem_withTopSet]
    exact isJoinDecomposition_singleton _
  | coe p =>
    obtain ⟨φ, hφ⟩ := h.exists_orderIso p
    let ψ : (∀ g : factors G p, Set.Iic ((g : P) : WithTop P)) ≃o
        (∀ g : factors G p, Set.Iic (g : P)) :=
      { toFun := fun y g => (iicCoeOrderIso (g : P)).symm (y g)
        invFun := fun y g => iicCoeOrderIso (g : P) (y g)
        left_inv := fun y => funext fun g => OrderIso.apply_symm_apply _ _
        right_inv := fun y => funext fun g => OrderIso.symm_apply_apply _ _
        map_rel_iff' := forall_congr' fun g => (iicCoeOrderIso (g : P)).symm.le_iff_le }
    rw [factors_withTopSet_coe]
    refine isJoinDecomposition_image_of_orderIso ((ψ.trans φ).trans (iicCoeOrderIso p)) fun g => ?_
    have hψ : ψ (Function.update ⊥ g ⊤) = Function.update ⊥ g ⊤ := by
      funext e
      change (iicCoeOrderIso (e : P)).symm _ = _
      by_cases he : e = g
      · subst he
        rw [Function.update_self, Function.update_self]
        exact OrderIso.map_top _
      · rw [Function.update_of_ne he, Function.update_of_ne he]
        exact OrderIso.map_bot _
    change ((φ (ψ (Function.update ⊥ g ⊤)) : P) : WithTop P) = _
    rw [hψ, hφ]

omit [DecidableEq P] in
theorem sup_map_coe_eq_iff (M : Finset P) (s : P) :
    letI := withTopLattice P
    (M.map ⟨((↑) : P → WithTop P), WithTop.coe_injective⟩).sup id = (s : WithTop P) ↔
      IsLUB (M : Set P) s := by
  let _ := withTopLattice P
  have key : ∀ t : WithTop P, (M.map ⟨((↑) : P → WithTop P), WithTop.coe_injective⟩).sup id ≤ t ↔
      ∀ m ∈ M, (m : WithTop P) ≤ t := fun t => by
    rw [Finset.sup_le_iff]
    simp
  constructor
  · intro h
    refine ⟨fun m hm => WithTop.coe_le_coe.1 ((key s).1 h.le m hm), fun t ht => ?_⟩
    exact WithTop.coe_le_coe.1 (h ▸ (key t).2 fun m hm => WithTop.coe_le_coe.2 (ht hm))
  · intro h
    refine le_antisymm ((key s).2 fun m hm => WithTop.coe_le_coe.2 (h.1 hm)) ?_
    have h1 := (key _).1 (le_refl ((M.map ⟨((↑) : P → WithTop P), WithTop.coe_injective⟩).sup id))
    generalize (M.map ⟨((↑) : P → WithTop P), WithTop.coe_injective⟩).sup id = t at h1 ⊢
    induction t using WithTop.recTopCoe with
    | top => exact le_top
    | coe t => exact WithTop.coe_le_coe.2 (h.2 fun m hm => WithTop.coe_le_coe.1 (h1 m hm))

omit [DecidableEq P] in
/-- The nested sets of `G` are the nested sets of `G ∪ {⊤}` without `⊤`. -/
theorem isNestedSet_withTopSet_iff :
    letI := withTopLattice P
    IsNestedSet (withTopSet G) (N.map ⟨((↑) : P → WithTop P), WithTop.coe_injective⟩) ↔
      IsSemilatticeNestedSet G N := by
  let _ := withTopLattice P
  constructor
  · refine fun h => ⟨fun p hp => coe_mem_withTopSet.1 (h.1 (Finset.mem_map_of_mem _ hp)),
      fun M hM => ?_⟩
    have h1 := h.2 _ (Finset.map_subset_map.2 hM)
    have hne : (M.map ⟨((↑) : P → WithTop P), WithTop.coe_injective⟩).sup id ≠ ⊤ := fun h' => by
      rw [h'] at h1
      obtain ⟨m, -, hm⟩ := Finset.mem_map.1 (h1 top_mem_withTopSet)
      exact WithTop.coe_ne_top hm
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hne
    refine ⟨s, (sup_map_coe_eq_iff M s).1 hs.symm, fun hsG => ?_⟩
    rw [← hs] at h1
    exact (Finset.mem_map' (⟨((↑) : P → WithTop P), WithTop.coe_injective⟩ : P ↪ WithTop P)).1
      (h1 (coe_mem_withTopSet.2 hsG))
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq => ?_, fun M' hM' => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hq)
      exact coe_mem_withTopSet.2 (h1 hp)
    · obtain ⟨M, hM, rfl⟩ := Finset.subset_map_iff.1 hM'
      obtain ⟨s, hs, hsG⟩ := h2 M hM
      rw [(sup_map_coe_eq_iff M s).2 hs]
      exact fun h => Finset.mem_map_of_mem _ (hsG (coe_mem_withTopSet.1 h))

/-- The nested set complex of `G` is the nested set complex of `G ∪ {⊤}` in the lattice `WithTop P`.
-/
theorem map_semilatticeNestedSetComplex (G : Set P) :
    letI := withTopLattice P
    (semilatticeNestedSetComplex G).map ((↑) : P → WithTop P) =
      nestedSetComplex (withTopSet G) := by
  let _ := withTopLattice P
  classical
  refine SetLike.ext fun N => ?_
  rw [mem_nestedSetComplex, mem_map_iff]
  constructor
  · rintro ⟨M, ⟨h1, h2⟩, rfl⟩
    refine ⟨h1.image _, by simp, ?_⟩
    have := isNestedSet_withTopSet_iff.2 h2
    rwa [Finset.map_eq_image] at this
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨M, rfl⟩ : ∃ M : Finset P, M.image ((↑) : P → WithTop P) = N := by
      refine ⟨N.preimage _ WithTop.coe_injective.injOn, ?_⟩
      rw [Finset.image_preimage, Finset.filter_true_of_mem]
      exact fun q hq => WithTop.ne_top_iff_exists.1 fun h => h2 (h ▸ hq)
    refine ⟨M, ⟨Finset.image_nonempty.1 h1, isNestedSet_withTopSet_iff.1 ?_⟩, rfl⟩
    rwa [Finset.map_eq_image]

theorem nonempty_homeomorph_withTopSet (G : Set P) :
    letI := withTopLattice P
    Nonempty (Nerve.Poly (semilatticeNestedSetComplex G) ≃ₜ
      Nerve.Poly (nestedSetComplex (withTopSet G))) := by
  let _ := withTopLattice P
  exact ⟨(Nerve.relabelHomeomorph _ ⟨((↑) : P → WithTop P), WithTop.coe_injective⟩).trans
    (Nerve.congrHomeomorph (map_semilatticeNestedSetComplex G))⟩

/-- **The theorem of Feichtner and Müller**: the homeomorphism type of the nested set complex of a
finite meet-semilattice does not depend on the building set. -/
theorem nonempty_homeomorph_semilatticeNestedSetComplex (hG : IsLatticeBuildingSet G)
    (hH : IsLatticeBuildingSet H) : Nonempty (Nerve.Poly (semilatticeNestedSetComplex G) ≃ₜ
      Nerve.Poly (semilatticeNestedSetComplex H)) := by
  let _ := withTopLattice P
  obtain ⟨e⟩ := nonempty_homeomorph_withTopSet G
  obtain ⟨f⟩ := nonempty_homeomorph_withTopSet H
  obtain ⟨g⟩ := nonempty_homeomorph_nestedSetComplex hG.withTop hH.withTop top_mem_withTopSet
    top_mem_withTopSet
  exact ⟨(e.trans g).trans f.symm⟩

/-- **The nested set complex of a finite meet-semilattice is homeomorphic to the order complex of
the elements different from `⊥`**, for every building set. -/
theorem nonempty_homeomorph_semilatticeNestedSetComplex_orderComplex (hG : IsLatticeBuildingSet G) :
    Nonempty (Nerve.Poly (semilatticeNestedSetComplex G) ≃ₜ
      Nerve.Poly (orderComplex {x : P // x ≠ ⊥}).toPreAbstractSimplicialComplex) := by
  let _ := withTopLattice P
  obtain ⟨e⟩ := nonempty_homeomorph_withTopSet G
  obtain ⟨g⟩ := nonempty_homeomorph_nestedSetComplex_orderComplex hG.withTop top_mem_withTopSet
  let f : {x : P // x ≠ ⊥} ≃o {x : WithTop P // x ≠ ⊥ ∧ x ≠ ⊤} :=
    RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun x : {x : P // x ≠ ⊥} =>
      (⟨(x : P), fun h => x.2 (WithTop.coe_injective h), WithTop.coe_ne_top⟩ :
        {x : WithTop P // x ≠ ⊥ ∧ x ≠ ⊤})) fun _ _ => WithTop.coe_le_coe) fun x => by
      obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.1 x.2.2
      exact ⟨⟨p, fun h => x.2.1 (by rw [← hp, h]; rfl)⟩, Subtype.ext hp⟩
  exact ⟨((e.trans g).trans (Nerve.realizationHomeomorph _).symm).trans
    ((Nerve.orderComplexHomeomorphOfOrderIso f.symm).trans (Nerve.realizationHomeomorph _))⟩

end TopComb.MatroidGeometry
