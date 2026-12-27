module

public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Rat.Floor
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TopComb.CohenMacaulay.Shellable
public import TopComb.ConnectedMaps.Gluing
public import TopComb.Connectivity.NerveConn
public import TopComb.Index.Conn

/-!
# Connectivity of deleted joins of matroids

Let `M i`, for `i` in a finite set `ι`, be matroids on the same set `α`. The simplices of the
deleted join of the complexes of independent sets are the disjoint unions `⋃ i, σ i × {i}` of
pairwise disjoint sets `σ i`, where `σ i` is independent in `M i`. The lower bound for its
connectivity is due to I. Bárány, G. Kalai and R. Meshulam, *A Tverberg type theorem for matroids*,
arXiv:1607.01599.

* `TopComb.matroidDeletedJoin M`: the deleted join, on the vertices `⟨v, i⟩ : Σ _ : α, ι`.
* `TopComb.deletion_matroidDeletedJoin`, `TopComb.link_matroidDeletedJoin`: deletions and links of
  vertices are deleted joins of deletions and contractions of the matroids.
* `TopComb.isConnBelow_matroidDeletedJoin`, `TopComb.connGE_matroidDeletedJoin`: **if `A i` are
  pairwise disjoint sets such that `A i` is a union of `m` independent sets of `M i`, the deleted
  join is `(⌈(∑ i, #(A i)) / (m + 1)⌉ - 2)`-connected.**
* `TopComb.isConnBelow_matroidDeletedJoin_of_disjoint_isBase`,
  `TopComb.connGE_matroidDeletedJoin_of_disjoint_isBase`: the `k`-fold deleted join of one matroid
  of rank `r` with `b` disjoint bases has connectivity at least `b * r / (⌈b / k⌉ + 1) - 2`.

The proof is an induction on the number of vertices. If some vertex `⟨v, i⟩` has `v ∉ A i`, then the
deletion of this vertex and its link satisfy the assumptions, the link with a sum of cardinalities
that is smaller by at most `m + 1`. Otherwise the deleted join is the complex of a direct sum of
matroids, whose rank is at least `(∑ i, #(A i)) / m`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopologicalSpace TopComb.NerveConn
open scoped Matroid

namespace TopComb

variable {α ι : Type*}

/-! ### The complex -/

/-- **The deleted join of matroids** `M i` on the same set `α`: a face is a nonempty finite set `σ`
of pairs `⟨v, i⟩` such that no `v` occurs in two pairs of `σ` and, for every `i`, the set of all `v`
with `⟨v, i⟩ ∈ σ` is independent in `M i`. -/
def matroidDeletedJoin (M : ι → Matroid α) : PreAbstractSimplicialComplex (Σ _ : α, ι) where
  faces := {σ | σ.Nonempty ∧ Set.InjOn Sigma.fst (σ : Set (Σ _ : α, ι)) ∧
    ∀ i, (M i).Indep {v | ⟨v, i⟩ ∈ σ}}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτσ hτ => ⟨hτ, hσ.2.1.mono (coe_subset.2 hτσ),
    fun i => (hσ.2.2 i).subset fun _ hv => hτσ hv⟩⟩

variable {M : ι → Matroid α}

theorem mem_matroidDeletedJoin {σ : Finset (Σ _ : α, ι)} :
    σ ∈ matroidDeletedJoin M ↔ σ.Nonempty ∧ Set.InjOn Sigma.fst (σ : Set (Σ _ : α, ι)) ∧
      ∀ i, (M i).Indep {v | ⟨v, i⟩ ∈ σ} := Iff.rfl

/-- The vertices of the deleted join are the pairs `⟨v, i⟩` such that `v` is not a loop of `M i`. -/
theorem singleton_mem_matroidDeletedJoin {v : α} {i : ι} :
    ({⟨v, i⟩} : Finset (Σ _ : α, ι)) ∈ matroidDeletedJoin M ↔ (M i).IsNonloop v := by
  rw [mem_matroidDeletedJoin, ← Matroid.indep_singleton]
  have h : {u | (⟨u, i⟩ : Σ _ : α, ι) ∈ ({⟨v, i⟩} : Finset (Σ _ : α, ι))} = {v} := by
    ext u; simp
  refine ⟨fun hσ => h ▸ hσ.2.2 i, fun hv => ⟨singleton_nonempty _, by simp, fun j => ?_⟩⟩
  by_cases hj : j = i
  · subst hj; rwa [h]
  · have h' : {u | (⟨u, j⟩ : Σ _ : α, ι) ∈ ({⟨v, i⟩} : Finset (Σ _ : α, ι))} = ∅ := by
      ext u; simp [hj]
    exact h' ▸ (M j).empty_indep

section DeletionLink

variable [DecidableEq ι]

/-- The deletion of the vertex `⟨v, i₀⟩` is the deleted join with `M i₀ ＼ {v}` in place of
`M i₀`. -/
theorem deletion_matroidDeletedJoin (M : ι → Matroid α) (v : α) (i₀ : ι) :
    deletion (matroidDeletedJoin M) {⟨v, i₀⟩} =
      matroidDeletedJoin fun i => if i = i₀ then M i ＼ {v} else M i := by
  refine SetLike.ext fun σ => ?_
  rw [mem_deletion, mem_matroidDeletedJoin, mem_matroidDeletedJoin, and_assoc, and_assoc,
    singleton_subset_iff]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h i => ?_, fun h => ⟨fun i => ?_, ?_⟩⟩
  · split_ifs with hi
    · subst hi
      exact Matroid.deleteElem_indep_iff.2 ⟨h.1 i, h.2⟩
    · exact h.1 i
  · have := h i
    split_ifs at this with hi
    exacts [(Matroid.deleteElem_indep_iff.1 this).1, this]
  · have := h i₀
    rw [ite_eq_left rfl] at this
    exact (Matroid.deleteElem_indep_iff.1 this).2

/-- The link of the vertex `⟨v, i₀⟩` is the deleted join of the contraction `M i₀ ／ {v}` and the
deletions `M i ＼ {v}` for `i ≠ i₀`. -/
theorem link_matroidDeletedJoin [DecidableEq α] {v : α} {i₀ : ι} (hv : (M i₀).IsNonloop v) :
    link (matroidDeletedJoin M) {⟨v, i₀⟩} =
      matroidDeletedJoin fun i => if i = i₀ then M i ／ {v} else M i ＼ {v} := by
  refine SetLike.ext fun σ => ?_
  rw [mem_link_nonempty, mem_matroidDeletedJoin, mem_matroidDeletedJoin, disjoint_singleton_right]
  have h₀ : {u | (⟨u, i₀⟩ : Σ _ : α, ι) ∈ σ ∪ {⟨v, i₀⟩}} = insert v {u | ⟨u, i₀⟩ ∈ σ} := by
    ext u; simp
  have h₁ : ∀ i ≠ i₀, {u | (⟨u, i⟩ : Σ _ : α, ι) ∈ σ ∪ {⟨v, i₀⟩}} = {u | ⟨u, i⟩ ∈ σ} := by
    intro i hi; ext u; simp [hi]
  refine and_congr_right fun hne => ⟨fun ⟨h1, _, h2, h3⟩ => ⟨?_, fun i => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · exact h2.mono (coe_subset.2 subset_union_left)
  · split_ifs with hi
    · subst hi
      exact hv.contractElem_indep_iff.2 ⟨h1, h₀ ▸ h3 i⟩
    · refine Matroid.deleteElem_indep_iff.2 ⟨h₁ i hi ▸ h3 i, fun hvi => hi ?_⟩
      have := h2 (mem_coe.2 (mem_union_left _ hvi)) (mem_coe.2 (mem_union_right _
        (mem_singleton_self _))) rfl
      exact congrArg Sigma.snd this
  · have hi₀ := h2 i₀
    rw [ite_eq_left rfl, hv.contractElem_indep_iff] at hi₀
    have hvi : ∀ i, (⟨v, i⟩ : Σ _ : α, ι) ∉ σ := by
      intro i
      by_cases hi : i = i₀
      · exact hi ▸ hi₀.1
      · have := h2 i
        rw [ite_eq_right hi, Matroid.deleteElem_indep_iff] at this
        exact this.2
    refine ⟨hi₀.1, hne.mono subset_union_left, ?_, fun i => ?_⟩
    · rw [coe_union, coe_singleton, Set.union_singleton, Set.injOn_insert (hvi i₀)]
      refine ⟨h1, ?_⟩
      rintro ⟨⟨u, i⟩, hu, rfl⟩
      exact hvi i hu
    · by_cases hi : i = i₀
      · subst hi
        rw [h₀]
        exact hi₀.2
      · have := h2 i
        rw [ite_eq_right hi, Matroid.deleteElem_indep_iff] at this
        rw [h₁ i hi]
        exact this.1

end DeletionLink

/-! ### Direct sums -/

/-- The direct sum of the matroids `M i` as a matroid on the pairs `⟨v, i⟩`. -/
def matroidCopySum (M : ι → Matroid α) : Matroid (Σ _ : α, ι) :=
  (Matroid.sum' M).mapEquiv ((Equiv.prodComm ι α).trans (Equiv.sigmaEquivProd α ι).symm)

theorem indep_matroidCopySum {I : Set (Σ _ : α, ι)} :
    (matroidCopySum M).Indep I ↔ ∀ i, (M i).Indep {v | ⟨v, i⟩ ∈ I} := by
  rw [matroidCopySum, Matroid.mapEquiv_indep_iff, Matroid.sum'_indep_iff]
  refine forall_congr' fun i => iff_of_eq (congrArg _ (Set.ext fun v => ?_))
  constructor
  · rintro ⟨⟨u, j⟩, h, h'⟩
    cases h'
    exact h
  · exact fun h => ⟨⟨v, i⟩, h, rfl⟩

instance finite_matroidCopySum [Finite ι] [∀ i, (M i).Finite] : (matroidCopySum M).Finite := by
  have : (Matroid.sum' M).Finite := ⟨by
    rw [Matroid.sum'_ground_eq]
    exact Set.finite_iUnion fun i => (M i).ground_finite.image _⟩
  exact inferInstanceAs ((Matroid.sum' M).mapEquiv _).Finite

/-! ### The bound -/

section Bound

variable [Fintype ι]

/-- If the sets `C i j` are independent in `M i` and contain all elements that are not loops of
`M i`, and no element belongs to two of them, the deleted join is the complex of a direct sum. -/
private theorem isConnBelow_of_covering [∀ i, (M i).Finite] {m c : ℕ} {C : ι → Fin m → Finset α}
    (hC : ∀ i j, (M i).Indep (C i j))
    (hd : ∀ i j i' j' v, v ∈ C i j → v ∈ C i' j' → i = i' ∧ j = j')
    (hc : (m + 1) * c < ∑ i, ∑ j, #(C i j)) (hcov : ∀ i v, (M i).IsNonloop v → ∃ j, v ∈ C i j) :
    IsConnBelow c (Nerve.Poly (matroidDeletedJoin M)) := by
  classical
  have hK : matroidDeletedJoin M = matroidComplex (matroidCopySum M) := by
    refine SetLike.ext fun σ => ?_
    rw [mem_matroidDeletedJoin, mem_matroidComplex, indep_matroidCopySum]
    refine and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rintro ⟨v, i⟩ hv ⟨w, i'⟩ hw (rfl : v = w)
    obtain ⟨j, hj⟩ := hcov i v ((h i).isNonloop_of_mem hv)
    obtain ⟨j', hj'⟩ := hcov i' v ((h i').isNonloop_of_mem hw)
    rw [(hd i j i' j' v hj hj').1]
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 ((matroidCopySum M).eRank_ne_top_iff.2 inferInstance)
  have hcard : ∀ j, ∑ i, #(C i j) ≤ r := by
    intro j
    let T : Finset (Σ _ : α, ι) := ((univ : Finset ι).sigma fun i => C i j).map
      ⟨fun p => ⟨p.2, p.1⟩, fun p q h => by cases p; cases q; cases h; rfl⟩
    have hT : (matroidCopySum M).Indep (T : Set (Σ _ : α, ι)) := by
      refine indep_matroidCopySum.2 fun i => (hC i j).subset fun v hv => ?_
      obtain ⟨⟨i', u⟩, hu, h⟩ := mem_map.1 (mem_coe.1 hv)
      cases h
      exact (mem_sigma.1 hu).2
    have h := hT.encard_le_eRank
    rw [← hr, Set.encard_coe_eq_coe_finsetCard, card_map, card_sigma] at h
    exact_mod_cast h
  have hsum : ∑ i, ∑ j, #(C i j) ≤ m * r := by
    rw [sum_comm]
    simpa using sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin m))) => hcard j
  have hcr : c < r := by
    by_contra hrc
    have : m * r ≤ (m + 1) * c := Nat.mul_le_mul (Nat.le_succ m) (not_lt.1 hrc)
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
  have hd' : (matroidCopySum M).eRank = d + 1 := by simpa using hr.symm
  rw [hK]
  refine (isConnBelow_poly_of_isShellable (isShellable_matroidComplex hd') fun h => ?_).mono
    (by omega : c ≤ d)
  rw [matroidComplex_eq_bot_iff, hd'] at h
  exact absurd h (by simp)

/-- An element `v` that is not a loop can be added to every independent set after the removal of at
most one element. -/
private theorem exists_subset_insert_indep {N : Matroid α} {v : α} (hv : N.IsNonloop v)
    {C : Finset α} (hC : N.Indep C) :
    ∃ D ⊆ C, v ∉ D ∧ N.Indep (insert v (D : Set α)) ∧ #C ≤ #D + 1 := by
  classical
  obtain ⟨I, hI, hvI⟩ := (Matroid.indep_singleton.2 hv).subset_isBasis_of_subset
    (Set.singleton_subset_iff.2 (Set.mem_insert v (C : Set α)))
    (Set.insert_subset hv.mem_ground hC.subset_ground)
  have hvI' : v ∈ I := hvI rfl
  have hfin : I.Finite := (C.finite_toSet.insert v).subset hI.subset
  have hcard : #C ≤ #hfin.toFinset := by
    have h := hC.encard_le_eRk_of_subset (Set.subset_insert v (C : Set α))
    rw [← hI.encard_eq_eRk, hfin.encard_eq_coe_toFinset_card, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  refine ⟨hfin.toFinset.erase v, fun u hu => ?_, notMem_erase _ _, ?_, ?_⟩
  · obtain ⟨huv, hu⟩ := mem_erase.1 hu
    exact (hI.subset (hfin.mem_toFinset.1 hu)).resolve_left huv
  · rw [coe_erase, hfin.coe_toFinset, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hvI']
    exact hI.indep
  · rwa [card_erase_add_one (hfin.mem_toFinset.2 hvI')]

/-- The bound for a family of independent sets `C i j` of `M i` such that no element belongs to two
of them. -/
private theorem isConnBelow_of_family (n : ℕ) {m : ℕ} : ∀ {c : ℕ} (M : ι → Matroid α)
    [∀ i, (M i).Finite] (C : ι → Fin m → Finset α), (∀ i j, (M i).Indep (C i j)) →
    (∀ i j i' j' v, v ∈ C i j → v ∈ C i' j' → i = i' ∧ j = j') →
    (m + 1) * c < ∑ i, ∑ j, #(C i j) → {x : Σ _ : α, ι | (M x.2).IsNonloop x.1}.ncard = n →
    IsConnBelow c (Nerve.Poly (matroidDeletedJoin M)) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c M hM C hC hd hc hn
  by_cases hcov : ∀ i v, (M i).IsNonloop v → ∃ j, v ∈ C i j
  · exact isConnBelow_of_covering hC hd hc hcov
  push Not at hcov
  obtain ⟨i₀, v, hv, hvC⟩ := hcov
  have hvK := singleton_mem_matroidDeletedJoin.2 hv
  rcases c with _ | c
  · exact (isConnBelow_zero _).2 (nonempty_poly_of_mem hvK)
  have hfin : {x : Σ _ : α, ι | (M x.2).IsNonloop x.1}.Finite :=
    (matroidCopySum M).ground_finite.subset fun x hx => by
      have : (matroidCopySum M).Indep {x} := by
        have := (singleton_mem_matroidDeletedJoin.2 hx).2.2
        exact indep_matroidCopySum.2 (by simpa using this)
      exact this.subset_ground rfl
  suffices h : IsConnBelow (c + 1) (Nerve.Poly (deletion (matroidDeletedJoin M) {⟨v, i₀⟩})) ∧
      IsConnBelow c (Nerve.Poly (link (matroidDeletedJoin M) {⟨v, i₀⟩})) by
    -- the complex is the union of the deletion and the closed star, a cone over the link
    have h1 := ConnectedMaps.isConnBelow_poly_sup ⊤ h.1 (isConnBelow_poly_of_isCone ⊤
      (PreAbstractSimplicialComplex.le_top _) (isCone_closedStar hvK (mem_singleton_self _)) _)
      (by rw [inf_comm, closedStar_inf_deletion_singleton]; exact h.2)
    rwa [sup_comm, closedStar_sup_deletion] at h1
  constructor
  · -- the deletion
    rw [deletion_matroidDeletedJoin]
    have hfin' : ∀ i, (if i = i₀ then M i ＼ {v} else M i).Finite := fun i => by
      split_ifs <;> infer_instance
    refine ih _ ?_ _ C (fun i j => ?_) hd hc rfl
    · rw [← hn]
      refine Set.ncard_lt_ncard ⟨fun x hx => ?_, fun h => ?_⟩ hfin
      · simp only [Set.mem_ofPred_eq] at hx ⊢
        split_ifs at hx
        exacts [hx.of_delete, hx]
      · have := h (show (⟨v, i₀⟩ : Σ _ : α, ι) ∈ _ from hv)
        simp [Matroid.delete_isNonloop_iff] at this
    · split_ifs with hi
      · subst hi
        exact Matroid.deleteElem_indep_iff.2 ⟨hC i j, hvC j⟩
      · exact hC i j
  · -- the link
    rw [link_matroidDeletedJoin hv]
    have hfin' : ∀ i, (if i = i₀ then M i ／ {v} else M i ＼ {v}).Finite := fun i => by
      split_ifs <;> infer_instance
    have hD : ∀ i j, ∃ D ⊆ C i j, (if i = i₀ then M i ／ {v} else M i ＼ {v}).Indep D ∧
        #(C i j) ≤ #D + ((if i = i₀ then 1 else 0) + if v ∈ C i j then 1 else 0) := by
      intro i j
      split_ifs with hi hvi hvi
      · exact absurd hvi (hi ▸ hvC j)
      · subst hi
        obtain ⟨D, hDC, hvD, hD, hcard⟩ := exists_subset_insert_indep hv (hC i j)
        exact ⟨D, hDC, hv.contractElem_indep_iff.2 ⟨hvD, hD⟩, hcard⟩
      · exact ⟨(C i j).erase v, erase_subset _ _, Matroid.deleteElem_indep_iff.2
          ⟨(hC i j).subset (coe_subset.2 (erase_subset _ _)), notMem_erase v _⟩,
          by rw [zero_add, card_erase_add_one hvi]⟩
      · exact ⟨C i j, subset_rfl, Matroid.deleteElem_indep_iff.2 ⟨hC i j, hvi⟩, le_rfl⟩
    choose D hDC hDi hDcard using hD
    refine ih _ ?_ _ D hDi (fun i j i' j' u hu hu' => hd i j i' j' u (hDC _ _ hu) (hDC _ _ hu')) ?_
      rfl
    · rw [← hn]
      refine Set.ncard_lt_ncard ⟨fun x hx => ?_, fun h => ?_⟩ hfin
      · simp only [Set.mem_ofPred_eq] at hx ⊢
        split_ifs at hx
        exacts [hx.of_contract, hx.of_delete]
      · have := h (show (⟨v, i₀⟩ : Σ _ : α, ι) ∈ _ from hv)
        simp only [Set.mem_ofPred_eq, ite_true] at this
        exact this.mem_ground.2 rfl
    · have h1 : ∑ i, ∑ j : Fin m, (if i = i₀ then 1 else 0) = m := by simp
      have h2 : ∑ i, ∑ j, (if v ∈ C i j then 1 else 0) ≤ 1 := by
        rw [← sum_product', ← card_filter, card_le_one]
        intro p hp q hq
        obtain ⟨h, h'⟩ := hd _ _ _ _ v (mem_filter.1 hp).2 (mem_filter.1 hq).2
        exact Prod.ext h h'
      have h3 := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) =>
        sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin m))) => hDcard i j
      simp only [sum_add_distrib] at h3
      rw [h1] at h3
      have h4 : (m + 1) * (c + 1) = (m + 1) * c + (m + 1) := by ring
      omega

/-- **Connectivity of deleted joins of matroids**, Claim 2 of arXiv:1607.01599, without rounding.
Let `A i` be pairwise disjoint finite sets such that `A i` is covered by `m` independent sets of
`M i`. If `(m + 1) * c < ∑ i, #(A i)`, the deleted join of the matroids `M i` is
`(c - 1)`-connected. -/
theorem isConnBelow_matroidDeletedJoin (M : ι → Matroid α) [∀ i, (M i).Finite] {A : ι → Finset α}
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) {m c : ℕ}
    (hC : ∀ i, ∃ C : Fin m → Set α, (∀ j, (M i).Indep (C j)) ∧ (A i : Set α) ⊆ ⋃ j, C j)
    (hc : (m + 1) * c < ∑ i, #(A i)) :
    IsConnBelow c (Nerve.Poly (matroidDeletedJoin M)) := by
  classical
  choose C hCi hAC using hC
  have hne : Nonempty (Fin m) := by
    by_contra hm
    rw [not_nonempty_iff] at hm
    refine absurd hc (not_lt.2 ?_)
    rw [sum_eq_zero fun i _ => ?_]
    · exact Nat.zero_le _
    · rw [card_eq_zero, ← coe_eq_empty, ← Set.subset_empty_iff]
      simpa using hAC i
  have hg : ∀ i a, ∃ j, a ∈ A i → a ∈ C i j := fun i a => by
    by_cases ha : a ∈ A i
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hAC i ha)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨hne.some, fun h => absurd h ha⟩
  choose g hg using hg
  refine isConnBelow_of_family _ M (fun i j => {a ∈ A i | g i a = j}) (fun i j => ?_) ?_ ?_ rfl
  · refine (hCi i j).subset fun a ha => ?_
    obtain ⟨ha', rfl⟩ := mem_filter.1 (mem_coe.1 ha)
    exact hg i a ha'
  · intro i j i' j' v hv hv'
    obtain ⟨h1, h2⟩ := mem_filter.1 hv
    obtain ⟨h1', h2'⟩ := mem_filter.1 hv'
    have hi : i = i' := by
      by_contra hi
      exact disjoint_left.1 (hA hi) h1 h1'
    subst hi
    exact ⟨rfl, h2.symm.trans h2'⟩
  · refine hc.trans_eq (sum_congr rfl fun i _ => ?_)
    exact card_eq_sum_card_fiberwise fun _ _ => mem_univ _

/-- **Connectivity of deleted joins of matroids**, Claim 2 of arXiv:1607.01599. Let `M i` be
matroids on the same set, and let `A i` be pairwise disjoint finite sets such that `A i` is covered
by `m` independent sets of `M i`. Then the deleted join of the matroids `M i` is
`(⌈(∑ i, #(A i)) / (m + 1)⌉ - 2)`-connected. -/
theorem connGE_matroidDeletedJoin (M : ι → Matroid α) [∀ i, (M i).Finite] {A : ι → Finset α}
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) {m : ℕ}
    (hC : ∀ i, ∃ C : Fin m → Set α, (∀ j, (M i).Indep (C j)) ∧ (A i : Set α) ⊆ ⋃ j, C j) :
    ConnGE (Nerve.Poly (matroidDeletedJoin M)) (⌈((∑ i, #(A i) : ℕ) : ℚ) / (m + 1)⌉ - 2) := by
  intro c hc
  refine isConnBelow_matroidDeletedJoin M hA hC ?_
  have h : (c : ℤ) < ⌈((∑ i, #(A i) : ℕ) : ℚ) / (m + 1)⌉ := by omega
  rw [Int.lt_ceil, lt_div_iff₀ (by positivity)] at h
  rw [mul_comm]
  exact_mod_cast h

/-! ### One matroid with disjoint bases -/

/-- The `k`-fold deleted join of a matroid of rank `r` with `b` pairwise disjoint bases, where
`b ≤ k * m`: if `(m + 1) * c < b * r`, it is `(c - 1)`-connected. -/
theorem isConnBelow_matroidDeletedJoin_of_disjoint_isBase (M : Matroid α) [M.Finite] {r : ℕ}
    (hr : M.eRank = r) {b k m c : ℕ} {B : Fin b → Set α} (hB : ∀ j, M.IsBase (B j))
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j)) (hb : b ≤ k * m)
    (hc : (m + 1) * c < b * r) :
    IsConnBelow c (Nerve.Poly (matroidDeletedJoin fun _ : Fin k => M)) := by
  classical
  have hBfin : ∀ j, (B j).Finite := fun j => M.ground_finite.subset (hB j).subset_ground
  let e : Fin b ↪ Fin k × Fin m := (Fin.castLEEmb hb).trans finProdFinEquiv.symm.toEmbedding
  let A : Fin k → Finset α := fun i => ({j | (e j).1 = i} : Finset (Fin b)).biUnion
    fun j => (hBfin j).toFinset
  have hd : ∀ {j j' v}, v ∈ B j → v ∈ B j' → j = j' := fun {j j' v} h h' => by
    by_contra hj
    exact Set.disjoint_left.1 (hdisj hj) h h'
  have hcard : ∀ j, #(hBfin j).toFinset = r := fun j => by
    have h := (hB j).encard_eq_eRank
    rw [hr, (hBfin j).encard_eq_coe_toFinset_card] at h
    exact_mod_cast h
  refine isConnBelow_matroidDeletedJoin (fun _ => M) (A := A) (m := m) (fun i i' hi => ?_)
    (fun i => ⟨fun l => {v | ∃ j, e j = (i, l) ∧ v ∈ B j}, fun l => ?_, fun v hv => ?_⟩) ?_
  · refine disjoint_left.2 fun v hv hv' => hi ?_
    obtain ⟨j, hj, hvj⟩ := mem_biUnion.1 hv
    obtain ⟨j', hj', hvj'⟩ := mem_biUnion.1 hv'
    rw [← (mem_filter.1 hj).2, ← (mem_filter.1 hj').2,
      hd ((hBfin j).mem_toFinset.1 hvj) ((hBfin j').mem_toFinset.1 hvj')]
  · by_cases h : ∃ j, e j = (i, l)
    · obtain ⟨j, hj⟩ := h
      refine (hB j).indep.subset ?_
      rintro v ⟨j', hj', hv⟩
      rwa [e.injective (hj.trans hj'.symm)]
    · convert M.empty_indep
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro v ⟨j, hj, -⟩
      exact h ⟨j, hj⟩
  · obtain ⟨j, hj, hvj⟩ := mem_biUnion.1 (mem_coe.1 hv)
    exact Set.mem_iUnion.2 ⟨(e j).2, j, Prod.ext (mem_filter.1 hj).2 rfl,
      (hBfin j).mem_toFinset.1 hvj⟩
  · refine hc.trans_eq ?_
    have h : ∀ i, #(A i) = ∑ j ∈ {j | (e j).1 = i}, r := fun i => by
      rw [card_biUnion fun j _ j' _ hj => disjoint_left.2 fun v hv hv' => hj
        (hd ((hBfin j).mem_toFinset.1 hv) ((hBfin j').mem_toFinset.1 hv'))]
      exact sum_congr rfl fun j _ => hcard j
    rw [sum_congr rfl fun i _ => h i, sum_fiberwise]
    simp

/-- **Corollary 3 of arXiv:1607.01599.** Let `M` be a matroid of rank `r` with `b` pairwise disjoint
bases, and let `k ≥ 1`. The connectivity of the `k`-fold deleted join of `M` is at least
`b * r / (⌈b / k⌉ + 1) - 2`. -/
theorem connGE_matroidDeletedJoin_of_disjoint_isBase (M : Matroid α) [M.Finite] {r : ℕ}
    (hr : M.eRank = r) {b k : ℕ} (hk : 0 < k) {B : Fin b → Set α} (hB : ∀ j, M.IsBase (B j))
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j)) :
    ConnGE (Nerve.Poly (matroidDeletedJoin fun _ : Fin k => M))
      (⌈(b * r : ℚ) / (⌈(b : ℚ) / k⌉₊ + 1)⌉ - 2) := by
  intro c hc
  refine isConnBelow_matroidDeletedJoin_of_disjoint_isBase M hr hB hdisj (m := ⌈(b : ℚ) / k⌉₊) ?_ ?_
  · have h := Nat.le_ceil ((b : ℚ) / k)
    rw [div_le_iff₀ (by exact_mod_cast hk), mul_comm] at h
    exact_mod_cast h
  · have h : (c : ℤ) < ⌈(b * r : ℚ) / (⌈(b : ℚ) / k⌉₊ + 1)⌉ := by omega
    rw [Int.lt_ceil, lt_div_iff₀ (by positivity)] at h
    rw [mul_comm]
    exact_mod_cast h

end Bound

end TopComb
