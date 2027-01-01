module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TopComb.TverbergGraphs.CliqueNeighborhoods
public import TopComb.TverbergGraphs.ListColorings

/-!
# Squids and the local bound for the connectivity of list coloring complexes

Let `F` be a graph on a finite set `Y`, let `L_w`, `w ∈ Y`, be finite lists of colors, and let
`N(v)` and `N²(v)` be the sets of vertices at distance one and two from `v`. If `|L_v| > |N²(v)| +
2|N(v)|` for every `v`, then the complex of partial proper list colorings of `F` is homologically
`(|Y| - 2)`-connected (Theorem 3.10 of arXiv:2611.41670). This is the version for lists of the local
bound of A. Engström, arXiv:1002.3447. The complex is the independence complex of the graph `F □ L`
whose vertices are the pairs `⟨w, c⟩`, `c ∈ L_w`.

* `TopComb.TverbergGraphs.secondNeighborSet`: the set `N²(v)`;
* `TopComb.TverbergGraphs.IsSquid`: squids with body `w`, certain sets of vertices of `F □ L`;
* `TopComb.TverbergGraphs.exists_mem_forall_notMem_squid`: **Lemma 3.9 of arXiv:2611.41670**, squids
  with different bodies do not cover the fiber over a vertex that is not a body;
* `TopComb.TverbergGraphs.isAcyclicBelow_fullSub_compl_squids`: **Theorem 3.10 of
  arXiv:2611.41670**, the connectivity after the deletion of squids;
* `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_local`: the last sentence of this
  theorem, the connectivity of the complex itself.
-/

@[expose] public section

noncomputable section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
  TopComb.Nerve

namespace TopComb.TverbergGraphs

variable {Y κ : Type*} {F : SimpleGraph Y} {L : Y → Finset κ}

/-! ### Vertices at distance two -/

/-- The set `N²(v)` of the vertices at distance two from `v`. -/
def secondNeighborSet (F : SimpleGraph Y) (v : Y) : Set Y := {u | F.dist v u = 2}

theorem mem_secondNeighborSet {u v : Y} : u ∈ secondNeighborSet F v ↔
    u ≠ v ∧ ¬F.Adj v u ∧ ∃ w, F.Adj v w ∧ F.Adj w u := by
  change F.dist v u = 2 ↔ _
  constructor
  · intro h
    have hr : F.Reachable v u := SimpleGraph.Reachable.of_dist_ne_zero (by omega)
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    rw [h] at hp
    refine ⟨?_, fun hadj => ?_, ?_⟩
    · rintro rfl
      simp at h
    · rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj] at h
      omega
    · match p, hp with
      | .cons h1 (.cons h2 .nil), _ => exact ⟨_, h1, h2⟩
  · rintro ⟨h1, h2, w, h3, h4⟩
    have h5 := SimpleGraph.dist_le (.cons h3 (.cons h4 .nil) : F.Walk v u)
    have h6 : F.dist v u ≠ 0 := fun h => h1
      (((h3.reachable.trans h4.reachable).dist_eq_zero_iff).1 h).symm
    have h7 : F.dist v u ≠ 1 := fun h => h2 (SimpleGraph.dist_eq_one_iff_adj.1 h)
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h5
    omega

/-! ### Squids -/

/-- A **squid with body** `w` is a set `S` of vertices of `F □ L` that contains the fiber
`{w} × L_w`, such that one of the following holds:

* (A) there are a neighbor `v'` of `w` and a color `i` such that every element of `S` outside this
  fiber is a pair `⟨x, i⟩` with `x ∈ N(v') ∪ N(w)`;
* (B) there are two colors `i ≠ i'` such that every element of `S` outside this fiber is a pair
  `⟨x, i⟩` or `⟨x, i'⟩` with `x ∈ N(w)`

(Section 3 of arXiv:2611.41670, after Definition 3.3 of arXiv:1002.3447). -/
def IsSquid (F : SimpleGraph Y) (L : Y → Finset κ) (w : Y) (S : Set (Σ _ : Y, κ)) : Prop :=
  (∀ x ∈ S, x.2 ∈ L x.1) ∧ (∀ c ∈ L w, ⟨w, c⟩ ∈ S) ∧
    ((∃ v', F.Adj w v' ∧ ∃ i, ∀ x ∈ S, x.1 = w ∨ (F.Adj v' x.1 ∨ F.Adj w x.1) ∧ x.2 = i) ∨
      ∃ i i', i ≠ i' ∧ ∀ x ∈ S, x.1 = w ∨ F.Adj w x.1 ∧ (x.2 = i ∨ x.2 = i'))

/-- A squid with body `w ≠ u` contains at most two elements of the fiber over `u` if `w ∈ N(u)`, at
most one if `w ∈ N²(u)`, and none otherwise. -/
theorem IsSquid.card_fiber_le {w u : Y} {S : Set (Σ _ : Y, κ)} (hS : IsSquid F L w S) (hu : u ≠ w)
    [DecidablePred fun c => (⟨u, c⟩ : Σ _ : Y, κ) ∈ S] [Decidable (F.Adj u w)]
    [Decidable (w ∈ secondNeighborSet F u)] :
    #{c ∈ L u | (⟨u, c⟩ : Σ _ : Y, κ) ∈ S} ≤
      (if w ∈ secondNeighborSet F u then 1 else 0) + 2 * if F.Adj u w then 1 else 0 := by
  classical
  rcases ({c ∈ L u | (⟨u, c⟩ : Σ _ : Y, κ) ∈ S} : Finset κ).eq_empty_or_nonempty with h0 | ⟨c₀, h0⟩
  · rw [h0, card_empty]
    exact Nat.zero_le _
  have h0 := (mem_filter.1 h0).2
  rcases hS.2.2 with ⟨v', hv', i, h⟩ | ⟨i, i', -, h⟩
  · have hle : #{c ∈ L u | (⟨u, c⟩ : Σ _ : Y, κ) ∈ S} ≤ 1 := by
      refine (card_le_card (t := {i}) fun c hc => ?_).trans (card_singleton i).le
      exact mem_singleton.2 ((h _ (mem_filter.1 hc).2).resolve_left hu).2
    by_cases hadj : F.Adj u w
    · rw [ite_eq_left hadj]
      omega
    · have h1 := ((h _ h0).resolve_left hu).1.resolve_right fun h => hadj h.symm
      rw [ite_eq_left (mem_secondNeighborSet.2 ⟨hu.symm, hadj, v', h1.symm, hv'.symm⟩)]
      omega
  · have hle : #{c ∈ L u | (⟨u, c⟩ : Σ _ : Y, κ) ∈ S} ≤ 2 := by
      refine (card_le_card (t := {i, i'}) fun c hc => ?_).trans card_le_two
      rw [mem_insert, mem_singleton]
      exact ((h _ (mem_filter.1 hc).2).resolve_left hu).2
    have hadj : F.Adj u w := ((h _ h0).resolve_left hu).1.symm
    rw [ite_eq_left hadj]
    omega

variable [Finite Y]

/-- **Lemma 3.9 of arXiv:2611.41670.** Let `|L_v| > |N²(v)| + 2|N(v)|` for every vertex `v` of `F`,
and let `S_j` be squids with pairwise different bodies `w_j`. For every vertex `u` that is not one
of the bodies, the fiber over `u` is not contained in the union of the squids. -/
theorem exists_mem_forall_notMem_squid
    (hL : ∀ v, (secondNeighborSet F v).ncard + 2 * (F.neighborSet v).ncard < (L v).card)
    {ι : Type*} [Finite ι] {w : ι → Y} (hw : Function.Injective w) {S : ι → Set (Σ _ : Y, κ)}
    (hS : ∀ j, IsSquid F L (w j) (S j)) {u : Y} (hu : ∀ j, w j ≠ u) :
    ∃ c ∈ L u, ∀ j, (⟨u, c⟩ : Σ _ : Y, κ) ∉ S j := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite Y
  by_contra! hcon
  have h1 : L u ⊆ univ.biUnion fun j => {c ∈ L u | (⟨u, c⟩ : Σ _ : Y, κ) ∈ S j} := fun c hc => by
    obtain ⟨j, hj⟩ := hcon c hc
    exact mem_biUnion.2 ⟨j, mem_univ j, mem_filter.2 ⟨hc, hj⟩⟩
  have hcount (P : Y → Prop) : ∑ j, (if P (w j) then 1 else 0) ≤ Set.ncard {y | P y} := by
    rw [Set.ncard_eq_toFinset_card', ← card_filter, ← card_map ⟨w, hw⟩]
    refine card_le_card fun y hy => ?_
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hy
    exact Set.mem_toFinset.2 (mem_filter.1 hj).2
  have h2 := (card_le_card h1).trans (card_biUnion_le.trans
    (sum_le_sum fun j _ => (hS j).card_fiber_le (hu j).symm))
  rw [sum_add_distrib, ← mul_sum] at h2
  have h3 := hcount fun y => y ∈ secondNeighborSet F u
  have h4 := hcount (F.Adj u)
  have h5 := hL u
  change _ ≤ (secondNeighborSet F u).ncard at h3
  change _ ≤ (F.neighborSet u).ncard at h4
  omega

/-! ### The connectivity after the deletion of squids -/

omit [Finite Y] in
/-- The lists `M_y` are obtained from the lists `L_y` by the deletion of squids with the bodies in
`B`, one for every body. -/
private def IsSquidDeletion (F : SimpleGraph Y) (L : Y → Finset κ) (B : Finset Y)
    (M : Y → Finset κ) : Prop :=
  ∃ S : Y → Set (Σ _ : Y, κ), (∀ w ∈ B, IsSquid F L w (S w)) ∧
    ∀ y c, c ∈ M y ↔ c ∈ L y ∧ ∀ w ∈ B, (⟨y, c⟩ : Σ _ : Y, κ) ∉ S w

omit [Finite Y] in
/-- The deletion of one more squid. -/
private theorem IsSquidDeletion.insert [DecidableEq Y] {B : Finset Y} {M M' : Y → Finset κ}
    (h : IsSquidDeletion F L B M) {w : Y} (hw : w ∉ B) {S : Set (Σ _ : Y, κ)}
    (hS : IsSquid F L w S) (hM : ∀ y c, c ∈ M' y ↔ c ∈ M y ∧ (⟨y, c⟩ : Σ _ : Y, κ) ∉ S) :
    IsSquidDeletion F L (insert w B) M' := by
  obtain ⟨T, hT, hTM⟩ := h
  have hne {x : Y} (hx : x ∈ B) : x ≠ w := fun h => hw (h ▸ hx)
  refine ⟨Function.update T w S, fun x hx => ?_, fun y c => ?_⟩
  · rcases mem_insert.1 hx with rfl | hx
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (hne hx)]
      exact hT x hx
  · rw [hM, hTM, forall_mem_insert, Function.update_self, and_assoc, and_comm (b := _ ∉ S)]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x hx => ?_
    rw [Function.update_of_ne (hne hx)]

omit [Finite Y] in
private theorem IsSquidDeletion.notMem {B : Finset Y} {M : Y → Finset κ}
    (h : IsSquidDeletion F L B M) {w : Y} (hw : w ∈ B) (c : κ) : c ∉ M w := by
  obtain ⟨S, hS, hM⟩ := h
  intro hc
  obtain ⟨h1, h2⟩ := (hM w c).1 hc
  exact h2 w hw ((hS w hw).2.1 c h1)

omit [Finite Y] in
private theorem IsSquidDeletion.subset {B : Finset Y} {M : Y → Finset κ}
    (h : IsSquidDeletion F L B M) {y : Y} {c : κ} (hc : c ∈ M y) : c ∈ L y := by
  obtain ⟨S, hS, hM⟩ := h
  exact ((hM y c).1 hc).1

variable {R : Type*} [CommRing R]

/-- Theorem 3.10 of arXiv:2611.41670 in terms of the lists that remain after the deletion of the
squids; `k` is the number of vertices of `F` that are not bodies. -/
private theorem isAcyclicBelow_of_isSquidDeletion
    (hL : ∀ v, (secondNeighborSet F v).ncard + 2 * (F.neighborSet v).ncard < (L v).card) (k : ℕ) :
    ∀ (B : Finset Y) (M : Y → Finset κ), #B + k = Nat.card Y → IsSquidDeletion F L B M →
      IsAcyclicBelow R (listColoringComplex F M) k := by
  classical
  have := Fintype.ofFinite Y
  induction k with
  | zero => exact fun _ _ _ _ => isAcyclicBelow_zero
  | succ k ih =>
    intro B M hB hM
    -- a vertex `u` that is not a body, and a color `i` that remains in its list
    obtain ⟨u, hu⟩ : ∃ u, u ∉ B := by
      by_contra! h
      rw [eq_univ_iff_forall.2 h, card_univ, Nat.card_eq_fintype_card] at hB
      omega
    obtain ⟨i, hi⟩ : ∃ i, i ∈ M u := by
      obtain ⟨S, hS, hSM⟩ := hM
      obtain ⟨i, hi, h⟩ := exists_mem_forall_notMem_squid hL (ι := B) Subtype.val_injective
        (S := fun w => S w) (fun w => hS w w.2) (u := u) fun w h => hu (h ▸ w.2)
      exact ⟨i, (hSM u i).2 ⟨hi, fun w hw => h ⟨w, hw⟩⟩⟩
    have hcard {w : Y} (hw : w ∉ B) : #(insert w B) + k = Nat.card Y := by
      rw [card_insert_of_notMem hw]
      omega
    -- the lists in which the neighbors of `u` outside `T` lose the color `i`
    let D : Finset Y → Y → Finset κ := fun T y =>
      if F.Adj u y ∧ y ∉ T then (M y).erase i else M y
    have hD (T : Finset Y) (y : Y) (c : κ) :
        c ∈ D T y ↔ c ∈ M y ∧ ¬(F.Adj u y ∧ y ∉ T ∧ c = i) := by
      by_cases h : F.Adj u y ∧ y ∉ T
      · simp only [D, ite_eq_left h, mem_erase]
        tauto
      · simp only [D, ite_eq_right h]
        tauto
    suffices H : ∀ T : Finset Y, IsAcyclicBelow R (listColoringComplex F (D T)) (k + 1) by
      convert H univ using 2
      funext y
      simp [D]
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have hD' (y : Y) (c : κ) : c ∈ D ∅ y ↔ c ∈ M y ∧ ¬(F.Adj u y ∧ c = i) := by
        rw [hD]
        simp
      have hiD : i ∈ D ∅ u := (hD' u i).2 ⟨hi, fun h => h.1.ne rfl⟩
      refine .of_link_of_cone (x := ⟨u, i⟩)
        (U := ((D ∅ u).erase i).image fun c => (⟨u, c⟩ : Σ _ : Y, κ))
        (singleton_mem_listColoringComplex.2 hiD) ?_ ?_ ?_ ?_
      · intro h
        obtain ⟨c, hc, h⟩ := mem_image.1 h
        exact (mem_erase.1 hc).1 (eq_of_heq (Sigma.mk.inj h).2)
      · intro s hs hsU
        have hsu (v : Σ _ : Y, κ) (hv : v ∈ s) (h : u = v.1) : v = ⟨u, i⟩ := by
          obtain ⟨y, c⟩ := v
          obtain rfl : u = y := h
          by_contra hne
          exact disjoint_left.1 hsU hv (mem_image.2
            ⟨c, mem_erase.2 ⟨fun h => hne (by rw [h]), hs.2.1 _ hv⟩, rfl⟩)
        have hsi (v : Σ _ : Y, κ) (hv : v ∈ s) (h : F.Adj u v.1) : v.2 ≠ i := fun h' =>
          ((hD' _ _).1 (hs.2.1 v hv)).2 ⟨h, h'⟩
        refine ⟨insert_nonempty _ _, ?_, ?_, ?_⟩
        · exact (forall_mem_insert _ _ _).2 ⟨hiD, hs.2.1⟩
        · intro v hv w hw h
          rcases mem_insert.1 hv with rfl | hv <;> rcases mem_insert.1 hw with rfl | hw
          · rfl
          · exact (hsu w hw h).symm
          · exact hsu v hv h.symm
          · exact hs.2.2.1 v hv w hw h
        · intro v hv w hw h
          rcases mem_insert.1 hv with rfl | hv <;> rcases mem_insert.1 hw with rfl | hw
          · exact absurd rfl h.ne
          · exact (hsi w hw h).symm
          · exact hsi v hv h.symm
          · exact hs.2.2.2 v hv w hw h
      · rintro v hv w hw hvw h
        obtain ⟨c, -, rfl⟩ := mem_image.1 hv
        obtain ⟨c', -, rfl⟩ := mem_image.1 hw
        exact hvw (h.2.2.1 _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_singleton_self _)) rfl)
      · intro v hv
        obtain ⟨c, hc, rfl⟩ := mem_image.1 hv
        obtain ⟨hci, hc⟩ := mem_erase.1 hc
        rw [link_listColoringComplex hc]
        -- the link is given by a squid of type (B) with body `u`
        refine ih _ _ (hcard hu) (hM.insert hu (S := {x | x.2 ∈ L x.1 ∧
          (x.1 = u ∨ F.Adj u x.1 ∧ (x.2 = i ∨ x.2 = c))}) ⟨fun x hx => hx.1,
            fun b hb => ⟨hb, .inl rfl⟩, .inr ⟨i, c, hci.symm, fun x hx => hx.2⟩⟩ fun y b => ?_)
        have := hM.subset (y := y) (c := b)
        rw [mem_linkLists, hD']
        change _ ↔ _ ∧ ¬(b ∈ L y ∧ (y = u ∨ F.Adj u y ∧ (b = i ∨ b = c)))
        tauto
    | insert w T hw ihT =>
      by_cases hiw : F.Adj u w ∧ i ∈ M w
      · obtain ⟨huw, hiw⟩ := hiw
        have hwB : w ∉ B := fun h => hM.notMem h i hiw
        refine isAcyclicBelow_of_erase_of_link (w := w) (c := i)
          ((hD _ _ _).2 ⟨hiw, fun h => h.2.1 (mem_insert_self _ _)⟩) ?_ ?_
        · convert ihT using 2
          funext y
          ext b
          by_cases hy : y = w
          · subst hy
            rw [Function.update_self, mem_erase, hD, hD]
            have := mem_insert_self y T
            tauto
          · rw [Function.update_of_ne hy, hD, hD, mem_insert]
            tauto
        · -- the link is given by a squid of type (A) with body `w` and the neighbor `u` of `w`
          refine ih _ _ (hcard hwB) (hM.insert hwB (S := {x | x.2 ∈ L x.1 ∧
            (x.1 = w ∨ (F.Adj u x.1 ∧ x.1 ∉ insert w T ∨ F.Adj w x.1) ∧ x.2 = i)})
              ⟨fun x hx => hx.1, fun b hb => ⟨hb, .inl rfl⟩, .inl ⟨u, huw.symm, i, fun x hx =>
                hx.2.imp_right fun h => ⟨h.1.imp_left And.left, h.2⟩⟩⟩ fun y b => ?_)
          have := hM.subset (y := y) (c := b)
          rw [mem_linkLists, hD]
          change _ ↔ _ ∧ ¬(b ∈ L y ∧
            (y = w ∨ (F.Adj u y ∧ y ∉ insert w T ∨ F.Adj w y) ∧ b = i))
          tauto
      · convert ihT using 2
        funext y
        ext b
        rw [hD, hD, mem_insert]
        by_cases hy : y = w
        · subst hy
          by_cases hb : b = i
          · subst hb
            tauto
          · tauto
        · tauto

/-- **Theorem 3.10 of arXiv:2611.41670.** Let `F` be a graph on a finite set `Y` and let the lists
satisfy `|L_v| > |N²(v)| + 2|N(v)|` for every `v ∈ Y`. Let `S_j`, `j ∈ ι`, be `m = |ι|` squids with
pairwise different bodies `w_j`. If `m < |Y|`, then the independence complex of the graph that is
obtained from `F □ L` by the deletion of all squids is homologically `(|Y| - m - 2)`-connected, over
every commutative ring of coefficients. For `m = |Y|` the statement is empty. -/
theorem isAcyclicBelow_fullSub_compl_squids
    (hL : ∀ v, (secondNeighborSet F v).ncard + 2 * (F.neighborSet v).ncard < (L v).card)
    {ι : Type*} [Finite ι] {w : ι → Y} (hw : Function.Injective w) {S : ι → Set (Σ _ : Y, κ)}
    (hS : ∀ j, IsSquid F L (w j) (S j)) :
    IsAcyclicBelow R (fullSub (listColoringComplex F L) (⋃ j, S j)ᶜ) (Nat.card Y - Nat.card ι) := by
  classical
  have := Fintype.ofFinite ι
  have hcard : #(univ.map ⟨w, hw⟩) = Nat.card ι := by
    rw [card_map, card_univ, Nat.card_eq_fintype_card]
  have hle := Nat.card_le_card_of_injective w hw
  rw [fullSub_listColoringComplex]
  refine isAcyclicBelow_of_isSquidDeletion hL _ (univ.map ⟨w, hw⟩) _ (by omega)
    ⟨Function.extend w S fun _ => ∅, fun y hy => ?_, fun y c => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_map.1 hy
    change IsSquid F L (w j) (Function.extend w S _ (w j))
    rw [hw.extend_apply]
    exact hS j
  · simp [hw.extend_apply]

/-- **The local bound for lists**, the last sentence of Theorem 3.10 of arXiv:2611.41670: if `|L_v|
> |N²(v)| + 2|N(v)|` for every vertex `v` of a graph `F` on a finite set `Y`, then the complex of
partial proper list colorings is homologically `(|Y| - 2)`-connected. -/
theorem isAcyclicBelow_listColoringComplex_of_local
    (hL : ∀ v, (secondNeighborSet F v).ncard + 2 * (F.neighborSet v).ncard < (L v).card) :
    IsAcyclicBelow R (listColoringComplex F L) (Nat.card Y) :=
  isAcyclicBelow_of_isSquidDeletion hL _ ∅ L (by simp) ⟨fun _ => ∅, by simp, by simp⟩

end TopComb.TverbergGraphs
