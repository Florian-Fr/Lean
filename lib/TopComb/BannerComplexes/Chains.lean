module

public import TopComb.PosetFibers.HomologySwap
public import TopComb.Simplicial.Homology.Join

/-!
# The number of vertices of cycles in banner complexes

Let `S` be a family of finite sets that is closed under subsets, such as the faces of a simplicial
complex together with the empty set. A set `W` is *complete* if any two elements of `W` form a
member of `S`, and a complete set is *critical* if it becomes a member of `S` by the deletion of one
element. The family is *banner* for the number `d` if each critical set with at least `d` elements
belongs to `S`. The complex of a family whose members have at most `d` elements has dimension at
most `d - 1`.

* `TopComb.BannerComplexes.two_mul_le_card_of_not_acyc`: if `S` is banner for `j + 1` and the
  members of `S` in `W` carry a cycle on sets with `j` elements that is not a boundary, then `W` has
  at least `2 j` elements.
* `TopComb.BannerComplexes.two_mul_le_card_of_cycle`: if `S` is banner for `d` and its members have
  at most `d` elements, then a nonzero cycle on sets with `d` elements has at least `2 d` vertices.
* `TopComb.BannerComplexes.le_card_of_not_acyc_of_links`,
  `TopComb.BannerComplexes.le_card_of_cycle_of_links`: the corresponding bounds if only the links of
  the members with `b` elements are banner families or boundaries of triangles.

The coefficients are in an arbitrary commutative ring.

## References

* K. A. Adiprasito, A. Goodarzi, M. Varbaro, *Connectivity of pseudomanifold graphs from an
  algebraic point of view*, arXiv:1409.6657.
* A. Björner, K. Vorwerk, *On the connectivity of manifold graphs*, arXiv:1207.5381.
-/

@[expose] public section

open Finset Finsupp TopComb.SetChain

namespace TopComb.BannerComplexes

variable {ι : Type*}

/-! ### Critical sets -/

/-- Any two elements of `W` form a member of `S`; in particular each element of `W` does. -/
def IsCompleteIn [DecidableEq ι] (S : Set (Finset ι)) (W : Finset ι) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, {u, v} ∈ S

/-- A complete set is critical if the deletion of some element gives a member of `S`. -/
def IsCriticalIn [DecidableEq ι] (S : Set (Finset ι)) (W : Finset ι) : Prop :=
  IsCompleteIn S W ∧ ∃ v ∈ W, W.erase v ∈ S

/-- The family `S` is banner for the number `d` if each critical set with at least `d` elements
belongs to `S`. -/
def IsBannerFamily [DecidableEq ι] (S : Set (Finset ι)) (d : ℕ) : Prop :=
  ∀ W, IsCriticalIn S W → d ≤ W.card → W ∈ S

/-- The members of `S` that are contained in `W`. -/
def inducedFamily (S : Set (Finset ι)) (W : Finset ι) : Set (Finset ι) := {s | s ∈ S ∧ s ⊆ W}

/-- The link of `v` in the family `S`. -/
def vertexLink [DecidableEq ι] (S : Set (Finset ι)) (v : ι) : Set (Finset ι) :=
  {s | v ∉ s ∧ insert v s ∈ S}

/-- The link of `σ` in the family `S`. -/
def familyLink [DecidableEq ι] (S : Set (Finset ι)) (σ : Finset ι) : Set (Finset ι) :=
  {s | Disjoint s σ ∧ s ∪ σ ∈ S}

theorem vertexLink_down [DecidableEq ι] {S : Set (Finset ι)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    (v : ι) : ∀ s ∈ vertexLink S v, ∀ t ⊆ s, t ∈ vertexLink S v :=
  fun _ hs _ ht => ⟨fun h => hs.1 (ht h), hS _ hs.2 _ (insert_subset_insert v ht)⟩

theorem inducedFamily_down {S : Set (Finset ι)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    (W : Finset ι) : ∀ s ∈ inducedFamily S W, ∀ t ⊆ s, t ∈ inducedFamily S W :=
  fun _ hs _ ht => ⟨hS _ hs.1 _ ht, ht.trans hs.2⟩

/-- Links of banner families are banner families. -/
theorem IsBannerFamily.vertexLink [DecidableEq ι] {S : Set (Finset ι)} {d : ℕ}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (h : IsBannerFamily S (d + 1)) (v : ι) :
    IsBannerFamily (vertexLink S v) d := by
  rintro W ⟨hW, w, hw, hwW⟩ hd
  have hvW : v ∉ W := fun hv => (hW v hv v hv).1 (by simp)
  have hins : ∀ u ∈ W, {v, u} ∈ S := fun u hu =>
    hS _ (hW u hu u hu).2 _ (by simp)
  have hvv : {v, v} ∈ S := hS _ (hins w hw) _ (by simp)
  refine ⟨hvW, h _ ⟨?_, w, mem_insert_of_mem hw, ?_⟩ (by rw [card_insert_of_notMem hvW]; omega)⟩
  · intro a ha b hb
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact hvv
    · exact hins b hb'
    · rw [pair_comm]
      exact hins a ha'
    · exact hS _ (hW a ha' b hb').2 _ (subset_insert v _)
  · rw [erase_insert_of_ne fun h : v = w => hvW (h ▸ hw)]
    exact hwW.2

theorem familyLink_vertexLink [DecidableEq ι] {S : Set (Finset ι)} {v : ι} {σ : Finset ι}
    (hv : v ∉ σ) : familyLink (vertexLink S v) σ = familyLink S (insert v σ) := by
  ext s
  simp only [familyLink, vertexLink, Set.mem_ofPred_eq, mem_union, not_or, disjoint_insert_right,
    union_insert]
  tauto

theorem familyLink_empty [DecidableEq ι] (S : Set (Finset ι)) : familyLink S ∅ = S := by
  ext s
  simp [familyLink]

/-! ### Families with banner links -/

/-- The nonempty proper subsets of a set with three elements, together with the empty set. -/
def IsTriangleBoundary (S : Set (Finset ι)) : Prop :=
  ∃ T : Finset ι, T.card = 3 ∧ S = {s | s ⊂ T}

/-- The link of each member `σ` of `S` with `b` elements that is contained in a member with `d`
elements is a banner family for `d - b` or the boundary of a triangle. -/
def HasBannerLinks [DecidableEq ι] (S : Set (Finset ι)) (d b : ℕ) : Prop :=
  ∀ σ ∈ S, σ.card = b → (∃ τ ∈ S, σ ⊆ τ ∧ τ.card = d) →
    IsBannerFamily (familyLink S σ) (d - b) ∨ IsTriangleBoundary (familyLink S σ)

theorem HasBannerLinks.vertexLink [DecidableEq ι] {S : Set (Finset ι)} {d b : ℕ}
    (h : HasBannerLinks S (d + 1) (b + 1)) (v : ι) : HasBannerLinks (vertexLink S v) d b := by
  rintro σ hσ hb ⟨τ, hτ, hστ, hd⟩
  have := h (insert v σ) hσ.2 (by rw [card_insert_of_notMem hσ.1, hb])
    ⟨insert v τ, hτ.2, insert_subset_insert v hστ, by rw [card_insert_of_notMem hτ.1, hd]⟩
  rwa [Nat.add_sub_add_right, ← familyLink_vertexLink hσ.1] at this

/-- In a boundary of a triangle that contains a set with `d` elements as a set of maximal
cardinality, `d` is two. -/
theorem IsTriangleBoundary.eq_two {S : Set (Finset ι)} (hS : IsTriangleBoundary S) {d : ℕ}
    (h1 : ∀ s ∈ S, s.card ≤ d) (h2 : ∃ s ∈ S, s.card = d) : d = 2 := by
  obtain ⟨T, hT, rfl⟩ := hS
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
  have h3 := h1 t (Finset.ssubset_iff_subset_ne.mpr ⟨ht, fun h => by rw [h] at hc; omega⟩)
  obtain ⟨s, hs, hd⟩ := h2
  have := card_lt_card hs
  omega

variable [LinearOrder ι] {R : Type*} [CommRing R] {S : Set (Finset ι)}

/-! ### Cycles and vertex links -/

open scoped Classical in
/-- The elements of `W` that form a member of `S` together with the element `v`. -/
noncomputable def nbrs (S : Set (Finset ι)) (W : Finset ι) (v : ι) : Finset ι :=
  (W.erase v).filter fun w => {v, w} ∈ S

theorem mem_nbrs {W : Finset ι} {v w : ι} : w ∈ nbrs S W v ↔ (w ≠ v ∧ w ∈ W) ∧ {v, w} ∈ S := by
  simp only [nbrs, mem_filter, mem_erase]

theorem card_nbrs_lt {W : Finset ι} {v : ι} (hv : v ∈ W) : (nbrs S W v).card + 1 ≤ W.card := by
  have h : nbrs S W v ⊆ W.erase v := fun w hw => mem_erase.mpr (mem_nbrs.mp hw).1
  have := card_le_card h
  have := card_erase_add_one hv
  omega

theorem card_nbrs_lt_of_exists {W : Finset ι} {v w : ι} (hv : v ∈ W) (hw : w ∈ W) (hwv : w ≠ v)
    (h : {v, w} ∉ S) : (nbrs S W v).card + 2 ≤ W.card := by
  have h1 : nbrs S W v ⊆ (W.erase v).erase w := fun u hu => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_nbrs.mp hu
    exact mem_erase.mpr ⟨fun e => h (e ▸ h3), mem_erase.mpr ⟨h1, h2⟩⟩
  have := card_le_card h1
  have := card_erase_add_one hv
  have := card_erase_add_one (mem_erase.mpr ⟨hwv, hw⟩)
  omega

theorem inducedFamily_vertexLink (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {W : Finset ι} {v : ι}
    (hv : v ∈ W) :
    vertexLink (inducedFamily S W) v =
      inducedFamily (vertexLink S v) (nbrs S W v) := by
  ext s
  constructor
  · rintro ⟨hvs, hs, hsW⟩
    refine ⟨⟨hvs, hs⟩, fun w hw => mem_nbrs.mpr ⟨⟨fun h : w = v => hvs (h ▸ hw),
      hsW (mem_insert_of_mem hw)⟩, hS _ hs _ ?_⟩⟩
    exact insert_subset_insert v (singleton_subset_iff.mpr hw)
  · rintro ⟨⟨hvs, hs⟩, hsW⟩
    exact ⟨hvs, hs, insert_subset hv fun w hw => (mem_nbrs.mp (hsW hw)).1.2⟩

/-- **The star of a vertex.** If the members of `S` without `v` have no reduced homology on sets
with `j + 1` elements and the link of `v` has none on sets with `j` elements, then `S` has no
reduced homology on sets with `j + 1` elements. -/
theorem acyc_of_vertexLink (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (v : ι) {j : ℕ}
    (hdel : Acyc R {s | s ∈ S ∧ v ∉ s} (j + 1)) (hlk : Acyc R (vertexLink S v) j) :
    Acyc R S (j + 1) := by
  intro z hz hbz
  set y := dropVertex R v z with hy
  set w := z - y with hw
  have hzS := (supp_iff R).mp hz
  have hyS : supp R {s | s ∈ S ∧ v ∉ s} (j + 1) y := (supp_iff R).mpr fun s hs => by
    rw [hy, dropVertex_apply] at hs
    split_ifs at hs with h
    · exact absurd rfl hs
    · exact ⟨⟨(hzS s hs).1, h⟩, (hzS s hs).2⟩
  have hwc : cone R v (bd R w) = w := cone_bd_of_forall_mem fun s hs => mem_of_sub_dropVertex s hs
  have hbw : bd R w = -bd R y := by rw [hw, map_sub, hbz, zero_sub]
  have hdown : ∀ s ∈ {s | s ∈ S ∧ v ∉ s}, ∀ t ⊆ s, t ∈ {s | s ∈ S ∧ v ∉ s} :=
    fun s hs t ht => ⟨hS s hs.1 t ht, fun h => hs.2 (ht h)⟩
  have hby := (supp_iff R).mp (supp_bd R hdown hyS)
  have hlkw : supp R (vertexLink S v) j (bd R w) := (supp_iff R).mpr fun t ht => by
    have ht' : bd R y t ≠ 0 := by
      rw [hbw, Finsupp.neg_apply, neg_ne_zero] at ht
      exact ht
    obtain ⟨⟨-, hvt⟩, hc⟩ := hby t ht'
    refine ⟨⟨hvt, (hzS (insert v t) ?_).1⟩, hc⟩
    have h1 : w (insert v t) ≠ 0 := by
      rw [← hwc, cone_apply_insert R hvt]
      intro h0
      apply ht
      rw [← one_mul (bd R w t), ← sgn_sq R (insert v t) v, mul_assoc, h0, mul_zero]
    rw [hw, Finsupp.sub_apply, hy, dropVertex_apply, ite_eq_left (mem_insert_self v t),
      sub_zero] at h1
    exact h1
  obtain ⟨u, hu, hbu⟩ := hlk _ hlkw (bd_bd R w)
  have hu' := (supp_iff R).mp hu
  have hcu : bd R (cone R v u) = u - w := by rw [bd_cone_eq, hbu, hwc]
  obtain ⟨x, hx, hbx⟩ := hdel (y + u) (Submodule.add_mem _ hyS ((supp_iff R).mpr fun s hs =>
    ⟨⟨hS _ (hu' s hs).1.2 _ (subset_insert v s), (hu' s hs).1.1⟩, (hu' s hs).2⟩)) (by
      rw [map_add, hbu, hbw, add_neg_cancel])
  refine ⟨x - cone R v u, Submodule.sub_mem _ (supp_mono_set (Set.sep_subset _ _) hx)
    ((supp_iff R).mpr fun s hs => ?_), ?_⟩
  · obtain ⟨t, ht, hvt, rfl⟩ := exists_of_cone_apply_ne_zero R hs
    exact ⟨(hu' t ht).1.2, by rw [card_insert_of_notMem hvt, (hu' t ht).2]⟩
  · rw [map_sub, hbx, hcu, hw]
    abel

/-- A vertex `v` such that `insert v t` belongs to `S` for all members `t` of `S` with `j` elements
that do not contain `v`: each cycle on sets with `j` elements is a boundary. -/
theorem acyc_of_forall_insert {v : ι} {j : ℕ}
    (h : ∀ t ∈ S, t.card = j → v ∉ t → insert v t ∈ S) : Acyc R S j := by
  intro z hz hbz
  refine ⟨cone R v z, (supp_iff R).mpr fun s hs => ?_, by rw [bd_cone_eq, hbz, map_zero, sub_zero]⟩
  obtain ⟨t, ht, hvt, rfl⟩ := exists_of_cone_apply_ne_zero R hs
  obtain ⟨h1, h2⟩ := (supp_iff R).mp hz t ht
  exact ⟨h t h1 h2 hvt, by rw [card_insert_of_notMem hvt, h2]⟩

omit [LinearOrder ι] in
theorem inducedFamily_erase [DecidableEq ι] (W : Finset ι) (v : ι) :
    {s | s ∈ inducedFamily S W ∧ v ∉ s} = inducedFamily S (W.erase v) := by
  ext s
  simp only [inducedFamily, Set.mem_ofPred_eq, subset_erase, and_assoc]

/-- In a minimal set that carries a cycle which is not a boundary, the links of the vertices carry
such a cycle in the degree below. -/
theorem exists_minimal_not_acyc (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {W : Finset ι} {j : ℕ}
    (h : ¬ Acyc R (inducedFamily S W) (j + 1)) :
    ∃ W' ⊆ W, W'.Nonempty ∧ ¬ Acyc R (inducedFamily S W') (j + 1) ∧ ∀ v ∈ W',
      ¬ Acyc R (inducedFamily (vertexLink S v) (nbrs S W' v)) j := by
  induction W using Finset.strongInduction with | _ W ih => ?_
  by_cases hmin : ∃ v ∈ W, ¬ Acyc R (inducedFamily S (W.erase v)) (j + 1)
  · obtain ⟨v, hv, hvW⟩ := hmin
    obtain ⟨W', h1, h2⟩ := ih _ (erase_ssubset hv) hvW
    exact ⟨W', h1.trans (erase_subset v W), h2⟩
  · push Not at hmin
    refine ⟨W, Subset.rfl, ?_, h, fun v hv hl => h ?_⟩
    · by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      refine h fun z hz _ => ⟨0, supp_zero R _ _, ?_⟩
      ext s
      rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, eq_comm]
      by_contra hs
      obtain ⟨h1, h2⟩ := (supp_iff R).mp hz s hs
      rw [subset_empty.mp h1.2, card_empty] at h2
      omega
    · refine acyc_of_vertexLink (inducedFamily_down hS W) v ?_ ?_
      · rw [inducedFamily_erase]
        exact hmin v hv
      · rwa [inducedFamily_vertexLink hS hv]

/-- A set that carries a cycle on sets with `j ≥ 1` elements which is not a boundary has more than
`j` elements. -/
theorem lt_card_of_not_acyc {W : Finset ι} {j : ℕ} (hj : 1 ≤ j)
    (h : ¬ Acyc R (inducedFamily S W) j) : j < W.card := by
  by_contra hle
  push Not at hle
  obtain hne | ⟨v, hv⟩ := W.eq_empty_or_nonempty
  · subst hne
    refine h fun z hz _ => ⟨0, supp_zero R _ _, ?_⟩
    ext s
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, eq_comm]
    by_contra hs
    obtain ⟨h1, h2⟩ := (supp_iff R).mp hz s hs
    rw [subset_empty.mp h1.2, card_empty] at h2
    omega
  · refine h (acyc_of_forall_insert (v := v) fun t ht hc hvt => ?_)
    have : t = W := eq_of_subset_of_card_le ht.2 (by omega)
    exact absurd (this ▸ hv) hvt

/-- **Cycles in induced subcomplexes of banner complexes** (Lemma 9 of arXiv:1409.6657 for banner
complexes). If the family `S` is banner for the number `j + 1`, and the members of `S` contained in
`W` carry a cycle on sets with `j` elements that is not a boundary, then `W` has at least `2 j`
elements. -/
theorem two_mul_le_card_of_not_acyc {j : ℕ} :
    ∀ {S : Set (Finset ι)}, (∀ s ∈ S, ∀ t ⊆ s, t ∈ S) → IsBannerFamily S (j + 1) →
      ∀ {W : Finset ι}, ¬ Acyc R (inducedFamily S W) j → 2 * j ≤ W.card := by
  induction j with
  | zero => intros; omega
  | succ j ih =>
    intro S hS hb W hW
    obtain ⟨W', hW'W, ⟨v, hv⟩, hW', hlk⟩ := exists_minimal_not_acyc hS hW
    have h1 := ih (vertexLink_down hS v) (hb.vertexLink hS v) (hlk v hv)
    have h2 := card_le_card hW'W
    by_cases hall : ∀ w ∈ W', w ≠ v → {v, w} ∈ S
    · refine absurd (acyc_of_forall_insert (v := v) fun t ht hc hvt => ?_) hW'
      have hvw : ∀ w ∈ t, {v, w} ∈ S := fun w hw => hall w (ht.2 hw) fun h => hvt (h ▸ hw)
      refine ⟨hb _ ⟨?_, v, mem_insert_self v t, by rw [erase_insert hvt]; exact ht.1⟩
        (by rw [card_insert_of_notMem hvt, hc]), insert_subset hv ht.2⟩
      obtain ⟨w₀, hw₀⟩ := card_pos.mp (by omega : 0 < t.card)
      intro a ha b hb
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact hS _ (hvw w₀ hw₀) _ (by simp)
      · exact hvw b hb'
      · rw [pair_comm]
        exact hvw a ha'
      · exact hS _ ht.1 _ (insert_subset ha' (singleton_subset_iff.mpr hb'))
    · push Not at hall
      obtain ⟨w, hw, hwv, hnot⟩ := hall
      have := card_nbrs_lt_of_exists hv hw hwv hnot
      omega

/-! ### Cycles of maximal dimension -/

/-- The link of a vertex of a cycle carries a cycle. -/
theorem exists_link_cycle {d : ℕ} {c : Finset ι →₀ R}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hc : supp R S (d + 1) c) (hbc : bd R c = 0) {W : Finset ι}
    (hW : ∀ s, c s ≠ 0 → s ⊆ W) {v : ι} {s : Finset ι} (hs : c s ≠ 0) (hv : v ∈ s) :
    ∃ l : Finset ι →₀ R, l ≠ 0 ∧ bd R l = 0 ∧ supp R (vertexLink S v) d l ∧
      ∀ t, l t ≠ 0 → t ⊆ nbrs S W v := by
  have hcS := (supp_iff R).mp hc
  set w := c - dropVertex R v c with hw
  have hwc : cone R v (bd R w) = w := cone_bd_of_forall_mem fun s hs => mem_of_sub_dropVertex s hs
  have hwv : ∀ t, v ∈ t → w t = c t := fun t ht => by
    rw [hw, Finsupp.sub_apply, dropVertex_apply, ite_eq_left ht, sub_zero]
  have hbw : bd R w = -bd R (dropVertex R v c) := by rw [hw, map_sub, hbc, zero_sub]
  have hyS : supp R {s | s ∈ S ∧ v ∉ s} (d + 1) (dropVertex R v c) :=
    (supp_iff R).mpr fun s hs => by
      rw [dropVertex_apply] at hs
      split_ifs at hs with h
      · exact absurd rfl hs
      · exact ⟨⟨(hcS s hs).1, h⟩, (hcS s hs).2⟩
  have hdown : ∀ s ∈ {s | s ∈ S ∧ v ∉ s}, ∀ t ⊆ s, t ∈ {s | s ∈ S ∧ v ∉ s} :=
    fun s hs t ht => ⟨hS s hs.1 t ht, fun h => hs.2 (ht h)⟩
  have hby := (supp_iff R).mp (supp_bd R hdown hyS)
  have key : ∀ t, bd R w t ≠ 0 → v ∉ t ∧ t.card = d ∧ c (insert v t) ≠ 0 := by
    intro t ht
    have ht' : bd R (dropVertex R v c) t ≠ 0 := by
      rw [hbw, Finsupp.neg_apply, neg_ne_zero] at ht
      exact ht
    obtain ⟨⟨-, hvt⟩, hcard⟩ := hby t ht'
    refine ⟨hvt, hcard, ?_⟩
    rw [← hwv _ (mem_insert_self v t), ← hwc, cone_apply_insert R hvt]
    intro h0
    apply ht
    rw [← one_mul (bd R w t), ← sgn_sq R (insert v t) v, mul_assoc, h0, mul_zero]
  refine ⟨bd R w, fun h0 => ?_, bd_bd R w, (supp_iff R).mpr fun t ht => ?_, fun t ht a ha => ?_⟩
  · rw [h0, map_zero] at hwc
    apply hs
    rw [← hwv s hv, ← hwc, Finsupp.coe_zero, Pi.zero_apply]
  · obtain ⟨h1, h2, h3⟩ := key t ht
    exact ⟨⟨h1, (hcS _ h3).1⟩, h2⟩
  · obtain ⟨h1, h2, h3⟩ := key t ht
    refine mem_nbrs.mpr ⟨⟨fun h : a = v => h1 (h ▸ ha), hW _ h3 (mem_insert_of_mem ha)⟩,
      hS _ (hcS _ h3).1 _ (insert_subset_insert v (singleton_subset_iff.mpr ha))⟩

/-- A nonzero cycle on sets with `d + 1` elements has a set that does not contain a given
vertex. -/
theorem exists_notMem_of_cycle {c : Finset ι →₀ R} (hc0 : c ≠ 0) (hbc : bd R c = 0) (v : ι) :
    ∃ s, c s ≠ 0 ∧ v ∉ s := by
  by_contra h
  push Not at h
  have := cone_bd_of_forall_mem (R := R) h
  rw [hbc, map_zero] at this
  exact hc0 this.symm

/-- A nonzero cycle on sets with `d ≥ 1` elements has more than `d` vertices. -/
theorem lt_card_of_cycle {d : ℕ} (hd : 1 ≤ d) {c : Finset ι →₀ R} (hc0 : c ≠ 0)
    (hbc : bd R c = 0) {W : Finset ι} (hW : ∀ s, c s ≠ 0 → s ⊆ W ∧ s.card = d) : d < W.card := by
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp hc0
  obtain ⟨h1, h2⟩ := hW s hs
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < s.card)
  obtain ⟨t, ht, hvt⟩ := exists_notMem_of_cycle hc0 hbc v
  obtain ⟨h3, h4⟩ := hW t ht
  rw [← h4]
  exact card_lt_card ⟨h3, fun h => hvt (h (h1 hv))⟩

/-- **The number of vertices of a cycle in a banner complex.** If the family `S` is banner for the
number `d` and its members have at most `d` elements, then a nonzero cycle on members of `S` with
`d` elements has at least `2 d` vertices. -/
theorem two_mul_le_card_of_cycle {d : ℕ} :
    ∀ {S : Set (Finset ι)}, (∀ s ∈ S, ∀ t ⊆ s, t ∈ S) → IsBannerFamily S d →
      (∀ s ∈ S, s.card ≤ d) → ∀ {c : Finset ι →₀ R}, supp R S d c → bd R c = 0 → c ≠ 0 →
        ∀ {W : Finset ι}, (∀ s, c s ≠ 0 → s ⊆ W) → 2 * d ≤ W.card := by
  induction d with
  | zero => intros; omega
  | succ d ih =>
    intro S hS hb hcard c hc hbc hc0 W hW
    have hcS := (supp_iff R).mp hc
    obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp hc0
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [(hcS s hs).2]; omega : 0 < s.card)
    obtain ⟨l, hl0, hbl, hlS, hlW⟩ := exists_link_cycle hS hc hbc hW hs hv
    have h1 := ih (vertexLink_down hS v) (hb.vertexLink hS v) (fun t ht => by
      have := hcard _ ht.2
      rw [card_insert_of_notMem ht.1] at this
      omega) hlS hbl hl0 hlW
    obtain ⟨t, ht, hvt⟩ := exists_notMem_of_cycle hc0 hbc v
    have hvS : {v, v} ∈ S := hS _ (hcS s hs).1 _ (by simpa using hv)
    obtain ⟨w, hw, hvw⟩ : ∃ w ∈ t, {v, w} ∉ S := by
      by_contra hall
      push Not at hall
      have hmem : insert v t ∈ S := by
        refine hb _ ⟨?_, v, mem_insert_self v t, by rw [erase_insert hvt]; exact (hcS t ht).1⟩
          (by rw [card_insert_of_notMem hvt, (hcS t ht).2]; omega)
        intro a ha b hb
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact hvS
        · exact hall b hb'
        · rw [pair_comm]
          exact hall a ha'
        · exact hS _ (hcS t ht).1 _ (insert_subset ha' (singleton_subset_iff.mpr hb'))
      have := hcard _ hmem
      rw [card_insert_of_notMem hvt, (hcS t ht).2] at this
      omega
    have := card_nbrs_lt_of_exists (hW s hs hv) (hW t ht hw) (fun h : w = v => hvt (h ▸ hw)) hvw
    omega

/-! ### Bounds for families with banner links -/

/-- **Cycles in induced subcomplexes of complexes with banner links** (Lemma 9 of arXiv:1409.6657).
Let the members of `S` have at most `d` elements, let each member be contained in a member with `d`
elements, and let the links of the members with `b` elements be banner or boundaries of triangles.
If the members of `S` contained in `W` carry a cycle on sets with `d - 1` elements that is not a
boundary, then `W` has at least `2 d - 2 - b` elements. -/
theorem le_card_of_not_acyc_of_links {b : ℕ} :
    ∀ {S : Set (Finset ι)} {j : ℕ}, (∀ s ∈ S, ∀ t ⊆ s, t ∈ S) → (∀ s ∈ S, s.card ≤ j + 1) →
      (∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ t.card = j + 1) → HasBannerLinks S (j + 1) b →
        ∀ {W : Finset ι}, ¬ Acyc R (inducedFamily S W) j → 2 * j ≤ W.card + b := by
  induction b with
  | zero =>
    intro S j hS hcard hpure hb W hW
    have hne : ∃ s, s ∈ S := by
      by_contra hne
      push Not at hne
      refine hW fun z hz _ => ⟨0, supp_zero R _ _, ?_⟩
      ext s
      rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, eq_comm]
      by_contra hs
      exact hne s ((supp_iff R).mp hz s hs).1.1
    obtain ⟨s, hs⟩ := hne
    have hempty := hS s hs ∅ (empty_subset s)
    obtain ⟨t, ht, -, htc⟩ := hpure _ hempty
    have h := hb ∅ hempty card_empty ⟨t, ht, empty_subset t, htc⟩
    rw [familyLink_empty] at h
    rcases h with h | h
    · exact two_mul_le_card_of_not_acyc hS h hW
    · have h2 := h.eq_two hcard ⟨t, ht, htc⟩
      have := lt_card_of_not_acyc (by omega) hW
      omega
  | succ b ih =>
    intro S j hS hcard hpure hb W hW
    rcases j with _ | j
    · omega
    obtain ⟨W', hW'W, ⟨v, hv⟩, hW', hlk⟩ := exists_minimal_not_acyc hS hW
    have h1 := ih (vertexLink_down hS v) (fun s hs => ?_) (fun s hs => ?_) (hb.vertexLink v)
      (hlk v hv)
    · have h2 := card_le_card hW'W
      have := card_nbrs_lt (S := S) hv
      omega
    · have := hcard _ hs.2
      rw [card_insert_of_notMem hs.1] at this
      omega
    · obtain ⟨t, ht, hst, htc⟩ := hpure _ hs.2
      have hvt := hst (mem_insert_self v s)
      refine ⟨t.erase v, ⟨notMem_erase v t, by rwa [insert_erase hvt]⟩, fun a ha => mem_erase.mpr
        ⟨fun h => hs.1 (h ▸ ha), hst (mem_insert_of_mem ha)⟩, ?_⟩
      rw [card_erase_of_mem hvt, htc]
      omega

/-- **The number of vertices of a cycle in a complex with banner links.** Under the hypotheses of
`TopComb.BannerComplexes.le_card_of_not_acyc_of_links`, a nonzero cycle on members of `S` with `d`
elements has at least `2 d - 1 - b` vertices. -/
theorem le_card_of_cycle_of_links {b : ℕ} :
    ∀ {S : Set (Finset ι)} {d : ℕ}, (∀ s ∈ S, ∀ t ⊆ s, t ∈ S) → (∀ s ∈ S, s.card ≤ d) →
      HasBannerLinks S d b → ∀ {c : Finset ι →₀ R}, supp R S d c → bd R c = 0 → c ≠ 0 →
        ∀ {W : Finset ι}, (∀ s, c s ≠ 0 → s ⊆ W) → 2 * d ≤ W.card + b + 1 := by
  induction b with
  | zero =>
    intro S d hS hcard hb c hc hbc hc0 W hW
    have hcS := (supp_iff R).mp hc
    obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp hc0
    have h := hb ∅ (hS _ (hcS s hs).1 _ (empty_subset s)) card_empty
      ⟨s, (hcS s hs).1, empty_subset s, (hcS s hs).2⟩
    rw [familyLink_empty] at h
    rcases h with h | h
    · have := two_mul_le_card_of_cycle hS h hcard hc hbc hc0 hW
      omega
    · have h2 := h.eq_two hcard ⟨s, hcS s hs⟩
      have := lt_card_of_cycle (by omega) hc0 hbc fun s hs => ⟨hW s hs, (hcS s hs).2⟩
      omega
  | succ b ih =>
    intro S d hS hcard hb c hc hbc hc0 W hW
    rcases d with _ | d
    · omega
    have hcS := (supp_iff R).mp hc
    obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp hc0
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [(hcS s hs).2]; omega : 0 < s.card)
    obtain ⟨l, hl0, hbl, hlS, hlW⟩ := exists_link_cycle hS hc hbc hW hs hv
    have h1 := ih (vertexLink_down hS v) (fun t ht => by
      have := hcard _ ht.2
      rw [card_insert_of_notMem ht.1] at this
      omega) (hb.vertexLink v) hlS hbl hl0 hlW
    have := card_nbrs_lt (S := S) (hW s hs hv)
    omega

end TopComb.BannerComplexes
