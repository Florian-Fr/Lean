module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import TopComb.Shelling.ColexShelling
public import TopComb.SimplicialPolytopes.MultisetSegments

/-!
# The shellable complex of a compressed multicomplex

To a multiset `M` of size `k ≤ d` with elements `b 0 ≤ ⋯ ≤ b (k - 1)` of natural numbers one
attaches the set with `d` elements `{0, …, d - k - 1} ∪ {b i + i + d - k + 1 | 0 ≤ i < k}`: one adds
`1` to the elements, adjoins `d - k` zeros, and applies the bijection between multisets and sets. If
`S` is a compressed multicomplex, these sets are the facets of a complex that is shelled by the
colexicographic order, the restriction set of the facet of `M` is its second part, and so the
`h`-numbers of the complex count the multisets of each size in `S`.

* `TopComb.SimplicialPolytopes.multisetFacet d M`: the facet of `M`.
* `TopComb.SimplicialPolytopes.multisetFacet_eq`: the formula above.
* `TopComb.SimplicialPolytopes.collapse_insert_erase`: the change of the multiset of a set if an
  element is moved to the next gap below it.
* `TopComb.SimplicialPolytopes.exists_isShellingOrder_multisetFacet`: the shelling.
* `TopComb.SimplicialPolytopes.hNumber_ofFacets_multisetFacet`: the `h`-numbers.

## References

* A. Björner, P. Frankl, R. Stanley, *The number of faces of balanced Cohen–Macaulay complexes and a
  generalized Macaulay theorem*, Combinatorica 7 (1987), 23–34.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, pp. 266–267.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.SimplicialPolytopes

/-! ### The facets -/

/-- The set with `d` elements that belongs to a multiset `M` with at most `d` elements: one adds `1`
to the elements of `M`, adjoins zeros up to the size `d`, and takes the set of this multiset. -/
def multisetFacet (d : ℕ) (M : Multiset ℕ) : Finset ℕ :=
  spread (M.map (· + 1) + Multiset.replicate (d - Multiset.card M) 0)

variable {d : ℕ} {M : Multiset ℕ}

theorem card_multisetFacet (hM : Multiset.card M ≤ d) : (multisetFacet d M).card = d := by
  rw [multisetFacet, card_spread, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
  omega

theorem spread_replicate_zero (t : ℕ) : spread (Multiset.replicate t 0) = range t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Multiset.replicate_succ, spread_cons fun x hx => (Multiset.eq_of_mem_replicate hx).le, ih,
      Multiset.card_replicate, zero_add, range_add_one]

theorem spread_map_add_replicate (M : Multiset ℕ) (t : ℕ) :
    spread (M.map (· + 1) + Multiset.replicate t 0) =
      range t ∪ (spread M).image (· + (t + 1)) := by
  induction M using multiset_induction_on_max with
  | h0 => simp [spread_replicate_zero]
  | h a M ha ih =>
    have h : ∀ x ∈ M.map (· + 1) + Multiset.replicate t 0, x ≤ a + 1 := by
      intro x hx
      rcases Multiset.mem_add.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        exact Nat.succ_le_succ (ha y hy)
      · rw [Multiset.eq_of_mem_replicate hx]
        exact Nat.zero_le _
    rw [Multiset.map_cons, Multiset.cons_add, spread_cons h, ih, spread_cons ha, image_insert,
      union_insert, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
    congr 1
    omega

/-- **The facet of a multiset**, in terms of the set of the multiset. -/
theorem multisetFacet_eq (d : ℕ) (M : Multiset ℕ) : multisetFacet d M =
    range (d - Multiset.card M) ∪ (spread M).image (· + (d - Multiset.card M + 1)) :=
  spread_map_add_replicate M _

/-- The multisets with at most `d` elements are determined by their facets. -/
theorem multisetFacet_injOn (d : ℕ) :
    Set.InjOn (multisetFacet d) {M | Multiset.card M ≤ d} := by
  intro M _ N _ h
  have h1 := congrArg (Multiset.filter (0 < ·)) (spread_injective h)
  have h2 : ∀ (L : Multiset ℕ) (t : ℕ),
      (L.map (· + 1) + Multiset.replicate t 0).filter (0 < ·) = L.map (· + 1) := by
    intro L t
    rw [Multiset.filter_add, Multiset.filter_eq_self.2, Multiset.filter_eq_nil.2, add_zero]
    · intro x hx
      rw [Multiset.eq_of_mem_replicate hx]
      exact lt_irrefl 0
    · intro x hx
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
      exact Nat.succ_pos y
  rw [h2, h2] at h1
  exact Multiset.map_injective (add_left_injective 1) h1

/-- The elements of a facet that have a gap below them. -/
theorem mem_multisetFacet_and_exists_iff {x : ℕ} :
    (x ∈ multisetFacet d M ∧ ∃ y < x, y ∉ multisetFacet d M) ↔
      x ∈ multisetFacet d M \ range (d - Multiset.card M) := by
  rw [mem_sdiff, mem_range, not_lt]
  refine and_congr_right fun hx => ?_
  rw [multisetFacet_eq] at hx ⊢
  have h0 : d - Multiset.card M ∉ range (d - Multiset.card M) ∪
      (spread M).image (· + (d - Multiset.card M + 1)) := by
    simp only [mem_union, mem_range, mem_image, not_or, not_exists, not_and]
    exact ⟨lt_irrefl _, fun y _ h => by omega⟩
  constructor
  · rintro ⟨y, hy, h⟩
    by_contra h1
    exact h (mem_union_left _ (mem_range.2 (by omega)))
  · intro h
    exact ⟨_, lt_of_le_of_ne h fun h1 => h0 (h1 ▸ hx), h0⟩

/-! ### Moving an element to the next gap -/

/-- Let `x` be an element of a finite set `G`, and let `y < x` be the largest number below `x` that
is not in `G`. If `x` is replaced by `y`, then in the multiset of `G` the elements `b + 1` that
belong to the numbers from `y + 1` to `x` are replaced by `b`. -/
theorem collapse_insert_erase {G : Finset ℕ} {x y : ℕ} (hx : x ∈ G) (hyx : y < x) (hy : y ∉ G)
    (h : ∀ z, y < z → z < x → z ∈ G) :
    ∃ (b : ℕ) (R : Multiset ℕ), collapse G = R + Multiset.replicate (x - y) (b + 1) ∧
      collapse (insert y (G.erase x)) = R + Multiset.replicate (x - y) b := by
  set A := G \ Ioc y x with hA
  have hsub : Ioc y x ⊆ G := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hz
    rcases h2.eq_or_lt with rfl | h2
    · exact hx
    · exact h z h1 h2
  have hG : G = A.disjUnion (Ioc y x) sdiff_disjoint := by
    rw [disjUnion_eq_union, sdiff_union_of_subset hsub]
  have hdisj : Disjoint A (Ico y x) := disjoint_left.2 fun z hz hz' => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
    obtain ⟨h3, h4⟩ := mem_Ico.1 hz'
    rcases h3.eq_or_lt with rfl | h3
    · exact hy h1
    · exact h2 (mem_Ioc.2 ⟨h3, h4.le⟩)
  have hG' : insert y (G.erase x) = A.disjUnion (Ico y x) hdisj := by
    ext z
    rw [disjUnion_eq_union, mem_insert, mem_erase, mem_union, mem_sdiff, mem_Ioc, mem_Ico]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact .inr ⟨le_rfl, hyx⟩
      · by_cases h3 : y < z ∧ z ≤ x
        · exact .inr ⟨h3.1.le, lt_of_le_of_ne h3.2 h1⟩
        · exact .inl ⟨h2, h3⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine .inr ⟨?_, h1⟩
        rintro rfl
        exact h2 ⟨hyx, le_rfl⟩
      · rcases h1.eq_or_lt with rfl | h1
        · exact .inl rfl
        · exact .inr ⟨h2.ne, h z h1 h2⟩
  set c := (G.filter (· < y)).card with hc
  have hcy : c ≤ y := by
    simpa using card_le_card fun z hz => mem_range.2 (mem_filter.1 hz).2
  -- the number of smaller elements
  have h1 : ∀ z ∈ Ioc y x, (G.filter (· < z)).card = c + (z - y - 1) := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hz
    have h3 : G.filter (· < z) = (G.filter (· < y)).disjUnion (Ioo y z)
        (disjoint_left.2 fun w hw hw' =>
          ((mem_filter.1 hw).2.trans (mem_Ioo.1 hw').1).false) := by
      ext w
      rw [disjUnion_eq_union, mem_union, mem_filter, mem_filter, mem_Ioo]
      constructor
      · rintro ⟨h3, h4⟩
        rcases lt_trichotomy w y with h5 | rfl | h5
        · exact .inl ⟨h3, h5⟩
        · exact absurd h3 hy
        · exact .inr ⟨h5, h4⟩
      · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
        · exact ⟨h3, h4.trans h1⟩
        · exact ⟨h w h3 (h4.trans_le h2), h4⟩
    rw [h3, card_disjUnion, Nat.card_Ioo]
  have h2 : ∀ z ∈ Ico y x, ((insert y (G.erase x)).filter (· < z)).card = c + (z - y) := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_Ico.1 hz
    have h3 : (insert y (G.erase x)).filter (· < z) = (G.filter (· < y)).disjUnion (Ico y z)
        (disjoint_left.2 fun w hw hw' =>
          ((mem_filter.1 hw).2.trans_le (mem_Ico.1 hw').1).false) := by
      ext w
      rw [disjUnion_eq_union, mem_union, mem_filter, mem_filter, mem_Ico, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h3, h4⟩, h5⟩
        · exact .inr ⟨le_rfl, h5⟩
        · rcases lt_or_ge w y with h6 | h6
          · exact .inl ⟨h4, h6⟩
          · exact .inr ⟨h6, h5⟩
      · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
        · exact ⟨.inr ⟨(h4.trans hyx).ne, h3⟩, h4.trans_le h1⟩
        · rcases h3.eq_or_lt with rfl | h3
          · exact ⟨.inl rfl, h4⟩
          · exact ⟨.inr ⟨(h4.trans h2).ne, h w h3 (h4.trans h2)⟩, h4⟩
    rw [h3, card_disjUnion, Nat.card_Ico]
  have h3 : ∀ z ∈ A, ((insert y (G.erase x)).filter (· < z)).card = (G.filter (· < z)).card := by
    intro z hz
    obtain ⟨h4, h5⟩ := mem_sdiff.1 hz
    rw [mem_Ioc, not_and_or, not_lt, not_le] at h5
    rcases h5 with h5 | h5
    · rw [filter_insert, ite_eq_right h5.not_gt, filter_erase, erase_eq_of_notMem fun h6 =>
        ((mem_filter.1 h6).2.trans_le (h5.trans hyx.le)).false]
    · rw [filter_insert, ite_eq_left (hyx.trans h5), filter_erase,
        card_insert_of_notMem fun h6 => hy (mem_filter.1 (mem_of_mem_erase h6)).1,
        card_erase_add_one (mem_filter.2 ⟨hx, h5⟩)]
  refine ⟨y - c, A.val.map fun g => g - (G.filter (· < g)).card, ?_, ?_⟩
  · have h4 : (Ioc y x).val.map (fun g => g - (G.filter (· < g)).card) =
        Multiset.replicate (x - y) (y - c + 1) := by
      rw [Multiset.map_congr rfl fun z hz => ?_, Multiset.map_const', card_val, Nat.card_Ioc]
      rw [h1 z (mem_def.2 hz)]
      have := mem_Ioc.1 (mem_def.2 hz)
      omega
    rw [← h4, ← Multiset.map_add, collapse]
    exact congrArg (Multiset.map _) (congrArg val hG)
  · have h4 : (Ico y x).val.map (fun g => g - ((insert y (G.erase x)).filter (· < g)).card) =
        Multiset.replicate (x - y) (y - c) := by
      rw [Multiset.map_congr rfl fun z hz => ?_, Multiset.map_const', card_val, Nat.card_Ico]
      rw [h2 z (mem_def.2 hz)]
      have := mem_Ico.1 (mem_def.2 hz)
      omega
    have h5 : A.val.map (fun g => g - (G.filter (· < g)).card) =
        A.val.map fun g => g - ((insert y (G.erase x)).filter (· < g)).card :=
      Multiset.map_congr rfl fun z hz => by rw [h3 z (mem_def.2 hz)]
    rw [← h4, h5, ← Multiset.map_add, collapse]
    exact congrArg (Multiset.map _) (congrArg val hG')

/-! ### The shelling -/

section

variable {S : Finset (Multiset ℕ)} (hlow : ∀ M ∈ S, ∀ N ≤ M, N ∈ S)
  (hcomp : ∀ M ∈ S, ∀ N, Multiset.card N = Multiset.card M →
    multisetColex N < multisetColex M → N ∈ S)
include hlow hcomp

/-- In the family of the facets of a compressed multicomplex one can replace an element of a facet
by the next gap below it. -/
theorem exists_multisetFacet_eq_insert_erase (hM : M ∈ S) (hd : Multiset.card M ≤ d) {x y : ℕ}
    (hx : x ∈ multisetFacet d M) (hyx : y < x) (hy : y ∉ multisetFacet d M) :
    ∃ z < x, z ∉ multisetFacet d M ∧
      ∃ N ∈ S, multisetFacet d N = insert z ((multisetFacet d M).erase x) := by
  set G := multisetFacet d M with hG
  obtain ⟨z, hz, hmax⟩ := exists_max_image ((range x).filter (· ∉ G)) id
    ⟨y, mem_filter.2 ⟨mem_range.2 hyx, hy⟩⟩
  obtain ⟨hzx, hzG⟩ := mem_filter.1 hz
  rw [mem_range] at hzx
  refine ⟨z, hzx, hzG, ?_⟩
  obtain ⟨b, R, h1, h2⟩ := collapse_insert_erase hx hzx hzG fun w hw hwx => by
    by_contra hwG
    exact (hmax w (mem_filter.2 ⟨mem_range.2 hwx, hwG⟩)).not_gt hw
  set t := x - z with ht
  have ht0 : t ≠ 0 := by omega
  rw [hG, multisetFacet, collapse_spread] at h1
  -- the multiset contains the element `b` at least `t` times
  have h3 : Multiset.replicate t b ≤ M := by
    rw [← Multiset.le_count_iff_replicate_le]
    have h4 := congrArg (Multiset.count (b + 1)) h1
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_replicate, ite_eq_right (Nat.succ_ne_zero b).symm,
      Multiset.count_map_eq_count' _ _ (add_left_injective 1)] at h4
    omega
  obtain ⟨T, rfl⟩ := Multiset.le_iff_exists_add.1 h3
  have h4 : R = T.map (· + 1) +
      Multiset.replicate (d - Multiset.card (Multiset.replicate t b + T)) 0 := by
    rw [Multiset.map_add, Multiset.map_replicate, add_assoc, add_comm] at h1
    exact (add_right_cancel h1).symm
  have h5 : insert z (G.erase x) = spread (R + Multiset.replicate t b) := by
    rw [← h2, spread_collapse]
  rw [h5, h4]
  rw [Multiset.card_add, Multiset.card_replicate] at hd ⊢
  cases b with
  | zero =>
    refine ⟨T, hlow _ hM T (Multiset.le_add_left _ _), ?_⟩
    rw [multisetFacet, add_assoc, ← Multiset.replicate_add]
    congr 3
    omega
  | succ b =>
    refine ⟨Multiset.replicate t b + T, hcomp _ hM _ (by simp) ?_, ?_⟩
    · rw [multisetColex_add, multisetColex_add, add_lt_add_iff_right]
      refine multisetColex_lt_iff_count.2 ⟨b + 1, fun j hj => ?_, ?_⟩
      · rw [Multiset.count_replicate, Multiset.count_replicate, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      · rw [Multiset.count_replicate, Multiset.count_replicate_self, ite_eq_right (by omega)]
        exact Nat.pos_of_ne_zero ht0
    · rw [multisetFacet, Multiset.map_add, Multiset.map_replicate, Multiset.card_add,
        Multiset.card_replicate]
      congr 1
      abel

variable {D : ℕ} (hcard : ∀ M ∈ S, Multiset.card M ≤ D + 1)
include hcard

/-- **The shelling of the complex of a compressed multicomplex** (A. Björner, P. Frankl, R. Stanley,
1987; G. M. Ziegler, *Lectures on Polytopes*, p. 267). Let `S` be a finite set of multisets of size
at most `D + 1` that contains with a multiset all its submultisets, and all smaller multisets of the
same size. Then the colexicographic order of the sets `multisetFacet (D + 1) M`, `M ∈ S`, is a
shelling, and the restriction set of the facet of `M` is the facet without
`{0, …, D - |M|}`. -/
theorem exists_isShellingOrder_multisetFacet :
    ∃ F : Fin S.card → Multiset ℕ, (∀ M, M ∈ S ↔ ∃ i, F i = M) ∧
      StrictMono (fun i => toColex (multisetFacet (D + 1) (F i))) ∧
      IsShellingOrder D (fun i => multisetFacet (D + 1) (F i)) ∧
      ∀ i, restrictionSet (fun i => multisetFacet (D + 1) (F i)) i =
        multisetFacet (D + 1) (F i) \ range (D + 1 - Multiset.card (F i)) := by
  have hinj : Set.InjOn (multisetFacet (D + 1)) S := fun M hM N hN h =>
    multisetFacet_injOn (D + 1) (hcard M hM) (hcard N hN) h
  obtain ⟨G, hG, hmem⟩ := Shelling.exists_colex_enumeration (S.image (multisetFacet (D + 1)))
    (card_image_of_injOn hinj)
  have hex : ∀ i, ∃ M ∈ S, multisetFacet (D + 1) M = G i := fun i =>
    mem_image.1 ((hmem _).2 ⟨i, rfl⟩)
  choose F hFS hFG using hex
  have hFG' : (fun i => multisetFacet (D + 1) (F i)) = G := funext hFG
  have hFmem : ∀ M, M ∈ S ↔ ∃ i, F i = M := fun M => by
    constructor
    · intro hM
      obtain ⟨i, hi⟩ := (hmem _).1 (mem_image_of_mem _ hM)
      exact ⟨i, hinj (hFS i) hM ((hFG i).trans hi)⟩
    · rintro ⟨i, rfl⟩
      exact hFS i
  have hmono : StrictMono fun i => toColex (multisetFacet (D + 1) (F i)) := by
    simpa only [hFG] using hG
  have hc : ∀ i, (multisetFacet (D + 1) (F i)).card = D + 1 := fun i =>
    card_multisetFacet (hcard _ (hFS i))
  have hex : ∀ i, ∀ x ∈ multisetFacet (D + 1) (F i), ∀ y < x, y ∉ multisetFacet (D + 1) (F i) →
      ∃ z < x, z ∉ multisetFacet (D + 1) (F i) ∧ ∃ j, multisetFacet (D + 1) (F j) =
        insert z ((multisetFacet (D + 1) (F i)).erase x) := fun i x hx y hyx hy => by
    obtain ⟨z, hz, hzi, N, hN, h⟩ := exists_multisetFacet_eq_insert_erase hlow hcomp (hFS i)
      (hcard _ (hFS i)) hx hyx hy
    obtain ⟨j, rfl⟩ := (hFmem N).1 hN
    exact ⟨z, hz, hzi, j, h⟩
  refine ⟨F, hFmem, hmono, Shelling.isShellingOrder_of_strictMono_toColex hmono hc hex,
    fun i => ?_⟩
  ext x
  rw [Shelling.mem_restrictionSet_iff_of_strictMono_toColex hmono hc hex]
  exact mem_multisetFacet_and_exists_iff

end

theorem card_multisetFacet_sdiff (hM : Multiset.card M ≤ d) :
    (multisetFacet d M \ range (d - Multiset.card M)).card = Multiset.card M := by
  rw [card_sdiff_of_subset, card_multisetFacet hM, card_range]
  · omega
  · rw [multisetFacet_eq]
    exact subset_union_left

/-- **The h-numbers** of a complex that is shelled by the facets of an enumeration `F` of a finite
set `S` of multisets with the restriction sets of `exists_isShellingOrder_multisetFacet`: they count
the multisets of each size in `S`. -/
theorem hNumber_ofFacets_multisetFacet {S : Finset (Multiset ℕ)} (hne : S.Nonempty) {D : ℕ}
    (hcard : ∀ M ∈ S, Multiset.card M ≤ D + 1) {F : Fin S.card → Multiset ℕ}
    (hF : ∀ M, M ∈ S ↔ ∃ i, F i = M)
    (h : IsShellingOrder D fun i => multisetFacet (D + 1) (F i))
    (hR : ∀ i, restrictionSet (fun i => multisetFacet (D + 1) (F i)) i =
      multisetFacet (D + 1) (F i) \ range (D + 1 - Multiset.card (F i))) (k : ℕ) :
    (ofFacets fun i => multisetFacet (D + 1) (F i)).hNumber (D + 1) k =
      ((S.filter fun M => Multiset.card M = k).card : ℤ) := by
  have h1 : univ.image F = S := by
    ext M
    rw [mem_image, hF]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, mem_univ i, h⟩⟩
  have hinj : Function.Injective F := by
    rw [← Set.injOn_univ, ← coe_univ, ← card_image_iff, h1, card_univ, Fintype.card_fin]
  rw [h.hNumber_ofFacets (card_pos.2 hne), Nat.cast_inj, ← card_map ⟨F, hinj⟩]
  congr 1
  ext M
  rw [mem_map, mem_filter, hF]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, rfl⟩, ?_⟩
    rw [← (mem_filter.1 hi).2, hR i, card_multisetFacet_sdiff (hcard _ ((hF _).2 ⟨i, rfl⟩))]
    rfl
  · rintro ⟨⟨i, rfl⟩, hi⟩
    refine ⟨i, mem_filter.2 ⟨mem_univ i, ?_⟩, rfl⟩
    rw [hR i, card_multisetFacet_sdiff (hcard _ ((hF _).2 ⟨i, rfl⟩)), hi]

end TopComb.SimplicialPolytopes
