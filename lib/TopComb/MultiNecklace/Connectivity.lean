module

public import TopComb.Connectivity.Bridge
public import TopComb.MultiNecklace.ConeAttachment
public import TopComb.MultiNecklace.FacetUnion
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The space of labelled divisions is highly connected

The configuration space `Ω(m; G)` of the labelled divisions of a cube is the union of the cells
`range (mk ω)`, one for each labelling `ω`; each is a copy of the product of simplices
`∏ i, Δ_{m i}`.

* `exists_topologicalShelling`: the cells can be ordered such that the intersection of each cell,
  except for the first, with the union of the preceding ones is contractible or the boundary of the
  cell. This is Theorem 5 of arXiv:math/0610800 (M. de Longueville, R. T. Živaljević, *Splitting
  multidimensional necklaces*) for a product of simplices.
* `isConnBelow_configurationSpace`, `isNConnected_configurationSpace`: `Ω(m; G)` is
  `(∑ i, m i - 1)`-connected. The case of two directions and two labels is the connectivity in
  Theorem 3 of the same paper.

A label `g₀` is fixed, and the labellings are ordered by the number of labels different from `g₀`.
The cell of `ω ≠ g₀` meets the union of the preceding ones in the divisions for which a box with
label different from `g₀` is degenerate. This is a union of facets `facetUnion F`, and the cell is
a cone over it. So the cells are attached one at a time by `isConnBelow_union_image_cone`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace

namespace TopComb.MultiNecklace

open ConfigurationSpace

section Facets

variable {ι : Type*} [Fintype ι] {m : ι → ℕ} {G : Type*} (g₀ : G)

open Classical in
/-- The boxes with a label different from `g₀`. -/
def labelSupport (ω : (∀ i, Fin (m i + 1)) → G) : Finset (∀ i, Fin (m i + 1)) :=
  Finset.univ.filter fun j => ω j ≠ g₀

open Classical in
/-- The numbers in direction `i` of the boxes with a label different from `g₀`. -/
def labelFacets (ω : (∀ i, Fin (m i + 1)) → G) (i : ι) : Finset (Fin (m i + 1)) :=
  (labelSupport g₀ ω).image fun j => j i

variable {g₀}

theorem mem_labelSupport {ω : (∀ i, Fin (m i + 1)) → G} {j : ∀ i, Fin (m i + 1)} :
    j ∈ labelSupport g₀ ω ↔ ω j ≠ g₀ := by
  simp [labelSupport]

theorem labelFacets_nonempty {ω : (∀ i, Fin (m i + 1)) → G} (h : (labelSupport g₀ ω).Nonempty)
    (i : ι) : (labelFacets g₀ ω i).Nonempty :=
  h.image _

theorem eq_const_of_labelSupport_card {ω : (∀ i, Fin (m i + 1)) → G}
    (h : (labelSupport g₀ ω).card = 0) : ω = fun _ => g₀ := by
  funext j
  by_contra hj
  exact Finset.notMem_empty j (Finset.card_eq_zero.1 h ▸ mem_labelSupport.2 hj)

/-- Let `s` be a set of labellings different from `ω` with at most as many labels different from
`g₀` as `ω` has, containing all labellings with fewer such labels. The cell of `ω` meets the union
of the cells of `s` in the union of the facets belonging to `labelFacets g₀ ω`. -/
theorem mk_mem_biUnion_iff {ω : (∀ i, Fin (m i + 1)) → G} {s : Set ((∀ i, Fin (m i + 1)) → G)}
    (hs : ∀ ν ∈ s, ν ≠ ω ∧ (labelSupport g₀ ν).card ≤ (labelSupport g₀ ω).card)
    (hs' : ∀ ν, (labelSupport g₀ ν).card < (labelSupport g₀ ω).card → ν ∈ s) (t : divisions m) :
    mk ω t ∈ ⋃ ν ∈ s, range (mk (m := m) ν) ↔ t.1 ∈ facetUnion (labelFacets g₀ ω) := by
  classical
  simp only [mem_iUnion, mem_range]
  constructor
  · rintro ⟨ν, hν, t', ht'⟩
    obtain ⟨rfl, h⟩ := mk_eq_mk.1 ht'
    refine ⟨t'.2, ?_⟩
    by_contra! hne
    have hag : ∀ j ∈ labelSupport g₀ ω, ν j = ω j := fun j hj => by
      by_contra hj'
      obtain ⟨i, hi⟩ := h j hj'
      exact hne i (j i) (Finset.mem_image_of_mem _ hj) hi
    have hsub : labelSupport g₀ ω ⊆ labelSupport g₀ ν := fun j hj =>
      mem_labelSupport.2 (hag j hj ▸ mem_labelSupport.1 hj)
    have heq := Finset.eq_of_subset_of_card_le hsub (hs ν hν).2
    refine (hs ν hν).1 (funext fun j => ?_)
    by_cases hj : j ∈ labelSupport g₀ ω
    · exact hag j hj
    · have h1 : ω j = g₀ := not_not.1 fun h => hj (mem_labelSupport.2 h)
      have h2 : ν j = g₀ := not_not.1 fun h => hj (heq ▸ mem_labelSupport.2 h)
      rw [h1, h2]
  · rintro ⟨-, i, a, ha, h0⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
    refine ⟨Function.update ω j g₀, hs' _ (Finset.card_lt_card ?_), t, mk_eq_mk.2 ⟨rfl, ?_⟩⟩
    · refine Finset.ssubset_iff_of_subset (fun j' hj' => ?_) |>.2 ⟨j, hj, fun h => ?_⟩
      · rw [mem_labelSupport] at hj' ⊢
        by_cases h : j' = j
        · subst h
          exact absurd (Function.update_self ..) hj'
        · rwa [Function.update_of_ne h] at hj'
      · exact mem_labelSupport.1 h (Function.update_self ..)
    · intro j' hj'
      by_cases h : j' = j
      · exact ⟨i, h ▸ h0⟩
      · exact absurd (Function.update_of_ne h ..) hj'

variable (g₀) in
/-- The labellings can be listed such that the number of labels different from `g₀` does not
decrease. -/
theorem exists_equiv_monotone [Finite G] : ∃ e : Fin (Nat.card ((∀ i, Fin (m i + 1)) → G)) ≃
    ((∀ i, Fin (m i + 1)) → G), Monotone fun j => (labelSupport g₀ (e j)).card := by
  classical
  let e₀ := (Finite.equivFin ((∀ i, Fin (m i + 1)) → G)).symm
  exact ⟨(Tuple.sort fun j => (labelSupport g₀ (e₀ j)).card).trans e₀,
    Tuple.monotone_sort fun j => (labelSupport g₀ (e₀ j)).card⟩

/-- The intersection of a cell with the preceding ones for a listing as in
`exists_equiv_monotone`. -/
theorem mk_mem_iUnion_lt_iff {n : ℕ} {e : Fin n ≃ ((∀ i, Fin (m i + 1)) → G)}
    (he : Monotone fun j => (labelSupport g₀ (e j)).card) (j : Fin n) (t : divisions m) :
    mk (e j) t ∈ ⋃ i < j, range (mk (m := m) (e i)) ↔
      t.1 ∈ facetUnion (labelFacets g₀ (e j)) := by
  rw [← mk_mem_biUnion_iff (s := e '' Iio j), biUnion_image]
  · rfl
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨fun h => (ne_of_lt hi) (e.injective h), he (le_of_lt hi)⟩
  · intro ν hν
    obtain ⟨i, rfl⟩ := e.surjective ν
    exact ⟨i, lt_of_not_ge fun h => hν.not_ge (he h), rfl⟩

theorem labelSupport_nonempty_of_lt {n : ℕ} {e : Fin n ≃ ((∀ i, Fin (m i + 1)) → G)}
    (he : Monotone fun j => (labelSupport g₀ (e j)).card) {i j : Fin n} (hij : i < j) :
    (labelSupport g₀ (e j)).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, ← Finset.card_eq_zero] at h
  have h' : (labelSupport g₀ (e i)).card = 0 := Nat.le_zero.1 (h ▸ he hij.le)
  exact hij.ne (e.injective
    ((eq_const_of_labelSupport_card h').trans (eq_const_of_labelSupport_card h).symm))

/-- **The configuration space is shellable** (Theorem 5 of arXiv:math/0610800 for the product of
simplices `∏ i, Δ_{m i}`). The cells `range (mk ω)` of `Ω(m; G)` can be listed such that the
intersection of each cell, except for the first, with the union of the preceding ones is
contractible or the boundary of the cell. By `boundaryHomeomorphSphere` the boundary is a sphere of
dimension `∑ i, m i - 1`. -/
theorem exists_topologicalShelling [Finite G] [Nonempty G] :
    ∃ e : Fin (Nat.card ((∀ i, Fin (m i + 1)) → G)) ≃ ((∀ i, Fin (m i + 1)) → G),
      ∀ j, 0 < j.1 →
        ContractibleSpace ↥(range (mk (m := m) (e j)) ∩ ⋃ i < j, range (mk (m := m) (e i))) ∨
        range (mk (m := m) (e j)) ∩ ⋃ i < j, range (mk (m := m) (e i)) =
          mk (e j) '' {t | t.1 ∈ boundary m} := by
  obtain ⟨g₀⟩ := ‹Nonempty G›
  obtain ⟨e, he⟩ := exists_equiv_monotone (m := m) g₀
  refine ⟨e, fun j hj => ?_⟩
  have hint : range (mk (m := m) (e j)) ∩ ⋃ i < j, range (mk (m := m) (e i)) =
      mk (e j) '' {t | t.1 ∈ facetUnion (labelFacets g₀ (e j))} := by
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, ht⟩
      exact ⟨t, (mk_mem_iUnion_lt_iff he j t).1 ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mem_range_self t, (mk_mem_iUnion_lt_iff he j t).2 ht⟩
  have hne := labelSupport_nonempty_of_lt he (i := ⟨0, hj.trans j.2⟩) (j := j) hj
  by_cases h : ∃ i, ∃ a, a ∉ labelFacets g₀ (e j) i
  · obtain ⟨i, a, ha⟩ := h
    have h1 := contractibleSpace_facetUnion ha (labelFacets_nonempty hne i)
    have h2 : IsEmbedding (mk (m := m) (e j)) :=
      ((continuous_mk (e j)).isClosedEmbedding (mk_injective (e j))).isEmbedding
    let f : facetUnion (labelFacets g₀ (e j)) ≃ₜ
        {t : divisions m | t.1 ∈ facetUnion (labelFacets g₀ (e j))} :=
      { toFun := fun t => ⟨⟨t.1, t.2.1⟩, t.2⟩
        invFun := fun t => ⟨t.1.1, t.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    rw [hint]
    exact Or.inl ((f.trans (h2.homeomorphImage _)).symm.contractibleSpace)
  · push Not at h
    have h1 : labelFacets g₀ (e j) = fun _ => Finset.univ :=
      funext fun i => Finset.eq_univ_of_forall (h i)
    exact Or.inr (by rw [hint, h1])

end Facets

/-! ### Connectivity -/

variable {ι : Type} [Fintype ι] {m : ι → ℕ} {G : Type}

/-- Attaching a cell of the configuration space along a union of facets. -/
theorem isConnBelow_union_range_mk [Nonempty ι] {ω : (∀ i, Fin (m i + 1)) → G}
    {F : ∀ i, Finset (Fin (m i + 1))} (hF : ∀ i, (F i).Nonempty)
    {A : Set (ConfigurationSpace m G)} (hA : IsClosed A)
    (hAF : ∀ t : divisions m, mk ω t ∈ A ↔ t.1 ∈ facetUnion F) {n : ℕ} (hn : ∑ i, m i = n + 1)
    (h : IsConnBelow (n + 1) A) : IsConnBelow (n + 1) ↥(A ∪ range (mk (m := m) ω)) := by
  classical
  let c := facetCenter F
  have hc : c ∈ divisions m := facetCenter_mem hF
  let D : Set (∀ i, Fin (m i + 1) → ℝ) := {u | c + u ∈ divisions m}
  let q (u : ∀ i, Fin (m i + 1) → ℝ) : ConfigurationSpace m G :=
    if hu : c + u ∈ divisions m then mk ω ⟨c + u, hu⟩ else mk ω ⟨c, hc⟩
  have hqD {u : ∀ i, Fin (m i + 1) → ℝ} (hu : u ∈ D) : q u = mk ω ⟨c + u, hu⟩ := dite_eq_left hu
  have himg : q '' D = range (mk (m := m) ω) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, (hqD hu).symm⟩
    · rintro ⟨t, rfl⟩
      have ht : c + (t.1 - c) = t.1 := add_sub_cancel _ _
      have ht' : t.1 - c ∈ D := by
        change c + (t.1 - c) ∈ divisions m
        exact ht.symm ▸ t.2
      exact ⟨t.1 - c, ht', (hqD ht').trans (congrArg _ (Subtype.ext ht))⟩
  have hs := sigma_nonempty hF
  rw [← himg]
  refine isConnBelow_union_image_cone (p := facetGauge F hs)
    ((Homeomorph.addLeft c).isCompact_preimage.2 (isCompact_divisions m))
    (by change c + 0 ∈ divisions m; rwa [add_zero]) (continuous_facetGauge hs)
    (fun a ha u => facetGauge_smul ha u) (fun u hu => facetGauge_nonneg hF hu)
    (fun u hu => facetGauge_le_one hu) (fun u hu => eq_zero_of_facetGauge_eq_zero hF hu)
    (fun u hu a ha hle => facetCenter_add_smul_mem hF hu ha hle) ?_ ?_ hA ?_ h ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun u : D => mk ω (⟨c + u.1, u.2⟩ : divisions m) :=
      (continuous_mk ω).comp ((continuous_const.add continuous_subtype_val).subtype_mk _)
    exact h1.congr fun u => (hqD u.2).symm
  · intro u hu v hv huv
    rw [hqD hu, hqD hv] at huv
    exact add_left_cancel (congrArg Subtype.val (mk_injective ω huv))
  · intro u hu
    rw [hqD hu, hAF]
    exact (facetGauge_eq_one_iff hu).symm
  · let f : ↥{u | u ∈ D ∧ facetGauge F hs u = 1} ≃ₜ facetUnion F :=
      { toFun := fun u => ⟨c + u.1, (facetGauge_eq_one_iff u.2.1).1 u.2.2⟩
        invFun := fun t => ⟨t.1 - c, by
          have ht : c + (t.1 - c) = t.1 := add_sub_cancel _ _
          have ht' : c + (t.1 - c) ∈ divisions m := ht.symm ▸ t.2.1
          exact ⟨ht', (facetGauge_eq_one_iff ht').2 (ht.symm ▸ t.2)⟩⟩
        left_inv := fun u => Subtype.ext (add_sub_cancel_left _ _)
        right_inv := fun t => Subtype.ext (add_sub_cancel _ _)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact (IsConnBelow.homeomorph_iff f n).2 (isConnBelow_facetUnion hF hn)

/-- The unions of the first cells of the configuration space, for a listing as in
`exists_equiv_monotone`, are highly connected. -/
theorem isConnBelow_iUnion_le [Nonempty ι] {n N : ℕ} (hn : ∑ i, m i = n + 1) {g₀ : G}
    {e : Fin N ≃ ((∀ i, Fin (m i + 1)) → G)}
    (he : Monotone fun j => (labelSupport g₀ (e j)).card) (k : ℕ) (hk : k < N) :
    IsConnBelow (n + 1) ↥(⋃ i ≤ (⟨k, hk⟩ : Fin N), range (mk (m := m) (e i))) := by
  induction k with
  | zero =>
    have h1 : ⋃ i ≤ (⟨0, hk⟩ : Fin N), range (mk (m := m) (e i)) =
        range (mk (m := m) (e ⟨0, hk⟩)) := by
      refine Subset.antisymm (iUnion₂_subset fun i hi => ?_)
        (subset_iUnion₂_of_subset ⟨0, hk⟩ le_rfl subset_rfl)
      rw [show i = ⟨0, hk⟩ from Fin.ext (Nat.le_zero.1 hi)]
    rw [h1]
    have h2 := ((continuous_mk (m := m) (e ⟨0, hk⟩)).isClosedEmbedding
      (mk_injective _)).isEmbedding.toHomeomorph
    have hne : (divisions m).Nonempty :=
      ⟨_, facetCenter_mem (F := fun _ => Finset.univ) fun _ => Finset.univ_nonempty⟩
    have := (convex_divisions m).contractibleSpace hne
    exact (IsConnBelow.homeomorph_iff h2 _).1 (IsConnBelow.of_contractibleSpace _)
  | succ k ih =>
    let j : Fin N := ⟨k + 1, hk⟩
    have hlt : ⋃ i < j, range (mk (m := m) (e i)) =
        ⋃ i ≤ (⟨k, k.lt_succ_self.trans hk⟩ : Fin N), range (mk (m := m) (e i)) :=
      iUnion_congr fun i => iUnion_congr_Prop Nat.lt_succ_iff fun _ => rfl
    have hle : ⋃ i ≤ j, range (mk (m := m) (e i)) =
        (⋃ i < j, range (mk (m := m) (e i))) ∪ range (mk (m := m) (e j)) := by
      ext x
      simp only [mem_iUnion, mem_union, exists_prop]
      constructor
      · rintro ⟨i, hi, hx⟩
        rcases hi.eq_or_lt with rfl | hi
        exacts [Or.inr hx, Or.inl ⟨i, hi, hx⟩]
      · rintro (⟨i, hi, hx⟩ | hx)
        exacts [⟨i, hi.le, hx⟩, ⟨j, le_rfl, hx⟩]
    change IsConnBelow (n + 1) ↥(⋃ i ≤ j, range (mk (m := m) (e i)))
    rw [hle]
    have hne := labelSupport_nonempty_of_lt he (i := ⟨0, k.succ_pos.trans hk⟩) (j := j)
      (Nat.succ_pos k)
    refine isConnBelow_union_range_mk (labelFacets_nonempty hne) ?_
      (mk_mem_iUnion_lt_iff he j) hn ?_
    · exact (toFinite (Iio j)).isClosed_biUnion fun i _ =>
        (isCompact_range (continuous_mk _)).isClosed
    · rw [hlt]
      exact ih _

variable (m G) in
/-- **The configuration space is highly connected**: the space `Ω(m; G)` of the divisions of the
cube by `m i` hyperplanes perpendicular to `e_i`, with boxes labelled by a finite nonempty set `G`,
is `(∑ i, m i - 1)`-connected (Theorem 5 and Corollary 1 of arXiv:math/0610800 for the product
of simplices `∏ i, Δ_{m i}`; the connectivity in Theorem 3 of the same paper is the case of two
directions and two labels). -/
theorem isConnBelow_configurationSpace [Finite G] [Nonempty G] :
    IsConnBelow (∑ i, m i) (ConfigurationSpace m G) := by
  classical
  rcases Nat.eq_zero_or_eq_succ_pred (∑ i, m i) with h0 | hn
  · rw [h0]
    exact (isConnBelow_zero _).2 inferInstance
  obtain ⟨n, hn⟩ : ∃ n, ∑ i, m i = n + 1 := ⟨_, hn⟩
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hn
  obtain ⟨g₀⟩ := ‹Nonempty G›
  obtain ⟨e, he⟩ := exists_equiv_monotone (m := m) g₀
  generalize Nat.card ((∀ i, Fin (m i + 1)) → G) = N at e he
  have hNpos : 0 < N := (e.symm fun _ => g₀).pos
  have hall : ⋃ i ≤ (⟨N - 1, by omega⟩ : Fin N), range (mk (m := m) (e i)) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨ω, t, rfl⟩ := exists_mk x
    obtain ⟨i, rfl⟩ := e.surjective ω
    exact mem_iUnion₂.2 ⟨i, Nat.le_sub_one_of_lt i.2, mem_range_self t⟩
  have hfin := isConnBelow_iUnion_le hn he (N - 1) (by omega)
  rw [hall] at hfin
  rw [hn]
  exact (IsConnBelow.homeomorph_iff (Homeomorph.Set.univ _) _).1 hfin

variable (G) in
/-- The space of labelled divisions is `n`-connected if `∑ i, m i = n + 1`. -/
theorem isNConnected_configurationSpace [Finite G] [Nonempty G] {n : ℕ} (hn : ∑ i, m i = n + 1) :
    IsNConnected n (ConfigurationSpace m G) :=
  isConnBelow_succ_iff_isNConnected'.1 (hn ▸ isConnBelow_configurationSpace m G)

end TopComb.MultiNecklace
