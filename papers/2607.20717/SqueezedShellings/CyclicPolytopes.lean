module

public import SqueezedShellings.Ridges
public import TopComb.Polytope.Cyclic

/-!
# The set `𝓕^{[1,n]}_{2t}` and the cyclic polytope

Lemma 2.3 and the definition of `𝓕^{[1,n]}_{2t}` in Section 2.4 of arXiv:2607.20717.

* `SqueezedShellings.lemma_2_3`: Gale's evenness condition.
* `SqueezedShellings.mem_image_family_iff_even`: the sets `{a_1, a_1 + 1, …, a_t, a_t + 1}` are the
  subsets of `{1, …, n}` with `2t` elements such that an even number of elements is smaller than
  any given number outside the set.
* `SqueezedShellings.mem_image_family_iff`: **the sets of `𝓕^{[1,n]}_{2t}` are the facets of the
  cyclic polytope `C_{2t}(n)` with a left set and a right set of even size**; the middle sets of a
  facet have even size by Gale's condition.
-/

@[expose] public section

open Finset TopComb TopComb.Squeezed TopComb.Polytope

namespace SqueezedShellings

variable {n t : ℕ} {F : Finset ℕ}

/-- **Lemma 2.3. Gale's evenness condition.** The vertices of the cyclic polytope `C_d(N + 1)` with
the parameters `u_0 < … < u_N` are numbered by `Fin (N + 1)`. A set of `d` vertices is a facet if
and only if between any two vertices outside the set there is an even number of its elements. -/
theorem lemma_2_3 {N d : ℕ} {u : Fin (N + 1) → ℝ} (hu : StrictMono u) (hd : 1 ≤ d) (hdN : d ≤ N)
    {σ : Finset (Fin (N + 1))} (hcard : σ.card = d) :
    σ ∈ (boundaryCx (cyclicPts d u)).faces ↔
      ∀ i j, i ∉ σ → j ∉ σ → i < j → Even (σ.filter fun k => i < k ∧ k < j).card :=
  gale_evenness hu hd hdN hcard

/-- The right set of `F`: the elements `y` of `F` such that `F` contains all numbers `y, …, n`. -/
def rightSet (n : ℕ) (F : Finset ℕ) : Finset ℕ := F.filter fun y => Icc y n ⊆ F

/-! ### Unions of pairs -/

private theorem even_card_filter_facet {a : Fin t → ℕ} (ha : IsSpaced a) {y : ℕ}
    (hy : y ∉ facet a) : Even ((facet a).filter (· < y)).card := by
  have h1 : (facet a).filter (· < y) =
      ((univ.filter fun i : Fin t => a i < y) ×ˢ (univ : Finset Bool)).image
        (Squeezed.vertex a) := by
    ext v
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨h, hv⟩
      obtain ⟨⟨i, s⟩, -, rfl⟩ := mem_image.1 h
      refine ⟨(i, s), mem_product.2 ⟨mem_filter.2 ⟨mem_univ i, ?_⟩, mem_univ s⟩, rfl⟩
      exact (Nat.le_add_right _ _).trans_lt hv
    · rintro ⟨⟨i, s⟩, h, rfl⟩
      have h2 := (mem_filter.1 (mem_product.1 h).1).2
      refine ⟨vertex_mem_facet a _, ?_⟩
      have h3 : a i + 1 ≠ y := fun e => hy (e ▸ right_mem_facet a i)
      have h4 : Squeezed.vertex a (i, s) ≤ a i + 1 := by
        rw [Squeezed.vertex]
        split_ifs <;> simp
      simp only at h2
      omega
  rw [h1, card_image_of_injective _ ha.vertex_injective, card_product, card_univ,
    Fintype.card_bool]
  exact even_two.mul_left _

/-- The sets of `𝓕^{[1,n]}_{2t}` in terms of parities. -/
theorem mem_image_family_iff_even : F ∈ (family n t).image facet ↔ F ⊆ Icc 1 n ∧ F.card = 2 * t ∧
    ∀ y ∈ Icc 1 n, y ∉ F → Even (F.filter (· < y)).card := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h
    obtain ⟨h1, h2⟩ := mem_family.1 ha
    refine ⟨fun v hv => ?_, h1.isSpaced.card_facet,
      fun y _ hy => even_card_filter_facet h1.isSpaced hy⟩
    obtain ⟨i, hi⟩ := mem_facet.1 hv
    have := h1.one_le i
    have := h2 i
    exact mem_Icc.2 (by omega)
  · rintro ⟨h1, h2, h3⟩
    suffices h : ∃ a : Fin t → ℕ, IsSpaced a ∧ facet a = F by
      obtain ⟨a, ha, rfl⟩ := h
      have h4 := fun i => mem_Icc.1 (h1 (left_mem_facet a i))
      have h5 := fun i => mem_Icc.1 (h1 (right_mem_facet a i))
      exact mem_image_of_mem _ (mem_family.2 ⟨⟨ha, fun i => (h4 i).1⟩, fun i => (h5 i).2⟩)
    induction t generalizing F with
    | zero =>
      obtain rfl := card_eq_zero.1 h2
      exact ⟨Fin.elim0, fun i => i.elim0, by simp [facet]⟩
    | succ t ih =>
      have hne : F.Nonempty := card_pos.1 (by omega)
      have hk := F.min'_mem hne
      have hmin : ∀ x ∈ F, F.min' hne ≤ x := fun x hx => F.min'_le x hx
      generalize F.min' hne = k at hk hmin
      obtain ⟨hk1, hkn⟩ := mem_Icc.1 (h1 hk)
      have hk' : k + 1 ∈ F := by
        by_contra hk'
        have h4 : F.filter (· < k + 1) = {k} := by
          ext x
          rw [mem_filter, mem_singleton]
          refine ⟨fun h => ?_, fun h => by rw [h]; exact ⟨hk, Nat.lt_succ_self _⟩⟩
          have := hmin x h.1
          omega
        by_cases h5 : k + 1 ≤ n
        · have h6 := h3 (k + 1) (mem_Icc.2 ⟨by omega, h5⟩) hk'
          rw [h4, card_singleton] at h6
          exact absurd h6 (by decide)
        · have h6 : F.filter (· < k + 1) = F := filter_true_of_mem fun x hx => by
            have := (mem_Icc.1 (h1 hx)).2
            omega
          rw [h6] at h4
          rw [h4, card_singleton] at h2
          omega
      have hsub : ({k, k + 1} : Finset ℕ) ⊆ F :=
        insert_subset_iff.2 ⟨hk, singleton_subset_iff.2 hk'⟩
      have hc : ({k, k + 1} : Finset ℕ).card = 2 := card_pair (by omega)
      obtain ⟨c, hc1, hc2⟩ := ih (F := F \ {k, k + 1}) (sdiff_subset.trans h1)
        (by rw [card_sdiff_of_subset hsub, h2, hc]; omega) fun y hy hyF => by
          by_cases hyk : k + 1 < y
          · have h4 := h3 y hy fun h => hyF (mem_sdiff.2 ⟨h, by
              rw [mem_insert, mem_singleton]; omega⟩)
            have h5 : (F \ {k, k + 1}).filter (· < y) = F.filter (· < y) \ {k, k + 1} := by
              ext x
              simp only [mem_filter, mem_sdiff]
              tauto
            have h6 : ({k, k + 1} : Finset ℕ) ⊆ F.filter (· < y) := insert_subset_iff.2
              ⟨mem_filter.2 ⟨hk, by omega⟩, singleton_subset_iff.2 (mem_filter.2 ⟨hk', hyk⟩)⟩
            rw [h5, card_sdiff_of_subset h6, hc, Nat.even_sub (hc ▸ card_le_card h6)]
            exact iff_of_true h4 even_two
          · rw [filter_eq_empty_iff.2 fun x hx => ?_, card_empty]
            · exact ⟨0, rfl⟩
            · obtain ⟨h4, h5⟩ := mem_sdiff.1 hx
              rw [mem_insert, mem_singleton] at h5
              have := hmin x h4
              omega
      have hgt : ∀ i, k + 1 < c i := fun i => by
        obtain ⟨h4, h5⟩ := mem_sdiff.1 (hc2 ▸ left_mem_facet c i)
        rw [mem_insert, mem_singleton] at h5
        have := hmin _ h4
        omega
      refine ⟨Fin.cons k c, fun i j hij => ?_, ?_⟩
      · cases j using Fin.cases with
        | zero => exact absurd hij i.not_lt_zero
        | succ j =>
          cases i using Fin.cases with
          | zero => exact hgt j
          | succ i => exact hc1 i j (Fin.succ_lt_succ_iff.1 hij)
      · rw [← sdiff_union_of_subset hsub, ← hc2]
        ext x
        rw [mem_facet, mem_union, mem_facet, mem_insert, mem_singleton, Fin.exists_fin_succ,
          Fin.cons_zero, or_comm]
        rfl

/-! ### Left sets, middle sets and right sets -/

private theorem card_lt_eq {y z : ℕ} (hy : y ∉ F) (hyz : y < z) :
    (F.filter (· < z)).card = (F.filter (· < y)).card +
      (F.filter fun x => y < x ∧ x < z).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h, h'⟩
      rcases lt_trichotomy x y with h2 | rfl | h2
      · exact .inl ⟨h, h2⟩
      · exact absurd h hy
      · exact .inr ⟨h, h2, h'⟩
    · rintro (⟨h, h'⟩ | ⟨h, -, h'⟩)
      · exact ⟨h, h'.trans hyz⟩
      · exact ⟨h, h'⟩
  · exact disjoint_left.2 fun x h h' => by
      have := (mem_filter.1 h).2
      have := (mem_filter.1 h').2.1
      omega

/-- All numbers of elements below the gaps are even if and only if the left set, the middle sets and
the right set of `F` have even size. -/
private theorem forall_even_iff (h2 : Even F.card) (hne : ∃ y ∈ Icc 1 n, y ∉ F) :
    (∀ y ∈ Icc 1 n, y ∉ F → Even (F.filter (· < y)).card) ↔
      Even (leftSet F).card ∧ Even (rightSet n F).card ∧
        ∀ y ∈ Icc 1 n, ∀ z ∈ Icc 1 n, y ∉ F → z ∉ F → y < z →
          Even (F.filter fun x => y < x ∧ x < z).card := by
  classical
  have hS : (Icc 1 n \ F).Nonempty := let ⟨y, hy, h⟩ := hne; ⟨y, mem_sdiff.2 ⟨hy, h⟩⟩
  obtain ⟨hp, hpF⟩ := mem_sdiff.1 (min'_mem _ hS)
  obtain ⟨hq, hqF⟩ := mem_sdiff.1 (max'_mem _ hS)
  have hpmin : ∀ y ∈ Icc 1 n, y ∉ F → (Icc 1 n \ F).min' hS ≤ y := fun y hy h =>
    min'_le _ y (mem_sdiff.2 ⟨hy, h⟩)
  have hqmax : ∀ y ∈ Icc 1 n, y ∉ F → y ≤ (Icc 1 n \ F).max' hS := fun y hy h =>
    le_max' _ y (mem_sdiff.2 ⟨hy, h⟩)
  generalize (Icc 1 n \ F).min' hS = p at hp hpF hpmin
  generalize (Icc 1 n \ F).max' hS = q at hq hqF hqmax
  have hp' := mem_Icc.1 hp
  have hq' := mem_Icc.1 hq
  have hleft : leftSet F = F.filter (· < p) := by
    refine filter_congr fun x hx => ⟨fun h => ?_, fun h y hy => ?_⟩
    · by_contra h'
      exact hpF (h (mem_Icc.2 ⟨hp'.1, not_lt.1 h'⟩))
    · by_contra hyF
      have hy' := mem_Icc.1 hy
      have := hpmin y (mem_Icc.2 ⟨hy'.1, by omega⟩) hyF
      omega
  have hright : rightSet n F = F.filter (q < ·) := by
    refine filter_congr fun x hx => ⟨fun h => ?_, fun h y hy => ?_⟩
    · by_contra h'
      exact hqF (h (mem_Icc.2 ⟨not_lt.1 h', hq'.2⟩))
    · by_contra hyF
      have hy' := mem_Icc.1 hy
      have := hqmax y (mem_Icc.2 ⟨by omega, hy'.2⟩) hyF
      omega
  have hsum : F.card = (F.filter (· < q)).card + (F.filter (q < ·)).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_filter, mem_union]
      constructor
      · intro h
        have h3 : x ≠ q := fun e => hqF (e ▸ h)
        rcases lt_or_gt_of_ne h3 with h4 | h4
        · exact .inl ⟨h, h4⟩
        · exact .inr ⟨h, h4⟩
      · rintro (h | h) <;> exact h.1
    · exact disjoint_left.2 fun x h h' => by
        have := (mem_filter.1 h).2
        have := (mem_filter.1 h').2
        omega
  rw [hleft, hright]
  constructor
  · intro h
    refine ⟨h p hp hpF, ?_, fun y hy z hz hyF hzF hyz => ?_⟩
    · rw [hsum, Nat.even_add] at h2
      exact h2.1 (h q hq hqF)
    · have h3 := h z hz hzF
      rw [card_lt_eq hyF hyz, Nat.even_add] at h3
      exact h3.1 (h y hy hyF)
  · rintro ⟨h3, -, h4⟩ y hy hyF
    rcases (hpmin y hy hyF).eq_or_lt with rfl | h5
    · exact h3
    · rw [card_lt_eq hpF h5]
      exact h3.add (h4 p hp y hy hpF hyF h5)

/-- The numbers of the vertices: the vertex `v ∈ Fin (N + 1)` has the number `v + 1`. -/
def labels {N : ℕ} (σ : Finset (Fin (N + 1))) : Finset ℕ :=
  σ.image fun v : Fin (N + 1) => (v : ℕ) + 1

/-- **The set `𝓕^{[1,n]}_{2t}`** for `1 ≤ 2t < n`, `n = N + 1`. Let `u_0 < … < u_N` be real
numbers and let `σ` be a set of `2t` vertices of the cyclic polytope `C_{2t}(n)`; the vertex `v ∈
Fin (N + 1)` has the number `v + 1`. The set of the numbers of `σ` belongs to `𝓕^{[1,n]}_{2t}` if
and only if `σ` is a facet of `C_{2t}(n)` and the left set and the right set have even size. -/
theorem mem_image_family_iff {N : ℕ} {u : Fin (N + 1) → ℝ} (hu : StrictMono u) (ht : 1 ≤ t)
    (htN : 2 * t ≤ N) {σ : Finset (Fin (N + 1))} (hcard : σ.card = 2 * t) :
    labels σ ∈ (family (N + 1) t).image facet ↔
      σ ∈ (boundaryCx (cyclicPts (2 * t) u)).faces ∧
        Even (leftSet (labels σ)).card ∧
          Even (rightSet (N + 1) (labels σ)).card := by
  have hinj : Function.Injective fun v : Fin (N + 1) => (v : ℕ) + 1 := fun v w h =>
    Fin.ext (Nat.succ.inj h)
  have hmem : ∀ v : Fin (N + 1), (v : ℕ) + 1 ∈ labels σ ↔ v ∈ σ := fun v => by
    rw [labels]
    exact hinj.mem_finset_image
  have h1 : labels σ ⊆ Icc 1 (N + 1) := fun x hx => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hx
    exact mem_Icc.2 ⟨Nat.succ_pos _, v.isLt⟩
  have h2 : (labels σ).card = 2 * t := by
    rw [labels, card_image_of_injective _ hinj, hcard]
  have hne : ∃ y ∈ Icc 1 (N + 1), y ∉ labels σ := by
    by_contra h
    push Not at h
    have h3 := card_le_card (show Icc 1 (N + 1) ⊆ _ from h)
    rw [Nat.card_Icc, h2] at h3
    omega
  rw [mem_image_family_iff_even, lemma_2_3 hu (by omega) htN hcard,
    and_iff_right h1, and_iff_right h2, forall_even_iff (h2 ▸ even_two_mul t) hne]
  have h3 : (∀ y ∈ Icc 1 (N + 1), ∀ z ∈ Icc 1 (N + 1), y ∉ labels σ →
      z ∉ labels σ → y < z →
        Even ((labels σ).filter fun x => y < x ∧ x < z).card) ↔
      ∀ i j, i ∉ σ → j ∉ σ → i < j → Even (σ.filter fun k => i < k ∧ k < j).card := by
    have h4 : ∀ i j : Fin (N + 1), ((labels σ).filter fun x =>
        (i : ℕ) + 1 < x ∧ x < j + 1).card = (σ.filter fun k => i < k ∧ k < j).card := fun i j => by
      rw [labels, filter_image, card_image_of_injective _ hinj]
      simp only [Nat.succ_lt_succ_iff, Fin.lt_def]
    constructor
    · intro h i j hi hj hij
      rw [← h4]
      exact h _ (mem_Icc.2 ⟨Nat.succ_pos _, i.isLt⟩) _ (mem_Icc.2 ⟨Nat.succ_pos _, j.isLt⟩)
        (fun h => hi ((hmem i).1 h)) (fun h => hj ((hmem j).1 h))
        (Nat.succ_lt_succ (Fin.lt_def.1 hij))
    · intro h y hy z hz hyF hzF hyz
      obtain ⟨hy1, hy2⟩ := mem_Icc.1 hy
      obtain ⟨hz1, hz2⟩ := mem_Icc.1 hz
      obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
      rw [h4 ⟨y, by omega⟩ ⟨z, by omega⟩]
      exact h _ _ (fun h => hyF ((hmem ⟨y, by omega⟩).2 h))
        (fun h => hzF ((hmem ⟨z, by omega⟩).2 h))
        (Fin.lt_def.2 (Nat.lt_of_succ_lt_succ hyz))
  rw [h3]
  tauto

end SqueezedShellings
