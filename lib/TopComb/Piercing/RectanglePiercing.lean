module

public import TopComb.Piercing.DepthToPiercing

@[expose] public section

/-!
# Piercing numbers of families of axis-parallel rectangles

The *piercing number* `τ(F)` of a finite family of nonempty sets is the least number of points that
meet all members. For axis-parallel rectangles it is at most a constant times the largest number
`ν(F)` of pairwise disjoint members. The constant is computed from a constant `A` for the depth
bound (`TopComb.Piercing.Rectangles.DepthBound A`).

* `TopComb.Piercing.Rectangles.piercingNumber`: the piercing number of a family of sets.
* `TopComb.Piercing.Rectangles.DepthBound.piercingNumber_le`: `τ(F) ≤ c ν(F)` for
  `c = 2 (1 + 60 A log (2160 e² A²))`, for indexed families, in which members may be repeated.
* `TopComb.Piercing.Rectangles.DepthBound.piercingNumber_coe_le`,
  `TopComb.Piercing.Rectangles.DepthBound.exists_finset_card_le_of_finset`: the same for finite sets
  of rectangles, the second one without the numbers `τ` and `ν`.
* `TopComb.Piercing.Rectangles.DepthBound.exists_constant`: one constant `c < 1.6 · 10¹¹` for all
  finite sets of rectangles, if `A ≤ 29491200`.
* `TopComb.Piercing.Rectangles.DepthBound.exists_pairwiseDisjoint_or_exists_mem`: a family of more
  than `A (s - 1) (t - 1)` rectangles has `s` pairwise disjoint members or `t` members with a common
  point.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000.
* A. Gyárfás, J. Lehel, *Covering and coloring problems for relatives of intervals*, Discrete Math.
  55 (1985), 167–180.
-/

noncomputable section

open Finset

namespace TopComb.Piercing.Rectangles

variable {ι X : Type*} {A : ℕ}

/-- The *piercing number* `τ` of a family of sets: the least number of points that meet all
members. -/
def piercingNumber (F : ι → Set X) : ℕ :=
  sInf {n | ∃ S : Finset X, #S = n ∧ ∀ i, ∃ x ∈ S, x ∈ F i}

theorem piercingNumber_le_card {F : ι → Set X} {S : Finset X} (h : ∀ i, ∃ x ∈ S, x ∈ F i) :
    piercingNumber F ≤ #S :=
  Nat.sInf_le ⟨S, rfl, h⟩

/-- The piercing number of a finite family of nonempty sets is attained. -/
theorem exists_card_eq_piercingNumber [Finite ι] {F : ι → Set X} (hF : ∀ i, (F i).Nonempty) :
    ∃ S : Finset X, #S = piercingNumber F ∧ ∀ i, ∃ x ∈ S, x ∈ F i := by
  classical
  have := Fintype.ofFinite ι
  choose f hf using hF
  exact Nat.sInf_mem (s := {n | ∃ S : Finset X, #S = n ∧ ∀ i, ∃ x ∈ S, x ∈ F i})
    ⟨_, univ.image f, rfl, fun i => ⟨f i, mem_image_of_mem f (mem_univ i), hf i⟩⟩

/-- The matching number of the family of the elements of a finite set `𝓕` of sets, in terms of
subsets of `𝓕`. -/
theorem matchingLE_coe_iff {𝓕 : Finset (Set X)} {k : ℕ} :
    MatchingLE (fun R : 𝓕 => (R : Set X)) k ↔
      ∀ 𝓜 ⊆ 𝓕, (𝓜 : Set (Set X)).PairwiseDisjoint id → #𝓜 ≤ k := by
  classical
  refine ⟨fun h 𝓜 h𝓜 hd => ?_, fun h s hs => ?_⟩
  · have h1 := h (𝓜.subtype (· ∈ 𝓕)) fun a ha b hb hab =>
      hd (mem_subtype.1 (mem_coe.1 ha)) (mem_subtype.1 (mem_coe.1 hb)) fun h => hab (Subtype.ext h)
    rwa [card_subtype, filter_true_of_mem h𝓜] at h1
  · rw [← card_map (Function.Embedding.subtype _)]
    refine h _ (fun R hR => ?_) fun R hR R' hR' hne => ?_
    · obtain ⟨a, -, rfl⟩ := mem_map.1 hR
      exact a.2
    · obtain ⟨a, ha, rfl⟩ := mem_map.1 (mem_coe.1 hR)
      obtain ⟨b, hb, rfl⟩ := mem_map.1 (mem_coe.1 hR')
      exact hs ha hb fun h => hne (h ▸ rfl)

/-! ### Piercing -/

/-- **A linear bound for piercing rectangles** (Theorem 1 of arXiv:2612.25000): `τ(F) ≤ c ν(F)` for
every finite family of axis-parallel rectangles, with `c = 2 (1 + 60 A log (2160 e² A²))` for a
constant `A` for the depth bound. -/
theorem DepthBound.piercingNumber_le (hA : DepthBound A) [Fintype ι] {F : ι → Set (ℝ × ℝ)}
    (hF : ∀ i, IsRectangle (F i)) :
    (piercingNumber F : ℝ) ≤ piercingConstant A * matchingNumber F := by
  obtain ⟨S, hS, hS'⟩ := hA.exists_finset_card_le hF (matchingLE_matchingNumber F)
  exact (Nat.cast_le.2 (piercingNumber_le_card hS')).trans hS

/-- **A linear bound for piercing rectangles** (Theorem 1 of arXiv:2612.25000), for finite sets of
axis-parallel rectangles. -/
theorem DepthBound.piercingNumber_coe_le (hA : DepthBound A) {𝓕 : Finset (Set (ℝ × ℝ))}
    (h𝓕 : ∀ R ∈ 𝓕, IsRectangle R) :
    (piercingNumber (fun R : 𝓕 => (R : Set (ℝ × ℝ))) : ℝ) ≤
      piercingConstant A * matchingNumber fun R : 𝓕 => (R : Set (ℝ × ℝ)) :=
  hA.piercingNumber_le fun R => h𝓕 R R.2

/-- **A linear bound for piercing rectangles** (Theorem 1 of arXiv:2612.25000), without the numbers
`τ` and `ν`: if no `k + 1` elements of a finite set `𝓕` of axis-parallel rectangles are pairwise
disjoint, then some set of at most `c k` points meets all elements of `𝓕`. -/
theorem DepthBound.exists_finset_card_le_of_finset (hA : DepthBound A)
    {𝓕 : Finset (Set (ℝ × ℝ))} (h𝓕 : ∀ R ∈ 𝓕, IsRectangle R) {k : ℕ}
    (hk : ∀ 𝓜 ⊆ 𝓕, (𝓜 : Set (Set (ℝ × ℝ))).PairwiseDisjoint id → #𝓜 ≤ k) :
    ∃ S : Finset (ℝ × ℝ), (#S : ℝ) ≤ piercingConstant A * k ∧ ∀ R ∈ 𝓕, ∃ x ∈ S, x ∈ R := by
  obtain ⟨S, hS, hS'⟩ := hA.exists_finset_card_le (F := fun R : 𝓕 => (R : Set (ℝ × ℝ)))
    (fun R => h𝓕 R R.2) (matchingLE_coe_iff.2 hk)
  exact ⟨S, hS, fun R hR => hS' ⟨R, hR⟩⟩

/-- **Theorem 1 of arXiv:2612.25000**, from a constant `A ≤ 29491200` for the depth bound: there is
a constant `c < 1.6 · 10¹¹` with `τ(𝓕) ≤ c ν(𝓕)` for every finite set `𝓕` of axis-parallel
rectangles. -/
theorem DepthBound.exists_constant (hA : DepthBound A) (hA' : A ≤ 29491200) :
    ∃ c : ℝ, c < 160000000000 ∧ ∀ 𝓕 : Finset (Set (ℝ × ℝ)), (∀ R ∈ 𝓕, IsRectangle R) →
      (piercingNumber (fun R : 𝓕 => (R : Set (ℝ × ℝ))) : ℝ) ≤
        c * matchingNumber fun R : 𝓕 => (R : Set (ℝ × ℝ)) :=
  ⟨piercingConstant A, piercingConstant_lt hA', fun _ h𝓕 => hA.piercingNumber_coe_le h𝓕⟩

/-! ### Disjoint members or a common point -/

/-- **A Ramsey bound for rectangles** (Corollary 3 of arXiv:2612.25000): a family of more than
`A (s - 1) (t - 1)` axis-parallel rectangles has `s` pairwise disjoint members or `t` members with a
common point. Here `A` is a constant for the depth bound, and members may be repeated. -/
theorem DepthBound.exists_pairwiseDisjoint_or_exists_mem (hA : DepthBound A) [Fintype ι]
    {F : ι → Set (ℝ × ℝ)} (hF : ∀ i, IsRectangle (F i)) {s t : ℕ}
    (h : A * (s - 1) * (t - 1) < Fintype.card ι) :
    (∃ I : Finset ι, #I = s ∧ (I : Set ι).PairwiseDisjoint F) ∨
      ∃ I : Finset ι, #I = t ∧ ∃ x, ∀ i ∈ I, x ∈ F i := by
  classical
  by_contra! hn
  obtain ⟨h1, h2⟩ := hn
  have hD : DepthLE F (t - 1) := fun x => by
    by_contra! hx
    obtain ⟨I, hI, hI'⟩ := exists_subset_card_eq (show t ≤ #{i | x ∈ F i} by omega)
    obtain ⟨i, hi, hi'⟩ := h2 I hI' x
    exact hi' (mem_filter.1 (hI hi)).2
  have hM : MatchingLE F (s - 1) := fun I hI => by
    by_contra! hs
    obtain ⟨I', h3, h4⟩ := exists_subset_card_eq (show s ≤ #I by omega)
    exact h1 I' h4 (hI.subset (coe_subset.2 h3))
  have h3 := hA.card_le hF hD hM
  rw [mul_right_comm] at h3
  omega

/-- **A Ramsey bound for rectangles** (Corollary 3 of arXiv:2612.25000), for finite sets: more than
`A (s - 1) (t - 1)` axis-parallel rectangles contain `s` pairwise disjoint ones or `t` with a common
point. -/
theorem DepthBound.exists_subset_pairwiseDisjoint_or_exists_mem (hA : DepthBound A)
    {𝓕 : Finset (Set (ℝ × ℝ))} (h𝓕 : ∀ R ∈ 𝓕, IsRectangle R) {s t : ℕ}
    (h : A * (s - 1) * (t - 1) < #𝓕) :
    (∃ 𝓜 ⊆ 𝓕, #𝓜 = s ∧ (𝓜 : Set (Set (ℝ × ℝ))).PairwiseDisjoint id) ∨
      ∃ 𝓜 ⊆ 𝓕, #𝓜 = t ∧ ∃ x, ∀ R ∈ 𝓜, x ∈ R := by
  classical
  have hsub (I : Finset 𝓕) : I.map (Function.Embedding.subtype _) ⊆ 𝓕 := fun R hR => by
    obtain ⟨a, -, rfl⟩ := mem_map.1 hR
    exact a.2
  rcases hA.exists_pairwiseDisjoint_or_exists_mem (F := fun R : 𝓕 => (R : Set (ℝ × ℝ)))
    (fun R => h𝓕 R R.2) (h.trans_eq (Fintype.card_coe 𝓕).symm) with ⟨I, hI, hd⟩ | ⟨I, hI, x, hx⟩
  · refine Or.inl ⟨_, hsub I, by rw [card_map, hI], fun R hR R' hR' hne => ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_map.1 (mem_coe.1 hR)
    obtain ⟨b, hb, rfl⟩ := mem_map.1 (mem_coe.1 hR')
    exact hd ha hb fun h => hne (h ▸ rfl)
  · refine Or.inr ⟨_, hsub I, by rw [card_map, hI], x, fun R hR => ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hR
    exact hx a ha

end TopComb.Piercing.Rectangles
