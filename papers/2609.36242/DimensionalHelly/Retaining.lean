module

public import TopComb.ColorfulHelly.MinimalConvexSet
public import TopComb.ColorfulHelly.SetDimension

/-!
# Convex sets that retain the intersection condition

The notions of Section 4.1 of arXiv:2609.36242. A family `𝒞` is given by sets `U i`, `i ∈ ι`, with a
coloring `c : ι → κ`. Since the proof passes to some of the color classes, the definitions depend on
a finite set `R` of colors; `colored c R` is the set of all members with a color in `R`.

* `IsSemiIntersecting U d 𝒢`: the family `𝒢` is `d`-semi-intersecting (Definition 1.6).
* `commonInter U c I`: the set `K_I(𝒞)`, the intersection of all members with a color in `I`.
* `IsRequired c d m k R 𝒢 𝒜`: the required pairs `(𝒢, 𝒜)`.
* `Retains U c d m k R Q`: the set `Q` retains the condition of Theorem 1.7.
* `exists_superset_of_colors`: subfamilies of a given size that use given colors.
* `IsMinimalRetaining`, `lemma_4_2`, `lemma_4_2_vertex`: minimal retaining sets, Lemma 4.2.
* `exists_retains`, `lemma_4_2_exists`: under the condition of Theorem 1.7 there is a retaining set,
  and hence a minimal one.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace DimensionalHelly

variable {E ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- **Definition 1.6 of arXiv:2609.36242.** A finite family `𝒢` of at least `d + 1` sets is
*`d`-semi-intersecting* if for every proper subfamily `𝒜` of `d` sets there is a member `C` of
`𝒢 ∖ 𝒜` such that the sets in `𝒜 ∪ {C}` have a common point. -/
def IsSemiIntersecting (U : ι → Set E) (d : ℕ) (G : Finset ι) : Prop :=
  d + 1 ≤ #G ∧ ∀ A ⊆ G, A ≠ G → #A = d → ∃ i ∈ G \ A, (⋂ j ∈ insert i A, U j).Nonempty

/-- The set `K_I(𝒞)`: the intersection of all sets `U i` with a color in `I`. -/
def commonInter (U : ι → Set E) (c : ι → κ) (I : Finset κ) : Set E := ⋂ i, ⋂ (_ : c i ∈ I), U i

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem mem_commonInter {U : ι → Set E} {c : ι → κ} {I : Finset κ} {x : E} :
    x ∈ commonInter U c I ↔ ∀ i, c i ∈ I → x ∈ U i := by
  simp [commonInter]

/-- The members of the family with a color in `R`. -/
def colored (c : ι → κ) (R : Finset κ) : Finset ι := univ.filter fun i => c i ∈ R

omit [DecidableEq ι] in
@[simp] theorem mem_colored {c : ι → κ} {R : Finset κ} {i : ι} : i ∈ colored c R ↔ c i ∈ R := by
  simp [colored]

/-- A *required pair* `(𝒢, 𝒜)` of subfamilies, for the classes with colors in `R`: `𝒜` is a proper
subfamily of `𝒢` with `d` members, and `𝒢` has `d + m` members and at least `k` colors, or `𝒢` is
the whole family and the whole family has fewer than `d + m` members. -/
def IsRequired (c : ι → κ) (d m k : ℕ) (R : Finset κ) (G A : Finset ι) : Prop :=
  (A ⊆ G ∧ A ≠ G ∧ #A = d) ∧
    ((G ⊆ colored c R ∧ #G = d + m ∧ k ≤ #(G.image c)) ∨
      (G = colored c R ∧ #(colored c R) < d + m))

/-- The set `Q` *retains* the condition: for every required pair `(𝒢, 𝒜)` there is a member `C` of
`𝒢 ∖ 𝒜` such that the sets in `𝒜 ∪ {C}` have a common point in `Q`. -/
def Retains (U : ι → Set E) (c : ι → κ) (d m k : ℕ) (R : Finset κ) (Q : Set E) : Prop :=
  ∀ G A, IsRequired c d m k R G A → ∃ i ∈ G \ A, (Q ∩ ⋂ j ∈ insert i A, U j).Nonempty

omit [Fintype ι] in
/-- Let `G` be a subfamily of `V`, and let `J` be a set of colors of members of `V`. If
`|G| + |J| ≤ N ≤ |V|`, then there is a family between `G` and `V` with `N` members that uses the
colors in `J`. -/
theorem exists_superset_of_colors {c : ι → κ} {V G : Finset ι} {J : Finset κ} {N : ℕ}
    (hGV : G ⊆ V) (hJ : J ⊆ V.image c) (h1 : #G + #J ≤ N) (h2 : N ≤ #V) :
    ∃ F : Finset ι, G ⊆ F ∧ F ⊆ V ∧ #F = N ∧ G.image c ∪ J ⊆ F.image c := by
  obtain ⟨T, hTV, hinj, hT⟩ := exists_subset_injOn_image_eq_of_surjOn (f := c) (V : Set ι) J
    fun j hj => by simpa using hJ hj
  have hTJ : #T = #J := by rw [← hT, card_image_of_injOn hinj]
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_subsuperset_card_eq
    (union_subset hGV (coe_subset.1 hTV)) ((card_union_le G T).trans (by omega)) h2
  refine ⟨F, subset_union_left.trans hF1, hF2, hF3, union_subset ?_ ?_⟩
  · exact image_subset_image (subset_union_left.trans hF1)
  · rw [← hT]; exact image_subset_image (subset_union_right.trans hF1)

omit [DecidableEq ι] in
theorem image_colored {c : ι → κ} (hc : Function.Surjective c) (R : Finset κ) :
    (colored c R).image c = R := by
  ext j
  simp only [mem_image, mem_colored]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hj
    obtain ⟨i, rfl⟩ := hc j
    exact ⟨i, hj, rfl⟩

omit [DecidableEq ι] in
theorem card_le_card_colored {c : ι → κ} (hc : Function.Surjective c) (R : Finset κ) :
    #R ≤ #(colored c R) := by
  conv_lhs => rw [← image_colored hc R]
  exact card_image_le

/-- There is a required pair. -/
theorem exists_isRequired {c : ι → κ} (hc : Function.Surjective c) {d m k : ℕ} {R : Finset κ}
    (hd : d + 1 ≤ #R) (hm : 1 ≤ m) (hkm : k ≤ m + d) (hkR : k ≤ #R) :
    ∃ G A, IsRequired c d m k R G A := by
  have hV := card_le_card_colored hc R
  have key : ∃ G : Finset ι, d + 1 ≤ #G ∧ ((G ⊆ colored c R ∧ #G = d + m ∧ k ≤ #(G.image c)) ∨
      (G = colored c R ∧ #(colored c R) < d + m)) := by
    rcases lt_or_ge #(colored c R) (d + m) with h | h
    · exact ⟨_, hd.trans hV, Or.inr ⟨rfl, h⟩⟩
    · obtain ⟨J, hJR, hJ⟩ := exists_subset_card_eq hkR
      obtain ⟨F, -, hF1, hF2, hF3⟩ := exists_superset_of_colors (c := c) (V := colored c R)
        (empty_subset _) (J := J) (by rwa [image_colored hc]) (by rw [card_empty]; omega) h
      refine ⟨F, by omega, Or.inl ⟨hF1, hF2, ?_⟩⟩
      rw [← hJ]
      exact card_le_card (subset_union_right.trans hF3)
  obtain ⟨G, hG, h⟩ := key
  obtain ⟨A, hAG, hA⟩ := exists_subset_card_eq (by omega : d ≤ #G)
  exact ⟨G, A, ⟨hAG, by rintro rfl; omega, hA⟩, h⟩

section Minimal

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {U : ι → Set E} {c : ι → κ} {d m k : ℕ}
  {R : Finset κ}

/-- An inclusion-minimal compact convex set that retains the condition. -/
def IsMinimalRetaining (U : ι → Set E) (c : ι → κ) (d m k : ℕ) (R : Finset κ) (Q : Set E) : Prop :=
  Minimal (fun Q => IsCompact Q ∧ Convex ℝ Q ∧ Retains U c d m k R Q) Q

/-- For a required pair `(𝒢, 𝒜)`, the union of the sets `⋂ (𝒜 ∪ {C})` with `C ∈ 𝒢 ∖ 𝒜`. -/
def requiredSet (U : ι → Set E) (c : ι → κ) (d m k : ℕ) (R : Finset κ)
    (p : {p : Finset ι × Finset ι // IsRequired c d m k R p.1 p.2}) : Set E :=
  ⋃ i ∈ p.1.1 \ p.1.2, ⋂ j ∈ insert i p.1.2, U j

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The set `Q` retains the condition if and only if it meets all sets `requiredSet`. -/
theorem retains_iff {Q : Set E} :
    Retains U c d m k R Q ↔ ∀ p, (Q ∩ requiredSet U c d m k R p).Nonempty := by
  constructor
  · rintro h ⟨⟨G, A⟩, hGA⟩
    obtain ⟨i, hi, x, hx, hxA⟩ := h G A hGA
    exact ⟨x, hx, Set.mem_iUnion₂.2 ⟨i, hi, hxA⟩⟩
  · intro h G A hGA
    obtain ⟨x, hx, hxA⟩ := h ⟨(G, A), hGA⟩
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hxA
    exact ⟨i, hi, x, hx, hxi⟩

theorem isMinimalRetaining_iff {Q : Set E} : IsMinimalRetaining U c d m k R Q ↔
    Minimal (fun Q => IsCompact Q ∧ Convex ℝ Q ∧
      ∀ p, (Q ∩ requiredSet U c d m k R p).Nonempty) Q := by
  simp only [IsMinimalRetaining, retains_iff]

/-- **Lemma 4.2 of arXiv:2609.36242**, first part. Let the sets `U i` be closed, and let the compact
convex set `Q₀` retain the condition. Then `Q₀` contains an inclusion-minimal compact convex set `Q`
that retains the condition. It is a nonempty polytope. -/
theorem lemma_4_2 (hU : ∀ i, IsClosed (U i)) (hc : Function.Surjective c) (hd : d + 1 ≤ #R)
    (hm : 1 ≤ m) (hkm : k ≤ m + d) (hkR : k ≤ #R) {Q₀ : Set E} (hQ₀ : IsCompact Q₀)
    (hQ₀' : Convex ℝ Q₀) (h : Retains U c d m k R Q₀) :
    ∃ Q ⊆ Q₀, IsMinimalRetaining U c d m k R Q ∧ Q.Nonempty ∧
      ∃ F : Set E, F.Finite ∧ Q = convexHull ℝ F := by
  obtain ⟨G, A, hGA⟩ := exists_isRequired hc hd hm hkm hkR
  obtain ⟨Q, hQ₁, hQ₂⟩ := exists_minimal_convex_meeting (W := requiredSet U c d m k R)
    (fun p => isClosed_biUnion_finset fun i _ => isClosed_biInter fun j _ => hU j) hQ₀ hQ₀'
    (retains_iff.1 h)
  exact ⟨Q, hQ₁, isMinimalRetaining_iff.2 hQ₂,
    (hQ₂.prop.2.2 ⟨(G, A), hGA⟩).mono Set.inter_subset_left, exists_eq_convexHull_of_minimal hQ₂⟩

/-- Under the condition of Theorem 1.7 the convex hull of one point from each nonempty intersection
of members of the family retains the condition. -/
theorem exists_retains [Fintype κ]
    (h : ∀ G : Finset ι, #G = d + m → k ≤ #(G.image c) → IsSemiIntersecting U d G)
    (h' : Fintype.card ι < d + m → IsSemiIntersecting U d (univ : Finset ι)) :
    ∃ Q : Set E, IsCompact Q ∧ Convex ℝ Q ∧ Retains U c d m k univ Q := by
  choose p hp using fun s : {s : Finset ι // (⋂ i ∈ s, U i).Nonempty} => s.2
  refine ⟨convexHull ℝ (Set.range p), (Set.finite_range p).isCompact_convexHull (𝕜 := ℝ),
    convex_convexHull ℝ _, fun G A hGA => ?_⟩
  have huniv : colored c (univ : Finset κ) = univ := by ext; simp
  have hG : IsSemiIntersecting U d G := by
    rcases hGA.2 with ⟨-, h1, h2⟩ | ⟨h1, h2⟩
    · exact h G h1 h2
    · rw [huniv] at h1 h2
      rw [h1]
      exact h' (by rwa [card_univ] at h2)
  obtain ⟨i, hi, hne⟩ := hG.2 A hGA.1.1 hGA.1.2.1 hGA.1.2.2
  exact ⟨i, hi, p ⟨_, hne⟩, subset_convexHull ℝ _ ⟨_, rfl⟩, hp ⟨_, hne⟩⟩

/-- **Lemma 4.2 of arXiv:2609.36242**, first part, under the condition of Theorem 1.7: if the sets
`U i` are closed, then there is an inclusion-minimal compact convex set that retains the condition,
and it is a nonempty polytope. -/
theorem lemma_4_2_exists [Fintype κ] (hU : ∀ i, IsClosed (U i)) (hc : Function.Surjective c)
    (hr : d + 1 ≤ Fintype.card κ) (hm : 1 ≤ m) (hk : k ≤ min (m + d) (Fintype.card κ))
    (h : ∀ G : Finset ι, #G = d + m → k ≤ #(G.image c) → IsSemiIntersecting U d G)
    (h' : Fintype.card ι < d + m → IsSemiIntersecting U d (univ : Finset ι)) :
    ∃ Q : Set E, IsMinimalRetaining U c d m k univ Q ∧ Q.Nonempty ∧
      ∃ F : Set E, F.Finite ∧ Q = convexHull ℝ F := by
  obtain ⟨Q₀, h1, h2, h3⟩ := exists_retains h h'
  obtain ⟨Q, -, hQ⟩ := lemma_4_2 hU hc (by rwa [card_univ]) hm (hk.trans (min_le_left _ _))
    (by rw [card_univ]; exact hk.trans (min_le_right _ _)) h1 h2 h3
  exact ⟨Q, hQ⟩

/-- **Lemma 4.2 of arXiv:2609.36242**, second part. For every extreme point `v` of a minimal
retaining set `Q` there is a required pair `(𝒢, 𝒜)` such that the sets in `𝒜 ∪ {C}` have no common
point in `Q` except `v`, for all `C ∈ 𝒢 ∖ 𝒜`. -/
theorem lemma_4_2_vertex {Q : Set E} (hQ : IsMinimalRetaining U c d m k R Q) {v : E}
    (hv : v ∈ Q.extremePoints ℝ) : ∃ G A, IsRequired c d m k R G A ∧
      ∀ i ∈ G \ A, Q ∩ ⋂ j ∈ insert i A, U j ⊆ {v} := by
  obtain ⟨⟨⟨G, A⟩, hGA⟩, h⟩ :=
    exists_inter_subset_singleton_of_minimal (isMinimalRetaining_iff.1 hQ) hv
  exact ⟨G, A, hGA, fun i hi =>
    (Set.inter_subset_inter_right _ (Set.subset_biUnion_of_mem (u := fun i =>
      ⋂ j ∈ insert i A, U j) hi)).trans h⟩

end Minimal

end DimensionalHelly
