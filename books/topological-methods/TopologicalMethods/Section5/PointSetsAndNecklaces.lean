module

public import TopComb.Convex.RainbowPartition
public import TopComb.Necklace.CutSets

/-!
# Section 5: matchings, simplices with vertices of all colors, and necklaces

A. Björner, *Topological methods*, Section 5, pp. 1828–1829.

The space `ℝ^d` is `EuclideanSpace ℝ (Fin d)`. An open necklace with `N` beads of `t` colors is a
map `b : Fin N → Fin t`. The places between consecutive beads are numbered by `1, …, N - 1`: the
place `m + 1` is between the beads `m` and `m + 1`. A division of the necklace is given by the set
`C` of the places of the cuts and by the pile of every bead; beads that are not separated by a cut
belong to the same pile.
-/

public section

open TopComb TopComb.Transversal Finset
open scoped RealInnerProductSpace

namespace TopologicalMethods

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The tuples of a rainbow partition correspond to the points of each color. -/
private theorem bijective_of_isRainbowPartition {d : ℕ} {A : Fin d → Finset (E d)}
    {P : Finset (Fin d → E d)} (h : IsRainbowPartition A P) (i : Fin d) :
    Function.Bijective fun t : P => (⟨t.1 i, h.1 t.1 t.2 i⟩ : A i) := by
  refine ⟨fun t t' htt => ?_, fun x => ?_⟩
  · obtain ⟨u, -, hu⟩ := h.2.1 i _ (h.1 t.1 t.2 i)
    have h1 := hu t.1 ⟨t.2, rfl⟩
    have h2 := hu t'.1 ⟨t'.2, (congrArg Subtype.val htt).symm⟩
    exact Subtype.ext (h1.trans h2.symm)
  · obtain ⟨t, ⟨ht, htx⟩, -⟩ := h.2.1 i x.1 x.2
    exact ⟨⟨t, ht⟩, Subtype.ext htx⟩

/-- **Section 5, matchings in the plane** (p. 1828): let `n` red and `n` blue points be given in the
plane, no three of them on a line. Then the red points can be connected to the blue points by `n`
segments that are pairwise disjoint. -/
theorem section_5_matching {n : ℕ} (R B : Finset (E 2)) (hR : R.card = n) (hB : B.card = n)
    (hRB : Disjoint R B)
    (hgp : ∀ x ∈ R ∪ B, ∀ y ∈ R ∪ B, ∀ z ∈ R ∪ B, x ≠ y → x ≠ z → y ≠ z → ¬Collinear ℝ {x, y, z}) :
    ∃ f : R ≃ B, ∀ x y : R, x ≠ y → Disjoint (segment ℝ x.1 (f x).1) (segment ℝ y.1 (f y).1) := by
  classical
  have hU : univ.biUnion ![R, B] = R ∪ B := by
    ext x
    simp [Fin.exists_fin_two]
  obtain ⟨P, hP⟩ := exists_rainbowPartition ![R, B] (n := n) (by
      intro i; fin_cases i
      exacts [hR, hB]) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]) (by
      intro u hu c
      rw [hU]
      by_contra! hlt
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.1 hlt
      rw [mem_filter] at hx hy hz
      refine hgp x hx.1 y hy.1 z hz.1 hxy hxz hyz ?_
      have hle : vectorSpan ℝ ({x, y, z} : Set (E 2)) ≤ (Submodule.span ℝ {u})ᗮ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨a, ha, b, hb, rfl⟩
        have hval : ∀ a ∈ ({x, y, z} : Set (E 2)), ⟪u, a⟫ = c := by
          rintro a (rfl | rfl | rfl)
          exacts [hx.2, hy.2, hz.2]
        refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
        change ⟪u, a - b⟫ = 0
        rw [inner_sub_right, hval a ha, hval b hb, sub_self]
      have : Fact (Module.finrank ℝ (E 2) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
      exact collinear_iff_finrank_le_one.2 ((Submodule.finrank_mono hle).trans
        (Submodule.finrank_orthogonal_span_singleton (n := 1) hu).le))
  let e₀ := Equiv.ofBijective _ (bijective_of_isRainbowPartition hP 0)
  let e₁ := Equiv.ofBijective _ (bijective_of_isRainbowPartition hP 1)
  have hseg : ∀ t : P, segment ℝ (e₀ t).1 (e₁ t).1 = convexHull ℝ (Set.range t.1) := by
    intro t
    rw [← convexHull_pair]
    congr 1
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_congr eq_comm eq_comm
  refine ⟨e₀.symm.trans e₁, fun x y hxy => ?_⟩
  obtain ⟨t, rfl⟩ := e₀.surjective x
  obtain ⟨t', rfl⟩ := e₀.surjective y
  have htt : t.1 ≠ t'.1 := fun h => hxy (congrArg e₀ (Subtype.ext h))
  have h : ∀ t, (e₀.symm.trans e₁) (e₀ t) = e₁ t := fun t =>
    congrArg e₁ (e₀.symm_apply_apply t)
  have hd : Disjoint (segment ℝ (e₀ t).1 (e₁ t).1) (segment ℝ (e₀ t').1 (e₁ t').1) := by
    rw [hseg, hseg]
    exact hP.2.2 t.2 t'.2 htt
  rw [← h t, ← h t'] at hd
  exact hd

/-- **Theorem 5.1** (p. 1828; J. Akiyama, N. Alon): let `A₁, …, A_d` be pairwise disjoint sets of
`n` points in `ℝ^d` with no more than `d` points of their union on any hyperplane. Then there are
`n` simplices `s₁, …, s_n` that are pairwise disjoint, such that each simplex `s_k` has `d` vertices
`s_k i ∈ A_i` and meets each set `A_i` in its vertex `s_k i` only. For `n ≥ 2` the vertices of each
simplex are affinely independent, that is the simplices have the dimension `d - 1`; for `n = 1` this
does not follow from the condition on the hyperplanes. -/
theorem theorem_5_1 {d n : ℕ} (hd : 1 ≤ d) (A : Fin d → Finset (E d)) (hcard : ∀ i, (A i).card = n)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hgp : ∀ u : E d, u ≠ 0 → ∀ c : ℝ, #{x ∈ univ.biUnion A | ⟪u, x⟫ = c} ≤ d) :
    ∃ s : Fin n → Fin d → E d,
      (∀ k l, k ≠ l →
        Disjoint (convexHull ℝ (Set.range (s k))) (convexHull ℝ (Set.range (s l)))) ∧
      (∀ k i, convexHull ℝ (Set.range (s k)) ∩ (A i : Set (E d)) = {s k i}) ∧
      (2 ≤ n → ∀ k, AffineIndependent ℝ (s k)) := by
  classical
  obtain ⟨P, hP⟩ := exists_rainbowPartition A hcard (fun i j => hdisj i j) hgp
  have hPn : P.card = n := by
    have h := Fintype.card_congr (Equiv.ofBijective _ (bijective_of_isRainbowPartition hP ⟨0, hd⟩))
    rwa [Fintype.card_coe, Fintype.card_coe, hcard] at h
  let e : Fin n ≃ P := (P.equivFinOfCardEq hPn).symm
  have hs : ∀ k l, k ≠ l → Disjoint (convexHull ℝ (Set.range (e k).1))
      (convexHull ℝ (Set.range (e l).1)) := fun k l hkl =>
    hP.2.2 (e k).2 (e l).2 fun h => hkl (e.injective (Subtype.ext h))
  refine ⟨fun k => (e k).1, hs, fun k i => ?_, fun hn k => ?_⟩
  · refine Set.eq_singleton_iff_unique_mem.2
      ⟨⟨subset_convexHull ℝ _ ⟨i, rfl⟩, hP.1 _ (e k).2 i⟩, ?_⟩
    rintro x ⟨hx, hxA⟩
    obtain ⟨t, ⟨ht, rfl⟩, -⟩ := hP.2.1 i x hxA
    obtain ⟨l, hl⟩ := e.surjective ⟨t, ht⟩
    have hl' : (e l).1 = t := congrArg Subtype.val hl
    have hkl : k = l := by
      by_contra hkl
      refine Set.disjoint_left.1 (hs k l hkl) hx (subset_convexHull ℝ _ ⟨i, ?_⟩)
      rw [hl']
    beta_reduce
    rw [hkl, hl']
  · have hU : d + 1 ≤ (univ.biUnion A).card := by
      rw [card_biUnion fun i _ j _ hij => hdisj i j hij]
      simp only [hcard, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      nlinarith
    have hinj : Function.Injective (e k).1 := fun i j hij => by
      by_contra hne
      exact disjoint_left.1 (hdisj i j hne) (hP.1 _ (e k).2 i) (hij ▸ hP.1 _ (e k).2 j)
    have hsub : univ.image (e k).1 ⊆ univ.biUnion A := fun x hx => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact mem_biUnion.2 ⟨i, mem_univ i, hP.1 _ (e k).2 i⟩
    have h : AffineIndependent ℝ ((↑) : (univ.image (e k).1 : Finset (E d)) → E d) :=
      inGeneralPosition_of_card_hyperplane_le hU hgp _ hsub (card_image_le.trans (by simp))
    let ι : Fin d ↪ (univ.image (e k).1 : Finset (E d)) :=
      ⟨fun i => ⟨(e k).1 i, mem_image_of_mem _ (mem_univ i)⟩,
        fun i j hij => hinj (congrArg Subtype.val hij)⟩
    exact h.comp_embedding ι

/-- **Theorem 5.2** (p. 1828; N. Alon, D. West): an open necklace with `k a_i` beads of color `i`,
for `1 ≤ i ≤ t`, can be cut in at most `t (k - 1)` places so that the resulting segments can be
arranged into `k` piles with exactly `a_i` beads of color `i` in each pile. -/
theorem theorem_5_2 {N t k : ℕ} (hk : 1 ≤ k) (b : Fin N → Fin t) (a : Fin t → ℕ)
    (hb : ∀ i, #{m | b m = i} = k * a i) :
    ∃ (C : Finset ℕ) (pile : Fin N → Fin k), #C ≤ t * (k - 1) ∧ (∀ m ∈ C, 1 ≤ m ∧ m ≤ N - 1) ∧
      (∀ (m : ℕ) (hm : m + 1 < N), m + 1 ∉ C → pile ⟨m, by omega⟩ = pile ⟨m + 1, hm⟩) ∧
      ∀ j i, #{m | pile m = j ∧ b m = i} = a i := by
  obtain ⟨C, pile, h1, h2, h3, h4⟩ := Necklace.exists_cutSet_of_beadCount_eq_mul hk b a hb
  exact ⟨C, pile, h1, fun m hm => by have := h2 m hm; omega, h3, h4⟩

/-- **Section 5, the number of cuts** (p. 1828): if the beads of each color appear contiguously on
the necklace, then at least `t (k - 1)` cuts are needed to divide the necklace into `k` piles with
`a_i ≥ 1` beads of color `i` in each pile. -/
theorem section_5_cuts {N t k : ℕ} (b : Fin N → Fin t) (hb : ∀ i, {m | b m = i}.OrdConnected)
    (a : Fin t → ℕ) (ha : ∀ i, 1 ≤ a i) (C : Finset ℕ) (pile : Fin N → Fin k)
    (hC : ∀ (m : ℕ) (hm : m + 1 < N), m + 1 ∉ C → pile ⟨m, by omega⟩ = pile ⟨m + 1, hm⟩)
    (h : ∀ j i, #{m | pile m = j ∧ b m = i} = a i) : t * (k - 1) ≤ #C := by
  refine Necklace.le_card_cutSet_of_ordConnected b hb C pile hC fun j i => ?_
  obtain ⟨m, hm⟩ := card_pos.1 ((ha i).trans_eq (h j i).symm)
  exact ⟨m, by simpa using hm⟩

end TopologicalMethods
