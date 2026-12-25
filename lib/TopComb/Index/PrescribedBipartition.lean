module

public import TopComb.Index.KneserBoxComplex
public import TopComb.Index.SchrijverBoxComplex

@[expose] public section

/-!
# Colorful complete bipartite subgraphs with prescribed colors on the two sides

If the box complex `B₀(G)` of a finite graph has coindex at least `t - 1`, a proper coloring of `G`
with `t` colors contains, for every bipartition of the set of colors into `S` and its complement, a
complete bipartite subgraph on `t` vertices of different colors whose sides have the colors `S` and
`Sᶜ` (`TopComb.HasPrescribedBipartitions`, `TopComb.hasPrescribedBipartitions_of_coindexGE`). This
is Theorem 3 of G. Simonyi and G. Tardos, *Colorful subgraphs in Kneser-like graphs*.

For the proof compose an odd map `S^{t-1} → B₀(G)` with the map of a proper `t`-coloring, which
sends a point to the vector `y` whose coordinate `yₖ` is the weight of the color `k` on the positive
side minus its weight on the negative side. This vector has no zero coordinate at a point where the
`t` numbers `εₖ yₖ` are equal, for signs `εₖ`, and the Borsuk–Ulam theorem gives such a point.

* `TopComb.hasPrescribedBipartitions_kneserGraph`,
  `TopComb.hasPrescribedBipartitions_kneserGraph_fin`,
  `TopComb.hasPrescribedBipartitions_schrijverGraph`: the Kneser graph of a family of sets with
  colorability defect at least `t`, the Kneser graphs `KG(n, k)` and the Schrijver graphs `SG(n, k)`
  with `t = n - 2k + 2`.
* `TopComb.HasPrescribedBipartitions.exists_ground_bipartition`: for a graph of sets with
  adjacency given by disjointness, the ground set has a bipartition into `E` and its complement such
  that the sets in `E` have exactly the colors in `S`, and those in the complement of `E` exactly
  the other colors. For `KG(n, k)` and sets `S` with half of the colors this is a theorem of
  G. Spencer and F. E. Su.
* `TopComb.colorabilityDefect_le_three`: a family of nonempty sets in which at most one member is
  disjoint from both of any two members has colorability defect at most `3`.

## References

* G. Simonyi, G. Tardos, *Colorful subgraphs in Kneser-like graphs*, European J. Combin. 28 (2007),
  2188–2200, arXiv:math/0512019.
-/

open Finset

namespace TopComb

open Examples

variable {V W : Type*}

/-- For every proper coloring of `G` with `t` colors and every set `S` of colors there are vertices
`f i` of color `i`, one for each color, such that `f i` and `f j` are adjacent for `i ∈ S` and
`j ∉ S`. -/
def HasPrescribedBipartitions (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ (c : G.Coloring (Fin t)) (S : Finset (Fin t)),
    ∃ f : Fin t → V, (∀ i, c (f i) = i) ∧ ∀ i ∈ S, ∀ j ∉ S, G.Adj (f i) (f j)

/-- **Theorem 3 of Simonyi and Tardos** (arXiv:math/0512019): if `coind B₀(G) ≥ d`, every proper
coloring of `G` with `d + 1` colors has complete bipartite subgraphs with all colors for every
bipartition of the colors. -/
theorem hasPrescribedBipartitions_of_coindexGE [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : CoindexGE (BoxComplex.involution G) d) : HasPrescribedBipartitions G (d + 1) := by
  classical
  intro c S
  let y (k : Fin (d + 1)) (p : FlagComplex.points (BoxComplex.graph G)) : ℝ :=
    ∑ v ∈ univ.filter (fun v => c v = k), (p.val (.inl v) - p.val (.inr v))
  have hyc (k) : Continuous (y k) := continuous_finsetSum _ fun v _ =>
    ((continuous_apply _).comp continuous_subtype_val).sub
      ((continuous_apply _).comp continuous_subtype_val)
  have hyo (k p) : y k (BoxComplex.involution G p) = -y k p := by
    simp only [y, BoxComplex.flip_inl, BoxComplex.flip_inr, ← Finset.sum_neg_distrib, neg_sub]
  have hp0 (p : FlagComplex.points (BoxComplex.graph G)) (l) : 0 ≤ p.val l := p.property.1.1 l
  let ε (k : Fin (d + 1)) : ℝ := if k ∈ S then 1 else -1
  -- a point at which the numbers `ε k * y k p` are equal
  obtain ⟨p, hp⟩ := h.exists_eq (f := fun p (k : Fin d) => ε k.succ * y k.succ p - ε 0 * y 0 p)
    (continuous_pi fun k => ((hyc _).const_mul _).sub ((hyc _).const_mul _))
  have heq (k) : ε k * y k p = ε 0 * y 0 p := by
    refine Fin.cases rfl (fun k => ?_) k
    have := congrFun hp k
    simp only [hyo] at this
    linarith
  -- some coordinate is not zero
  have hne : ∃ k, y k p ≠ 0 := by
    have hsum := p.property.1.2
    obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    have key {u v : V} (hu : p.val (.inl u) ≠ 0) (huv : c u = c v) : p.val (.inr v) = 0 := by
      by_contra hv
      exact c.valid (p.property.2 (.inl u) (.inr v) hu hv) huv
    rcases l with v | v
    · refine ⟨c v, ne_of_gt ?_⟩
      refine sum_pos' (fun u hu => ?_) ⟨v, by simp, ?_⟩
      · rw [key hl (mem_filter.1 hu).2.symm, sub_zero]
        exact hp0 _ _
      · rw [key hl rfl, sub_zero]
        exact (hp0 _ _).lt_of_ne' hl
    · have key' {u : V} (hu : c u = c v) : p.val (.inl u) = 0 := by
        by_contra h0
        exact hl (key h0 hu)
      refine ⟨c v, ne_of_lt ?_⟩
      refine sum_neg' (fun u hu => ?_) ⟨v, by simp, ?_⟩
      · rw [key' (mem_filter.1 hu).2, zero_sub]
        exact neg_nonpos.2 (hp0 _ _)
      · rw [key' rfl, zero_sub]
        exact neg_neg_of_pos ((hp0 _ _).lt_of_ne' hl)
  -- the point, or its antipode, has the signs `ε`
  obtain ⟨q, hq⟩ : ∃ q, ∀ k, 0 < ε k * y k q := by
    have h0 : ε 0 * y 0 p ≠ 0 := by
      obtain ⟨k, hk⟩ := hne
      rw [← heq k]
      refine mul_ne_zero ?_ hk
      dsimp only [ε]
      split_ifs <;> norm_num
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · refine ⟨BoxComplex.involution G p, fun k => ?_⟩
      rw [hyo, mul_neg, heq k]
      exact neg_pos.2 h1
    · exact ⟨p, fun k => (heq k).symm ▸ h1⟩
  have hsel (k) : ∃ v, c v = k ∧ (k ∈ S → q.val (.inl v) ≠ 0) ∧ (k ∉ S → q.val (.inr v) ≠ 0) := by
    have hk := hq k
    by_cases hkS : k ∈ S
    · simp only [ε, ite_eq_left hkS, one_mul] at hk
      obtain ⟨v, hv, hv0⟩ := exists_lt_of_sum_lt (s := univ.filter fun v => c v = k)
        (f := fun _ => (0 : ℝ)) (by simpa using hk)
      exact ⟨v, (mem_filter.1 hv).2, fun _ => by linarith [hp0 q (.inr v)] , fun h => (h hkS).elim⟩
    · simp only [ε, ite_eq_right hkS] at hk
      obtain ⟨v, hv, hv0⟩ := exists_lt_of_sum_lt (s := univ.filter fun v => c v = k)
        (g := fun _ => (0 : ℝ)) (f := fun v => q.val (.inl v) - q.val (.inr v))
        (by simpa [y] using hk)
      exact ⟨v, (mem_filter.1 hv).2, fun h => (hkS h).elim, fun _ => by linarith [hp0 q (.inl v)]⟩
  choose f hf hl hr using hsel
  exact ⟨f, hf, fun i hi j hj => q.property.2 (.inl (f i)) (.inr (f j)) (hl i hi) (hr j hj)⟩

namespace HasPrescribedBipartitions

variable {G : SimpleGraph V} {t : ℕ}

/-- The property passes to the target of a graph homomorphism, for instance from a subgraph to the
graph. -/
theorem of_hom {H : SimpleGraph W} (h : HasPrescribedBipartitions G t) (φ : G →g H) :
    HasPrescribedBipartitions H t := by
  intro c S
  obtain ⟨f, hf, hadj⟩ := h (c.comp φ) S
  exact ⟨φ ∘ f, hf, fun i hi j hj => φ.map_rel (hadj i hi j hj)⟩

/-- The two sides as sets of vertices: `L` has one vertex of each color in `S`, and `R` one vertex
of each other color. -/
theorem exists_sides [DecidableEq V] (h : HasPrescribedBipartitions G t) (c : G.Coloring (Fin t))
    (S : Finset (Fin t)) : ∃ L R : Finset V, Disjoint L R ∧ L.card = S.card ∧ R.card = Sᶜ.card ∧
      L.image c = S ∧ R.image c = Sᶜ ∧ ∀ v ∈ L, ∀ w ∈ R, G.Adj v w := by
  obtain ⟨f, hf, hadj⟩ := h c S
  have hinj : Function.Injective f := Function.LeftInverse.injective (g := c) hf
  have him (T : Finset (Fin t)) : (T.image f).image c = T := by
    rw [image_image]
    exact (image_congr fun i _ => hf i).trans image_id
  have hLR : ∀ v ∈ S.image f, ∀ w ∈ Sᶜ.image f, G.Adj v w := by
    intro v hv w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
    exact hadj i hi j (mem_compl.1 hj)
  exact ⟨S.image f, Sᶜ.image f, disjoint_left.2 fun v hv hv' => (hLR v hv v hv').ne rfl,
    card_image_of_injective _ hinj, card_image_of_injective _ hinj, him _, him _, hLR⟩

/-- **Corollary 6 and Remark 3 of Simonyi and Tardos** (arXiv:math/0512019). Let the vertices of `G`
be given by nonempty subsets `σ v` of a finite set `α`, with `v` and `w` adjacent if and only if
`σ v` and `σ w` are disjoint. For every proper coloring with `t` colors and every set `S` of colors
there is a set `E ⊆ α` such that the colors of the vertices with `σ v ⊆ E` are the elements of `S`,
and the colors of the vertices with `σ v ⊆ Eᶜ` are the elements of `Sᶜ`. -/
theorem exists_ground_bipartition {α : Type*} [Fintype α] [DecidableEq α] {σ : V → Finset α}
    (h : HasPrescribedBipartitions G t) (hσ : ∀ v w, G.Adj v w ↔ Disjoint (σ v) (σ w))
    (c : G.Coloring (Fin t)) (S : Finset (Fin t)) :
    ∃ E : Finset α, c '' {v | σ v ⊆ E} = S ∧ c '' {v | σ v ⊆ Eᶜ} = (Sᶜ : Finset (Fin t)) := by
  obtain ⟨f, hf, hadj⟩ := h c S
  set E := S.biUnion fun i => σ (f i) with hE
  have h1 {i} (hi : i ∈ S) : σ (f i) ⊆ E := subset_biUnion_of_mem (fun i => σ (f i)) hi
  have h2 {j} (hj : j ∉ S) : Disjoint E (σ (f j)) :=
    (disjoint_biUnion_left _ _ _).2 fun i hi => (hσ _ _).1 (hadj i hi j hj)
  refine ⟨E, Set.ext fun i => ⟨?_, fun hi => ⟨f i, h1 hi, hf i⟩⟩,
    Set.ext fun j => ⟨?_, fun hj => ⟨f j, ?_, hf j⟩⟩⟩
  · rintro ⟨v, hv, rfl⟩
    by_contra hi
    exact c.valid ((hσ v (f (c v))).2 ((h2 hi).mono_left hv)) (hf _).symm
  · rintro ⟨v, hv, rfl⟩
    refine mem_coe.2 (mem_compl.2 fun hj => ?_)
    refine c.valid ((hσ v (f (c v))).2 ?_) (hf _).symm
    exact (disjoint_compl_left (a := E)).mono hv (h1 hj)
  · exact subset_compl_iff_disjoint_left.2 (h2 (mem_compl.1 (mem_coe.1 hj)))

end HasPrescribedBipartitions

/-! ### Kneser graphs -/

section Kneser

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For a family `F` of nonempty sets with colorability defect at least `t ≥ 1`, the Kneser graph of
`F` has colorful complete bipartite subgraphs for every bipartition of the colors of a proper
`t`-coloring (Theorem 3 with Remark 2 of arXiv:math/0512019). -/
theorem hasPrescribedBipartitions_kneserGraph {F : Set (Finset α)} (hF : ∅ ∉ F) {t : ℕ}
    (ht : 1 ≤ t) (h : t ≤ colorabilityDefect 2 F) :
    HasPrescribedBipartitions (kneserGraph F) t := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact hasPrescribedBipartitions_of_coindexGE (BoxComplex.coindexGE_kneserGraph hF h)

/-- The ground set bipartition for the Kneser graph of a family of nonempty sets with colorability
defect at least `t ≥ 1` (Remark 3 of arXiv:math/0512019). -/
theorem exists_ground_bipartition_kneserGraph {F : Set (Finset α)} (hF : ∅ ∉ F) {t : ℕ}
    (ht : 1 ≤ t) (h : t ≤ colorabilityDefect 2 F) (c : (kneserGraph F).Coloring (Fin t))
    (S : Finset (Fin t)) : ∃ E : Finset α, c '' {v | v.val ⊆ E} = S ∧
      c '' {v | v.val ⊆ Eᶜ} = (Sᶜ : Finset (Fin t)) := by
  refine (hasPrescribedBipartitions_kneserGraph hF ht h).exists_ground_bipartition
    (σ := Subtype.val) (fun v w => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩) c S
  rintro rfl
  have h0 : v.val = ∅ := disjoint_self.1 h
  exact hF (h0 ▸ v.property)

/-- Kneser graphs `KG(n, k)` with `t = n - 2k + 2` colors (Corollary 5(i) of
arXiv:math/0512019). -/
theorem hasPrescribedBipartitions_kneserGraph_fin {n k t : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (ht : t = n - 2 * k + 2) : HasPrescribedBipartitions (SimpleGraph.kneserGraph (Fin n) k) t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain rfl : t = d + 1 + 1 := by omega
  exact hasPrescribedBipartitions_of_coindexGE (BoxComplex.coindexGE_kneserGraph_gale hk)

/-- Schrijver graphs `SG(n, k)` with `t = n - 2k + 2` colors (Corollary 5(ii) of
arXiv:math/0512019). -/
theorem hasPrescribedBipartitions_schrijverGraph {n k t : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (ht : t = n - 2 * k + 2) : HasPrescribedBipartitions (SimpleGraph.schrijverGraph n k) t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain rfl : t = d + 1 + 1 := by omega
  exact hasPrescribedBipartitions_of_coindexGE (BoxComplex.coindexGE_schrijverGraph hk)

/-- **Corollary 6 of Simonyi and Tardos** (arXiv:math/0512019), for `S` with half of the colors a
theorem of G. Spencer and F. E. Su. For every proper coloring `c` of the Kneser graph `KG(n, k)`
with `t = n - 2k + 2` colors and every set `S` of colors, `[n]` is the union of disjoint sets `E`
and `Eᶜ` such that the `k`-subsets of `E` have exactly the colors in `S` and the `k`-subsets of `Eᶜ`
have exactly the other colors. -/
theorem exists_ground_bipartition_kneserGraph_fin {n k t : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (ht : t = n - 2 * k + 2) (c : (SimpleGraph.kneserGraph (Fin n) k).Coloring (Fin t))
    (S : Finset (Fin t)) : ∃ E : Finset (Fin n), c '' {v | v.val ⊆ E} = S ∧
      c '' {v | v.val ⊆ Eᶜ} = (Sᶜ : Finset (Fin t)) :=
  (hasPrescribedBipartitions_kneserGraph_fin hk hn ht).exists_ground_bipartition
    (fun v w => SimpleGraph.kneserGraph_adj_iff_disjoint hk v w) c S

/-- The ground set bipartition for the Schrijver graph `SG(n, k)` (Remark 3 of
arXiv:math/0512019). -/
theorem exists_ground_bipartition_schrijverGraph {n k t : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (ht : t = n - 2 * k + 2) (c : (SimpleGraph.schrijverGraph n k).Coloring (Fin t))
    (S : Finset (Fin t)) : ∃ E : Finset (Fin n), c '' {v | v.val ⊆ E} = S ∧
      c '' {v | v.val ⊆ Eᶜ} = (Sᶜ : Finset (Fin t)) :=
  (hasPrescribedBipartitions_schrijverGraph hk hn ht).exists_ground_bipartition
    (σ := fun v => v.val) (fun v w => SimpleGraph.schrijverGraph_adj_iff_disjoint hk v w) c S

/-- **Corollary 2 of Simonyi and Tardos** (arXiv:math/0512019): if for any two different members of
a family `F` of nonempty sets at most one member of `F` is disjoint from both, the colorability
defect of `F` is at most `3`. The proof is the elementary one: for two members `A ≠ B` with `A ∪ B`
as small as possible, delete a point of `A`, a point of `B \ A` and a point of the member that is
disjoint from both, and give the remaining points of `A ∪ B` one color and all other points the
second color. -/
theorem colorabilityDefect_le_three {F : Set (Finset α)} (hF : ∅ ∉ F)
    (h : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∀ C ∈ F, ∀ D ∈ F, Disjoint A C → Disjoint B C →
      Disjoint A D → Disjoint B D → C = D) : colorabilityDefect 2 F ≤ 3 := by
  have hne {A} (hA : A ∈ F) : A.Nonempty := nonempty_iff_ne_empty.2 fun h0 => hF (h0 ▸ hA)
  -- two disjoint sets without members of `F` that miss at most three points
  have key (R X : Finset α) (hX : X.card ≤ 3) (h1 : ∀ C ∈ F, ¬ C ⊆ R \ X)
      (h2 : ∀ C ∈ F, ¬ C ⊆ Rᶜ \ X) : colorabilityDefect 2 F ≤ 3 := by
    refine (colorabilityDefect_le_iff hF).2 ⟨![R \ X, Rᶜ \ X], ?_, ?_, ?_⟩
    · have hd : Disjoint (R \ X) (Rᶜ \ X) := disjoint_compl_right.mono sdiff_subset sdiff_subset
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hd
      · exact hd.symm
      · exact absurd rfl hij
    · intro i C hC
      fin_cases i
      · exact h1 C hC
      · exact h2 C hC
    · rw [Fin.sum_univ_two]
      change _ ≤ (R \ X).card + (Rᶜ \ X).card + 3
      have h3 := le_card_sdiff X R
      have h4 := card_sdiff_add_card_inter R X
      have h5 := card_sdiff_add_card_inter Rᶜ X
      have h6 := card_add_card_compl R
      have h7 : (R ∩ X).card + (Rᶜ ∩ X).card = X.card := by
        rw [← card_union_of_disjoint, ← union_inter_distrib_right, union_compl, univ_inter]
        exact disjoint_compl_right.mono inter_subset_left inter_subset_left
      omega
  by_cases hP : ∃ p : Finset α × Finset α, p.1 ∈ F ∧ p.2 ∈ F ∧ ¬ p.2 ⊆ p.1
  · classical
    obtain ⟨⟨A, B⟩, hp, hmin⟩ := exists_min_image
      (univ.filter fun p : Finset α × Finset α => p.1 ∈ F ∧ p.2 ∈ F ∧ ¬ p.2 ⊆ p.1)
      (fun p => (p.1 ∪ p.2).card) (hP.imp fun p hp => mem_filter.2 ⟨mem_univ _, hp⟩)
    obtain ⟨-, hA, hB, hBA⟩ := mem_filter.1 hp
    obtain ⟨a, ha⟩ := hne hA
    obtain ⟨b, hb, hbA⟩ := not_subset.1 hBA
    have hAB : A ≠ B := fun h0 => hBA h0.ge
    have hred (X : Finset α) (haX : a ∈ X) (hbX : b ∈ X) : ∀ C ∈ F, ¬ C ⊆ (A ∪ B) \ X := by
      intro C hC hCs
      have haC : a ∉ C := fun h0 => (mem_sdiff.1 (hCs h0)).2 haX
      have hbC : b ∉ C := fun h0 => (mem_sdiff.1 (hCs h0)).2 hbX
      have hCAB : C ⊆ A ∪ B := hCs.trans sdiff_subset
      have hle : (A ∪ B).card ≤ (A ∪ C).card := by
        by_cases hCA : C ⊆ A
        · have := hmin (C, A) (mem_filter.2 ⟨mem_univ _, hC, hA, fun h0 => haC (h0 ha)⟩)
          rwa [union_comm C A] at this
        · exact hmin (A, C) (mem_filter.2 ⟨mem_univ _, hA, hC, hCA⟩)
      have heq := eq_of_subset_of_card_le (union_subset subset_union_left hCAB) hle
      have hb' : b ∈ A ∪ C := heq ▸ mem_union_right _ hb
      exact (mem_union.1 hb').elim hbA hbC
    by_cases hD : ∃ D ∈ F, Disjoint A D ∧ Disjoint B D
    · obtain ⟨D, hD, hAD, hBD⟩ := hD
      obtain ⟨x, hx⟩ := hne hD
      refine key (A ∪ B) {a, b, x} card_le_three (hred _ (by simp) (by simp)) fun C hC hCs => ?_
      have hdis : Disjoint (A ∪ B) C := disjoint_compl_right.mono_right (hCs.trans sdiff_subset)
      rw [disjoint_union_left] at hdis
      have : C = D := h A hA B hB hAB C hC D hD hdis.1 hdis.2 hAD hBD
      exact (mem_sdiff.1 (hCs (this ▸ hx))).2 (by simp)
    · refine key (A ∪ B) {a, b} (card_le_two.trans (by omega)) (hred _ (by simp) (by simp))
        fun C hC hCs => hD ⟨C, hC, ?_⟩
      have hdis : Disjoint (A ∪ B) C := disjoint_compl_right.mono_right (hCs.trans sdiff_subset)
      exact disjoint_union_left.1 hdis
  · -- at most one member
    push Not at hP
    by_cases hA : ∃ A, A ∈ F
    · obtain ⟨A, hA⟩ := hA
      obtain ⟨a, ha⟩ := hne hA
      have hall : ∀ C ∈ F, a ∈ C := fun C hC => hP (C, A) hC hA ha
      exact key ∅ {a} (by simp) (fun C hC hCs => by simpa using hCs (hall C hC))
        fun C hC hCs => by simpa using hCs (hall C hC)
    · push Not at hA
      exact key ∅ ∅ (by simp) (fun C hC => (hA C hC).elim) fun C hC => (hA C hC).elim

end Kneser

end TopComb
