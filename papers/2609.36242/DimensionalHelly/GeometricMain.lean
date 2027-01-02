module

public import DimensionalHelly.Geometric

/-!
# The general geometric theorem

Results of W. Rao, *Dimensional colorful Helly theorems and topological variants*,
arXiv:2609.36242, on a finite family of convex sets `U i`, `i ∈ ι`, in a real vector space of
dimension `d`, colored by a surjective map `c : ι → κ`, so that `r` is the number of elements of
`κ`.

* `theorem_1_7`: Theorem 1.7.
* `theorem_4_4`: Theorem 4.4, the existence of one nonempty intersection.
* `theorem_1_2`, `theorem_1_3`, `theorem_1_4`: the theorems of J. L. Arocha, I. Bárány, J. Bracho,
  R. Fabila and L. Montejano, of L. Montejano and R. Karasev, and of M. Kim and A. Lew, as
  consequences.
-/

@[expose] public section

noncomputable section

open Module Finset TopComb TopComb.Leray

namespace DimensionalHelly

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {c : ι → κ}
  {d m k : ℕ}

/-- Theorem 1.7 of arXiv:2609.36242 in a normed space. -/
theorem theorem_1_7_of_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : ι → Set E} (hU : ∀ i, Convex ℝ (U i))
    (hc : Function.Surjective c) (hd : finrank ℝ E = d) (hr : d + 1 ≤ Fintype.card κ) (hm : 1 ≤ m)
    (hmk : m ≤ k) (hk : k ≤ min (m + d) (Fintype.card κ))
    (h : ∀ G : Finset ι, #G = d + m → k ≤ #(G.image c) → IsSemiIntersecting U d G)
    (h' : Fintype.card ι < d + m → IsSemiIntersecting U d (univ : Finset ι)) :
    ∃ 𝓘 ⊆ powersetCard (Fintype.card κ - k + 1) (univ : Finset κ),
      #𝓘 = (if k = 1 then 1 else d + 1) ∧ 0 ≤ ∑ I ∈ 𝓘, setDim (commonInter U c I) := by
  -- compact convex subsets of the sets `U i`, spanned by points of the nonempty intersections
  choose p hp using fun s : nerveFaces U => s.2
  let C (i : ι) : Set E := convexHull ℝ (p '' {s | i ∈ s.1})
  have hCU (i : ι) : C i ⊆ U i := convexHull_min (by
    rintro _ ⟨s, hs, rfl⟩
    exact Set.mem_iInter₂.1 (hp s) i hs) (hU i)
  have huniv : colored c (univ : Finset κ) = univ := by ext; simp
  have hret : Retains C c d m k univ (convexHull ℝ (Set.range p)) := by
    intro G A hGA
    have hG : IsSemiIntersecting U d G := by
      rcases hGA.2 with ⟨-, h1, h2⟩ | ⟨h1, h2⟩
      · exact h G h1 h2
      · rw [huniv] at h1 h2
        rw [h1]
        exact h' (by rwa [card_univ] at h2)
    obtain ⟨i, hi, hne⟩ := hG.2 A hGA.1.1 hGA.1.2.1 hGA.1.2.2
    let s : nerveFaces U := ⟨insert i A, hne⟩
    exact ⟨i, hi, p s, subset_convexHull ℝ _ ⟨s, rfl⟩,
      Set.mem_iInter₂.2 fun j hj => subset_convexHull ℝ _ ⟨s, hj, rfl⟩⟩
  obtain ⟨𝓘, h1, h2, h3⟩ := exists_sets_of_retains
    (fun i => ((Set.toFinite _).image p).isCompact_convexHull (𝕜 := ℝ))
    (fun i => convex_convexHull ℝ _) hc d m k univ _ (by rwa [card_univ]) hm hmk (by omega)
    (by rw [card_univ]; omega) ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ _) ((Submodule.finrank_le _).trans hd.le) hret
  rw [card_univ] at h1
  refine ⟨𝓘, h1, h2, h3.trans (sum_le_sum fun I _ => setDim_mono ?_)⟩
  rintro x ⟨-, hx⟩
  exact mem_commonInter.2 fun i hi => hCU i (mem_commonInter.1 hx i hi)

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {U : ι → Set E}

/-- **Theorem 1.7 of arXiv:2609.36242.** Let `d ≥ 0`, `r ≥ d + 1`, `1 ≤ m ≤ r` and
`m ≤ k ≤ min {m + d, r}`. Let `U i`, `i ∈ ι`, be a finite family of convex sets in a real vector
space of dimension `d`, colored with `r` different colors, such that every subfamily of `d + m`
sets with at least `k` colors is `d`-semi-intersecting; if there are fewer than `d + m` sets, then
the whole family is `d`-semi-intersecting. Put `s = r - k + 1`, and `p = 1` if `k = 1` and
`p = d + 1` if `k ≥ 2`. Then there are `p` different sets `I` of `s` colors such that the sum of
the dimensions of the sets `K_I(𝒞)` is not negative. -/
theorem theorem_1_7 (hU : ∀ i, Convex ℝ (U i)) (hc : Function.Surjective c)
    (hd : finrank ℝ E = d) (hr : d + 1 ≤ Fintype.card κ) (hm : 1 ≤ m) (hmk : m ≤ k)
    (hk : k ≤ min (m + d) (Fintype.card κ))
    (h : ∀ G : Finset ι, #G = d + m → k ≤ #(G.image c) → IsSemiIntersecting U d G)
    (h' : Fintype.card ι < d + m → IsSemiIntersecting U d (univ : Finset ι)) :
    ∃ 𝓘 ⊆ powersetCard (Fintype.card κ - k + 1) (univ : Finset κ),
      #𝓘 = (if k = 1 then 1 else d + 1) ∧ 0 ≤ ∑ I ∈ 𝓘, setDim (commonInter U c I) := by
  let g : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let _ : NormedAddCommGroup E := NormedAddCommGroup.induced E _ g g.injective
  let _ : NormedSpace ℝ E := NormedSpace.induced ℝ E _ g
  exact theorem_1_7_of_normedSpace hU hc hd hr hm hmk hk h h'

/-- **Theorem 4.4 of arXiv:2609.36242.** Under the condition of Theorem 1.7 there is a set `I` of
`r - k + 1` colors such that `K_I(𝒞)` is not empty. -/
theorem theorem_4_4 (hU : ∀ i, Convex ℝ (U i)) (hc : Function.Surjective c)
    (hd : finrank ℝ E = d) (hr : d + 1 ≤ Fintype.card κ) (hm : 1 ≤ m) (hmk : m ≤ k)
    (hk : k ≤ min (m + d) (Fintype.card κ))
    (h : ∀ G : Finset ι, #G = d + m → k ≤ #(G.image c) → IsSemiIntersecting U d G)
    (h' : Fintype.card ι < d + m → IsSemiIntersecting U d (univ : Finset ι)) :
    ∃ I : Finset κ, #I = Fintype.card κ - k + 1 ∧ (commonInter U c I).Nonempty := by
  obtain ⟨𝓘, h1, h2, h3⟩ := theorem_1_7 hU hc hd hr hm hmk hk h h'
  obtain ⟨I, hI, hne⟩ := exists_le_of_sum_le (s := 𝓘) (f := fun _ => (0 : ℤ))
    (g := fun I => setDim (commonInter U c I))
    (card_pos.1 (by rw [h2]; split_ifs <;> omega)) (by rwa [sum_const_zero])
  exact ⟨I, (mem_powersetCard.1 (h1 hI)).2, setDim_nonneg_iff.1 hne⟩

/-- **Theorem 1.4 of arXiv:2609.36242** (M. Kim, A. Lew). Let `r ≥ d + 1`, `1 ≤ m ≤ r` and
`m ≤ k ≤ min {m + d, r}`, and let the family have at least `m + d` members. If for any disjoint
subfamilies `A` of `d` sets and `B` of `m` sets that have at least `k` colors together there is a
member `C` of `B` such that the sets in `A ∪ {C}` have a common point, then there are `r - k + 1`
color classes whose union has a common point. -/
theorem theorem_1_4 (hU : ∀ i, Convex ℝ (U i)) (hc : Function.Surjective c)
    (hd : finrank ℝ E = d) (hr : d + 1 ≤ Fintype.card κ) (hm : 1 ≤ m) (hmk : m ≤ k)
    (hk : k ≤ min (m + d) (Fintype.card κ)) (hι : m + d ≤ Fintype.card ι)
    (h : ∀ A B : Finset ι, Disjoint A B → #A = d → #B = m → k ≤ #((A ∪ B).image c) →
      ∃ i ∈ B, (⋂ j ∈ insert i A, U j).Nonempty) :
    ∃ I : Finset κ, #I = Fintype.card κ - k + 1 ∧ (commonInter U c I).Nonempty := by
  refine theorem_4_4 hU hc hd hr hm hmk hk (fun G hG hGk => ⟨by omega, fun A hAG _ hA => ?_⟩)
    fun h' => by omega
  exact h A (G \ A) disjoint_sdiff hA (by rw [card_sdiff_of_subset hAG]; omega)
    (by rwa [union_sdiff_of_subset hAG])

/-- **Theorem 1.2 of arXiv:2609.36242** (J. L. Arocha, I. Bárány, J. Bracho, R. Fabila, L.
Montejano). Let `1 ≤ k ≤ d + 1`, and let the family be colored with `d + 1` colors. If any `d + 1`
sets with at least `k` colors have a common point, then there are `d + 2 - k` color classes whose
union has a common point. -/
theorem theorem_1_2 (hU : ∀ i, Convex ℝ (U i)) (hc : Function.Surjective c)
    (hd : finrank ℝ E = d) (hr : Fintype.card κ = d + 1) (hk1 : 1 ≤ k) (hk : k ≤ d + 1)
    (h : ∀ G : Finset ι, #G = d + 1 → k ≤ #(G.image c) → (⋂ i ∈ G, U i).Nonempty) :
    ∃ I : Finset κ, #I = d + 2 - k ∧ (commonInter U c I).Nonempty := by
  have hι := Fintype.card_le_of_surjective c hc
  obtain ⟨I, hI, hne⟩ := theorem_1_4 (m := 1) hU hc hd hr.ge le_rfl hk1 (by omega) (by omega)
    fun A B hAB hA hB hAk => by
      obtain ⟨i, rfl⟩ := card_eq_one.1 hB
      refine ⟨i, mem_singleton_self i, ?_⟩
      rw [union_comm] at hAk
      refine h (insert i A) ?_ hAk
      rw [card_insert_of_notMem (disjoint_singleton_right.1 hAB), hA]
  exact ⟨I, by omega, hne⟩

/-- **Theorem 1.3 of arXiv:2609.36242** (L. Montejano, R. Karasev). Let the family be colored with
`d + 2` colors. If for any choice `f` of one set of each color at most one of the subfamilies of
`d + 1` sets has no common point, then the sets of some color have a common point. -/
theorem theorem_1_3 (hU : ∀ i, Convex ℝ (U i)) (hc : Function.Surjective c)
    (hd : finrank ℝ E = d) (hr : Fintype.card κ = d + 2)
    (h : ∀ f : κ → ι, (∀ j, c (f j) = j) → ∀ j j' : κ, j ≠ j' →
      (⋂ a ∈ univ.erase j, U (f a)).Nonempty ∨ (⋂ a ∈ univ.erase j', U (f a)).Nonempty) :
    ∃ j : κ, (commonInter U c {j}).Nonempty := by
  have hι := Fintype.card_le_of_surjective c hc
  obtain ⟨I, hI, hne⟩ := theorem_1_4 (m := 2) (k := d + 2) hU hc hd (by omega) (by omega)
    (by omega) (by omega) (by omega) fun A B hAB hA hB hAk => by
      have hAB' : #(A ∪ B) = d + 2 := by rw [card_union_of_disjoint hAB, hA, hB]
      have hinj : Set.InjOn c (A ∪ B : Finset ι) :=
        card_image_iff.1 (le_antisymm card_image_le (by omega))
      have himg : (A ∪ B).image c = univ := by
        rw [← card_eq_iff_eq_univ, hr]
        exact le_antisymm (card_image_le.trans hAB'.le) hAk
      have hex (j : κ) : ∃ i ∈ A ∪ B, c i = j := by
        have := mem_univ j
        rwa [← himg, mem_image] at this
      choose f hf hcf using hex
      have hfc {i : ι} (hi : i ∈ A ∪ B) : f (c i) = i := hinj (hf _) hi (hcf _)
      obtain ⟨b, b', hbb, rfl⟩ := card_eq_two.1 hB
      have hb : b ∈ A ∪ {b, b'} := by simp
      have hb' : b' ∈ A ∪ {b, b'} := by simp
      have hcb : c b ≠ c b' := fun hcc => hbb (hinj hb hb' hcc)
      -- the sets without the color of `a` contain the sets in `A ∪ {a'}`
      have key {a a' : ι} (ha : a ∉ A) (ha' : a' ∈ A ∪ {b, b'}) (haa : c a' ≠ c a)
          (haA : a ∈ A ∪ {b, b'})
          (hne : (⋂ j ∈ univ.erase (c a), U (f j)).Nonempty) :
          (⋂ j ∈ insert a' A, U j).Nonempty := by
        obtain ⟨x, hx⟩ := hne
        refine ⟨x, Set.mem_iInter₂.2 fun i hi => ?_⟩
        have hiA : i ∈ A ∪ {b, b'} := by
          rcases mem_insert.1 hi with rfl | hi
          · exact ha'
          · exact mem_union_left _ hi
        have hia : c i ≠ c a := by
          rcases mem_insert.1 hi with rfl | hi
          · exact haa
          · exact fun hcc => ha (by rw [← hinj hiA haA hcc]; exact hi)
        have h1 := Set.mem_iInter₂.1 hx (c i) (mem_erase.2 ⟨hia, mem_univ _⟩)
        rwa [hfc hiA] at h1
      have hbA : b ∉ A := fun hbA => disjoint_left.1 hAB hbA (by simp)
      have hbA' : b' ∉ A := fun hbA => disjoint_left.1 hAB hbA (by simp)
      rcases h f hcf (c b) (c b') hcb with h1 | h1
      · exact ⟨b', by simp, key hbA hb' hcb.symm hb h1⟩
      · exact ⟨b, by simp, key hbA' hb hcb hb' h1⟩
  obtain ⟨j, rfl⟩ := card_eq_one.1 (show #I = 1 by omega)
  exact ⟨j, hne⟩

end DimensionalHelly
