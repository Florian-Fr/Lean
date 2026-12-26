module

public import TopComb.VanKampen.MomentMap
public import TopComb.Embedding.Complexes

@[expose] public section

/-!
# The van Kampen obstruction of the skeleton of a simplex and of the join of three-point sets

Let `n ≥ 1`. For the `n`-skeleton of the `(2n+2)`-simplex and for the join of `n + 1` copies of
three points the set `facePairs K n` of all ordered pairs of disjoint `n`-faces is a mod 2 cycle
(`isPairCycle_skel`, `isPairCycle_threeJoin`). The number of interlaced unordered pairs is `2n + 3`
in the first case, one for each omitted vertex, and `3^{n+1}` in the second case, one for each
choice of two points in every copy (`intersectionNumber_skel`, `intersectionNumber_threeJoin`). Both
numbers are odd. Hence:

* `odd_intersectionNumber_skel`, `odd_intersectionNumber_threeJoin`: every map in general position
  of one of these complexes to `ℝ^{2n}` has an odd number of intersections of images of disjoint
  `n`-faces, counted over the unordered pairs of faces;
* `vanKampenClassModTwo_skel_ne_zero`, `vanKampenClassModTwo_threeJoin_ne_zero`,
  `vanKampenClass_skel_ne_zero`, `vanKampenClass_threeJoin_ne_zero`: the van Kampen obstruction and
  its reduction mod 2 do not vanish;
* `not_injective_skel`, `not_injective_threeJoin`: the two complexes do not embed in `ℝ^{2n}`
  (E. R. van Kampen, *Komplexe in euklidischen Räumen*, 1932; A. Flores, *Über die Existenz
  n-dimensionaler Komplexe, die nicht in den R_{2n} topologisch einbettbar sind*, 1933). For
  `n = 1` these are the complete graph `K₅` and the complete bipartite graph `K_{3,3}`.

The `r`-fold van Kampen–Flores theorem for continuous maps of the skeleton of a simplex is
`TopComb.van_kampen_flores` (`Tverberg/Tverberg.lean`); its proof uses the connectivity of the
deleted product, and the proof here counts intersections.
-/

noncomputable section

open Finset

namespace TopComb.VanKampen

variable {N n : ℕ} {K : Cx N}

open scoped Classical in
/-- All ordered pairs of disjoint `n`-faces of `K`. -/
def facePairs (K : Cx N) (n : ℕ) : Finset (Finset (Fin (N + 1)) × Finset (Fin (N + 1))) :=
  {p | p.1 ∈ K.faces ∧ p.2 ∈ K.faces ∧ Disjoint p.1 p.2 ∧ #p.1 = n + 1 ∧ #p.2 = n + 1}

theorem mem_facePairs {p : Finset (Fin (N + 1)) × Finset (Fin (N + 1))} :
    p ∈ facePairs K n ↔
      p.1 ∈ K.faces ∧ p.2 ∈ K.faces ∧ Disjoint p.1 p.2 ∧ #p.1 = n + 1 ∧ #p.2 = n + 1 := by
  simp [facePairs]

/-- The set of all pairs of disjoint `n`-faces is a mod 2 cycle if every `(n-1)`-face that is
contained in some `n`-face disjoint from an `n`-face `σ` is contained in an even number of them. -/
theorem isPairCycle_facePairs
    (h : ∀ p ∈ facePairs K n, ∀ w ∈ p.2, ∃ A : Finset (Fin (N + 1)), Even #A ∧
      ∀ v, v ∈ A ↔ v ∉ p.2.erase w ∧ (p.1, insert v (p.2.erase w)) ∈ facePairs K n) :
    IsPairCycle K n (facePairs K n) := by
  classical
  refine ⟨fun p hp => mem_facePairs.1 hp, fun p hp => ?_, fun σ ρ hρ => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := mem_facePairs.1 hp
    exact mem_facePairs.2 ⟨h2, h1, h3.symm, h5, h4⟩
  · have hext : ∀ τ : Finset (Fin (N + 1)), #τ = n + 1 → ρ ⊆ τ →
        ∃ w ∈ τ, ρ = τ.erase w := fun τ hτ hsub => by
      have h1 : #(τ \ ρ) = 1 := by
        rw [card_sdiff_of_subset hsub]
        omega
      obtain ⟨w, hw⟩ := card_eq_one.1 h1
      refine ⟨w, (mem_sdiff.1 (hw ▸ mem_singleton_self w)).1, ?_⟩
      rw [erase_eq, ← hw, Finset.sdiff_sdiff_eq_self hsub]
    rcases Finset.eq_empty_or_nonempty {p ∈ facePairs K n | p.1 = σ ∧ ρ ⊆ p.2} with h0 | ⟨p, hp⟩
    · rw [h0, card_empty]
      exact Even.zero
    · obtain ⟨hpZ, rfl, hsub⟩ := mem_filter.1 hp
      obtain ⟨w, hw, hρw⟩ := hext p.2 (mem_facePairs.1 hpZ).2.2.2.2 hsub
      obtain ⟨A, hA, hmem⟩ := h p hpZ w hw
      rw [← hρw] at hmem
      convert hA using 1
      symm
      refine card_bij (fun v _ => (p.1, insert v ρ)) (fun v hv => ?_) (fun a ha b hb hab => ?_)
        fun q hq => ?_
      · exact mem_filter.2 ⟨((hmem v).1 hv).2, rfl, subset_insert _ _⟩
      · have h2 : insert a ρ = insert b ρ := (Prod.ext_iff.1 hab).2
        have h1 : a ∈ insert b ρ := h2 ▸ mem_insert_self a ρ
        exact (mem_insert.1 h1).resolve_right ((hmem a).1 ha).1
      · obtain ⟨hqZ, hq1, hq2⟩ := mem_filter.1 hq
        obtain ⟨v, hv, hρv⟩ := hext q.2 (mem_facePairs.1 hqZ).2.2.2.2 hq2
        have hins : insert v ρ = q.2 := by rw [hρv, insert_erase hv]
        have hq' : (p.1, insert v ρ) = q := Prod.ext hq1.symm hins
        refine ⟨v, (hmem v).2 ⟨?_, hq' ▸ hqZ⟩, hq'⟩
        rw [hρv]
        exact notMem_erase v _

/-! ### Interlaced partitions of a set of vertices -/

/-- **A set of `2n + 2` vertices has exactly one interlaced unordered partition.** -/
theorem existsUnique_interlaced {S : Finset (Fin (N + 1))} (hS : #S = 2 * n + 2) :
    ∃! p : Finset (Fin (N + 1)) × Finset (Fin (N + 1)), p.1 ∪ p.2 = S ∧ Disjoint p.1 p.2 ∧
      #p.1 = n + 1 ∧ #p.2 = n + 1 ∧ minV p.1 < minV p.2 ∧ Interlaced p.1 p.2 := by
  classical
  let e := S.orderEmbOfFin hS
  have heS : ∀ k, e k ∈ S := fun k => S.orderEmbOfFin_mem hS k
  have hsurj : ∀ v ∈ S, ∃ k, e k = v := fun v hv => by
    have h : v ∈ Set.range e := by
      rw [S.range_orderEmbOfFin hS]
      exact hv
    exact h
  let a : Fin (n + 1) ↪ Fin (2 * n + 2) :=
    ⟨fun i => ⟨2 * i, by omega⟩, fun i j h => by simpa [Fin.ext_iff] using h⟩
  let b : Fin (n + 1) ↪ Fin (2 * n + 2) :=
    ⟨fun i => ⟨2 * i + 1, by omega⟩, fun i j h => by simpa [Fin.ext_iff] using h⟩
  let A := univ.map (a.trans e.toEmbedding)
  let B := univ.map (b.trans e.toEmbedding)
  have hA : ∀ k, e k ∈ A ↔ Even (k : ℕ) := fun k => by
    rw [mem_map]
    constructor
    · rintro ⟨i, -, hi⟩
      rw [← e.injective hi]
      exact even_two_mul _
    · rintro ⟨j, hj⟩
      exact ⟨⟨j, by omega⟩, mem_univ _, congrArg e (Fin.ext (by change 2 * j = _; omega))⟩
  have hB : ∀ k, e k ∈ B ↔ ¬ Even (k : ℕ) := fun k => by
    rw [mem_map, Nat.not_even_iff_odd]
    constructor
    · rintro ⟨i, -, hi⟩
      rw [← e.injective hi]
      exact odd_two_mul_add_one _
    · rintro ⟨j, hj⟩
      exact ⟨⟨j, by omega⟩, mem_univ _, congrArg e (Fin.ext (by change 2 * j + 1 = _; omega))⟩
  have hAS : A ⊆ S := fun v hv => by
    obtain ⟨i, -, rfl⟩ := mem_map.1 hv
    exact heS _
  have hBS : B ⊆ S := fun v hv => by
    obtain ⟨i, -, rfl⟩ := mem_map.1 hv
    exact heS _
  have hAB : A ∪ B = S := by
    refine Subset.antisymm (union_subset hAS hBS) fun v hv => ?_
    obtain ⟨k, rfl⟩ := hsurj v hv
    rw [mem_union, hA, hB]
    exact em _
  have hdisj : Disjoint A B := disjoint_left.2 fun v hv hv' => by
    obtain ⟨k, rfl⟩ := hsurj v (hAS hv)
    exact (hB k).1 hv' ((hA k).1 hv)
  have hcA : #A = n + 1 := by rw [card_map, card_univ, Fintype.card_fin]
  have hcB : #B = n + 1 := by rw [card_map, card_univ, Fintype.card_fin]
  have h0A : e 0 ∈ A := (hA 0).2 Even.zero
  have hle : ∀ v ∈ S, e 0 ≤ v := fun v hv => by
    obtain ⟨k, rfl⟩ := hsurj v hv
    exact e.monotone (Fin.zero_le k)
  refine ⟨(A, B), ⟨hAB, hdisj, hcA, hcB, ?_, ?_⟩, ?_⟩
  · have hBne : B.Nonempty := card_pos.1 (by omega)
    have hm := minV_mem hBne
    exact lt_of_le_of_ne ((minV_le h0A).trans (hle _ (hBS hm))) fun h =>
      disjoint_left.1 hdisj (minV_mem ⟨_, h0A⟩) (h ▸ hm)
  · intro u hu v hv huv hbt
    rw [hAB] at hu hv hbt
    obtain ⟨i, rfl⟩ := hsurj u hu
    obtain ⟨j, rfl⟩ := hsurj v hv
    have hij : i < j := e.lt_iff_lt.1 huv
    have hj : (j : ℕ) = i + 1 := by
      by_contra hne
      have h1 : (i : ℕ) < j := hij
      have h2 := j.isLt
      refine hbt (e ⟨i + 1, by omega⟩) (heS _) ⟨e.lt_iff_lt.2 ?_, e.lt_iff_lt.2 ?_⟩
      · exact Fin.lt_def.2 (Nat.lt_succ_self _)
      · exact Fin.lt_def.2 (by change (i : ℕ) + 1 < j; omega)
    rw [hA, hA, hj, Nat.even_add_one, not_not]
  · rintro ⟨σ, τ⟩ ⟨hU, hd, h1, h2, hlt, hI⟩
    dsimp only at hU hd h1 h2 hlt hI
    have hσne : σ.Nonempty := card_pos.1 (by omega)
    have h0 : e 0 ∈ σ := by
      by_contra h0
      have h0τ : e 0 ∈ τ := (mem_union.1 (hU ▸ heS 0)).resolve_left h0
      exact absurd ((minV_le h0τ).trans (hle _ (hU ▸ mem_union_left _ (minV_mem hσne))))
        (not_le.2 hlt)
    have halt := MomentCurve.iff_even_of_alternating (n := 2 * n + 1) (P := fun k => e k ∈ σ)
      fun k => hI _ (hU ▸ heS _) _ (hU ▸ heS _) (e.lt_iff_lt.2 (Fin.castSucc_lt_succ (i := k)))
        fun w hw hw' => by
          obtain ⟨j, rfl⟩ := hsurj w (hU ▸ hw)
          have h1 := Fin.lt_def.1 (e.lt_iff_lt.1 hw'.1)
          have h2 := Fin.lt_def.1 (e.lt_iff_lt.1 hw'.2)
          simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
          omega
    have hσA : ∀ k, e k ∈ σ ↔ Even (k : ℕ) := fun k => (halt k).trans (iff_true_right h0)
    refine Prod.ext (ext fun v => ?_) (ext fun v => ?_)
    · by_cases hv : v ∈ S
      · obtain ⟨k, rfl⟩ := hsurj v hv
        rw [hσA, hA]
      · exact iff_of_false (fun h => hv (hU ▸ mem_union_left _ h)) fun h => hv (hAS h)
    · by_cases hv : v ∈ S
      · obtain ⟨k, rfl⟩ := hsurj v hv
        rw [hB, ← hσA]
        exact ⟨fun h => disjoint_right.1 hd h, fun h => (mem_union.1 (hU ▸ hv)).resolve_left h⟩
      · exact iff_of_false (fun h => hv (hU ▸ mem_union_right _ h)) fun h => hv (hBS h)

/-! ### The skeleton of a simplex -/

theorem mem_facePairs_skel {p : Finset (Fin (2 * n + 2 + 1)) × Finset (Fin (2 * n + 2 + 1))} :
    p ∈ facePairs ((Cx.full (2 * n + 2)).skel n) n ↔
      Disjoint p.1 p.2 ∧ #p.1 = n + 1 ∧ #p.2 = n + 1 := by
  rw [mem_facePairs]
  refine ⟨fun h => h.2.2, fun h => ⟨⟨card_pos.1 ?_, h.2.1.le⟩, ⟨card_pos.1 ?_, h.2.2.le⟩, h⟩⟩
  · rw [h.2.1]
    exact Nat.succ_pos n
  · rw [h.2.2]
    exact Nat.succ_pos n

/-- The pairs of disjoint `n`-faces of the `(2n+2)`-simplex form a mod 2 cycle: an `n`-face and an
`(n-1)`-face that are disjoint omit two vertices. -/
theorem isPairCycle_skel (n : ℕ) :
    IsPairCycle ((Cx.full (2 * n + 2)).skel n) n
      (facePairs ((Cx.full (2 * n + 2)).skel n) n) := by
  refine isPairCycle_facePairs fun p hp w hw => ?_
  obtain ⟨hd, h1, h2⟩ := mem_facePairs_skel.1 hp
  have hd' : Disjoint p.1 (p.2.erase w) := disjoint_of_subset_right (erase_subset _ _) hd
  have hc : #(p.2.erase w) = n := by
    rw [card_erase_of_mem hw, h2]
    rfl
  refine ⟨univ \ (p.1 ∪ p.2.erase w), ?_, fun v => ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint hd', h1, hc]
    exact ⟨1, by omega⟩
  · rw [mem_facePairs_skel, mem_sdiff, mem_union, not_or]
    constructor
    · rintro ⟨-, hv1, hv2⟩
      exact ⟨hv2, disjoint_insert_right.2 ⟨hv1, hd'⟩, h1, by rw [card_insert_of_notMem hv2, hc]⟩
    · rintro ⟨hv2, h, -⟩
      exact ⟨mem_univ _, (disjoint_insert_right.1 h).1, hv2⟩

/-- The moment curve map of the `n`-skeleton of the `(2n+2)`-simplex to `ℝ^{2n}` has `2n + 3`
intersections. -/
theorem intersectionNumber_skel (n : ℕ) :
    intersectionNumber (facePairs ((Cx.full (2 * n + 2)).skel n) n)
      (momentMap (2 * n + 2) (2 * n)) = 2 * n + 3 := by
  classical
  rw [intersectionNumber_momentMap (isPairCycle_skel n)]
  have hc : #((univ : Finset (Fin (2 * n + 2 + 1))).powersetCard (2 * n + 2)) = 2 * n + 3 := by
    rw [card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_succ_self_right]
  refine Eq.trans ?_ hc
  refine card_bij (fun p _ => p.1 ∪ p.2) (fun p hp => ?_) (fun p hp q hq h => ?_) fun S hS => ?_
  · obtain ⟨hp, -⟩ := mem_filter.1 hp
    obtain ⟨hd, h1, h2⟩ := mem_facePairs_skel.1 (mem_filter.1 hp).1
    rw [mem_powersetCard, card_union_of_disjoint hd]
    exact ⟨subset_univ _, by omega⟩
  · obtain ⟨hp, hpI⟩ := mem_filter.1 hp
    obtain ⟨hq, hqI⟩ := mem_filter.1 hq
    obtain ⟨hp, hpm⟩ := mem_filter.1 hp
    obtain ⟨hq, hqm⟩ := mem_filter.1 hq
    obtain ⟨hd, h1, h2⟩ := mem_facePairs_skel.1 hp
    obtain ⟨hd', h1', h2'⟩ := mem_facePairs_skel.1 hq
    exact (existsUnique_interlaced (n := n) (S := p.1 ∪ p.2)
      (by rw [card_union_of_disjoint hd]; omega)).unique
      ⟨rfl, hd, h1, h2, hpm, hpI⟩ ⟨h.symm, hd', h1', h2', hqm, hqI⟩
  · obtain ⟨p, ⟨hU, hd, h1, h2, hm, hI⟩, -⟩ :=
      existsUnique_interlaced (n := n) (mem_powersetCard.1 hS).2
    exact ⟨p, mem_filter.2 ⟨mem_filter.2 ⟨mem_facePairs_skel.2 ⟨hd, h1, h2⟩, hm⟩, hI⟩, hU⟩

/-- **Van Kampen's parity theorem for the skeleton of a simplex.** Every map of the `n`-skeleton of
the `(2n+2)`-simplex to `ℝ^{2n}` in general position has an odd number of intersections of the
images of disjoint `n`-faces, counted over the unordered pairs of faces. -/
theorem odd_intersectionNumber_skel (hn : 1 ≤ n)
    {f : (Fin (2 * n + 2 + 1) → ℝ) → Fin (2 * n) → ℝ}
    (hf : IsGP ((Cx.full (2 * n + 2)).skel n) ![n, n] f) :
    Odd (intersectionNumber (facePairs ((Cx.full (2 * n + 2)).skel n) n) f) := by
  rw [Nat.odd_iff, intersectionNumber_mod_two_eq hn (isPairCycle_skel n) hf (isGP_momentMap _ _ _),
    intersectionNumber_skel]
  omega

/-- The mod 2 van Kampen obstruction of the `n`-skeleton of the `(2n+2)`-simplex is not zero. -/
theorem vanKampenClassModTwo_skel_ne_zero (hn : 1 ≤ n) :
    vanKampenClassModTwo ((Cx.full (2 * n + 2)).skel n) n ≠ 0 :=
  vanKampenClassModTwo_ne_zero hn (isPairCycle_skel n) (isGP_momentMap _ _ _)
    (odd_intersectionNumber_skel hn (isGP_momentMap _ _ _))

/-- The van Kampen obstruction of the `n`-skeleton of the `(2n+2)`-simplex is not zero. -/
theorem vanKampenClass_skel_ne_zero (hn : 1 ≤ n) :
    vanKampenClass ((Cx.full (2 * n + 2)).skel n) n ≠ 0 :=
  vanKampenClass_ne_zero_of_modTwo (vanKampenClassModTwo_skel_ne_zero hn)

/-- **The `n`-skeleton of the `(2n+2)`-simplex does not embed in `ℝ^{2n}`** (van Kampen 1932, Flores
1933). For `n = 1` this is the nonplanarity of `K₅`. -/
theorem not_injective_skel (hn : 1 ≤ n)
    (e : C(((Cx.full (2 * n + 2)).skel n).space, EuclideanSpace ℝ (Fin (2 * n)))) :
    ¬ Function.Injective e :=
  not_injective_of_vanKampenClass_ne_zero hn (vanKampenClass_skel_ne_zero hn) e

/-! ### The join of three-point sets -/

section ThreeJoin

open _root_.TopComb.Embedding

/-- The `n`-face of the join of `n + 1` triples with one vertex in each triple. -/
def transversal (s : Fin (n + 1) → Fin 3) : Finset (Fin (3 * n + 2 + 1)) :=
  univ.image fun i => tripleVertex n i (s i)

theorem tripleVertex_inj {i i' : Fin (n + 1)} {j j' : Fin 3} :
    tripleVertex n i j = tripleVertex n i' j' ↔ i = i' ∧ j = j' := by
  rw [← Prod.mk.injEq]
  exact (tripleVertex_bijective n).1.eq_iff (a := (i, j)) (b := (i', j'))

theorem tripleVertex_mem_transversal {s : Fin (n + 1) → Fin 3} {i : Fin (n + 1)} {j : Fin 3} :
    tripleVertex n i j ∈ transversal s ↔ s i = j := by
  simp only [transversal, mem_image, mem_univ, true_and, tripleVertex_inj]
  constructor
  · rintro ⟨_, rfl, h⟩
    exact h
  · exact fun h => ⟨i, rfl, h⟩

theorem transversal_injective : Function.Injective (transversal (n := n)) := fun s t h => by
  funext i
  have h1 : tripleVertex n i (s i) ∈ transversal t := h ▸ tripleVertex_mem_transversal.2 rfl
  exact (tripleVertex_mem_transversal.1 h1).symm

theorem card_transversal (s : Fin (n + 1) → Fin 3) : #(transversal s) = n + 1 := by
  rw [transversal, card_image_of_injective _ fun i j h => (tripleVertex_inj.1 h).1, card_univ,
    Fintype.card_fin]

theorem exists_tripleVertex (v : Fin (3 * n + 2 + 1)) : ∃ i j, tripleVertex n i j = v := by
  obtain ⟨⟨i, j⟩, h⟩ := (tripleVertex_bijective n).2 v
  exact ⟨i, j, h⟩

theorem tripleVertex_mem_tripleBlock {i i' : Fin (n + 1)} {j : Fin 3} :
    tripleVertex n i j ∈ tripleBlock n i' ↔ i = i' := by
  constructor
  · intro h
    obtain ⟨j', -, hj'⟩ := mem_image.1 h
    exact (tripleVertex_inj.1 (hj' : tripleVertex n i' j' = tripleVertex n i j)).1.symm
  · rintro rfl
    exact tripleVertex_mem n i j

theorem transversal_mem_faces (s : Fin (n + 1) → Fin 3) : transversal s ∈ (threeJoin n).faces := by
  refine ⟨card_pos.1 (by rw [card_transversal]; exact Nat.succ_pos n), fun i => ?_⟩
  refine card_le_one.2 fun a ha b hb => ?_
  obtain ⟨ha1, ha2⟩ := mem_inter.1 ha
  obtain ⟨hb1, hb2⟩ := mem_inter.1 hb
  obtain ⟨i1, j1, rfl⟩ := exists_tripleVertex a
  obtain ⟨i2, j2, rfl⟩ := exists_tripleVertex b
  obtain rfl := tripleVertex_mem_tripleBlock.1 ha2
  obtain rfl := tripleVertex_mem_tripleBlock.1 hb2
  rw [← tripleVertex_mem_transversal.1 ha1, ← tripleVertex_mem_transversal.1 hb1]

theorem exists_transversal {σ : Finset (Fin (3 * n + 2 + 1))} (hσ : σ ∈ (threeJoin n).faces)
    (hc : #σ = n + 1) : ∃ s, transversal s = σ := by
  classical
  have hone : ∀ {i j j'}, tripleVertex n i j ∈ σ → tripleVertex n i j' ∈ σ → j = j' :=
    fun {i j j'} h h' => (tripleVertex_inj.1 (card_le_one.1 (hσ.2 i) _
      (mem_inter.2 ⟨h, tripleVertex_mem n i j⟩) _
      (mem_inter.2 ⟨h', tripleVertex_mem n i j'⟩))).2
  -- the map from `σ` to the set of triples is injective, hence surjective
  choose row col hrc using exists_tripleVertex (n := n)
  have hinj : Set.InjOn row (σ : Set (Fin (3 * n + 2 + 1))) := fun a ha b hb hab => by
    have h1 := hrc a
    have h2 := hrc b
    rw [← h2, ← hab] at hb
    rw [← h1] at ha
    rw [← h1, ← h2, ← hab, hone ha hb]
  have himg : σ.image row = univ :=
    eq_univ_of_card _ (by rw [card_image_of_injOn hinj, hc, Fintype.card_fin])
  have hex : ∀ i, ∃ j, tripleVertex n i j ∈ σ := fun i => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (himg ▸ mem_univ i)
    exact ⟨col v, by rwa [hrc]⟩
  choose s hs using hex
  refine ⟨s, eq_of_subset_of_card_le (fun v hv => ?_) (by rw [hc, card_transversal])⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  exact hs i

theorem disjoint_transversal {s t : Fin (n + 1) → Fin 3} :
    Disjoint (transversal s) (transversal t) ↔ ∀ i, s i ≠ t i := by
  rw [disjoint_left]
  constructor
  · exact fun h i hi => h (tripleVertex_mem_transversal.2 rfl)
      (tripleVertex_mem_transversal.2 hi.symm)
  · intro h v hv hv'
    obtain ⟨i, j, rfl⟩ := exists_tripleVertex v
    exact h i ((tripleVertex_mem_transversal.1 hv).trans (tripleVertex_mem_transversal.1 hv').symm)

theorem mem_facePairs_threeJoin {p : Finset (Fin (3 * n + 2 + 1)) × Finset (Fin (3 * n + 2 + 1))} :
    p ∈ facePairs (threeJoin n) n ↔
      ∃ s t : Fin (n + 1) → Fin 3, (∀ i, s i ≠ t i) ∧ p = (transversal s, transversal t) := by
  rw [mem_facePairs]
  constructor
  · rintro ⟨h1, h2, hd, hc1, hc2⟩
    obtain ⟨s, hs⟩ := exists_transversal h1 hc1
    obtain ⟨t, ht⟩ := exists_transversal h2 hc2
    exact ⟨s, t, disjoint_transversal.1 (by rwa [hs, ht]), Prod.ext hs.symm ht.symm⟩
  · rintro ⟨s, t, h, rfl⟩
    exact ⟨transversal_mem_faces s, transversal_mem_faces t, disjoint_transversal.2 h,
      card_transversal s, card_transversal t⟩

/-- The pairs of disjoint `n`-faces of the join of `n + 1` triples form a mod 2 cycle: in the triple
that an `(n-1)`-face does not meet, two points are not in a given `n`-face. -/
theorem isPairCycle_threeJoin (n : ℕ) :
    IsPairCycle (threeJoin n) n (facePairs (threeJoin n) n) := by
  classical
  refine isPairCycle_facePairs fun p hp w hw => ?_
  obtain ⟨s, t, hst, rfl⟩ := mem_facePairs_threeJoin.1 hp
  dsimp only at hw ⊢
  obtain ⟨i, -, rfl⟩ := mem_image.1 hw
  have hins : ∀ j, insert (tripleVertex n i j) ((transversal t).erase (tripleVertex n i (t i))) =
      transversal (Function.update t i j) := fun j => by
    ext v
    obtain ⟨i', j', rfl⟩ := exists_tripleVertex v
    rw [mem_insert, mem_erase, tripleVertex_mem_transversal, tripleVertex_mem_transversal, Ne,
      tripleVertex_inj, tripleVertex_inj]
    by_cases hi : i' = i
    · subst hi
      rw [Function.update_self]
      constructor
      · rintro (⟨-, rfl⟩ | ⟨h1, h2⟩)
        · rfl
        · exact absurd ⟨rfl, h2.symm⟩ h1
      · exact fun h => Or.inl ⟨rfl, h.symm⟩
    · rw [Function.update_of_ne hi]
      simp [hi]
  refine ⟨((univ : Finset (Fin 3)).erase (s i)).image (tripleVertex n i), ?_, fun v => ?_⟩
  · rw [card_image_of_injective _ fun j j' h => (tripleVertex_inj.1 h).2,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    exact ⟨1, rfl⟩
  · constructor
    · intro hv
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
      have hj := (mem_erase.1 hj).1
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := mem_erase.1 h
        exact h1 (by rw [tripleVertex_mem_transversal.1 h2])
      · rw [hins]
        refine mem_facePairs_threeJoin.2 ⟨s, _, fun i' => ?_, rfl⟩
        by_cases hi : i' = i
        · subst hi
          rw [Function.update_self]
          exact hj.symm
        · rw [Function.update_of_ne hi]
          exact hst i'
    · rintro ⟨hv, hmem⟩
      obtain ⟨s', t', hst', h⟩ := mem_facePairs_threeJoin.1 hmem
      obtain ⟨hs, ht⟩ := Prod.ext_iff.1 h
      obtain rfl := transversal_injective hs
      dsimp only at ht
      -- the new vertex is the vertex of `t'` in the `i`-th triple
      have hvt : tripleVertex n i (t' i) = v := by
        have h1 : tripleVertex n i (t' i) ∈
            insert v ((transversal t).erase (tripleVertex n i (t i))) :=
          ht ▸ tripleVertex_mem_transversal.2 rfl
        refine (mem_insert.1 h1).resolve_right fun h2 => ?_
        obtain ⟨h3, h4⟩ := mem_erase.1 h2
        exact h3 (by rw [tripleVertex_mem_transversal.1 h4])
      rw [← hvt]
      exact mem_image_of_mem _ (mem_erase.2 ⟨(hst' i).symm, mem_univ _⟩)

theorem tripleVertex_lt {i i' : Fin (n + 1)} {j j' : Fin 3} :
    tripleVertex n i j < tripleVertex n i' j' ↔ i < i' ∨ i = i' ∧ j < j' := by
  have h1 := j.isLt
  have h2 := j'.isLt
  simp only [tripleVertex, Fin.lt_def, Fin.ext_iff]
  omega

/-- Two disjoint transversals, the first of which contains the first of all their vertices, are
interlaced if and only if the first one comes first in every triple. -/
theorem minV_lt_and_interlaced_iff {s t : Fin (n + 1) → Fin 3} (hst : ∀ i, s i ≠ t i) :
    minV (transversal s) < minV (transversal t) ∧ Interlaced (transversal s) (transversal t) ↔
      ∀ i, s i < t i := by
  have hd := disjoint_transversal.2 hst
  have hne : ∀ u : Fin (n + 1) → Fin 3, (transversal u).Nonempty := fun u =>
    ⟨_, tripleVertex_mem_transversal.2 (rfl : u 0 = u 0)⟩
  have hs : ∀ i, tripleVertex n i (s i) ∈ transversal s := fun i =>
    tripleVertex_mem_transversal.2 rfl
  have ht : ∀ i, tripleVertex n i (t i) ∈ transversal t := fun i =>
    tripleVertex_mem_transversal.2 rfl
  have hU : ∀ {v}, v ∈ transversal s ∪ transversal t →
      ∃ i, v = tripleVertex n i (s i) ∨ v = tripleVertex n i (t i) := fun {v} hv => by
    rcases mem_union.1 hv with h | h
    · obtain ⟨i, -, rfl⟩ := mem_image.1 h
      exact ⟨i, Or.inl rfl⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 h
      exact ⟨i, Or.inr rfl⟩
  have hmin : ∀ (u : Fin (n + 1) → Fin 3) (i j), minV (transversal u) = tripleVertex n i j →
      i = 0 ∧ j = u 0 := fun u i j h => by
    have h1 : minV (transversal u) ≤ tripleVertex n 0 (u 0) :=
      minV_le (tripleVertex_mem_transversal.2 rfl)
    have h2 := tripleVertex_mem_transversal.1 (h ▸ minV_mem (hne u))
    rw [h, ← not_lt, tripleVertex_lt, not_or] at h1
    have hi : i = 0 := le_antisymm (not_lt.1 h1.1) (Fin.zero_le i)
    subst hi
    exact ⟨rfl, h2.symm⟩
  have hmin' : ∀ u : Fin (n + 1) → Fin 3, minV (transversal u) = tripleVertex n 0 (u 0) :=
    fun u => by
      obtain ⟨i, j, h⟩ := exists_tripleVertex (minV (transversal u))
      obtain ⟨rfl, rfl⟩ := hmin u i j h.symm
      exact h.symm
  constructor
  · rintro ⟨hlt, hI⟩ i
    induction i using Fin.induction with
    | zero =>
      rw [hmin', hmin', tripleVertex_lt] at hlt
      exact (hlt.resolve_left (lt_irrefl _)).2
    | succ i ih =>
      by_contra hle
      have hts : t i.succ < s i.succ := lt_of_le_of_ne (not_lt.1 hle) (hst i.succ).symm
      -- the last vertex in the triple `i` and the first one in the triple `i + 1` are in `t`
      have h := hI _ (mem_union_right _ (ht i.castSucc)) _ (mem_union_right _ (ht i.succ))
        (tripleVertex_lt.2 (Or.inl (Fin.castSucc_lt_succ (i := i)))) fun w hw hw' => by
          have hgap : ∀ k : Fin (n + 1), i.castSucc < k → k < i.succ → False := fun k h1 h2 => by
            rw [Fin.lt_def] at h1 h2
            simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
            omega
          obtain ⟨k, rfl | rfl⟩ := hU hw
          · rcases tripleVertex_lt.1 hw'.1 with h1 | ⟨rfl, h1⟩
            · rcases tripleVertex_lt.1 hw'.2 with h2 | ⟨rfl, h2⟩
              · exact hgap k h1 h2
              · exact absurd h2 hts.not_gt
            · exact absurd h1 ih.not_gt
          · rcases tripleVertex_lt.1 hw'.1 with h1 | ⟨rfl, h1⟩
            · rcases tripleVertex_lt.1 hw'.2 with h2 | ⟨rfl, h2⟩
              · exact hgap k h1 h2
              · exact lt_irrefl _ h2
            · exact lt_irrefl _ h1
      exact disjoint_right.1 hd (ht i.castSucc) (h.2 (disjoint_right.1 hd (ht i.succ)))
  · intro h
    refine ⟨by rw [hmin', hmin', tripleVertex_lt]; exact Or.inr ⟨rfl, h 0⟩, ?_⟩
    intro u hu v hv huv hb
    obtain ⟨i, rfl | rfl⟩ := hU hu
    · refine iff_of_true (hs i) fun hv' => ?_
      obtain ⟨k, -, rfl⟩ := mem_image.1 hv'
      have hik : i < k := (tripleVertex_lt.1 huv).resolve_right fun h' => by
        obtain ⟨rfl, h'⟩ := h'
        exact lt_irrefl _ h'
      exact hb _ (mem_union_right _ (ht i)) ⟨tripleVertex_lt.2 (Or.inr ⟨rfl, h i⟩),
        tripleVertex_lt.2 (Or.inl hik)⟩
    · refine iff_of_false (disjoint_right.1 hd (ht i)) (not_not.2 ?_)
      by_contra hv'
      obtain ⟨k, -, rfl⟩ := mem_image.1 ((mem_union.1 hv).resolve_left hv')
      have hik : i < k := (tripleVertex_lt.1 huv).resolve_right fun h' => by
        obtain ⟨rfl, h'⟩ := h'
        exact lt_irrefl _ h'
      exact hb _ (mem_union_left _ (hs k)) ⟨tripleVertex_lt.2 (Or.inl hik),
        tripleVertex_lt.2 (Or.inr ⟨rfl, h k⟩)⟩

/-- The moment curve map of the join of `n + 1` triples to `ℝ^{2n}` has `3^{n+1}` intersections. -/
theorem intersectionNumber_threeJoin (n : ℕ) :
    intersectionNumber (facePairs (threeJoin n) n) (momentMap (3 * n + 2) (2 * n)) =
      3 ^ (n + 1) := by
  classical
  rw [intersectionNumber_momentMap (isPairCycle_threeJoin n)]
  let T : Finset (Fin 3 × Fin 3) := {q | q.1 < q.2}
  have hT : #T = 3 := by decide
  have hc : #(Fintype.piFinset fun _ : Fin (n + 1) => T) = 3 ^ (n + 1) := by
    rw [Fintype.card_piFinset_const, hT]
  rw [← hc]
  symm
  refine card_bij (fun q _ => (transversal fun i => (q i).1, transversal fun i => (q i).2))
    (fun q hq => ?_) (fun q _ q' _ h => ?_) fun p hp => ?_
  · have hq' : ∀ i, (q i).1 < (q i).2 := fun i =>
      (mem_filter.1 (Fintype.mem_piFinset.1 hq i)).2
    have h := (minV_lt_and_interlaced_iff fun i => (hq' i).ne).2 hq'
    exact mem_filter.2 ⟨mem_filter.2
      ⟨mem_facePairs_threeJoin.2 ⟨_, _, fun i => (hq' i).ne, rfl⟩, h.1⟩, h.2⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    funext i
    exact Prod.ext (congrFun (transversal_injective h1) i) (congrFun (transversal_injective h2) i)
  · obtain ⟨hp, hI⟩ := mem_filter.1 hp
    obtain ⟨hp, hm⟩ := mem_filter.1 hp
    obtain ⟨s, t, hst, rfl⟩ := mem_facePairs_threeJoin.1 hp
    have h := (minV_lt_and_interlaced_iff hst).1 ⟨hm, hI⟩
    exact ⟨fun i => (s i, t i), Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, h i⟩, rfl⟩

/-- **Van Kampen's parity theorem for the join of three-point sets.** Every map of the join of
`n + 1` copies of three points to `ℝ^{2n}` in general position has an odd number of intersections of
the images of disjoint `n`-faces, counted over the unordered pairs of faces. -/
theorem odd_intersectionNumber_threeJoin (hn : 1 ≤ n)
    {f : (Fin (3 * n + 2 + 1) → ℝ) → Fin (2 * n) → ℝ} (hf : IsGP (threeJoin n) ![n, n] f) :
    Odd (intersectionNumber (facePairs (threeJoin n) n) f) := by
  rw [Nat.odd_iff, intersectionNumber_mod_two_eq hn (isPairCycle_threeJoin n) hf
    (isGP_momentMap _ _ _), intersectionNumber_threeJoin, ← Nat.odd_iff]
  exact Odd.pow (by decide)

/-- The mod 2 van Kampen obstruction of the join of `n + 1` copies of three points is not zero. -/
theorem vanKampenClassModTwo_threeJoin_ne_zero (hn : 1 ≤ n) :
    vanKampenClassModTwo (threeJoin n) n ≠ 0 :=
  vanKampenClassModTwo_ne_zero hn (isPairCycle_threeJoin n) (isGP_momentMap _ _ _)
    (odd_intersectionNumber_threeJoin hn (isGP_momentMap _ _ _))

/-- The van Kampen obstruction of the join of `n + 1` copies of three points is not zero. -/
theorem vanKampenClass_threeJoin_ne_zero (hn : 1 ≤ n) : vanKampenClass (threeJoin n) n ≠ 0 :=
  vanKampenClass_ne_zero_of_modTwo (vanKampenClassModTwo_threeJoin_ne_zero hn)

/-- **The join of `n + 1` copies of three points does not embed in `ℝ^{2n}`** (van Kampen 1932,
Flores 1933). For `n = 1` this is the nonplanarity of `K_{3,3}`. -/
theorem not_injective_threeJoin (hn : 1 ≤ n)
    (e : C((threeJoin n).space, EuclideanSpace ℝ (Fin (2 * n)))) : ¬ Function.Injective e :=
  not_injective_of_vanKampenClass_ne_zero hn (vanKampenClass_threeJoin_ne_zero hn) e

end ThreeJoin

end TopComb.VanKampen

end
