module

public import Mathlib.LinearAlgebra.Lagrange
public import TopComb.WeakSaturation.Basic

/-!
# Weak saturation numbers for complete multipartite hypergraphs with one large part

Let `K_m`, for a vector `m = (m_1, …, m_{d+1})`, be the complete `(d + 1)`-partite hypergraph with
parts of sizes `m_i` (`TopComb.WeakSaturation.completeMultipartite`): its edges are the sets with
exactly one vertex in every part. If all but one of the `m_i` are equal to `1`, then the copies of
`K_m` are the *stars*: the hypergraphs with the edges `L ∪ {x}`, for the elements `x` of a set `X`
and a set `L` with `d` elements that is disjoint from `X`.

* `TopComb.WeakSaturation.weakSaturationNumber_complete`: in the complete `(d + 1)`-uniform
  hypergraph on `n` vertices the weak saturation number of `K_{(1, …, 1, n - d - r + 1)}` is
  `C(n - r, d + 1)`, for `d + r ≤ n`.
* `TopComb.WeakSaturation.weakSaturationNumber_multipartite`: in the complete `(d + 1)`-partite
  hypergraph with parts of sizes `n_i` the directed weak saturation number of the family of the
  hypergraphs `K_{m_i}`, where `m_i` has the entry `n_i - r_i + 1` at the position `i` and all other
  entries `1`, is `∏ (n_i - r_i)`, for `r_i ≤ n_i`.

For the lower bounds an edge `e` corresponds to the function `(q_i) ↦ ∏ v ∈ e, q_i(t_v)` of
polynomials `q_i` of bounded degree, one for every color `i`, where `i` is the color of `v` and the
`t_v` are different rational numbers.

## References

* O. Pikhurko, *Weakly saturated hypergraphs and exterior algebra*, Combin. Probab. Comput. 10
  (2001), 435–451.
* J. Balogh, B. Bollobás, R. Morris, O. Riordan, *Linear algebra and bootstrap percolation*, J.
  Combin. Theory Ser. A 119 (2012), 1328–1335.
* D. Chakraborti, M. Cho, J. Kim, M. Kim, *Colorful fractional Helly theorem via weak saturation*,
  arXiv:2408.15093.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TopComb.WeakSaturation

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-! ### Complete multipartite hypergraphs and stars -/

/-- The **complete multipartite hypergraph** with parts of sizes `m i`: the edges are the sets with
exactly one vertex in every part. -/
def completeMultipartite (m : ι → ℕ) : Finset (Finset (Σ i, Fin (m i))) :=
  (univ : Finset (∀ i, Fin (m i))).image fun f => univ.image fun i => ⟨i, f i⟩

/-- The star with the core `L` and the set `X` of leaves. -/
def star (L X : Finset α) : Finset (Finset α) := X.image fun x => insert x L

/-- The sizes of the parts of the hypergraph `K_{(1, …, q, …, 1)}`, with `q` at the position `i`. -/
abbrev starSizes (i : ι) (q : ℕ) : ι → ℕ := Function.update (fun _ => 1) i q

/-- A star is a copy of the complete multipartite hypergraph with one part of size `q` and all other
parts of size `1`. The vertex of the part `j` is `l j`. -/
theorem exists_embedding_map_eq_star {i : ι} {l : ι → α} {X : Finset α}
    (hl : ∀ j k, j ≠ i → k ≠ i → l j = l k → j = k) (hX : ∀ j ≠ i, l j ∉ X) :
    ∃ φ : (Σ j, Fin (starSizes i #X j)) ↪ α, (∀ b, b.1 ≠ i → φ b = l b.1) ∧
      (∀ b, b.1 = i → φ b ∈ X) ∧ (completeMultipartite (starSizes i #X)).map
        (mapEmbedding φ).toEmbedding = star ((univ.erase i).image l) X := by
  have hsize : starSizes i #X i = #X := by simp [starSizes]
  let g : Fin (starSizes i #X i) ≃ X := (finCongr hsize).trans X.equivFin.symm
  let φ : (Σ j, Fin (starSizes i #X j)) → α := fun b =>
    if h : b.1 = i then
      (g ⟨b.2, lt_of_lt_of_eq b.2.2 (congrArg (starSizes i #X) h)⟩).1 else l b.1
  have h1 : ∀ b, b.1 ≠ i → φ b = l b.1 := fun b hb => by simp [φ, hb]
  have h2 : ∀ x, φ ⟨i, x⟩ = g x := fun x => by simp [φ]
  have h3 : ∀ b, b.1 = i → φ b ∈ X := by
    rintro ⟨j, x⟩ hj
    obtain rfl : j = i := hj
    rw [h2]
    exact (g x).2
  have hinj : Function.Injective φ := by
    rintro ⟨j, x⟩ ⟨k, y⟩ h
    by_cases hj : j = i <;> by_cases hk : k = i
    · subst hj
      obtain rfl : k = j := hk
      rw [h2, h2] at h
      rw [g.injective (Subtype.ext h)]
    · exact absurd (h ▸ h3 ⟨j, x⟩ hj) (h1 ⟨k, y⟩ hk ▸ hX k hk)
    · exact absurd (h ▸ h3 ⟨k, y⟩ hk) (h1 ⟨j, x⟩ hj ▸ hX j hj)
    · rw [h1 _ hj, h1 _ hk] at h
      obtain rfl := hl j k hj hk h
      have : Subsingleton (Fin (starSizes i #X j)) := by
        rw [show starSizes i #X j = 1 by simp [starSizes, hj]]
        infer_instance
      rw [Subsingleton.elim x y]
  refine ⟨⟨φ, hinj⟩, h1, h3, ?_⟩
  have h4 : ∀ f : ∀ j, Fin (starSizes i #X j), (univ.image fun j => (⟨j, f j⟩ : Σ j, Fin _)).map
      ⟨φ, hinj⟩ = insert (g (f i)).1 ((univ.erase i).image l) := by
    intro f
    rw [map_eq_image, image_image, ← insert_erase (mem_univ i), image_insert]
    congr 1
    · exact h2 _
    · rw [erase_insert (notMem_erase i univ)]
      exact image_congr fun j hj => h1 _ (mem_erase.1 (mem_coe.1 hj)).1
  ext e
  simp only [completeMultipartite, star, mem_map, mem_image, mem_univ, true_and,
    exists_exists_eq_and, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, h4]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨_, (g (f i)).2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have h5 : ∀ j, 0 < starSizes i #X j := fun j => by
      by_cases hj : j = i
      · rw [hj, hsize]
        exact card_pos.2 ⟨x, hx⟩
      · simp [starSizes, hj]
    refine ⟨Function.update (fun j => ⟨0, h5 j⟩) i (g.symm ⟨x, hx⟩), ?_⟩
    simp

/-- Every copy of the complete multipartite hypergraph with one part of size `q` and all other parts
of size `1` is a star. -/
theorem exists_map_eq_star {i : ι} {q : ℕ} (φ : (Σ j, Fin (starSizes i q j)) ↪ α) :
    ∃ L X : Finset α, #X = q ∧ (∀ v ∈ L, ∃ b, b.1 ≠ i ∧ v = φ b) ∧
      (∀ x ∈ X, ∃ b, b.1 = i ∧ x = φ b) ∧ (completeMultipartite (starSizes i q)).map
        (mapEmbedding φ).toEmbedding = star L X := by
  have hsize : starSizes i q i = q := by simp [starSizes]
  have h1 : ∀ j ≠ i, starSizes i q j = 1 := fun j hj => by simp [starSizes, hj]
  refine ⟨({b | b.1 ≠ i} : Finset (Σ j, Fin (starSizes i q j))).map φ,
    (univ : Finset (Fin (starSizes i q i))).image fun x => φ ⟨i, x⟩, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ fun x y h => by simpa using φ.injective h, card_univ,
      Fintype.card_fin, hsize]
  · intro v hv
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hv
    exact ⟨b, (mem_filter.1 hb).2, rfl⟩
  · intro v hv
    obtain ⟨x, -, rfl⟩ := mem_image.1 hv
    exact ⟨_, rfl, rfl⟩
  · have h4 : ∀ f : ∀ j, Fin (starSizes i q j),
        (univ.image fun j => (⟨j, f j⟩ : Σ j, Fin _)).map φ =
          insert (φ ⟨i, f i⟩) (({b | b.1 ≠ i} : Finset (Σ j, Fin (starSizes i q j))).map φ) := by
      intro f
      ext v
      simp only [mem_map, mem_image, mem_univ, true_and, exists_exists_eq_and, mem_insert,
        mem_filter]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j = i
        · exact .inl (by rw [hj])
        · exact .inr ⟨_, hj, rfl⟩
      · rintro (rfl | ⟨⟨j, x⟩, hj, rfl⟩)
        · exact ⟨i, rfl⟩
        · have : Subsingleton (Fin (starSizes i q j)) := by
            rw [h1 j hj]
            infer_instance
          exact ⟨j, by rw [Subsingleton.elim x (f j)]⟩
    ext e
    simp only [completeMultipartite, star, mem_map, mem_image, mem_univ, true_and,
      exists_exists_eq_and, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, h4]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      have h5 : ∀ j, 0 < starSizes i q j := fun j => by
        by_cases hj : j = i
        · rw [hj]
          exact x.pos
        · rw [h1 j hj]
          exact Nat.one_pos
      exact ⟨Function.update (fun j => ⟨0, h5 j⟩) i x, by simp⟩

/-- A star with a core of `|ι| - 1` vertices is a copy of the hypergraph with one large part. -/
theorem star_mem_copies (i : ι) {L X : Finset α} (hL : #L + 1 = Fintype.card ι)
    (hX : X.Nonempty) (hLX : Disjoint L X) :
    star L X ∈ copies (completeMultipartite (starSizes i #X)) := by
  classical
  obtain ⟨x, hx⟩ := hX
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card L := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
    omega
  let g : {j // j ≠ i} ≃ L := Fintype.equivOfCardEq hcard
  let l : ι → α := fun j => if h : j ≠ i then (g ⟨j, h⟩).1 else x
  have hl : ∀ j (h : j ≠ i), l j = g ⟨j, h⟩ := fun j h => by simp [l, h]
  obtain ⟨φ, -, -, h⟩ := exists_embedding_map_eq_star (i := i) (l := l) (X := X)
    (fun j k hj hk h => by
      rw [hl j hj, hl k hk] at h
      exact congrArg Subtype.val (g.injective (Subtype.ext h)))
    (fun j hj => by
      rw [hl j hj]
      exact disjoint_left.1 hLX (g ⟨j, hj⟩).2)
  refine ⟨φ, ?_⟩
  rw [h]
  congr 1
  ext v
  rw [mem_image]
  constructor
  · intro hv
    refine ⟨g.symm ⟨v, hv⟩, mem_erase.2 ⟨(g.symm ⟨v, hv⟩).2, mem_univ _⟩, ?_⟩
    rw [hl _ (g.symm ⟨v, hv⟩).2]
    simp
  · rintro ⟨j, hj, rfl⟩
    rw [hl j (mem_erase.1 hj).1]
    exact (g _).2

/-- A star whose leaves have the color `i` and whose core has exactly one vertex of every other
color is a directed copy of the hypergraph with one large part. -/
theorem star_mem_directedCopies {c : α → ι} {i : ι} {L X : Finset α}
    (hL : ∀ j ≠ i, #{v ∈ L | c v = j} = 1) (hLi : ∀ v ∈ L, c v ≠ i) (hX : X.Nonempty)
    (hXi : ∀ x ∈ X, c x = i) :
    star L X ∈ directedCopies Sigma.fst c (completeMultipartite (starSizes i #X)) := by
  classical
  obtain ⟨x, hx⟩ := hX
  have h1 : ∀ j, ∃ v, j ≠ i → {u ∈ L | c u = j} = {v} := fun j => by
    by_cases hj : j = i
    · exact ⟨x, fun h => absurd hj h⟩
    · obtain ⟨v, hv⟩ := card_eq_one.1 (hL j hj)
      exact ⟨v, fun _ => hv⟩
  choose l hl using h1
  have h2 : ∀ j ≠ i, l j ∈ L ∧ c (l j) = j := fun j hj => by
    have := mem_singleton_self (l j)
    rwa [← hl j hj, mem_filter] at this
  obtain ⟨φ, h3, h4, h⟩ := exists_embedding_map_eq_star (i := i) (l := l) (X := X)
    (fun j k hj hk h => by rw [← (h2 j hj).2, h, (h2 k hk).2])
    (fun j hj h => hj (by rw [← (h2 j hj).2, hXi _ h]))
  refine ⟨φ, fun b => ?_, ?_⟩
  · by_cases hb : b.1 = i
    · rw [hXi _ (h4 b hb), hb]
    · rw [h3 b hb, (h2 _ hb).2]
  rw [h]
  congr 1
  ext v
  rw [mem_image]
  constructor
  · intro hv
    refine ⟨c v, mem_erase.2 ⟨hLi v hv, mem_univ _⟩, ?_⟩
    have h5 : v ∈ ({u ∈ L | c u = c v} : Finset α) := mem_filter.2 ⟨hv, rfl⟩
    rw [hl _ (hLi v hv)] at h5
    exact (mem_singleton.1 h5).symm
  · rintro ⟨j, hj, rfl⟩
    exact (h2 j (mem_erase.1 hj).1).1

/-! ### The lower bounds -/

/-- The value of the function of an edge `e` at a family of polynomials, one for every color. -/
def edgeFunction (c : α → ι) (t : α → ℚ) (N : ι → ℕ) (e : Finset α)
    (q : ∀ i, Polynomial.degreeLT ℚ (N i)) : ℚ :=
  ∏ v ∈ e, (q (c v)).1.eval (t v)

omit [Fintype ι] [DecidableEq ι] in
/-- If more than `N i` vertices have the color `i`, then the function of the edge `L ∪ {x}` for one
of these vertices `x` is a combination of the functions of the other edges `L ∪ {y}`. -/
theorem edgeFunction_mem_span {c : α → ι} {t : α → ℚ} (ht : Function.Injective t) {N : ι → ℕ}
    {i : ι} {L X : Finset α} (hLX : Disjoint L X) (hX : #X = N i + 1) (hXi : ∀ x ∈ X, c x = i)
    {e : Finset α} (he : e ∈ star L X) :
    edgeFunction c t N e ∈
      Submodule.span ℚ (edgeFunction c t N '' (star L X \ {e} : Finset (Finset α))) := by
  obtain ⟨x, hx, rfl⟩ := mem_image.1 he
  have h1 : ∀ y ∈ X, ∀ q, edgeFunction c t N (insert y L) q =
      (q i).1.eval (t y) * edgeFunction c t N L q := fun y hy q => by
    rw [edgeFunction, prod_insert fun h => disjoint_left.1 hLX h hy, hXi y hy]
    rfl
  have h2 : edgeFunction c t N (insert x L) = ∑ y ∈ X.erase x,
      (Lagrange.basis (X.erase x) t y).eval (t x) • edgeFunction c t N (insert y L) := by
    funext q
    have h3 : (q i).1 = Lagrange.interpolate (X.erase x) t fun y => (q i).1.eval (t y) := by
      refine Lagrange.eq_interpolate ht.injOn ?_
      rw [card_erase_of_mem hx, hX, Nat.add_sub_cancel]
      exact Polynomial.mem_degreeLT.1 (q i).2
    rw [h1 x hx, h3, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, sum_mul,
      Finset.sum_apply]
    refine sum_congr rfl fun y hy => ?_
    rw [Pi.smul_apply, h1 y (mem_of_mem_erase hy), Polynomial.eval_mul, Polynomial.eval_C,
      smul_eq_mul]
    ring
  rw [h2]
  refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, mem_coe.2 (mem_sdiff.2 ⟨mem_image_of_mem _ (mem_of_mem_erase hy), fun h => ?_⟩), rfl⟩)
  have h4 : y ∈ insert x L := mem_singleton.1 h ▸ mem_insert_self y L
  rcases mem_insert.1 h4 with h4 | h4
  · exact (mem_erase.1 hy).1 h4
  · exact disjoint_left.1 hLX h4 (mem_of_mem_erase hy)

omit [Fintype ι] in
/-- Let `E` be a set of edges with the same number of vertices, contained in a set `B`, such that
`B ∖ e` has fewer than `N i` vertices of color `i`, for all `i` and all `e ∈ E`. Then the functions
of the edges in `E` are linearly independent. -/
theorem card_le_finrank_span {c : α → ι} {t : α → ℚ} (ht : Function.Injective t) {N : ι → ℕ}
    {B : Finset α} {n : ℕ} {E G : Finset (Finset α)} (hE : ∀ e ∈ E, e ⊆ B ∧ #e = n)
    (hN : ∀ e ∈ E, ∀ i, #{v ∈ B \ e | c v = i} < N i) (hEG : E ⊆ G) :
    #E ≤ finrank ℚ (Submodule.span ℚ (edgeFunction c t N '' G)) := by
  have hli : LinearIndependent ℚ fun e : E => edgeFunction c t N e := by
    rw [Fintype.linearIndependent_iff]
    intro a ha e
    let q : ∀ i, Polynomial.degreeLT ℚ (N i) := fun i =>
      ⟨∏ u ∈ B \ e.1 with c u = i, (Polynomial.X - Polynomial.C (t u)), by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_prod]
        simpa using hN e e.2 i⟩
    have hq : ∀ v, (q (c v)).1.eval (t v) = 0 ↔ v ∈ B \ e.1 := by
      intro v
      simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        prod_eq_zero_iff, sub_eq_zero]
      exact ⟨fun ⟨u, hu, h⟩ => ht h ▸ (mem_filter.1 hu).1, fun h => ⟨v, mem_filter.2 ⟨h, rfl⟩, rfl⟩⟩
    have h1 : ∀ f : E, edgeFunction c t N f q = 0 ↔ f ≠ e := by
      intro f
      rw [edgeFunction, prod_eq_zero_iff]
      simp only [hq]
      constructor
      · rintro ⟨v, hv, hv'⟩ rfl
        exact (mem_sdiff.1 hv').2 hv
      · intro hfe
        by_contra h
        push Not at h
        refine hfe (Subtype.ext (eq_of_subset_of_card_le (fun v hv => ?_) ?_))
        · by_contra hve
          exact h v hv (mem_sdiff.2 ⟨(hE f f.2).1 hv, hve⟩)
        · rw [(hE f f.2).2, (hE e e.2).2]
    have h2 := congrFun ha q
    rw [Finset.sum_apply, sum_eq_single e] at h2
    · rcases mul_eq_zero.1 h2 with h2 | h2
      · exact h2
      · exact absurd ((h1 e).1 h2) (fun h => h rfl)
    · intro f _ hf
      rw [Pi.smul_apply, (h1 f).2 hf, smul_zero]
    · exact fun h => absurd (mem_univ e) h
  have : FiniteDimensional ℚ (Submodule.span ℚ (edgeFunction c t N '' G)) :=
    FiniteDimensional.span_of_finite ℚ (G.finite_toSet.image _)
  calc #E = finrank ℚ (Submodule.span ℚ (Set.range fun e : E => edgeFunction c t N e)) := by
        rw [finrank_span_eq_card hli, Fintype.card_coe]
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (by
        rintro _ ⟨e, rfl⟩
        exact ⟨e, hEG e.2, rfl⟩))

/-! ### The weak saturation numbers -/

/-- The edges of `G` inside a set `B` form a weakly saturated hypergraph if every edge `e` of `G`
that is not contained in `B` has a vertex `u` outside `B` such that a set of edges from `𝒞` contains
`e` and has otherwise only edges `(e ∖ {u}) ∪ {x}` of `G` with `x ∈ B`. -/
theorem isWeaklySaturated_filter_subset {𝒞 : Set (Finset (Finset α))} {G : Finset (Finset α)}
    (B : Finset α) (h : ∀ e ∈ G, ¬ e ⊆ B → ∃ u ∈ e, u ∉ B ∧ ∃ C ∈ 𝒞, e ∈ C ∧ ∀ f ∈ C, f ≠ e →
      f ∈ G ∧ ∃ x ∈ B, f = insert x (e.erase u)) :
    IsWeaklySaturated 𝒞 G {e ∈ G | e ⊆ B} := by
  refine isWeaklySaturated_iff.2 ⟨filter_subset _ G, fun A hBA hAG => ?_⟩
  obtain ⟨e, he, hmin⟩ := exists_min_image (G \ A) (fun e => #(e \ B))
    (sdiff_nonempty.2 fun h => hAG.2 h)
  obtain ⟨heG, heA⟩ := mem_sdiff.1 he
  obtain ⟨u, hu, huB, C, hC, heC, hCG⟩ := h e heG fun h => heA (hBA (mem_filter.2 ⟨heG, h⟩))
  refine ⟨e, heG, heA, C, hC, heC, fun f hf => ?_⟩
  by_cases hfe : f = e
  · exact mem_insert.2 (.inl hfe)
  refine mem_insert_of_mem ?_
  obtain ⟨hfG, x, hx, rfl⟩ := hCG f hf hfe
  by_contra hfA
  refine absurd (hmin _ (mem_sdiff.2 ⟨hfG, hfA⟩)) (not_le.2 (card_lt_card ⟨fun v hv => ?_, ?_⟩))
  · obtain ⟨hv, hvB⟩ := mem_sdiff.1 hv
    rcases mem_insert.1 hv with rfl | hv
    · exact absurd hx hvB
    · exact mem_sdiff.2 ⟨mem_of_mem_erase hv, hvB⟩
  · intro h
    rcases mem_insert.1 (mem_sdiff.1 (h (mem_sdiff.2 ⟨hu, huB⟩))).1 with rfl | h
    · exact huB hx
    · exact notMem_erase u e h

/-- **The weak saturation number of `K_{(1, …, 1, n - d - r + 1)}` in the complete
`(d + 1)`-uniform hypergraph on `n` vertices is `C(n - r, d + 1)`**, for `d + r ≤ n` (D.
Chakraborti, M. Cho, J. Kim, M. Kim, *Colorful fractional Helly theorem via weak saturation*,
arXiv:2408.15093, Proposition 1.6 (1); see O. Pikhurko, *Weakly saturated hypergraphs and exterior
algebra* (2001), Theorem 1.1). -/
theorem weakSaturationNumber_complete [Fintype α] {d r : ℕ} (h : d + r ≤ Fintype.card α) :
    weakSaturationNumber (copies (completeMultipartite
      (starSizes (Fin.last d) (Fintype.card α - d - r + 1))))
      (powersetCard (d + 1) (univ : Finset α)) = (Fintype.card α - r).choose (d + 1) := by
  set N := Fintype.card α - d - r with hN
  obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := Fintype.card α - r)
    (by rw [card_univ]; omega)
  have hBE : ({e ∈ powersetCard (d + 1) (univ : Finset α) | e ⊆ B} : Finset (Finset α)) =
      powersetCard (d + 1) B := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    exact and_comm
  refine le_antisymm ?_ (le_weakSaturationNumber fun H hH => ?_)
  · rw [← hB, ← card_powersetCard, ← hBE]
    refine IsWeaklySaturated.weakSaturationNumber_le (isWeaklySaturated_filter_subset B ?_)
    intro e he heB
    obtain ⟨u, hu, huB⟩ := not_subset.1 heB
    have hed := (mem_powersetCard.1 he).2
    have h1 : #(e.erase u) = d := by rw [card_erase_of_mem hu, hed, Nat.add_sub_cancel]
    obtain ⟨X, hXB, hX⟩ := exists_subset_card_eq (s := B \ e.erase u) (n := N) (by
      have := le_card_sdiff (e.erase u) B
      omega)
    have huX : u ∉ X := fun h => huB (mem_sdiff.1 (hXB h)).1
    have hX' : #(insert u X) = N + 1 := by rw [card_insert_of_notMem huX, hX]
    refine ⟨u, hu, huB, star (e.erase u) (insert u X), ?_, ?_, ?_⟩
    · rw [← hX']
      refine star_mem_copies _ (by rw [h1, Fintype.card_fin]) (insert_nonempty u X) ?_
      refine disjoint_insert_right.2 ⟨notMem_erase u e, ?_⟩
      exact disjoint_right.2 fun v hv => (mem_sdiff.1 (hXB hv)).2
    · exact mem_image.2 ⟨u, mem_insert_self u X, insert_erase hu⟩
    · intro f hf hfe
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hf
      rcases mem_insert.1 hx with rfl | hx
      · exact absurd (insert_erase hu) hfe
      · obtain ⟨hxB, hxe⟩ := mem_sdiff.1 (hXB hx)
        refine ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, x, hxB, rfl⟩
        rw [card_insert_of_notMem hxe, h1]
  · have ht : Function.Injective fun v : α => ((Fintype.equivFin α v : ℕ) : ℚ) := fun u v h =>
      (Fintype.equivFin α).injective (Fin.ext (Nat.cast_injective h))
    refine le_trans ?_ (hH.finrank_span_le_card (K := ℚ)
      (w := edgeFunction (fun _ => ()) (fun v => ((Fintype.equivFin α v : ℕ) : ℚ)) fun _ => N) ?_)
    · rw [← hB, ← card_powersetCard]
      refine card_le_finrank_span ht (B := B) (n := d + 1)
        (fun e he => mem_powersetCard.1 he) (fun e he i => ?_)
        (powersetCard_mono (subset_univ B))
      refine (card_filter_le _ _).trans_lt ?_
      obtain ⟨h1, h2⟩ := mem_powersetCard.1 he
      have := card_le_card h1
      rw [card_sdiff_of_subset h1]
      omega
    · rintro A ⟨φ, rfl⟩ - e he
      obtain ⟨L, X, hX, hL, hX', hA⟩ := exists_map_eq_star φ
      rw [hA] at he ⊢
      refine edgeFunction_mem_span ht (i := ()) ?_ hX (fun _ _ => rfl) he
      refine disjoint_left.2 fun v hv hv' => ?_
      obtain ⟨b, hb, rfl⟩ := hL v hv
      obtain ⟨b', hb', h⟩ := hX' _ hv'
      exact hb (φ.injective h ▸ hb')

/-- The *rainbow* sets: the edges of the complete multipartite hypergraph on the color classes of
`c`, which are the sets with exactly one vertex of every color. -/
def rainbowSets [Fintype α] (c : α → ι) : Finset (Finset α) := {e | ∀ i, #{v ∈ e | c v = i} = 1}

/-- The number of the rainbow sets inside a set `B` is the product of the numbers of the vertices of
the colors in `B`. -/
theorem card_filter_rainbowSets [Fintype α] (c : α → ι) (B : Finset α) :
    #{e ∈ rainbowSets c | e ⊆ B} = ∏ i, #{v ∈ B | c v = i} := by
  rw [← Fintype.card_piFinset]
  symm
  refine card_bij (fun f _ => univ.image f) (fun f hf => ?_) (fun f hf g hg h => ?_) fun e he => ?_
  · have h1 : ∀ i, f i ∈ B ∧ c (f i) = i := fun i => mem_filter.1 (Fintype.mem_piFinset.1 hf i)
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, fun v hv => ?_⟩
    · refine card_eq_one.2 ⟨f i, ?_⟩
      ext v
      simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨j, rfl⟩, h⟩
        rw [(h1 j).2] at h
        rw [h]
      · rintro rfl
        exact ⟨⟨i, rfl⟩, (h1 i).2⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      exact (h1 i).1
  · have h1 : ∀ i, c (f i) = i := fun i => (mem_filter.1 (Fintype.mem_piFinset.1 hf i)).2
    have h2 : ∀ i, c (g i) = i := fun i => (mem_filter.1 (Fintype.mem_piFinset.1 hg i)).2
    funext i
    obtain ⟨j, -, hj⟩ := mem_image.1 (h ▸ mem_image_of_mem f (mem_univ i))
    have h3 : j = i := by rw [← h2 j, hj, h1 i]
    rw [← hj, h3]
  · obtain ⟨he, heB⟩ := mem_filter.1 he
    have h1 := fun i => card_eq_one.1 ((mem_filter.1 he).2 i)
    choose f hf using h1
    have h2 : ∀ i, f i ∈ e ∧ c (f i) = i := fun i => by
      have := mem_singleton_self (f i)
      rwa [← hf i, mem_filter] at this
    refine ⟨f, Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨heB (h2 i).1, (h2 i).2⟩, ?_⟩
    ext v
    rw [mem_image]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact (h2 i).1
    · intro hv
      have h3 : v ∈ ({u ∈ e | c u = c v} : Finset α) := mem_filter.2 ⟨hv, rfl⟩
      rw [hf] at h3
      exact ⟨c v, mem_univ _, (mem_singleton.1 h3).symm⟩

omit [DecidableEq α] in
theorem card_of_mem_rainbowSets [Fintype α] {c : α → ι} {e : Finset α} (he : e ∈ rainbowSets c) :
    #e = Fintype.card ι := by
  rw [card_eq_sum_card_fiberwise (f := c) (t := univ) fun v _ => mem_univ (c v)]
  simp [(mem_filter.1 he).2]

/-- The rainbow sets of the vertices of `K_m`, colored by the parts, are the edges of `K_m`. -/
theorem rainbowSets_sigma_fst (m : ι → ℕ) :
    rainbowSets (Sigma.fst : (Σ i, Fin (m i)) → ι) = completeMultipartite m := by
  ext e
  constructor
  · intro he
    have h1 := fun i => card_eq_one.1 ((mem_filter.1 he).2 i)
    choose f hf using h1
    have h2 : ∀ i, f i ∈ e ∧ (f i).1 = i := fun i => by
      have := mem_singleton_self (f i)
      rwa [← hf i, mem_filter] at this
    have h3 : ∀ i, ∃ x : Fin (m i), f i = ⟨i, x⟩ := fun i =>
      ⟨(h2 i).2 ▸ (f i).2, by
        obtain ⟨h4, h5⟩ := h2 i
        generalize f i = b at h4 h5
        subst h5
        rfl⟩
    choose g hg using h3
    refine mem_image.2 ⟨g, mem_univ _, ?_⟩
    ext b
    simp only [mem_image, mem_univ, true_and, ← hg]
    constructor
    · rintro ⟨i, rfl⟩
      exact (h2 i).1
    · intro hb
      have h3 : b ∈ ({u ∈ e | u.1 = b.1} : Finset _) := mem_filter.2 ⟨hb, rfl⟩
      rw [hf] at h3
      exact ⟨b.1, (mem_singleton.1 h3).symm⟩
  · intro he
    obtain ⟨f, -, rfl⟩ := mem_image.1 he
    refine mem_filter.2 ⟨mem_univ _, fun i => card_eq_one.2 ⟨⟨i, f i⟩, ?_⟩⟩
    ext b
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, rfl⟩
      rfl
    · rintro rfl
      exact ⟨⟨i, rfl⟩, rfl⟩

/-- Exchange of a vertex of a rainbow set for a vertex of the same color. -/
theorem insert_erase_mem_rainbowSets [Fintype α] {c : α → ι} {e : Finset α}
    (he : e ∈ rainbowSets c) {u x : α} (hu : u ∈ e) (hx : c x = c u) :
    x ∉ e.erase u ∧ insert x (e.erase u) ∈ rainbowSets c := by
  have h1 : ∀ v ∈ e.erase u, c v ≠ c u := fun v hv h => by
    obtain ⟨a, ha⟩ := card_eq_one.1 ((mem_filter.1 he).2 (c u))
    have h2 : v ∈ ({a} : Finset α) := ha ▸ mem_filter.2 ⟨mem_of_mem_erase hv, h⟩
    have h3 : u ∈ ({a} : Finset α) := ha ▸ mem_filter.2 ⟨hu, rfl⟩
    exact (mem_erase.1 hv).1 ((mem_singleton.1 h2).trans (mem_singleton.1 h3).symm)
  have h2 : x ∉ e.erase u := fun h => h1 x h hx
  refine ⟨h2, mem_filter.2 ⟨mem_univ _, fun i => ?_⟩⟩
  rw [← (mem_filter.1 he).2 i]
  nth_rw 2 [← insert_erase hu]
  rw [filter_insert, filter_insert, hx]
  split_ifs with h
  · rw [card_insert_of_notMem fun h => h2 (mem_filter.1 h).1,
      card_insert_of_notMem fun h => notMem_erase u e (mem_filter.1 h).1]
  · rfl

/-- The core of a star of rainbow sets: `e ∖ {u}` has exactly one vertex of every color different
from the color of `u`. -/
theorem card_filter_erase_of_mem_rainbowSets [Fintype α] {c : α → ι} {e : Finset α}
    (he : e ∈ rainbowSets c) {u : α} (hu : u ∈ e) :
    (∀ j ≠ c u, #{v ∈ e.erase u | c v = j} = 1) ∧ ∀ v ∈ e.erase u, c v ≠ c u := by
  refine ⟨fun j hj => ?_, fun v hv h => ?_⟩
  · rw [filter_erase, erase_eq_of_notMem fun h => hj (mem_filter.1 h).2.symm]
    exact (mem_filter.1 he).2 j
  · exact (insert_erase_mem_rainbowSets he hu h).1 hv

/-- **The directed weak saturation number of the family of the hypergraphs with one large part.**
Let `c` be a coloring of a vertex set with `n i` vertices of color `i`. In the complete
multipartite hypergraph on the color classes the directed weak saturation number of the family of
the hypergraphs `K_{(1, …, n i - r i + 1, …, 1)}`, for all colors `i`, is `∏ (n i - r i)`; for a
color with `r i > n i` the difference is read as `0`
(D. Chakraborti, M. Cho, J. Kim, M. Kim, *Colorful fractional Helly theorem via weak saturation*,
arXiv:2408.15093, Proposition 1.6 (2); see J. Balogh, B. Bollobás, R. Morris, O. Riordan, *Linear
algebra and bootstrap percolation* (2012), Theorem 4). -/
theorem weakSaturationNumber_multipartite [Fintype α] (c : α → ι) {n r : ι → ℕ}
    (hn : ∀ i, #{v | c v = i} = n i) :
    weakSaturationNumber (⋃ i, directedCopies Sigma.fst c (completeMultipartite
      (starSizes i (n i - r i + 1)))) (rainbowSets c) = ∏ i, (n i - r i) := by
  have h1 : ∀ i, ∃ B ⊆ ({v | c v = i} : Finset α), #B = n i - r i := fun i =>
    exists_subset_card_eq (by rw [hn i]; omega)
  choose B' hB' hB'' using h1
  let B : Finset α := univ.biUnion B'
  have hB : ∀ i, ({v ∈ B | c v = i} : Finset α) = B' i := by
    intro i
    ext v
    simp only [B, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, h⟩
      have := (mem_filter.1 (hB' j hj)).2
      rwa [← h, this]
    · exact fun h => ⟨⟨i, h⟩, (mem_filter.1 (hB' i h)).2⟩
  have hBn : ∀ i, #{v ∈ B | c v = i} = n i - r i := fun i => by rw [hB, hB'']
  have hcard : #{e ∈ rainbowSets c | e ⊆ B} = ∏ i, (n i - r i) := by
    rw [card_filter_rainbowSets]
    exact prod_congr rfl fun i _ => hBn i
  rw [← hcard]
  refine le_antisymm ?_ (le_weakSaturationNumber fun H hH => ?_)
  · refine IsWeaklySaturated.weakSaturationNumber_le (isWeaklySaturated_filter_subset B ?_)
    intro e he heB
    obtain ⟨u, hu, huB⟩ := not_subset.1 heB
    have hX' : #(insert u {v ∈ B | c v = c u}) = n (c u) - r (c u) + 1 := by
      rw [card_insert_of_notMem fun h => huB (mem_filter.1 h).1, hBn]
    refine ⟨u, hu, huB, star (e.erase u) (insert u {v ∈ B | c v = c u}), ?_, ?_, ?_⟩
    · refine Set.mem_iUnion.2 ⟨c u, ?_⟩
      rw [← hX']
      obtain ⟨h2, h3⟩ := card_filter_erase_of_mem_rainbowSets he hu
      refine star_mem_directedCopies h2 h3 (insert_nonempty u _) fun x hx => ?_
      rcases mem_insert.1 hx with rfl | hx
      exacts [rfl, (mem_filter.1 hx).2]
    · exact mem_image.2 ⟨u, mem_insert_self u _, insert_erase hu⟩
    · intro f hf hfe
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hf
      rcases mem_insert.1 hx with rfl | hx
      · exact absurd (insert_erase hu) hfe
      · obtain ⟨hxB, hxe⟩ := mem_filter.1 hx
        exact ⟨(insert_erase_mem_rainbowSets he hu hxe).2, x, hxB, rfl⟩
  · have ht : Function.Injective fun v : α => ((Fintype.equivFin α v : ℕ) : ℚ) := fun u v h =>
      (Fintype.equivFin α).injective (Fin.ext (Nat.cast_injective h))
    refine le_trans ?_ (hH.finrank_span_le_card (K := ℚ)
      (w := edgeFunction c (fun v => ((Fintype.equivFin α v : ℕ) : ℚ)) fun i => n i - r i) ?_)
    · refine card_le_finrank_span ht (B := B) (n := Fintype.card ι)
        (fun e he => ⟨(mem_filter.1 he).2, card_of_mem_rainbowSets (mem_filter.1 he).1⟩)
        (fun e he i => ?_) (filter_subset _ _)
      obtain ⟨he, heB⟩ := mem_filter.1 he
      rw [← hBn i]
      obtain ⟨v, hv⟩ := card_eq_one.1 ((mem_filter.1 he).2 i)
      have hve : v ∈ e ∧ c v = i := mem_filter.1 (hv ▸ mem_singleton_self v)
      refine card_lt_card ⟨filter_subset_filter _ sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.1 (mem_filter.1 (h (mem_filter.2 ⟨heB hve.1, hve.2⟩))).1).2 hve.1
    · rintro A hA - e he
      obtain ⟨i, φ, hφ, rfl⟩ := Set.mem_iUnion.1 hA
      obtain ⟨L, X, hX, hL, hX', hA⟩ := exists_map_eq_star φ
      rw [hA] at he ⊢
      refine edgeFunction_mem_span ht (i := i) ?_ hX (fun x hx => ?_) he
      · refine disjoint_left.2 fun v hv hv' => ?_
        obtain ⟨b, hb, rfl⟩ := hL v hv
        obtain ⟨b', hb', h⟩ := hX' _ hv'
        exact hb (φ.injective h ▸ hb')
      · obtain ⟨b, hb, rfl⟩ := hX' x hx
        rw [hφ, hb]

end TopComb.WeakSaturation
