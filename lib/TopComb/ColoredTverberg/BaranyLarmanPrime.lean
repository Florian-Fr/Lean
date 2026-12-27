module

public import TopComb.ColoredTverberg.BaranyLarman
public import TopComb.ColoredTverberg.RainbowExtension
public import TopComb.ColoredTverberg.SkeletonTverberg

@[expose] public section

/-!
# The Bárány–Larman conjecture for prime numbers

P. Soberón, *The topological Bárány–Larman conjecture for prime numbers*, arXiv:2609.37876.
Let `p` be a prime and let vertices be colored with `d + 1` colors.

* `exists_rainbow_faces_of_prime`: if there are at least `p` vertices of each color, every
  continuous map from the rainbow complex to `ℝ^d` has `p` pairwise disjoint faces whose images have
  a common point (Theorem 1).
* `exists_full_rainbow_faces_of_prime`: the faces can be chosen with one vertex of each color.
* `exists_rainbow_partition_of_prime`: with exactly `p` vertices of each color they form a partition
  of the vertex set.
* `exists_rainbow_simplices_of_prime`: points of `ℝ^d` in `d + 1` colors, at least `p` of each
  color, contain `p` disjoint rainbow sets of `d + 1` points whose convex hulls have a common point.
* `exists_rainbow_perm_of_prime`: the form for families `X₀, …, X_d` of `p` points each.
* `exists_rainbow_simplices_of_prime_finset`, `exists_rainbow_partition_of_prime_finset`: the forms
  for finite sets of points; the last one is Conjecture 1 for a prime number `r`.

The proof removes a vertex `a c` of each color `c` and adds the vertex `a c₀` of one color `c₀`
again, as a vertex of an additional color. The map is composed with the map of
`exists_map_doubledColor_skel`, and the optimal colored Tverberg theorem on the `d`-skeleton,
`optimal_colored_tverberg_skel`, is applied. At most one of the faces contains `a c₀`, and only the
image of this face can use the vertices `a c` with `c ≠ c₀`. The dimension `d = 0` is included.
-/

noncomputable section

open Finset

namespace TopComb

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {α : Type*} {p r d N : ℕ}

/-- **The topological Bárány–Larman theorem for prime numbers** (Theorem 1 of arXiv:2609.37876).
Let `p` be a prime and let vertices be colored with `d + 1` colors, at least `p` vertices of each
color. Every map to `ℝ^d` that is continuous on the rainbow complex has `p` pairwise disjoint
rainbow faces whose images have a common point. -/
theorem exists_rainbow_faces_of_prime (hp : p.Prime) (col : Fin (N + 1) → Fin (d + 1))
    (hcol : ∀ c, p ≤ (univ.filter fun v => col v = c).card)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Cx.rainbow col).space) :
    ∃ σ : Fin p → Finset (Fin (N + 1)), (∀ i, σ i ∈ (Cx.rainbow col).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  classical
  choose T hT hTc using fun c => exists_subset_card_eq (hcol c)
  have hTcol {c v} (h : v ∈ T c) : col v = c := (mem_filter.1 (hT c h)).2
  choose a haT using fun c => card_pos.1 ((hTc c).symm ▸ hp.pos)
  have ha (c) : col (a c) = c := hTcol (haT c)
  let c₀ : Fin (d + 1) := Fin.last d
  -- the vertices of the smaller complex
  let U : Finset (Fin (N + 1)) := univ.biUnion fun c => (T c).erase (a c)
  have hU {v} (hv : v ∈ U) : v ∈ T (col v) ∧ v ≠ a (col v) := by
    obtain ⟨c, -, hc⟩ := mem_biUnion.1 hv
    obtain ⟨h1, h2⟩ := mem_erase.1 hc
    obtain rfl := hTcol h2
    exact ⟨h2, h1⟩
  have haU (c) : a c ∉ U := fun h => (hU h).2 (by rw [ha])
  have hcardU : (insert (a c₀) U).card = (p - 1) * (d + 1) + 1 := by
    rw [card_insert_of_notMem (haU c₀), card_biUnion fun c _ c' _ hcc =>
      disjoint_left.2 fun v hv hv' =>
        hcc ((hTcol (mem_of_mem_erase hv)).symm.trans (hTcol (mem_of_mem_erase hv')))]
    simp [card_erase_of_mem (haT _), hTc, mul_comm]
  let e : Fin ((p - 1) * (d + 1) + 1) ↪ Fin (N + 1) :=
    ((insert (a c₀) U).orderEmbOfFin hcardU).toEmbedding
  have he (w) : e w ∈ insert (a c₀) U := orderEmbOfFin_mem _ hcardU w
  let col' : Fin ((p - 1) * (d + 1) + 1) → Option (Fin (d + 1)) :=
    fun w => if e w = a c₀ then none else some (col (e w))
  have hcol' (c) : (univ.filter fun w => col' w = c).card ≤ p - 1 := by
    have h2 := hp.two_le
    cases c with
    | none =>
      refine (card_le_card_of_injOn e (t := {a c₀}) (fun w hw => ?_) e.injective.injOn).trans
        (by rw [card_singleton]; omega)
      by_contra h
      have h1 : e w ≠ a c₀ := fun h' => h (by simp [h'])
      simp [col', h1] at hw
    | some c =>
      refine (card_le_card_of_injOn e (t := (T c).erase (a c)) (fun w hw => ?_)
        e.injective.injOn).trans (by rw [card_erase_of_mem (haT c), hTc])
      have hw' : col' w = some c := (mem_filter.1 hw).2
      by_cases h1 : e w = a c₀
      · simp [col', h1] at hw'
      · obtain rfl : col (e w) = c := by simpa [col', h1] using hw'
        have h2 := hU ((mem_insert.1 (he w)).resolve_left h1)
        exact mem_coe.2 (mem_erase.2 ⟨h2.2, h2.1⟩)
  have hface {σ} (hσ : σ ∈ ((Cx.rainbow col').skel d).faces) :
      σ.map e ∈ ((Cx.doubledColor col a c₀).skel d).faces := by
    refine ⟨⟨hσ.1.1.map, fun c hc hm => ?_, ?_⟩, by rw [card_map]; exact hσ.2⟩
    · obtain ⟨w, -, hw⟩ := mem_map.1 hm
      rcases mem_insert.1 (he w) with h | h
      · exact hc (by rw [← ha c, ← hw, h, ha])
      · exact haU c (hw ▸ h)
    · intro v hv v' hv' hvv
      obtain ⟨hv0, hv⟩ := mem_erase.1 (mem_coe.1 hv)
      obtain ⟨hv0', hv'⟩ := mem_erase.1 (mem_coe.1 hv')
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hv
      obtain ⟨w', hw', rfl⟩ := mem_map.1 hv'
      exact congrArg e (hσ.1.2 hw hw' (by simp [col', hv0, hv0', hvv]))
  obtain ⟨g, hg, hgid, hgface⟩ := exists_map_doubledColor_skel col a ha c₀
  have hpush {σ} (hσ : σ ∈ ((Cx.rainbow col').skel d).faces) {x} (hx : x ∈ face σ) :
      pushVert e x ∈ ((Cx.doubledColor col a c₀).skel d).space :=
    Cx.face_subset_space _ (hface hσ) (pushVert_mem_face e hx)
  obtain ⟨σ, hσ, hdisj, hmeet⟩ := optimal_colored_tverberg_skel hp le_rfl col' hcol'
    (fun x => f (g (pushVert e x)))
    (hf.comp (hg.comp (continuous_pushVert e).continuousOn
      fun x hx => hpush hx.2.2 (mem_face_supp ⟨hx.1, hx.2.1⟩))
      fun x hx => (hgface _ (hface hx.2.2) _
        (pushVert_mem_face e (mem_face_supp ⟨hx.1, hx.2.1⟩))).1)
  obtain ⟨x, hx, heq⟩ := hmeet.exists_points
  have hy (i) := hgface _ (hface (hσ i)) _ (pushVert_mem_face e (hx i))
  have hdisj' (i j) (hij : i ≠ j) : Disjoint ((σ i).map e) ((σ j).map e) :=
    (disjoint_map e).2 (hdisj i j hij)
  -- a face without `a c₀` is fixed, hence disjoint from the images of the other faces
  have hfix (i j) (hij : i ≠ j) (hi : a c₀ ∉ (σ i).map e) :
      Disjoint (supp (g (pushVert e (x i)))) (supp (g (pushVert e (x j)))) := by
    have hmem := pushVert_mem_face e (hx i)
    have hK : (σ i).map e ∈ (Cx.rainbow col).faces :=
      ⟨(hface (hσ i)).1.1, by simpa [erase_eq_of_notMem hi] using (hface (hσ i)).1.2.2⟩
    rw [hgid _ ⟨Cx.face_subset_space _ hK hmem, hpush (hσ i) (hx i)⟩]
    refine disjoint_of_subset_left hmem.2 (disjoint_of_subset_right (hy j).2.2 ?_)
    refine disjoint_union_right.2 ⟨hdisj' i j hij, disjoint_left.2 fun v hv hv' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hv'
    exact (hface (hσ i)).1.2.1 c (ne_of_mem_erase hc) hv
  refine ⟨fun i => supp (g (pushVert e (x i))), fun i => (hy i).1.2.2, fun i j hij => ?_,
    ImagesMeet.of_points hp.pos (fun i => mem_face_supp (hy i).2.1) heq⟩
  by_cases hi : a c₀ ∈ (σ i).map e
  · exact (hfix j i hij.symm fun hj => disjoint_left.1 (hdisj' i j hij) hi hj).symm
  · exact hfix i j hij hi

/-- **The topological Bárány–Larman theorem for prime numbers, all colors** (Theorem 1 of
arXiv:2609.37876 and the last remark of its proof): the `p` pairwise disjoint faces can be chosen
with exactly one vertex of each color. -/
theorem exists_full_rainbow_faces_of_prime (hp : p.Prime) (col : Fin (N + 1) → Fin (d + 1))
    (hcol : ∀ c, p ≤ (univ.filter fun v => col v = c).card)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Cx.rainbow col).space) :
    ∃ σ : Fin p → Finset (Fin (N + 1)),
      (∀ i c, ((σ i).filter fun v => col v = c).card = 1) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  obtain ⟨σ, hσ, hdisj, hmeet⟩ := exists_rainbow_faces_of_prime hp col hcol f hf
  obtain ⟨τ, hστ, hτdisj, hτcol⟩ := exists_rainbow_completion col hcol σ (fun i => (hσ i).2) hdisj
  exact ⟨τ, hτcol, hτdisj, hmeet.mono hστ⟩

/-- If there are exactly `r` elements of each color, then `r` pairwise disjoint sets with one
element of each color cover all elements. -/
theorem biUnion_eq_of_card_filter_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq α]
    {S : Finset α} {col : α → κ} (hcard : ∀ c, (S.filter fun x => col x = c).card = r)
    {A : Fin r → Finset α} (hA : ∀ i, A i ⊆ S) (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcol : ∀ i c, ((A i).filter fun x => col x = c).card = 1) : univ.biUnion A = S := by
  refine eq_of_subset_of_card_le (biUnion_subset.2 fun i _ => hA i) ?_
  rw [card_biUnion fun i _ j _ hij => hdisj i j hij,
    card_eq_sum_card_fiberwise (f := col) (t := univ) (fun _ _ => mem_univ _)]
  have h (i) : (A i).card = Fintype.card κ := by
    rw [card_eq_sum_card_fiberwise (f := col) (t := univ) (fun _ _ => mem_univ _)]
    simp [hcol]
  simp [h, hcard, mul_comm]

/-- **The topological Bárány–Larman theorem for prime numbers, partitions** (Theorem 1 of
arXiv:2609.37876). Let `A₀, …, A_d` be the color classes of the vertices and let each of them have
`p` elements, `p` a prime. For every map to `ℝ^d` that is continuous on `A₀ * ⋯ * A_d`, the vertex
set has a partition into `p` rainbow `d`-simplices whose images have a common point. -/
theorem exists_rainbow_partition_of_prime (hp : p.Prime) (col : Fin (N + 1) → Fin (d + 1))
    (hcol : ∀ c, (univ.filter fun v => col v = c).card = p)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Cx.rainbow col).space) :
    ∃ σ : Fin p → Finset (Fin (N + 1)),
      (∀ i c, ((σ i).filter fun v => col v = c).card = 1) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ univ.biUnion σ = univ ∧ ImagesMeet f σ := by
  obtain ⟨σ, hσ, hdisj, hmeet⟩ :=
    exists_full_rainbow_faces_of_prime hp col (fun c => (hcol c).ge) f hf
  exact ⟨σ, hσ, hdisj, biUnion_eq_of_card_filter_eq_one hcol (fun _ => subset_univ _) hdisj hσ,
    hmeet⟩

/-- **The Bárány–Larman conjecture for `r` prime** (Section 1 of arXiv:2609.37876): points of `ℝ^d`
in `d + 1` colors, at least `r` of each color, contain `r` disjoint rainbow sets of `d + 1` points
whose convex hulls have a common point. The points are given by a finite set `S` of labels, the
positions `q` and the colors `col`. -/
theorem exists_rainbow_simplices_of_prime (hr : r.Prime) (S : Finset α)
    (q : α → E d) (col : α → Fin (d + 1))
    (hcard : ∀ c, r ≤ (S.filter fun x => col x = c).card) :
    ∃ A : Fin r → Finset α, (∀ i, A i ⊆ S) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i c, ((A i).filter fun x => col x = c).card = 1) ∧
      (⋂ i, convexHull ℝ (q '' (A i : Set α))).Nonempty := by
  classical
  have hS : S.card ≠ 0 :=
    ((hr.pos.trans_le (hcard 0)).trans_le (card_le_card (filter_subset _ _))).ne'
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hS
  let e : Fin (N + 1) ≃ S := (finCongr hN.symm).trans S.equivFin.symm
  let P : Fin (N + 1) ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hPS : univ.map P = S := by
    ext x
    simp only [mem_map, mem_univ, true_and]
    exact ⟨by rintro ⟨v, rfl⟩; exact (e v).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp [P]⟩⟩
  have hclass (c) : r ≤ (univ.filter fun v => (col ∘ P) v = c).card := by
    have h := hcard c
    rwa [← hPS, filter_map, card_map] at h
  let L := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  obtain ⟨σ, hσ, hdisj, y, hy⟩ := exists_full_rainbow_faces_of_prime hr (col ∘ P) hclass
    (affMap fun v => L (q (P v)))
    (continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const).continuousOn
  refine ⟨fun i => (σ i).map P, fun i => (map_subset_map.2 (subset_univ _)).trans hPS.subset,
    fun i j hij => (disjoint_map P).2 (hdisj i j hij), fun i c => ?_, L.symm y,
    Set.mem_iInter.2 fun i => ?_⟩
  · rw [filter_map, card_map]
    exact hσ i c
  · have h := hy i
    have himg : (fun v => L (q (P v))) '' (σ i : Set (Fin (N + 1))) =
        L.toLinearMap '' (q '' ((σ i).map P : Set α)) := by
      rw [coe_map, Set.image_image, Set.image_image]
      rfl
    rw [affMap_image_face, himg, ← LinearMap.image_convexHull] at h
    obtain ⟨z, hz, rfl⟩ := h
    simpa using hz

/-- **The Bárány–Larman conjecture for `r` prime, for families** (Conjecture 1 of arXiv:2609.37876
for a prime number `r`): for families `X₀, …, X_d` of `r` points of `ℝ^d` each, there are
permutations `π₀, …, π_d` such that the convex hulls of the sets `{X₀ (π₀ j), …, X_d (π_d j)}`,
`j = 1, …, r`, have a common point. The points can coincide. -/
theorem exists_rainbow_perm_of_prime (hr : r.Prime) (X : Fin (d + 1) → Fin r → E d) :
    ∃ π : Fin (d + 1) → Equiv.Perm (Fin r),
      (⋂ j, convexHull ℝ (Set.range fun c => X c (π c j))).Nonempty := by
  classical
  obtain ⟨A, -, hdisj, hcol, hmeet⟩ := exists_rainbow_simplices_of_prime hr
    (univ : Finset (Fin (d + 1) × Fin r)) (fun x => X x.1 x.2) Prod.fst (fun c => by
      have h : (univ.filter fun x : Fin (d + 1) × Fin r => x.1 = c) = {c} ×ˢ univ := by
        ext x; simp [mem_product, -singleton_product]
      simp [h])
  choose x hx using fun i c => card_eq_one.1 (hcol i c)
  have hxA (i c) : x i c ∈ A i ∧ (x i c).1 = c :=
    mem_filter.1 ((hx i c).symm ▸ mem_singleton_self _)
  have hinj (c) : Function.Injective fun j => (x j c).2 := by
    intro i j hij
    by_contra hne
    have h : x i c = x j c := Prod.ext ((hxA i c).2.trans (hxA j c).2.symm) hij
    exact disjoint_left.1 (hdisj i j hne) (hxA i c).1 (h ▸ (hxA j c).1)
  refine ⟨fun c => Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hinj c)),
    hmeet.mono (Set.iInter_mono fun j => convexHull_mono ?_)⟩
  rintro _ ⟨y, hy, rfl⟩
  have hyx : y = x j y.1 := mem_singleton.1 (hx j y.1 ▸ mem_filter.2 ⟨hy, rfl⟩)
  exact ⟨y.1, congrArg (X y.1) (congrArg Prod.snd hyx).symm⟩

/-- **The Bárány–Larman conjecture for `r` prime, for sets of points**: pairwise disjoint sets
`C₀, …, C_d ⊆ ℝ^d` of at least `r` points contain `r` pairwise disjoint sets `Aᵢ` with
`|Aᵢ ∩ C_c| = 1` for all `i`, `c`, whose convex hulls have a common point (Section 1 of
arXiv:2609.37876). -/
theorem exists_rainbow_simplices_of_prime_finset (hr : r.Prime)
    (C : Fin (d + 1) → Finset (E d)) (hC : ∀ c c', c ≠ c' → Disjoint (C c) (C c'))
    (hcard : ∀ c, r ≤ (C c).card) :
    ∃ A : Fin r → Finset (E d), (∀ i, A i ⊆ univ.biUnion C) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i c, (A i ∩ C c).card = 1) ∧
      (⋂ i, convexHull ℝ (A i : Set (E d))).Nonempty := by
  classical
  obtain ⟨col, h1, h2⟩ := exists_coloring_of_pairwise_disjoint C hC
  obtain ⟨A, hA, hd, hc, h⟩ := exists_rainbow_simplices_of_prime hr (univ.biUnion C) id col
    fun c => by rw [h1]; exact hcard c
  exact ⟨A, hA, hd, fun i c => by rw [← h2 _ (hA i), hc], by simpa only [Set.image_id] using h⟩

/-- **Conjecture 1 of arXiv:2609.37876 (I. Bárány and D. G. Larman) for a prime number `r`**: the
union of pairwise disjoint sets `X₀, …, X_d ⊆ ℝ^d` of `r` points each has a partition into `r` sets
`A₁, …, A_r` with `|A_j ∩ X_c| = 1` for all `j`, `c`, whose convex hulls have a common point. -/
theorem exists_rainbow_partition_of_prime_finset (hr : r.Prime)
    (X : Fin (d + 1) → Finset (E d)) (hX : ∀ c c', c ≠ c' → Disjoint (X c) (X c'))
    (hcard : ∀ c, (X c).card = r) :
    ∃ A : Fin r → Finset (E d), univ.biUnion A = univ.biUnion X ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i c, (A i ∩ X c).card = 1) ∧
      (⋂ i, convexHull ℝ (A i : Set (E d))).Nonempty := by
  classical
  obtain ⟨A, hA, hd, hc, h⟩ :=
    exists_rainbow_simplices_of_prime_finset hr X hX fun c => (hcard c).ge
  obtain ⟨col, h1, h2⟩ := exists_coloring_of_pairwise_disjoint X hX
  exact ⟨A, biUnion_eq_of_card_filter_eq_one (col := col) (fun c => by rw [h1, hcard]) hA hd
    fun i c => by rw [h2 _ (hA i), hc], hd, hc, h⟩

end TopComb
