module

public import TopComb.BannerComplexes.MinimalCycles

/-!
# The graphs of banner pseudomanifolds

Let `K` be a pure simplicial complex of dimension `n`. A *clique* is a set of vertices any two of
which form an edge, and a clique is *critical* if it becomes a face by the deletion of some vertex.
The complex `K` is *banner* if each critical clique with `n + 1` vertices is a face and `K` does not
contain the boundary complex of an `(n + 1)`-simplex
(`TopComb.BannerComplexes.IsPureBanner`). The number `b_K` is the smallest `j` such that the links
of all faces with `j` vertices are banner or boundaries of triangles
(`TopComb.BannerComplexes.pureBannerNumber`).

* `TopComb.BannerComplexes.isMinimalCycleComplex_of_isPseudomanifold`: a finite closed
  pseudomanifold of dimension `n ≥ 1` is a minimal cycle modulo two.
* `TopComb.BannerComplexes.isVertexConnected_of_isPseudomanifold`: the graph of a finite closed
  pseudomanifold `K` of dimension `n ≥ 1` is `(2 n - b_K)`-connected. The links need not be
  connected.
* `TopComb.BannerComplexes.isVertexConnected_of_isNormalPseudomanifold`: **the graph of an
  `n`-dimensional normal pseudomanifold is `(2 n - b_K)`-connected** (A. Björner, K. Vorwerk).
* `TopComb.BannerComplexes.isVertexConnected_of_isPureBanner`,
  `TopComb.BannerComplexes.isVertexConnected_two_mul_of_isFlag`: the graph of a banner normal
  pseudomanifold, for instance of a flag pseudomanifold, is `2 n`-connected.
* `TopComb.BannerComplexes.pureBannerNumber_le`: `b_K ≤ n - 1` for a normal pseudomanifold. Hence
  its graph is `(n + 1)`-connected (D. Barnette,
  `TopComb.BannerComplexes.isVertexConnected_succ_of_isNormalPseudomanifold`).

## References

* A. Björner, K. Vorwerk, *On the connectivity of manifold graphs*, arXiv:1207.5381.
* K. A. Adiprasito, A. Goodarzi, M. Varbaro, *Connectivity of pseudomanifold graphs from an
  algebraic point of view*, arXiv:1409.6657.
* C. A. Athanasiadis, *Some combinatorial properties of flag simplicial pseudomanifolds and
  spheres*, arXiv:0807.4369.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.SetChain
  TopComb.Pseudomanifold

namespace TopComb.BannerComplexes

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {n : ℕ}

/-! ### Banner complexes and the banner number -/

/-- A pure `n`-dimensional complex `K` is **banner** (Definition 3.3 of arXiv:1207.5381) if each
critical clique with `n + 1` vertices is a face, and `K` does not contain the boundary complex of an
`(n + 1)`-simplex. -/
def IsPureBanner (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  (∀ W : Finset ι, (∀ u ∈ W, ∀ v ∈ W, {u, v} ∈ K) → (∃ v ∈ W, W.erase v = ∅ ∨ W.erase v ∈ K) →
    W.card = n + 1 → W ∈ K) ∧
  ∀ T : Finset ι, T.card = n + 2 → ¬ simplexBoundary T ≤ K

/-- For complexes of dimension at most `n`, where `n ≥ 1`, the two definitions of banner complexes
agree. -/
theorem isPureBanner_iff (hn : 1 ≤ n) (hK : ∀ s ∈ K, s.card ≤ n + 1) :
    IsPureBanner K n ↔ IsBanner K (n + 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine isBanner_iff.mpr fun W hW hcrit hcard => ?_
    rcases hcard.eq_or_lt with hc | hc
    · exact h1 W hW hcrit hc.symm
    obtain ⟨v, hv, hvW⟩ := hcrit
    have hc2 := card_erase_add_one hv
    have hvW' : W.erase v ∈ K := hvW.resolve_left (card_pos.mp (by omega)).ne_empty
    have hc3 := hK _ hvW'
    refine absurd (fun s hs => ?_) (h2 W (by omega))
    obtain ⟨hne, hsW⟩ := mem_simplexBoundary.mp hs
    obtain ⟨u, hu, hus⟩ := exists_of_ssubset hsW
    have hsu : s ⊆ W.erase u := fun x hx => mem_erase.mpr ⟨fun h => hus (h ▸ hx), hsW.subset hx⟩
    refine (K.isRelLowerSet_faces ?_).2 hsu hne
    by_cases huv : u = v
    · exact huv ▸ hvW'
    have hc4 := card_erase_add_one hu
    have hvu : v ∈ W.erase u := mem_erase.mpr ⟨Ne.symm huv, hv⟩
    refine h1 _ (fun a ha b hb => hW a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      ⟨v, hvu, .inr ((K.isRelLowerSet_faces hvW').2 (erase_subset_erase v (erase_subset u W)) ?_)⟩
      (by omega)
    have := card_erase_add_one hvu
    exact card_pos.mp (by omega)
  · intro h
    refine ⟨fun W hW hcrit hc => isBanner_iff.mp h W hW hcrit hc.ge, fun T hT hTK => ?_⟩
    have hmem : ∀ s, s.Nonempty → s ⊆ T → s.card < T.card → s ∈ K := fun s hs hsT hc =>
      hTK (mem_simplexBoundary.mpr ⟨hs, Finset.ssubset_iff_subset_ne.mpr ⟨hsT, fun h => by
        rw [h] at hc; exact lt_irrefl _ hc⟩⟩)
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < T.card)
    have := hK T (isBanner_iff.mp h T (fun a ha b hb => hmem _ (insert_nonempty a {b})
      (insert_subset ha (singleton_subset_iff.mpr hb)) (by
        have := card_le_two (a := a) (b := b)
        omega)) ⟨v, hv, .inr (hmem _ (card_pos.mp (by rw [card_erase_of_mem hv]; omega))
          (erase_subset v T) (card_erase_lt_of_mem hv))⟩ (by omega))
    omega

/-- The link of `σ` in a pure complex of dimension `n` is banner or the boundary of a triangle. -/
def IsPureBannerOrTriangle (K : PreAbstractSimplicialComplex ι) (n : ℕ) (σ : Finset ι) : Prop :=
  IsPureBanner (link K σ) (n - σ.card) ∨ ∃ T : Finset ι, T.card = 3 ∧ link K σ = simplexBoundary T

/-- The **banner number** `b_K` of a pure complex `K` of dimension `n` (Definition 5.1 of
arXiv:1207.5381): the smallest `j` such that the link of each face with `j` vertices is banner or
the boundary of a triangle. The empty face, whose link is `K`, is the face with no vertices. -/
noncomputable def pureBannerNumber (K : PreAbstractSimplicialComplex ι) (n : ℕ) : ℕ :=
  sInf {j | ∀ σ ∈ augFaces K, σ.card = j → IsPureBannerOrTriangle K n σ}

theorem pureBannerNumber_spec (hK : ∀ s ∈ K, s.card ≤ n + 1) :
    ∀ σ ∈ augFaces K, σ.card = pureBannerNumber K n → IsPureBannerOrTriangle K n σ := by
  refine Nat.sInf_mem (s := {j | ∀ σ ∈ augFaces K, σ.card = j → IsPureBannerOrTriangle K n σ})
    ⟨n + 2, ?_⟩
  rintro σ (rfl | hσ) hc
  · simp at hc
  · have := hK σ hσ
    omega

theorem card_le_of_mem_link {σ : Finset ι} (hK : ∀ s ∈ K, s.card ≤ n + 1) :
    ∀ s ∈ link K σ, s.card + σ.card ≤ n + 1 := fun s hs => by
  obtain ⟨-, h1, h2⟩ := mem_link_nonempty.mp hs
  have := hK _ h2
  rwa [card_union_of_disjoint h1] at this

/-- For complexes of dimension at most `n`, where `n ≥ 1`, the banner number
`TopComb.BannerComplexes.bannerNumber` is at most the number `b_K`. -/
theorem bannerNumber_le_pureBannerNumber (hn : 1 ≤ n) (hK : ∀ s ∈ K, s.card ≤ n + 1) :
    bannerNumber K (n + 1) ≤ pureBannerNumber K n := by
  by_cases h : n ≤ pureBannerNumber K n
  · exact (bannerNumber_le (by omega) hK).trans (by omega)
  · refine Nat.sInf_le fun σ hσ hc _ => ?_
    refine (pureBannerNumber_spec hK σ hσ hc).imp (fun h1 => ?_) id
    rw [show n + 1 - σ.card = n - σ.card + 1 by omega]
    refine (isPureBanner_iff (by omega) fun s hs => ?_).mp h1
    have := card_le_of_mem_link hK s hs
    omega

/-- Links of vertices of banner complexes are banner (Proposition 3.7 of arXiv:1207.5381). -/
theorem IsPureBanner.link_singleton (hn : 1 ≤ n) (hK : ∀ s ∈ K, s.card ≤ n + 2)
    (h : IsPureBanner K (n + 1)) {v : ι} (hv : {v} ∈ K) : IsPureBanner (link K {v}) n := by
  refine (isPureBanner_iff hn fun s hs => ?_).mpr
    (((isPureBanner_iff (by omega) hK).mp h).link_singleton hv)
  have := card_le_of_mem_link hK s hs
  rw [card_singleton] at this
  omega

/-- The banner number `b_K` is zero if and only if `K` is banner or the boundary of a triangle. -/
theorem pureBannerNumber_eq_zero_iff (hK : ∀ s ∈ K, s.card ≤ n + 1) :
    pureBannerNumber K n = 0 ↔
      IsPureBanner K n ∨ ∃ T : Finset ι, T.card = 3 ∧ K = simplexBoundary T := by
  constructor
  · intro h
    have := pureBannerNumber_spec hK ∅ empty_mem_augFaces (by rw [card_empty, h])
    rwa [IsPureBannerOrTriangle, link_empty, card_empty, Nat.sub_zero] at this
  · intro h
    refine Nat.sInf_eq_zero.mpr (.inl ?_)
    rintro σ - hσ
    rw [card_eq_zero.mp hσ]
    rwa [IsPureBannerOrTriangle, link_empty, card_empty, Nat.sub_zero]

/-! ### Pseudomanifolds are minimal cycles -/

/-- **Pseudomanifolds are minimal cycles modulo two.** The faces with `n + 1` vertices of a finite
strongly connected closed pseudomanifold of dimension `n ≥ 1` form the only nonzero cycle modulo
two. -/
theorem isMinimalCycleComplex_of_isPseudomanifold {ι : Type*} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {n : ℕ} (hn : 1 ≤ n) (hfin : K.faces.Finite)
    (hK : K.IsPseudomanifold n) (hb : K.pseudomanifoldBoundary n = ⊥) (hne : K ≠ ⊥) :
    IsMinimalCycleComplex (ZMod 2) K (n + 1) := by
  obtain ⟨c, hc, hmin⟩ := (Rigidity.isMinimalCycle_facets hn hfin hK hb hne).isMinimalChain
  have hmem : ∀ s, c s ≠ 0 ↔ s ∈ K ∧ s.card = n + 1 := fun s => by
    rw [← Finsupp.mem_support_iff, hc, mem_filter, Set.Finite.mem_toFinset]
    rfl
  refine ⟨hfin, hne, fun s hs => isPure_iff.mp hK.isWeakPseudomanifold.isPure s hs, c,
    hmin.bd_eq_zero, hmem, fun z hz hbz => ?_⟩
  by_cases h0 : z = 0
  · exact ⟨0, by rw [h0, zero_smul]⟩
  · refine ⟨1, ?_⟩
    rw [one_smul]
    exact hmin.eq_of_subset z h0 (fun s hs => Finsupp.mem_support_iff.mpr
      ((hmem s).mpr ((supp_iff _).mp hz s (Finsupp.mem_support_iff.mp hs)))) hbz

/-! ### Connectivity -/

omit [DecidableEq ι] in
theorem card_le_of_isPure (hK : K.IsPure n) : ∀ s ∈ K, s.card ≤ n + 1 := fun s hs => by
  obtain ⟨t, -, hst, hc⟩ := isPure_iff.mp hK s hs
  exact hc ▸ card_le_card hst

/-- **The graphs of pseudomanifolds.** The graph of a finite strongly connected closed
pseudomanifold `K` of dimension `n ≥ 1` is `(2 n - b_K)`-connected. No condition on the links is
needed. This contains Theorem 1.1 of arXiv:1207.5381 and follows from Theorem 12 of
arXiv:1409.6657. -/
theorem isVertexConnected_of_isPseudomanifold (hn : 1 ≤ n) (hfin : K.faces.Finite)
    (hK : K.IsPseudomanifold n) (hb : K.pseudomanifoldBoundary n = ⊥) (hne : K ≠ ⊥) :
    (K.oneSkeleton.induce (Rigidity.vertices K)).IsVertexConnected
      ((2 * n - pureBannerNumber K n : ℕ) : ℕ∞) := by
  obtain ⟨o⟩ := exists_linearOrder ι
  obtain rfl : ‹DecidableEq ι› = o.toDecidableEq := Subsingleton.elim _ _
  refine (isMinimalCycleComplex_of_isPseudomanifold hn hfin hK hb hne).isVertexConnected.anti ?_
  have := bannerNumber_le_pureBannerNumber hn (card_le_of_isPure hK.isWeakPseudomanifold.isPure)
  exact_mod_cast (by omega : 2 * n - pureBannerNumber K n ≤
    2 * (n + 1) - bannerNumber K (n + 1) - 2)

theorem ne_bot_of_isConnectedComplex (hK : IsConnectedComplex K) : K ≠ ⊥ := by
  rintro rfl
  obtain ⟨x, hx⟩ := hK.1
  exact notMem_bot hx

/-- **The graphs of normal pseudomanifolds** (A. Björner, K. Vorwerk, Theorem 1.1 of
arXiv:1207.5381). The graph of a finite normal pseudomanifold `K` of dimension `n ≥ 1` is
`(2 n - b_K)`-connected: it has more than `2 n - b_K` vertices, and it remains connected if fewer
than `2 n - b_K` vertices are removed. -/
theorem isVertexConnected_of_isNormalPseudomanifold (hn : 1 ≤ n) (hfin : K.faces.Finite)
    (hK : IsNormalPseudomanifold K n) :
    (K.oneSkeleton.induce (Rigidity.vertices K)).IsVertexConnected
      ((2 * n - pureBannerNumber K n : ℕ) : ℕ∞) :=
  isVertexConnected_of_isPseudomanifold hn hfin
    (Rigidity.isPseudomanifold_of_isNormalPseudomanifold hK)
    (isClosedWeakPseudomanifold_iff.mp hK.isClosedWeakPseudomanifold).2
    (ne_bot_of_isConnectedComplex hK.isConnectedComplex)

/-- **The graphs of banner pseudomanifolds** (Theorem 4.1 of arXiv:1207.5381). The graph of a finite
banner normal pseudomanifold of dimension `n ≥ 1` is `2 n`-connected. -/
theorem isVertexConnected_of_isPureBanner (hn : 1 ≤ n) (hfin : K.faces.Finite)
    (hK : IsNormalPseudomanifold K n) (hb : IsPureBanner K n) :
    (K.oneSkeleton.induce (Rigidity.vertices K)).IsVertexConnected ((2 * n : ℕ) : ℕ∞) := by
  have := isVertexConnected_of_isNormalPseudomanifold hn hfin hK
  rwa [(pureBannerNumber_eq_zero_iff (card_le_of_isPure hK.isWeakPseudomanifold.isPure)).mpr
    (.inl hb), Nat.sub_zero] at this

/-- Flag complexes of dimension `n ≥ 1` are banner. -/
theorem isPureBanner_of_isFlag (hn : 1 ≤ n) (hK : ∀ s ∈ K, s.card ≤ n + 1) (hf : K.IsFlag) :
    IsPureBanner K n :=
  (isPureBanner_iff hn hK).mpr (isBanner_of_isFlag hf _)

/-- **The graphs of flag pseudomanifolds** (C. A. Athanasiadis, Proposition 3.2 of
arXiv:1207.5381). The graph of a finite strongly connected closed flag pseudomanifold of dimension
`n ≥ 1` is `2 n`-connected. -/
theorem isVertexConnected_two_mul_of_isFlag (hn : 1 ≤ n) (hfin : K.faces.Finite)
    (hK : K.IsPseudomanifold n) (hb : K.pseudomanifoldBoundary n = ⊥) (hne : K ≠ ⊥)
    (hf : K.IsFlag) :
    (K.oneSkeleton.induce (Rigidity.vertices K)).IsVertexConnected ((2 * n : ℕ) : ℕ∞) := by
  have hc := card_le_of_isPure hK.isWeakPseudomanifold.isPure
  have := isVertexConnected_of_isPseudomanifold hn hfin hK hb hne
  rwa [(pureBannerNumber_eq_zero_iff hc).mpr (.inl (isPureBanner_of_isFlag hn hc hf)),
    Nat.sub_zero] at this

/-! ### The range of the banner number -/

/-- A connected closed weak pseudomanifold of dimension one is banner or the boundary of a
triangle. -/
theorem isPureBanner_one_or_triangle (hK : IsNormalPseudomanifold K 1) :
    IsPureBanner K 1 ∨ ∃ T : Finset ι, T.card = 3 ∧ K = simplexBoundary T := by
  by_cases h : ∃ T : Finset ι, T.card = 3 ∧ simplexBoundary T ≤ K
  swap
  · push Not at h
    refine .inl ⟨fun W hW _ hc => ?_, h⟩
    obtain ⟨a, b, -, rfl⟩ := card_eq_two.mp hc
    exact hW a (by simp) b (by simp)
  obtain ⟨T, hT, hTK⟩ := h
  refine .inr ⟨T, hT, le_antisymm (fun s hs => ?_) hTK⟩
  have hweak := hK.isWeakPseudomanifold
  have hTmem : ∀ s, s.Nonempty → s ⊆ T → s.card ≤ 2 → s ∈ K := fun s h1 h2 h3 =>
    hTK (mem_simplexBoundary.mpr ⟨h1, Finset.ssubset_iff_subset_ne.mpr ⟨h2, fun h => by
      rw [h, hT] at h3; omega⟩⟩)
  -- a neighbour of a vertex of the triangle lies in the triangle
  have hnb : ∀ a ∈ T, ∀ b, {a, b} ∈ K → b ∈ T := by
    intro a ha b hab
    by_contra hbT
    have hba : a ≠ b := fun h => hbT (h ▸ ha)
    have hc : (T.erase a).card = 2 := by rw [card_erase_of_mem ha, hT]
    obtain ⟨x, y, hxy, hTa⟩ := card_eq_two.mp hc
    have hx : x ∈ T.erase a := by rw [hTa]; simp
    have hy : y ∈ T.erase a := by rw [hTa]; simp
    have hsub : (({ {a, b}, {a, x}, {a, y} } : Finset (Finset ι)) : Set (Finset ι)) ⊆
        K.incidentFacets 1 {a} := by
      have hedge : ∀ z ∈ T.erase a, ({a, z} : Finset ι) ∈ K.incidentFacets 1 {a} := fun z hz =>
        mem_incidentFacets_iff.mpr ⟨hTmem _ (insert_nonempty _ _) (insert_subset ha
          (singleton_subset_iff.mpr (mem_of_mem_erase hz))) card_le_two, by simp,
          card_pair (ne_of_mem_erase hz).symm⟩
      intro s hs
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · exact mem_incidentFacets_iff.mpr ⟨hab, by simp, card_pair hba⟩
      · exact hedge x hx
      · exact hedge y hy
    have hcard : ({ {a, b}, {a, x}, {a, y} } : Finset (Finset ι)).card = 3 := by
      have key : ∀ z ∈ T.erase a, ∀ w, w ≠ z → ({a, w} : Finset ι) ≠ {a, z} := fun z hz w hw h => by
        have h1 : z ∈ ({a, w} : Finset ι) := by rw [h]; simp
        rcases mem_insert.mp h1 with h2 | h2
        · exact ne_of_mem_erase hz h2
        · exact hw (mem_singleton.mp h2).symm
      refine card_eq_three.mpr ⟨_, _, _, key x hx b ?_, key y hy b ?_, key y hy x hxy, rfl⟩
      · exact fun h => hbT (h ▸ mem_of_mem_erase hx)
      · exact fun h => hbT (h ▸ mem_of_mem_erase hy)
    have h2 := (isWeakPseudomanifold_iff.mp hweak).2 (isRidge_iff.mpr
      ⟨hTmem {a} (singleton_nonempty a) (singleton_subset_iff.mpr ha) (by simp), card_singleton a⟩)
    have h3 := Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard, hcard] at h3
    exact absurd (h3.trans h2) (by decide)
  have hsK := K.isRelLowerSet_faces hs
  have hsc := card_le_of_isPure hweak.isPure s hs
  obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < T.card)
  refine mem_simplexBoundary.mpr ⟨hsK.1, Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_,
    fun h => by rw [h, hT] at hsc; omega⟩⟩
  have hpath := hK.isConnectedComplex.2 t x
    (hTmem {t} (singleton_nonempty t) (singleton_subset_iff.mpr ht) (by simp))
    (hsK.2 (singleton_subset_iff.mpr hx) (singleton_nonempty x))
  clear hx
  induction hpath with
  | refl => exact ht
  | tail _ hab ih => exact hnb _ ih _ hab

/-- Links of faces of codimension at least two of normal pseudomanifolds are normal
pseudomanifolds. -/
theorem isNormalPseudomanifold_link (hK : IsNormalPseudomanifold K n) {σ : Finset ι}
    (hσ : σ ∈ augFaces K) (hc : σ.card + 1 ≤ n) :
    IsNormalPseudomanifold (link K σ) (n - σ.card) := by
  induction hm : σ.card generalizing K n σ with
  | zero =>
    rw [card_eq_zero.mp hm, link_empty, Nat.sub_zero]
    exact hK
  | succ m ih =>
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < σ.card)
    have hσK : σ ∈ K := hσ.resolve_left (ne_empty_of_mem hv)
    have hvK : {v} ∈ K := (K.isRelLowerSet_faces hσK).2 (singleton_subset_iff.mpr hv)
      (singleton_nonempty v)
    have hcv := card_erase_add_one hv
    have h1 := ih (hK.link_singleton (by omega) hvK) (σ := σ.erase v) ?_ (by omega) (by omega)
    · rwa [link_link_singleton_erase hv, show n - 1 - m = n - (m + 1) by omega] at h1
    · rcases (σ.erase v).eq_empty_or_nonempty with h0 | h0
      · exact .inl h0
      · exact .inr (erase_mem_link_singleton hσK hv h0)

/-- The banner number of a normal pseudomanifold of dimension `n ≥ 1` is at most `n - 1`
(Section 5 of arXiv:1207.5381). -/
theorem pureBannerNumber_le (hn : 1 ≤ n) (hK : IsNormalPseudomanifold K n) :
    pureBannerNumber K n ≤ n - 1 := by
  refine Nat.sInf_le fun σ hσ hc => ?_
  have h := isNormalPseudomanifold_link hK hσ (by omega)
  rw [show n - σ.card = 1 by omega] at h
  rw [IsPureBannerOrTriangle, show n - σ.card = 1 by omega]
  exact isPureBanner_one_or_triangle h

/-- **Barnette's theorem** for normal simplicial pseudomanifolds (D. Barnette, *Decompositions of
homology manifolds and their graphs*, 1982): the graph of a finite normal pseudomanifold of
dimension `n ≥ 1` is `(n + 1)`-connected. -/
theorem isVertexConnected_succ_of_isNormalPseudomanifold (hn : 1 ≤ n) (hfin : K.faces.Finite)
    (hK : IsNormalPseudomanifold K n) :
    (K.oneSkeleton.induce (Rigidity.vertices K)).IsVertexConnected ((n + 1 : ℕ) : ℕ∞) := by
  refine (isVertexConnected_of_isNormalPseudomanifold hn hfin hK).anti ?_
  have := pureBannerNumber_le hn hK
  exact_mod_cast (by omega : n + 1 ≤ 2 * n - pureBannerNumber K n)

end TopComb.BannerComplexes
