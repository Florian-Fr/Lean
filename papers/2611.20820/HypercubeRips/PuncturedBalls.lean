module

public import HypercubeRips.CodimensionTwo
public import TopComb.Leray.ThetaRelabel

@[expose] public section

/-!
# Punctured Hamming balls, and Theorem 1.1

Sections 4.3 and 4.4 of arXiv:2611.20820.

* `HypercubeRips.lemma_4_7`: for `r ≤ 2` or `n ∈ {r+1, r+2}` the invariants of `VR(B*_{n,r}; r)`
  are `2^r - 1`.
* `HypercubeRips.theorem_1_1`: in the same cases the regularity, the Leray number, the
  collapsibility number and the theta-number of `VR(I_n; r)` are `2^r`.
* `HypercubeRips.theorem_1_1_lew`, `HypercubeRips.theorem_1_1_cochord`: the values of `d'` and of
  the co-chordal cover number.
-/

open Finset TopComb TopComb.Leray HypercubeRips.Point

namespace HypercubeRips

variable {n r : ℕ}

/-! ### Codimension one -/

/-- If `Y` contains with a point its antipode, the faces of `VR(Y; r)` with `n = r + 1` have at most
`#Y / 2` elements. -/
theorem kappa_rips_codim_one_le {Y : Finset (Point (r + 1))} (hY : ∀ x ∈ Y, antipode x ∈ Y)
    {m : ℕ} (hm : #Y ≤ 2 * m) : kappa (rips Y r) ≤ m := by
  refine kappa_le_iff.2 fun σ hσ => ?_
  have h1 : Disjoint σ (σ.image antipode) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
    have := hσ.2 y hy _ hx
    rw [hammingDist_antipode] at this
    omega
  have h2 : σ ∪ σ.image antipode ⊆ Y := union_subset hσ.1 (image_subset_iff.2 fun x hx =>
    hY x (hσ.1 hx))
  have h3 := card_le_card h2
  rw [card_union_of_disjoint h1,
    card_image_of_injective σ (show Function.Injective antipode from flip_injective _)] at h3
  omega

/-- `cochord(H_{r+1,r}) ≤ 2^r`: the graph is a perfect matching with `2^r` edges. -/
theorem cochordalCoverNumber_codim_one_le (r : ℕ) :
    cochordalCoverNumber (farGraph (r + 1) r) ≤ 2 ^ r := by
  let H : Point r → SimpleGraph (Point (r + 1)) := fun t =>
    SimpleGraph.fromEdgeSet {s(rep t, antipode (rep t))}
  have hH : IsCochordalCover (farGraph (r + 1) r) H := by
    refine ⟨fun t u v h => ?_, fun t => isCochordal_of_forall_adj_eq (u := rep t)
      (v := antipode (rep t)) fun x y h => ((SimpleGraph.fromEdgeSet_adj _).1 h).1,
      fun u v h => ?_⟩
    · rcases Sym2.eq_iff.1 ((SimpleGraph.fromEdgeSet_adj _).1 h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [farGraph_adj, hammingDist_antipode]
        exact r.lt_succ_self
      · rw [farGraph_adj, hammingDist_comm, hammingDist_antipode]
        exact r.lt_succ_self
    · obtain rfl := eq_antipode_of_le h
      obtain ⟨t, ht⟩ := exists_eq_rep u
      refine ⟨t, (SimpleGraph.fromEdgeSet_adj _).2 ⟨?_, h.ne⟩⟩
      rcases ht with rfl | rfl
      · rfl
      · rw [antipode_antipode]
        exact Sym2.eq_swap
  simpa using hH.cochordalCoverNumber_le

/-! ### Punctured balls -/

/-- The graph on all points of the cube with the edges of `H_{n,r}` that have both ends in `Y`. -/
def farGraphOn (Y : Finset (Point n)) (r : ℕ) : SimpleGraph (Point n) where
  Adj x y := (farGraph n r).Adj x y ∧ x ∈ Y ∧ y ∈ Y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem farGraphOn_adj {Y : Finset (Point n)} {x y : Point n} :
    (farGraphOn Y r).Adj x y ↔ (farGraph n r).Adj x y ∧ x ∈ Y ∧ y ∈ Y := Iff.rfl

/-- `VR(Y; r)` is induced by `Y` in the independence complex of `H_{n,r}[Y]`. -/
theorem rips_eq_induced_farGraphOn (Y : Finset (Point n)) (r : ℕ) :
    rips Y r = induced (independentFaces (farGraphOn Y r)) Y := by
  ext σ
  simp only [mem_rips, mem_induced, mem_independentFaces, farGraphOn_adj, farGraph_adj, not_and]
  constructor
  · exact fun h => ⟨fun x hx y hy hxy => absurd (h.2 x hx y hy) (not_le.2 hxy), h.1⟩
  · exact fun h => ⟨h.2, fun x hx y hy => not_lt.1 fun hxy => h.1 x hx y hy hxy (h.2 hx) (h.2 hy)⟩

theorem thetaNumber_rips_le_farGraphOn (Y : Finset (Point n)) (r : ℕ) :
    thetaNumber (rips Y r) ≤ thetaNumber (independentFaces (farGraphOn Y r)) := by
  rw [rips_eq_induced_farGraphOn]
  exact thetaNumber_induced_le (isLowerSet_independentFaces _) Y

/-- Lemma 4.7 of arXiv:2611.20820, the upper bound for `r = 1`. -/
theorem thetaNumber_punctured_one_le (n : ℕ) : thetaNumber (rips (punctured n 1) 1) ≤ 1 := by
  have h := chain_rips ℚ (punctured n 1) 1
  refine h.2.2.1.trans (h.2.2.2.trans ((kappa_le_iff (d := 1)).2 fun σ hσ => ?_))
  by_contra hcon
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (not_le.1 hcon)
  obtain ⟨h1, h2⟩ := mem_punctured.1 (hσ.1 hx)
  obtain ⟨h3, h4⟩ := mem_punctured.1 (hσ.1 hy)
  have h5 := hσ.2 x hx y hy
  have h6 := hammingDist_pos.2 h1.symm
  have h7 := hammingDist_pos.2 h3.symm
  have h8 := hammingDist_pos.2 hxy
  have h9 := Nat.even_iff.1 (even_hammingDist_add (origin n) x y)
  omega

/-- Lemma 4.7 of arXiv:2611.20820, the upper bound for `r = 2`. -/
theorem thetaNumber_punctured_two_le (n : ℕ) : thetaNumber (rips (punctured n 2) 2) ≤ 3 := by
  let G := (farGraph n 2).induce (punctured n 2 : Set (Point n))
  have h0 : rips (punctured n 2) 2 = Finset.image Subtype.val '' independentFaces G := by
    ext σ
    constructor
    · intro h
      refine ⟨σ.subtype (· ∈ (punctured n 2 : Set (Point n))), (mem_independentFaces G).2
        fun x hx y hy hxy => ?_, ?_⟩
      · exact absurd (h.2 _ (mem_subtype.1 hx) _ (mem_subtype.1 hy)) (not_le.2 hxy)
      · have h1 := subtype_map_of_mem (p := (· ∈ (punctured n 2 : Set (Point n)))) h.1
        rw [map_eq_image] at h1
        exact h1
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨y, -, rfl⟩ := mem_image.1 hx
        exact y.2
      · simp only [forall_mem_image]
        exact fun x hx y hy => not_lt.1 ((mem_independentFaces G).1 hτ x hx y hy)
  obtain ⟨h1, h2⟩ := lemma_4_1 G
  rw [h0, thetaNumber_image Subtype.val_injective (isLowerSet_independentFaces G)]
  refine h1.trans (h2.trans ?_)
  have h3 : mu G ≤ 2 := (mu_le_iff (d := 2)).2 fun a b hab T hT hT' => by
    have hP : ∀ x : (punctured n 2 : Set (Point n)), x.1 ≠ origin n ∧
        hammingDist (origin n) x.1 ≤ 2 := fun x => mem_punctured.1 x.2
    have h4 : origin n ∉ T.image Subtype.val := fun h => by
      obtain ⟨x, -, hx⟩ := mem_image.1 h
      exact (hP x).1 hx
    have hT1 : ∀ x ∈ T, ∀ y ∈ T, hammingDist x.1 y.1 ≤ 2 := fun x hx y hy =>
      not_lt.1 ((mem_independentFaces G).1 hT x hx y hy)
    have h5 := card_le_three (a := a.1) (b := b.1) hab
      (T := insert (origin n) (T.image Subtype.val)) ?_ ?_
    · rw [card_insert_of_notMem h4, card_image_of_injective _ Subtype.val_injective] at h5
      omega
    · simp only [forall_mem_insert, forall_mem_image, hammingDist_self]
      exact ⟨⟨Nat.zero_le _, fun x _ => (hP x).2⟩, fun x hx =>
        ⟨hammingDist_comm _ (origin n) ▸ (hP x).2, hT1 x hx⟩⟩
    · simp only [forall_mem_insert, forall_mem_image]
      refine ⟨⟨hammingDist_comm _ (origin n) ▸ (hP a).2, hammingDist_comm _ (origin n) ▸ (hP b).2⟩,
        fun x hx => ?_⟩
      obtain ⟨-, -, h6, h7⟩ := hT' x hx
      exact ⟨hammingDist_comm x.1 a.1 ▸ not_lt.1 h6, hammingDist_comm x.1 b.1 ▸ not_lt.1 h7⟩
  exact (add_le_add_left h3 1).trans_eq (by norm_num)

/-- Lemma 4.7 of arXiv:2611.20820, the upper bound for `n = r + 1`. -/
theorem thetaNumber_punctured_codim_one_le (r : ℕ) :
    thetaNumber (rips (punctured (r + 1) r) r) ≤ (2 ^ r - 1 : ℕ) := by
  have h := chain_rips ℚ (punctured (r + 1) r) r
  have h0 : hammingDist (origin (r + 1)) (antipode (origin (r + 1))) = r + 1 :=
    hammingDist_antipode _
  have h1 : punctured (r + 1) r = univ \ {origin (r + 1), antipode (origin (r + 1))} := by
    ext x
    simp only [mem_punctured, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    refine and_congr_right fun _ => ⟨?_, fun h2 => ?_⟩
    · rintro h2 rfl
      omega
    · exact Nat.lt_succ_iff.1 (lt_of_not_ge fun h3 => h2 (eq_antipode_of_le h3))
  refine h.2.2.1.trans (h.2.2.2.trans (kappa_rips_codim_one_le (fun x hx => ?_) ?_))
  · simp only [h1, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hx ⊢
    exact ⟨fun e => hx.2 (by rw [← e, antipode_antipode]), fun e => hx.1 (flip_injective _ e)⟩
  · have h2 : origin (r + 1) ≠ antipode (origin (r + 1)) := fun e => by
      rw [← e, hammingDist_self] at h0
      omega
    rw [h1, card_sdiff_of_subset (subset_univ _), card_pair h2, card_univ]
    have h3 : Fintype.card (Point (r + 1)) = 2 ^ r * 2 := by simp [pow_succ]
    omega

/-- Lemma 4.7 of arXiv:2611.20820, the upper bound for `n = r + 2`: the graph `P_p` for the pair `p`
of `0` has no edge inside the punctured ball. -/
theorem thetaNumber_punctured_codim_two_le (r : ℕ) :
    thetaNumber (rips (punctured (r + 2) r) r) ≤ (2 ^ r - 1 : ℕ) := by
  refine (thetaNumber_rips_le_farGraphOn _ _).trans
    ((thetaNumber_le_cochordalCoverNumber _).trans ?_)
  let H : {t : Point r // t ≠ origin r} → SimpleGraph (Point (r + 2)) := fun t =>
    { Adj := fun x y => (pairGraph t.1).Adj x y ∧ x ∈ punctured (r + 2) r ∧ y ∈ punctured (r + 2) r
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have h0 : (Fin.snoc (rep (origin r)) false : Point (r + 2)) = origin (r + 2) := by
    ext i
    refine Fin.lastCases (by simp [origin]) (fun i => ?_) i
    rw [Fin.snoc_castSucc, rep]
    exact Fin.cases rfl (fun _ => rfl) i
  have h1 : ∀ x ∈ pairClique (origin r), x ∉ punctured (r + 2) r := by
    rintro x (rfl | rfl) hx
    · exact (mem_punctured.1 hx).1 h0
    · have h2 := (mem_punctured.1 hx).2
      rw [← h0, hammingDist_snoc, hammingDist_antipode] at h2
      omega
  have h2 : (Fin.snoc (antipode (rep (origin r))) true : Point (r + 2)) ∉ punctured (r + 2) r :=
    fun hx => by
      have h2 := (mem_punctured.1 hx).2
      rw [← h0, hammingDist_snoc, hammingDist_antipode] at h2
      omega
  have hH : IsCochordalCover (farGraphOn (punctured (r + 2) r) r) H := by
    refine ⟨fun t x y h => ⟨pairGraph_le _ h.1, h.2⟩, fun t => (isCochordal_pairGraph t.1).restrict
      (Y := (punctured (r + 2) r : Set (Point (r + 2)))) fun _ _ => Iff.rfl, fun x y h => ?_⟩
    obtain ⟨t, ht⟩ := (isCochordalCover_pairGraph r).cover x y h.1
    refine ⟨⟨t, ?_⟩, ht, h.2⟩
    rintro rfl
    rcases ht with ht | ⟨-, ht | ht⟩
    · rcases Sym2.eq_iff.1 ht with ⟨-, h3⟩ | ⟨h3, -⟩
      · exact h2 (h3 ▸ h.2.2)
      · exact h2 (h3 ▸ h.2.1)
    · exact h1 _ ht h.2.1
    · exact h1 _ ht h.2.2
  refine hH.cochordalCoverNumber_le.trans_eq ?_
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp

/-- **Lemma 4.7 of arXiv:2611.20820**: if `r ∈ {1, 2}` or `n ∈ {r + 1, r + 2}`, with `n > r`, then
the induced matching number of `H_{n,r}[B*_{n,r}]` and the Leray number, the collapsibility number
and the theta-number of `VR(B*_{n,r}; r)` are `2^r - 1`. -/
theorem lemma_4_7 (k : Type*) [Field k] (h : r < n)
    (hc : r = 1 ∨ r = 2 ∨ n = r + 1 ∨ n = r + 2) :
    inducedMatchingNumber ((farGraph n r).induce (punctured n r : Set (Point n))) =
        (2 ^ r - 1 : ℕ) ∧
      leray k (rips (punctured n r) r) = (2 ^ r - 1 : ℕ) ∧
      collapsibilityNumber (rips (punctured n r) r) = (2 ^ r - 1 : ℕ) ∧
      thetaNumber (rips (punctured n r) r) = (2 ^ r - 1 : ℕ) := by
  have h1 : thetaNumber (rips (punctured n r) r) ≤ (2 ^ r - 1 : ℕ) := by
    rcases hc with rfl | rfl | rfl | rfl
    · simpa using thetaNumber_punctured_one_le n
    · simpa using thetaNumber_punctured_two_le n
    · exact thetaNumber_punctured_codim_one_le r
    · exact thetaNumber_punctured_codim_two_le r
  have h2 := chain_rips k (punctured n r) r
  have h3 := (proposition_3_9 k h).1.1
  have h4 := h2.1.trans (h2.2.1.trans h1)
  refine ⟨le_antisymm (ENat.forall_natCast_le_iff_le.1 fun m hm => ?_) ?_, le_antisymm h4 h3,
    le_antisymm (h2.2.1.trans h1) (h3.trans h2.1),
    le_antisymm h1 (h3.trans (h2.1.trans h2.2.1))⟩
  · obtain ⟨a, b, h5, h6⟩ := le_inducedMatchingNumber_iff.1 hm
    refine (le_leray_rips k (fun i => (a i).2) (fun i => (b i).2) h5 fun i j hij => ?_).trans h4
    simpa only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, farGraph_adj, not_lt]
      using h6 i j hij
  · obtain ⟨a, b, ha, hb, h5, h6⟩ := exists_pairs_punctured h
    refine le_inducedMatchingNumber_iff.2 ⟨fun i => ⟨a i, ha i⟩, fun i => ⟨b i, hb i⟩, h5,
      fun i j hij => ?_⟩
    simpa only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, farGraph_adj, not_lt]
      using h6 i j hij

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1 of arXiv:2611.20820**. Let `n > r ≥ 1` and `r ∈ {1, 2}` or `n ∈ {r + 1, r + 2}`.
Over every field `k` the regularity `reg(S/I)`, the Leray number, the collapsibility number and the
theta-number of `VR(I_n; r)` are `2^r`. -/
theorem theorem_1_1 (k : Type*) [Field k] (h : r < n)
    (hc : r = 1 ∨ r = 2 ∨ n = r + 1 ∨ n = r + 2) :
    faceRingRegularity k (cubeRips n r) (isLowerSet_rips univ r) = 2 ^ r ∧
      leray k (cubeRips n r) = 2 ^ r ∧ collapsibilityNumber (cubeRips n r) = 2 ^ r ∧
      thetaNumber (cubeRips n r) = 2 ^ r :=
  eq_two_pow_of_thetaNumber_le k h (proposition_3_9_a k h (lemma_4_7 k h hc).2.2.2).2.2.le

/-- **Theorem 1.1 of arXiv:2611.20820**, Lew's invariant: `d'(VR(I_n; r)) = 2^r` for `n > r` if
`r ∈ {1, 2}` or `n = r + 1`. -/
theorem theorem_1_1_lew (h : r < n) (hc : r = 1 ∨ r = 2 ∨ n = r + 1) :
    lewNumber (cubeRips n r) = 2 ^ r := by
  rcases hc with rfl | rfl | rfl
  · simpa using (proposition_4_2 ℚ h).2.2.2.2.2
  · rw [(theorem_4_3 ℚ h).2.2.2.2.2]
    norm_num
  · refine (eq_two_pow_of_lewNumber_le ℚ h ((lewNumber_le_kappa _).trans ?_)).2.2.2.2
    exact_mod_cast kappa_rips_codim_one_le (m := 2 ^ r) (fun _ _ => mem_univ _)
      (by simp [pow_succ'])

/-- **Theorem 1.1 of arXiv:2611.20820**, co-chordal covers: `cochord(H_{n,r}) = 2^r` for `n > r` if
`r = 1` or `n ∈ {r + 1, r + 2}`. -/
theorem theorem_1_1_cochord (h : r < n) (hc : r = 1 ∨ n = r + 1 ∨ n = r + 2) :
    cochordalCoverNumber (farGraph n r) = 2 ^ r := by
  refine le_antisymm ?_ ?_
  · rcases hc with rfl | rfl | rfl
    · simpa using cochordalCoverNumber_farGraph_one n
    · exact cochordalCoverNumber_codim_one_le r
    · exact cochordalCoverNumber_codim_two_le r
  · have h1 := (theorem_3_2 ℚ h)
    rw [h1.2.2.1] at h1
    have h2 := thetaNumber_le_cochordalCoverNumber (farGraph n r)
    rw [← proposition_3_1_flag] at h2
    exact h1.2.1.trans (h1.2.2.2.1.trans (h1.2.2.2.2.trans h2))

end HypercubeRips
