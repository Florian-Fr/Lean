module

public import HypercubeRips.Links

@[expose] public section

/-!
# The scales one and two

Section 4.1 of arXiv:2611.20820.

* `HypercubeRips.mu G`: the maximum, over the edges `ab` of `G`, of the sizes of the independent
  sets without vertices in the closed neighbourhoods of `a` and `b`.
* `HypercubeRips.lemma_4_1`: `θ(Ind G) ≤ d'(Ind G) ≤ μ(G) + 1`, with equality for perfect matchings
  (`HypercubeRips.lemma_4_1_matching`).
* `HypercubeRips.proposition_4_2`, `HypercubeRips.theorem_4_3`: the values for `r = 1` and `r = 2`.
-/

open Finset TopComb TopComb.Leray HypercubeRips.Point

namespace HypercubeRips

/-! ### Common non-neighbours of an edge -/

section Graph

variable {V : Type*} {G : SimpleGraph V}

/-- The number `μ(G)`: the maximum over all edges `ab` of `G` of the greatest size of an independent
set that contains none of `a`, `b` and no neighbour of `a` or `b`. The value is `0` if there is no
edge. -/
noncomputable def mu (G : SimpleGraph V) : ℕ∞ :=
  ⨆ (a : V) (b : V) (_ : G.Adj a b) (T : Finset V)
    (_ : T ∈ independentFaces G ∧ ∀ x ∈ T, x ≠ a ∧ x ≠ b ∧ ¬ G.Adj x a ∧ ¬ G.Adj x b), (#T : ℕ∞)

theorem mu_le_iff {d : ℕ} : mu G ≤ d ↔ ∀ a b, G.Adj a b → ∀ T ∈ independentFaces G,
    (∀ x ∈ T, x ≠ a ∧ x ≠ b ∧ ¬ G.Adj x a ∧ ¬ G.Adj x b) → #T ≤ d := by
  simp [mu, iSup_le_iff]

/-- **Lemma 4.1 of arXiv:2611.20820**: `θ(Ind G) ≤ d'(Ind G) ≤ μ(G) + 1`. -/
theorem lemma_4_1 [Finite V] [DecidableEq V] (G : SimpleGraph V) :
    thetaNumber (independentFaces G) ≤ lewNumber (independentFaces G) ∧
      lewNumber (independentFaces G) ≤ mu G + 1 := by
  refine ⟨thetaNumber_le_lewNumber (isLowerSet_independentFaces G) (Set.toFinite _)
    (empty_mem_independentFaces G), ?_⟩
  rcases eq_or_ne (mu G) ⊤ with h | h
  · simp [h]
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h
  rw [← hd]
  refine (lewNumber_le_iff (d := d + 1)).2 fun k v τ hv => ?_
  obtain ⟨p, q, hp, h1, h2, h3⟩ := (exists_isExclusionSequence_independentFaces_iff G).1 ⟨v, τ, hv⟩
  obtain _ | k := k
  · exact Nat.zero_le _
  have h4 := mu_le_iff.1 hd.ge (p (Fin.last k)) (q (Fin.last k)) (h2 _)
    (univ.image fun i : Fin k => p i.castSucc) (by
      rw [mem_independentFaces]
      simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
      exact fun i j => h1 _ _) (by
      simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
      refine fun i => ⟨fun e => (Fin.castSucc_lt_last i).ne (hp e), fun e => ?_, h1 _ _,
        h3 _ _ (Fin.castSucc_lt_last i)⟩
      exact h1 (Fin.last k) i.castSucc (e ▸ h2 (Fin.last k)))
  rw [card_image_of_injective _ fun i j e => Fin.castSucc_injective k (hp e), card_univ,
    Fintype.card_fin] at h4
  omega

/-- **Lemma 4.1 of arXiv:2611.20820** for perfect matchings: if every vertex of `G` has exactly one
neighbour and `G` has `m ≥ 1` edges, then `θ(Ind G) = d'(Ind G) = μ(G) + 1 = m`. -/
theorem lemma_4_1_matching [Finite V] [DecidableEq V] (hG : ∀ v, ∃! w, G.Adj v w) {m : ℕ}
    (hm : 1 ≤ m) (hcard : G.edgeSet.encard = m) :
    thetaNumber (independentFaces G) = m ∧ lewNumber (independentFaces G) = m ∧
      mu G + 1 = m := by
  have := Fintype.ofFinite V
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  choose f hf hf' using hG
  have h1 : ∀ T ∈ independentFaces G, #T ≤ m := fun T hT => by
    rw [mem_independentFaces] at hT
    have h2 : Set.InjOn (fun v => s(v, f v)) (T : Set V) := fun x hx y hy e => by
      rcases Sym2.eq_iff.1 e with ⟨h3, -⟩ | ⟨h3, h4⟩
      · exact h3
      · exact (hT y hy x hx (h3 ▸ hf y)).elim
    have h3 := h2.encard_image
    rw [Set.encard_coe_eq_coe_finsetCard] at h3
    have h4 := Set.encard_le_encard (show (fun v => s(v, f v)) '' (T : Set V) ⊆ G.edgeSet by
      rintro _ ⟨v, -, rfl⟩
      exact hf v)
    rw [h3, hcard] at h4
    exact_mod_cast h4
  have h2 : (m : ℕ∞) ≤ inducedMatchingNumber G := by
    have h3 : (⊤ : G.Subgraph).IsMatching := fun v _ => ⟨f v, hf v, hf' v⟩
    have h4 : (⊤ : G.Subgraph).IsInduced := fun _ _ _ _ h => h
    have h5 := le_iSup₂ (f := fun (M : G.Subgraph) (_ : M.IsMatching ∧ M.IsInduced) =>
      M.edgeSet.encard) ⊤ ⟨h3, h4⟩
    rw [SimpleGraph.Subgraph.edgeSet_top, hcard] at h5
    exact h5
  have h3 : (m : ℕ∞) ≤ thetaNumber (independentFaces G) := by
    obtain ⟨h4, h5, h6, -⟩ := theorem_1_2 ℚ G
    refine h2.trans (h4.trans (h5.trans (h6.trans (le_of_eq ?_))))
    congr!
  have h4 : mu G ≤ (m - 1 : ℕ) := mu_le_iff.2 fun a b hab T hT hT' => by
    have h5 := h1 (insert a T) ((mem_independentFaces G).2 fun x hx y hy hxy => ?_)
    · rw [card_insert_of_notMem fun h => (hT' a h).1 rfl] at h5
      omega
    · rcases mem_insert.1 hx with h6 | h6 <;> rcases mem_insert.1 hy with h7 | h7
      · exact hxy.ne (h6.trans h7.symm)
      · exact (hT' y h7).2.2.1 (h6 ▸ hxy.symm)
      · exact (hT' x h6).2.2.1 (h7 ▸ hxy)
      · exact (mem_independentFaces G).1 hT x h6 y h7 hxy
  obtain ⟨h5, h6⟩ := lemma_4_1 G
  have h7 : mu G + 1 ≤ m := (add_le_add_left h4 1).trans (by norm_cast; omega)
  exact ⟨le_antisymm (h5.trans (h6.trans h7)) h3, le_antisymm (h6.trans h7) (h3.trans h5),
    le_antisymm h7 (h3.trans (h5.trans h6))⟩

end Graph

variable {n r : ℕ}

/-! ### Scale one -/

/-- The sum of the three distances between three points is even. -/
theorem even_hammingDist_add (x y z : Point n) :
    Even (hammingDist x y + hammingDist y z + hammingDist x z) := by
  rw [hammingDist_eq_card, hammingDist_eq_card, hammingDist_eq_card, card_filter, card_filter,
    card_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine even_sum _ fun i _ => ?_
  cases x i <;> cases y i <;> cases z i <;> decide

/-- Faces of `VR(I_n; 1)` have at most two vertices. -/
theorem kappa_cubeRips_one (n : ℕ) : kappa (cubeRips n 1) ≤ 2 := by
  refine (kappa_le_iff (d := 2)).2 fun σ hσ => ?_
  by_contra hcon
  obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3⟩ := two_lt_card.1 (not_le.1 hcon)
  rw [mem_cubeRips] at hσ
  have h4 := hσ x hx y hy
  have h5 := hσ y hy z hz
  have h6 := hσ x hx z hz
  have h7 := hammingDist_pos.2 h1
  have h8 := hammingDist_pos.2 h2
  have h9 := hammingDist_pos.2 h3
  have := even_hammingDist_add x y z
  rw [Nat.even_iff] at this
  omega

/-- **Proposition 4.2 of arXiv:2611.20820**, the cover: the edges of `H_{n,1}` that meet the points
of even weight, and those that meet the points of odd weight, form two co-chordal subgraphs. -/
theorem cochordalCoverNumber_farGraph_one (n : ℕ) : cochordalCoverNumber (farGraph n 1) ≤ 2 := by
  let A : Fin 2 → Set (Point n) := fun j => {x | hammingDist (origin n) x % 2 = j}
  have hA : ∀ j, (farGraph n 1).IsClique (A j) := fun j x hx y hy hxy => by
    have h1 := Nat.even_iff.1 (even_hammingDist_add (origin n) x y)
    have h2 := hammingDist_pos.2 hxy
    have hx' : hammingDist (origin n) x % 2 = j := hx
    have hy' : hammingDist (origin n) y % 2 = j := hy
    rw [farGraph_adj]
    omega
  let P : Fin 2 → SimpleGraph (Point n) := fun j =>
    { Adj := fun x y => (farGraph n 1).Adj x y ∧ (x ∈ A j ∨ y ∈ A j)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hP : IsCochordalCover (farGraph n 1) P :=
    ⟨fun _ _ _ h => h.1, fun j => isCochordal_of_forall_adj_mem (A := A j)
      (fun x hx y hy hxy => ⟨hA j hx hy hxy, .inl hx⟩) fun _ _ h => h.2,
      fun x y h => ⟨⟨hammingDist (origin n) x % 2, Nat.mod_lt _ two_pos⟩, h, .inl rfl⟩⟩
  simpa using hP.cochordalCoverNumber_le

/-- If `d'(VR(I_n; r)) ≤ 2^r` and `r < n`, then the regularity, the Leray number, the collapsibility
number, the theta-number and `d'` of `VR(I_n; r)` are `2^r`. -/
theorem eq_two_pow_of_lewNumber_le (k : Type*) [Field k] (h : r < n)
    (hd : lewNumber (cubeRips n r) ≤ 2 ^ r) :
    faceRingRegularity k (cubeRips n r) (isLowerSet_rips univ r) = 2 ^ r ∧
      leray k (cubeRips n r) = 2 ^ r ∧ collapsibilityNumber (cubeRips n r) = 2 ^ r ∧
      thetaNumber (cubeRips n r) = 2 ^ r ∧ lewNumber (cubeRips n r) = 2 ^ r := by
  have h1 := (chain_rips k (univ : Finset (Point n)) r).2.2.1
  obtain ⟨h2, h3, h4, h5⟩ := eq_two_pow_of_thetaNumber_le k h (h1.trans hd)
  exact ⟨h2, h3, h4, h5, le_antisymm hd (h5.ge.trans h1)⟩

/-- **Proposition 4.2 of arXiv:2611.20820**: for `n ≥ 2` the numbers `im(H_{n,1})`,
`cochord(H_{n,1})` and the Leray number, the collapsibility number, the theta-number and `d'` of
`VR(I_n; 1)` are `2`.
-/
theorem proposition_4_2 (k : Type*) [Field k] (h : 2 ≤ n) :
    inducedMatchingNumber (farGraph n 1) = 2 ∧ cochordalCoverNumber (farGraph n 1) = 2 ∧
      leray k (cubeRips n 1) = 2 ∧ collapsibilityNumber (cubeRips n 1) = 2 ∧
      thetaNumber (cubeRips n 1) = 2 ∧ lewNumber (cubeRips n 1) = 2 := by
  have h1 := eq_two_pow_of_lewNumber_le (r := 1) k h
    ((lewNumber_le_kappa _).trans ((kappa_cubeRips_one n).trans_eq (pow_one _).symm))
  have h2 := corollary_3_4 (r := 1) h
  simp only [pow_one] at h1 h2
  refine ⟨h2, le_antisymm (cochordalCoverNumber_farGraph_one n) ?_, h1.2⟩
  have h3 := thetaNumber_le_cochordalCoverNumber (farGraph n 1)
  rw [← proposition_3_1_flag, h1.2.2.2.1] at h3
  exact h3

/-! ### Scale two -/

/-- Three points and the set of coordinates: if `X` and `D` are the sets in which `x` and `b` differ
from `a`, then `d(a, x) + d(b, x) = #D + 2 #(X \ D)`. -/
theorem hammingDist_add_eq (a b x : Point n) : hammingDist a x + hammingDist b x =
    hammingDist a b + 2 * #(diff a x \ diff a b) := by
  have h : #(diff a x \ diff a b) = ∑ i, if a i ≠ x i ∧ a i = b i then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext i
    simp [mem_diff]
  rw [h, hammingDist_eq_card, hammingDist_eq_card, hammingDist_eq_card, card_filter, card_filter,
    card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases a i <;> cases b i <;> cases x i <;> decide

/-- **Theorem 4.3 of arXiv:2611.20820**, the count: if `d(a, b) ≥ 3` and `T` is a set of points at
distance at most `2` from `a`, from `b` and from each other, then `T` has at most three elements. -/
theorem card_le_three {a b : Point n} (hab : 2 < hammingDist a b) {T : Finset (Point n)}
    (hT : ∀ x ∈ T, ∀ y ∈ T, hammingDist x y ≤ 2)
    (hT' : ∀ x ∈ T, hammingDist a x ≤ 2 ∧ hammingDist b x ≤ 2) : #T ≤ 3 := by
  set D := diff a b with hD
  have hDc : #D = hammingDist a b := card_diff a b
  have h1 : ∀ x ∈ T, diff a x ⊆ D ∧ #D ≤ 4 ∧ #D ≤ 2 + hammingDist a x := fun x hx => by
    have h2 := hammingDist_add_eq a b x
    rw [← hD] at h2
    obtain ⟨h3, h4⟩ := hT' x hx
    refine ⟨sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by omega)), by omega, by omega⟩
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hD4 := (h1 x₀ hx₀).2.1
  have hinj : Function.Injective fun x : Point n => diff a x := fun x y e => by
    rw [← flip_diff a x, show diff a x = diff a y from e, flip_diff]
  let F := T.image fun x => diff a x
  have hF : ∀ X ∈ F, X ⊆ D ∧ #X ≤ 2 ∧ #D ≤ 2 + #X := by
    intro X hX
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hX
    exact ⟨(h1 x hx).1, (hT' x hx).1, (h1 x hx).2.2⟩
  let F' := F.image fun X => D \ X
  have hdisj : Disjoint F F' := by
    rw [disjoint_left]
    rintro X hX hX'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hX
    obtain ⟨Y, hY, hYX⟩ := mem_image.1 hX'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hY
    have h2 : D ⊆ diff x y := fun i hi => by
      have h3 : i ∈ diff a x ↔ ¬ i ∈ diff a y := by
        rw [← show D \ diff a y = diff a x from hYX, mem_sdiff]
        exact and_iff_right hi
      rw [mem_diff, mem_diff] at h3
      rw [mem_diff]
      cases h4 : a i <;> cases h5 : x i <;> cases h6 : y i <;> simp_all
    have h3 := card_le_card h2
    have h4 := hT x hx y hy
    have h5 := card_diff x y
    omega
  have hF' : #F' = #F := card_image_of_injOn fun X hX Y hY e => by
    have h2 := congrArg (D \ ·) (show D \ X = D \ Y from e)
    simpa [Finset.sdiff_sdiff_eq_self, (hF X hX).1, (hF Y hY).1] using h2
  have hTF : #F = #T := card_image_of_injective _ hinj
  have hsub : F ∪ F' ⊆ (Icc (#D - 2) 2).biUnion fun j => powersetCard j D := by
    intro X hX
    rcases mem_union.1 hX with hX | hX
    · obtain ⟨h2, h3, h4⟩ := hF X hX
      exact mem_biUnion.2 ⟨#X, mem_Icc.2 ⟨by omega, h3⟩, mem_powersetCard.2 ⟨h2, rfl⟩⟩
    · obtain ⟨Y, hY, rfl⟩ := mem_image.1 hX
      obtain ⟨h2, h3, h4⟩ := hF Y hY
      have h5 := card_sdiff_add_card_eq_card h2
      exact mem_biUnion.2 ⟨#(D \ Y), mem_Icc.2 ⟨by omega, by omega⟩,
        mem_powersetCard.2 ⟨sdiff_subset, rfl⟩⟩
  have h2 := (card_le_card hsub).trans card_biUnion_le
  rw [card_union_of_disjoint hdisj, hF', hTF] at h2
  have h3 : #D = 3 ∨ #D = 4 := by omega
  rcases h3 with h3 | h3 <;> simp only [card_powersetCard, h3] at h2
  · have : ∑ j ∈ Icc (3 - 2) 2, Nat.choose 3 j = 6 := by decide
    omega
  · have : ∑ j ∈ Icc (4 - 2) 2, Nat.choose 4 j = 6 := by decide
    omega

/-- `μ(H_{n,2}) ≤ 3`. -/
theorem mu_farGraph_two_le (n : ℕ) : mu (farGraph n 2) ≤ 3 := by
  refine (mu_le_iff (d := 3)).2 fun a b hab T hT hT' => card_le_three hab ?_ fun x hx => ?_
  · simpa only [mem_independentFaces, farGraph_adj, not_lt] using hT
  · obtain ⟨-, -, h1, h2⟩ := hT' x hx
    rw [farGraph_adj, not_lt, hammingDist_comm] at h1 h2
    exact ⟨h1, h2⟩

/-- **Theorem 4.3 of arXiv:2611.20820**, the upper bound: `θ(VR(Y; 2)) ≤ 4` for every set `Y` of
points. -/
theorem theorem_4_3_le (Y : Finset (Point n)) : thetaNumber (rips Y 2) ≤ 4 := by
  obtain ⟨h1, h2⟩ := lemma_4_1 (farGraph n 2)
  rw [← proposition_3_1_flag] at h1 h2
  exact (thetaNumber_rips_mono (subset_univ Y)).trans (h1.trans (h2.trans
    ((add_le_add_left (mu_farGraph_two_le n) 1).trans_eq (by norm_num))))

/-- **Theorem 4.3 of arXiv:2611.20820**: for `n ≥ 3` the numbers `im(H_{n,2})`, `reg(S/I)`,
`L_k(VR(I_n; 2))`, `C(VR(I_n; 2))`, `θ(VR(I_n; 2))` and `d'(VR(I_n; 2))` are `4`. -/
theorem theorem_4_3 (k : Type*) [Field k] (h : 3 ≤ n) :
    inducedMatchingNumber (farGraph n 2) = 4 ∧
      faceRingRegularity k (cubeRips n 2) (isLowerSet_rips univ 2) = 4 ∧
      leray k (cubeRips n 2) = 4 ∧ collapsibilityNumber (cubeRips n 2) = 4 ∧
      thetaNumber (cubeRips n 2) = 4 ∧ lewNumber (cubeRips n 2) = 4 := by
  obtain ⟨-, h2⟩ := lemma_4_1 (farGraph n 2)
  rw [← proposition_3_1_flag] at h2
  have h3 : ((2 : ℕ∞) ^ 2) = 4 := by norm_num
  have h1 := eq_two_pow_of_lewNumber_le (r := 2) k h (h2.trans
    ((add_le_add_left (mu_farGraph_two_le n) 1).trans_eq (by norm_num)))
  have h4 := corollary_3_4 (r := 2) h
  rw [h3] at h1 h4
  exact ⟨h4, h1⟩

end HypercubeRips
