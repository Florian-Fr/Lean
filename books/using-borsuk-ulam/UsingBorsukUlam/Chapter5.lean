module

public import TopComb.Kneser.Sarkaria
public import TopComb.Tverberg.Tverberg
public import TopComb.Tverberg.AffineColored
public import TopComb.Index.JoinBounds
public import TopComb.Index.FreeComplexIndex
public import TopComb.Index.DeletedProductTest
public import TopComb.Index.CrosspolytopeHomeomorph
public import TopComb.Index.EuclideanDeletedJoin
public import TopComb.Index.EmbeddingTest
public import TopComb.Index.PFoldDeletedJoin
public import TopComb.Index.QuotientJoinIndex
public import TopComb.Dimension.Dold
public import TopComb.Simplicial.BierComplex

/-!
# Chapter 5: `ℤ₂`-maps and nonembeddability (Sections 5.1–5.6)

Statements of Sections 5.1–5.6 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (pp. 88–118).

Conventions:
* A `ℤ₂`-space is a topological space with an action of `ℤˣ`; the element `-1` acts as the
  involution `ν`. A `ℤ₂`-map is an `EquivariantMap ℤˣ`. The sphere `S^n` (`Examples.Sphere n`)
  carries the antipodal action.
* The `ℤ₂`-index is `TopComb.Z2.ind : WithBot ℕ∞`: `⊥` stands for the index `-1` of the empty
  space and `⊤` for `∞`. The inequality of Proposition 5.3.2(iii) is stated through
  `WithBot.succ`, which sends `-1` to `0`.
* The join `X * Y` of two spaces is `TopComb.QuotientJoin X Y`, the quotient of
  `X × Y × [0, 1]` of Definition 4.2.3; for `ℤ₂`-spaces `ℤ₂` acts by
  `g • [x, y, t] = [g • x, g • y, t]`.
* "`X` is `k`-connected" is `IsConnBelow (k + 1) X`.
* Complexes on the vertices of a simplex are `TopComb.Cx N` (faces on `Fin (N + 1)`), with
  polyhedron `‖K‖ = K.space ⊆ ℝ^{N+1}` and the closed faces `face σ`. A map on `‖K‖` is a map
  `ℝ^{N+1} → ℝ^d` continuous on `‖K‖` (or a continuous map `K.space → ℝ^d`). The deleted product
  `‖K‖²_Δ` is `Z2.DeletedProduct K`, the polyhedron of the deleted join `K^{*2}_Δ` is
  `Z2.complexDeletedJoin K`, and that of `(σ^n)^{*2}_Δ` is `Z2.SimplexDeletedJoin n`.
* In Lemma 5.5.2 the deleted join `K^{*2}_Δ` of a TauCeti complex is
  `PFoldDeletedJoin.deletedJoinTwo (Fin 2) K`, on two copies of the vertices, with the
  permutations of `Fin 2` acting on the copies.
* Simplicial `ℤ₂`-complexes in Proposition 5.3.2(iii), (v) are finite TauCeti complexes with a
  simplicial action of `ℤˣ` on the vertices, acting on the realization through
  `realizationMulAction`; "free" means free on the realization.
* In Section 5.6 a simplicial complex on the ground set `[n]` is, as in the book, a hereditary
  system `K` of subsets of `[n] = Fin n` (`IsLowerSet K`). The Bier sphere `Bier_n(K)` is
  `TopComb.Bier.bierComplex K`, on the vertex set `[n] × [2] = Fin n ⊕ Fin n`; its face `F ⊎ G`
  is `F.disjSum G`, and `[n] \ H` is `Hᶜ`.
-/

@[expose] public section

namespace UsingBorsukUlam

open TopComb TopComb.Z2 Examples Finset

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-! ### Section 5.1 -/

/-- **Theorem 5.1.1** (Van Kampen–Flores theorem), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 89. For `d ≥ 1`, every continuous map from the `d`-skeleton `K` of the `(2d+2)`-simplex to
`ℝ^{2d}` maps some two disjoint faces of `K` to sets that meet. -/
theorem theorem_5_1_1 {d : ℕ} (_hd : 1 ≤ d) (f : (Fin (2 * d + 2 + 1) → ℝ) → Fin (2 * d) → ℝ)
    (hf : ContinuousOn f ((Cx.full (2 * d + 2)).skel d).space) :
    ∃ F₁ F₂ : Finset (Fin (2 * d + 2 + 1)), F₁ ∈ ((Cx.full (2 * d + 2)).skel d).faces ∧
      F₂ ∈ ((Cx.full (2 * d + 2)).skel d).faces ∧ Disjoint F₁ F₂ ∧
      (f '' face F₁ ∩ f '' face F₂).Nonempty := by
  have hc : KGColorable 2 1 ((Cx.full (2 * d + 2)).skel d) (Cx.full (2 * d + 2)) := by
    unfold KGColorable
    rw [familyColorable_one_iff, Cx.minNonfaces_skel]
    intro σ hσ hdisj
    have h0 : (σ 0).card = d + 2 := hσ 0
    have h1 : (σ 1).card = d + 2 := hσ 1
    have hu := card_union_of_disjoint (hdisj 0 1 (by decide))
    have hle := card_le_univ (σ 0 ∪ σ 1)
    simp only [Fintype.card_fin] at hle
    omega
  obtain ⟨σ, hσ, hdisj, y, hy⟩ := exists_tverberg_of_kgColorable_simplex (r := 2) (k := 1)
    Nat.prime_two.isPrimePow (by omega) _ hc f hf
  exact ⟨σ 0, σ 1, hσ 0, hσ 1, hdisj 0 1 (by decide), y, hy 0, hy 1⟩

/-- **Theorem 5.1.2** (topological Radon theorem), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 89. For every continuous map `f : ‖σ^{d+1}‖ → ℝ^d` there are two disjoint faces `F₁`, `F₂` of
`σ^{d+1}` with `f(F₁) ∩ f(F₂) ≠ ∅`. -/
theorem theorem_5_1_2 {d : ℕ} (f : (Fin (d + 1 + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex (d + 1))) :
    ∃ F₁ F₂ : Finset (Fin (d + 1 + 1)), F₁.Nonempty ∧ F₂.Nonempty ∧ Disjoint F₁ F₂ ∧
      (f '' face F₁ ∩ f '' face F₂).Nonempty := by
  obtain ⟨σ, hne, hdisj, y, hy⟩ :=
    topological_tverberg' (r := 2) Nat.prime_two.isPrimePow (d := d) (N := d + 1) (by omega) f hf
  exact ⟨σ 0, σ 1, hne 0, hne 1, hdisj 0 1 (by decide), y, hy 0, hy 1⟩

/-- **Theorem 5.1.3** (Radon's theorem), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 90. Every
set `X` of `d + 2` points in `ℝ^d` can be divided into two disjoint subsets whose convex hulls
intersect. -/
theorem theorem_5_1_3 {d : ℕ} (X : Finset (E d)) (hX : X.card = d + 2) :
    ∃ A B : Set (E d), A ∪ B = ↑X ∧ Disjoint A B ∧ (convexHull ℝ A ∩ convexHull ℝ B).Nonempty := by
  obtain ⟨A, hU, hdisj, y, hy⟩ := exists_tverberg_partition_finset (r := 2) (by omega) X
    (by omega)
  refine ⟨A 0, A 1, ?_, hdisj 0 1 (by decide), y, Set.mem_iInter.1 hy 0, Set.mem_iInter.1 hy 1⟩
  rw [← hU]
  ext x
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rintro ⟨i, h⟩
    fin_cases i
    · exact Or.inl h
    · exact Or.inr h

/-! ### Section 5.3 -/

section Section53

variable {X Y : Type*} [TopologicalSpace X] [MulAction ℤˣ X] [TopologicalSpace Y]
  [MulAction ℤˣ Y]

/-- **Proposition 5.3.2(i)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 96. If there is a
`ℤ₂`-map `X → Y`, then `ind X ≤ ind Y`. -/
theorem proposition_5_3_2_i (h : Nonempty (EquivariantMap ℤˣ X Y)) : ind X ≤ ind Y :=
  ind_le_of_equivariantMap h.some

/-- **Proposition 5.3.2(i)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 96, second sentence:
`ind X > ind Y` implies that there is no `ℤ₂`-map `X → Y`. -/
theorem proposition_5_3_2_i_not (h : ind Y < ind X) : IsEmpty (EquivariantMap ℤˣ X Y) :=
  ⟨fun f => (ind_le_of_equivariantMap f).not_gt h⟩

/-- **Proposition 5.3.2(ii)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 96. `ind S^n = n`
for the antipodal action, for all `n ≥ 0`. -/
theorem proposition_5_3_2_ii (n : ℕ) : ind (Sphere n) = n :=
  ind_sphere n

/-- **Proposition 5.3.2(iii)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 96. For `ℤ₂`-spaces
`X` and `Y`, `ind (X * Y) ≤ ind X + ind Y + 1`, in the form
`ind (X * Y) + 1 ≤ (ind X + 1) + (ind Y + 1)`. -/
theorem proposition_5_3_2_iii :
    WithBot.succ (ind (QuotientJoin X Y)) ≤ WithBot.succ (ind X) + WithBot.succ (ind Y) :=
  ind_quotientJoin_succ_le

/-- **Proposition 5.3.2(iii)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 96, for finite
simplicial `ℤ₂`-complexes, with the simplicial join. `ind (K * L) ≤ ind K + ind L + 1`, in the form
`ind (K * L) + 1 ≤ (ind K + 1) + (ind L + 1)`. -/
theorem proposition_5_3_2_iii_simplicial {α β : Type*} [Finite α] [Finite β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) [MulAction ℤˣ α]
    [MulAction ℤˣ β] [K.IsSimplicialAction ℤˣ] [L.IsSimplicialAction ℤˣ] :
    WithBot.succ (ind (K.join L).Realization) ≤
      WithBot.succ (ind K.Realization) + WithBot.succ (ind L.Realization) :=
  ind_join_succ_le K L

/-- **Proposition 5.3.2(iv)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 96. If `X` is
`(n−1)`-connected, then `ind X ≥ n`. -/
theorem proposition_5_3_2_iv [ContinuousConstSMul ℤˣ X] {n : ℕ}
    (hX : TopologicalSpace.IsConnBelow n X) : (n : WithBot ℕ∞) ≤ ind X :=
  (le_coind_iff.mpr (ConnGE.coindexGE (connGE_sub_one_iff.mpr hX))).trans coind_le_ind

/-- **Proposition 5.3.2(v)** (simplicial complexes), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 96. A free finite simplicial `ℤ₂`-complex of dimension at most `n` has `ind K ≤ n`. -/
theorem proposition_5_3_2_v {V : Type*} [Finite V] (K : AbstractSimplicialComplex V)
    [MulAction ℤˣ V] [K.IsSimplicialAction ℤˣ] (hfree : IsFreeAction ℤˣ K.Realization) {n : ℕ}
    (hdim : K.dimension ≤ n) : ind K.Realization ≤ n :=
  ind_realization_le_of_isFreeAction K hfree hdim

/-- **Proposition 5.3.2(v)** for paracompact spaces (footnote 2 on p. 96), J. Matoušek, *Using the
Borsuk–Ulam Theorem*: a free `ℤ₂`-space `Y` that is paracompact (Hausdorff) of covering dimension
at most `n` (`TopComb.CoveringDimLE Y n`) has `ind Y ≤ n`. -/
theorem proposition_5_3_2_v_paracompact [ContinuousConstSMul ℤˣ Y] [ParacompactSpace Y]
    [T2Space Y] (hfree : IsFreeAction ℤˣ Y) {n : ℕ} (hdim : CoveringDimLE Y n) : ind Y ≤ n :=
  ind_le_of_coveringDimLE hfree hdim

end Section53

/-! ### Sections 5.4 and 5.5 -/

/-- **Proposition 5.4.1**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 110. If
`ind ‖K‖²_Δ ≥ d`, then every continuous map `f : ‖K‖ → ℝ^d` identifies two points with disjoint
supports, that is, two points coming from disjoint faces of `K`. -/
theorem proposition_5_4_1 {N d : ℕ} (K : Cx N) (h : (d : WithBot ℕ∞) ≤ ind (DeletedProduct K))
    (f : C(K.space, E d)) : ∃ x y : K.space, Disjoint (supp x.val) (supp y.val) ∧ f x = f y :=
  exists_disjoint_supp_eq_of_le_ind h f

/-- **Proposition 5.4.1**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 110, last sentence: if
`ind ‖K‖²_Δ ≥ d`, then `K` cannot be realized in `ℝ^d`: no continuous map `‖K‖ → ℝ^d` is injective.
-/
theorem proposition_5_4_1_not_injective {N d : ℕ} (K : Cx N)
    (h : (d : WithBot ℕ∞) ≤ ind (DeletedProduct K)) (f : C(K.space, E d)) :
    ¬ Function.Injective f :=
  not_injective_of_le_ind h f

/-- **Lemma 5.5.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 113. For simplicial complexes
`K` and `L`, `(K * L)^{*2}_Δ ≅ K^{*2}_Δ * L^{*2}_Δ`, compatibly with the exchange of the two copies.
-/
theorem lemma_5_5_2 {V W : Type*} (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) :
    ∃ e : (Σ _ : V ⊕ W, Fin 2) ≃ (Σ _ : V, Fin 2) ⊕ (Σ _ : W, Fin 2),
      (∀ σ, σ ∈ PFoldDeletedJoin.deletedJoinTwo (Fin 2) (K.join L) ↔
        σ.map e.toEmbedding ∈
          (PFoldDeletedJoin.deletedJoinTwo (Fin 2) K).join
            (PFoldDeletedJoin.deletedJoinTwo (Fin 2) L)) ∧
      ∀ (g : Equiv.Perm (Fin 2)) x, e (g • x) = g • e x :=
  PFoldDeletedJoin.deletedJoinTwo_join (Equiv.Perm (Fin 2))

/-- **Corollary 5.5.3**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 113. `(σ^n)^{*2}_Δ ≅ S^n`,
by a homeomorphism that takes the exchange of the two factors to the antipodal map. -/
theorem corollary_5_5_3 (n : ℕ) :
    ∃ h : SimplexDeletedJoin n ≃ₜ Sphere n, ∀ (g : ℤˣ) (z : SimplexDeletedJoin n),
      h (g • z) = g • h z :=
  ⟨deletedJoinHomeomorph n, deletedJoinHomeomorph_smul⟩

/-- **Lemma 5.5.4** (deleted join of `ℝ^d`), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 114.
There is a `ℤ₂`-map `(ℝ^d)^{*2}_Δ → S^d`, and consequently `ind (ℝ^d)^{*2}_Δ ≤ d`. Here
`(ℝ^d)^{*2}_Δ` is the join `ℝ^d * ℝ^d` (the quotient of Definition 4.2.3) without the points
`½ y ⊕ ½ y`. -/
theorem lemma_5_5_4 (d : ℕ) :
    Nonempty (EquivariantMap ℤˣ (EuclideanDeletedJoin d) (Sphere d)) ∧
      ind (EuclideanDeletedJoin d) ≤ d :=
  ⟨⟨euclideanDeletedJoinToSphere d⟩, ind_euclideanDeletedJoin_le d⟩

/-- **Theorem 5.5.5** (nonembeddability and index of the deleted join), J. Matoušek, *Using the
Borsuk–Ulam Theorem*, p. 115. If `ind K^{*2}_Δ > d`, then every continuous map `f : ‖K‖ → ℝ^d`
identifies two points with disjoint supports: the images of some two disjoint faces of `K`
intersect. -/
theorem theorem_5_5_5 {N d : ℕ} (K : Cx N) (h : (d : WithBot ℕ∞) < ind (complexDeletedJoin K))
    (f : C(K.space, E d)) : ∃ x y : K.space, Disjoint (supp x.val) (supp y.val) ∧ f x = f y := by
  have hf : f ∉ Embedding.AEmb K d := by
    rw [aemb_eq_empty_of_not_indexLE K (lt_ind_iff.mp h)]
    exact Set.notMem_empty f
  simp only [Embedding.AEmb, Set.mem_ofPred_eq, not_forall, not_not] at hf
  obtain ⟨x, y, hxy, he⟩ := hf
  exact ⟨x, y, hxy, he⟩

/-- **Theorem 5.5.5**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 115, last sentence: if
`ind K^{*2}_Δ > d`, then `ℝ^d` contains no subspace homeomorphic to `‖K‖`. -/
theorem theorem_5_5_5_not_embedding {N d : ℕ} (K : Cx N)
    (h : (d : WithBot ℕ∞) < ind (complexDeletedJoin K)) (f : C(K.space, E d)) :
    ¬ Topology.IsEmbedding f :=
  not_isEmbedding_of_lt_ind K h f

/-! ### Section 5.6 -/

/-- **Lemma 5.6.4** (facets of Bier spheres), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 118. For a simplicial complex `K ⊆ 2^{[n]}`, the facets (maximal faces) of `Bier_n(K)` are the
`F ⊎ ([n] \ H)` with `F ⊆ H`, `F ∈ K`, `H ∉ K` and `|H \ F| = 1`. In particular `Bier_n(K)` is
pure of dimension `n − 2`: every face lies in a facet, and every facet has `n − 1` vertices. -/
theorem lemma_5_6_4 {n : ℕ} (K : Set (Finset (Fin n))) (_hK : IsLowerSet K) :
    (∀ s, Maximal (· ∈ Bier.bierComplex K) s ↔
      ∃ F H, F ∈ K ∧ H ∉ K ∧ F ⊆ H ∧ #(H \ F) = 1 ∧ s = F.disjSum Hᶜ) ∧
    (∀ s ∈ Bier.bierComplex K, ∃ t, Maximal (· ∈ Bier.bierComplex K) t ∧ s ⊆ t) ∧
    ∀ t, Maximal (· ∈ Bier.bierComplex K) t → #t = n - 1 :=
  ⟨fun _ => Bier.maximal_bierComplex_iff, fun _ => Bier.exists_maximal_bierComplex_superset,
    fun _ ht => (Bier.card_of_maximal_bierComplex ht).trans (by rw [Fintype.card_fin])⟩

end UsingBorsukUlam
