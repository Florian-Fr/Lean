module

public import TopComb.Combinatorics.CompleteMissingTuplesCounting

/-!
# Large cliques in uniform hypergraphs without a complete tuple of missing edges

Let `E` be the edge set of a `k`-uniform hypergraph on `n` vertices. A complete `m`-tuple of missing
edges consists of `m` pairwise disjoint `k`-sets outside `E` all of whose transversals are cliques
(`IsCompleteMissingTuple`).

* `exists_isUniformClique_card_ge`: if a hypergraph on `n ≥ m` vertices has at least `α C(n, m)`
  cliques with `m` vertices and no complete `m`-tuple of missing edges, then it has a clique with at
  least `β n` vertices, where `β > 0` depends only on `α`, `k` and `m`. This is Theorem 1.2 of
  A. F. Holmsen, *Large cliques in hypergraphs with forbidden substructures*, arXiv:1903.00245; the
  case `k = m = 2` is due to A. Gyárfás, A. Hubenko and J. Solymosi.
* `exists_isUniformClique_card_ge_of_one_lt`: for `k ≥ 2` the condition `n ≥ m` is not needed.
* `exists_isUniformClique_card_ge_of_card_tuples`: the same for ordered `m`-tuples of vertices.

The proof replaces the vertices of an `m`-clique by missing edges one after the other. For a set `J`
of positions, `partialMissingTuples E J z` consists of the arrays `w i c` of vertices, with `m` rows
of length `k`, such that the rows in `J` are missing edges, and all choices of one entry in each
row, with the entry in the fixed column `z` for the rows outside `J`, give cliques with `m`
vertices. If the other rows are fixed, the possible values of one entry `w i z` form a set `S` of
vertices, and `S` has linear size for a positive proportion of the choices of the other rows. If
there are no large cliques, a positive proportion of all `k`-tuples are missing edges in `S`
(`card_missingEdgeTuples_ge`). These are possible rows `i` for `J ∪ {i}`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {V ι : Type*} {E : Set (Finset V)} {k : ℕ} [Fintype V] [DecidableEq V]

/-! ### Replacing vertices by missing edges -/

/-- The arrays `w` of vertices with rows `w i`, `i : ι`, of length `k`, such that the rows in `J`
are missing edges, and every choice of one entry in each row, namely the entry in the column `z`
for the rows outside `J`, consists of distinct vertices that form a clique. -/
def partialMissingTuples [Fintype ι] (E : Set (Finset V)) (J : Finset ι) (z : Fin k) :
    Finset (ι → Fin k → V) := by
  classical
  exact univ.filter fun w =>
    (∀ i ∈ J, Function.Injective (w i) ∧ univ.image (w i) ∉ E) ∧
    ∀ a : ι → Fin k, (∀ i ∉ J, a i = z) → Function.Injective (fun i => w i (a i)) ∧
      IsUniformClique E k (Set.range fun i => w i (a i))

section Replace

variable [Fintype ι]

theorem mem_partialMissingTuples {J : Finset ι} {z : Fin k} {w : ι → Fin k → V} :
    w ∈ partialMissingTuples E J z ↔
      (∀ i ∈ J, Function.Injective (w i) ∧ univ.image (w i) ∉ E) ∧
      ∀ a : ι → Fin k, (∀ i ∉ J, a i = z) → Function.Injective (fun i => w i (a i)) ∧
        IsUniformClique E k (Set.range fun i => w i (a i)) := by
  classical
  simp [partialMissingTuples]

/-- For `J = univ` the rows form a complete tuple of missing edges. -/
theorem isCompleteMissingTuple_of_mem_partialMissingTuples {z : Fin k} {w : ι → Fin k → V}
    (hw : w ∈ partialMissingTuples E univ z) :
    IsCompleteMissingTuple E k fun i => univ.image (w i) := by
  classical
  obtain ⟨h1, h2⟩ := mem_partialMissingTuples.mp hw
  refine ⟨fun i => ?_, fun i => (h1 i (mem_univ i)).2, fun i j hij => ?_, fun t ht => ?_⟩
  · rw [card_image_of_injective _ (h1 i (mem_univ i)).1, card_univ, Fintype.card_fin]
  · rw [disjoint_left]
    intro v hvi hvj
    obtain ⟨c, -, hc⟩ := mem_image.mp hvi
    obtain ⟨d, -, hd⟩ := mem_image.mp hvj
    refine hij ((h2 (Function.update (fun _ => d) i c) (by simp)).1 ?_)
    simp [hij.symm, hc, hd]
  · have h3 : ∀ i, ∃ c, w i c = t i := fun i => by simpa using ht i
    choose a ha using h3
    simpa [ha] using (h2 a (by simp)).2

variable [DecidableEq ι]

/-- The vertices that are possible in the row `i`, if the other rows of `w` are fixed. -/
def possibleVertices (E : Set (Finset V)) (J : Finset ι) (z : Fin k) (w : ι → Fin k → V) (i : ι) :
    Finset V :=
  univ.filter fun v => Function.update w i (fun _ => v) ∈ partialMissingTuples E J z

/-- For `i ∉ J` only the entry in the column `z` of the row `i` matters. -/
theorem update_mem_partialMissingTuples_iff {J : Finset ι} {z : Fin k} {w : ι → Fin k → V} {i : ι}
    (hi : i ∉ J) {x : Fin k → V} :
    Function.update w i x ∈ partialMissingTuples E J z ↔ x z ∈ possibleVertices E J z w i := by
  rw [possibleVertices, mem_filter, and_iff_right (mem_univ _), mem_partialMissingTuples,
    mem_partialMissingTuples]
  refine and_congr (forall₂_congr fun j hj => ?_) (forall₂_congr fun a ha => ?_)
  · have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [hji]
  · have h : (fun j => Function.update w i x j (a j))
        = fun j => Function.update w i (fun _ => x z) j (a j) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [ha j hi]
      · simp [hj]
    rw [h]

/-- A missing edge among the possible vertices is a possible row for `insert i J`. -/
theorem update_mem_partialMissingTuples_insert {J : Finset ι} {z : Fin k} {w : ι → Fin k → V}
    {i : ι} (hi : i ∉ J) {x : Fin k → V}
    (hx : x ∈ missingEdgeTuples E k (possibleVertices E J z w i)) :
    Function.update w i x ∈ partialMissingTuples E (insert i J) z := by
  obtain ⟨hinj, hxE, hxS⟩ := mem_missingEdgeTuples.mp hx
  have h : ∀ c, Function.update w i (fun _ => x c) ∈ partialMissingTuples E J z := fun c =>
    (mem_filter.mp (hxS c)).2
  refine mem_partialMissingTuples.mpr ⟨fun j hj => ?_, fun a ha => ?_⟩
  · rcases eq_or_ne j i with rfl | hji
    · simpa using ⟨hinj, hxE⟩
    · have h1 := (mem_partialMissingTuples.mp (h z)).1 j (mem_of_mem_insert_of_ne hj hji)
      simpa [hji] using h1
  · have h1 := (mem_partialMissingTuples.mp (h (a i))).2 (Function.update a i z) (by
      intro j hj
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simpa [hji] using ha j (by simp [hj, hji]))
    have h2 : (fun j => Function.update w i x j (a j))
        = fun j => Function.update w i (fun _ => x (a i)) j (Function.update a i z j) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]
    rw [h2]
    exact h1

/-- One replacement step: a positive proportion of arrays for `J` gives a positive proportion of
arrays for `insert i J`. -/
theorem card_partialMissingTuples_insert_ge {J : Finset ι} {z : Fin k} {i : ι} (hi : i ∉ J)
    [Nonempty V] {α γ : ℝ} (hα0 : 0 ≤ α) (hγ : 0 ≤ γ)
    (hS : ∀ S : Finset V, α / 2 * Fintype.card V ≤ S.card →
      γ * (Fintype.card V : ℝ) ^ k ≤ (missingEdgeTuples E k S).card)
    (hα : α * ((Fintype.card V : ℝ) ^ k) ^ Fintype.card ι ≤ (partialMissingTuples E J z).card) :
    γ * (α / 2) * ((Fintype.card V : ℝ) ^ k) ^ Fintype.card ι
      ≤ (partialMissingTuples E (insert i J) z).card := by
  classical
  have hk : 0 < k := z.pos
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hN : 0 < n ^ k := by positivity
  let B := partialMissingTuples E J z
  let B' := partialMissingTuples E (insert i J) z
  let f : (ι → Fin k → V) → ℕ := fun w => (univ.filter fun x => Function.update w i x ∈ B).card
  let f' : (ι → Fin k → V) → ℕ := fun w => (univ.filter fun x => Function.update w i x ∈ B').card
  have hf : ∀ w, (f w : ℝ) = (possibleVertices E J z w i).card * n ^ (k - 1) := by
    intro w
    have h1 : f w = (univ.filter fun x : Fin k → V => x z ∈ possibleVertices E J z w i).card :=
      congrArg card (filter_congr fun x _ => update_mem_partialMissingTuples_iff hi)
    rw [h1, card_filter_apply_mem, Fintype.card_fin]
    push_cast
    rfl
  have hf' : ∀ w, (missingEdgeTuples E k (possibleVertices E J z w i)).card ≤ f' w := fun w =>
    card_le_card fun x hx => mem_filter.mpr
      ⟨mem_univ _, update_mem_partialMissingTuples_insert hi hx⟩
  have hnk : n * n ^ (k - 1) = n ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  have hpoint : ∀ w, γ * ((f w : ℝ) - α / 2 * n ^ k) ≤ f' w := by
    intro w
    rcases le_or_gt (α / 2 * n) (possibleVertices E J z w i).card with h | h
    · have h1 : ((possibleVertices E J z w i).card : ℝ) ≤ n := by
        rw [hn]; exact_mod_cast card_le_univ _
      have h2 : (f w : ℝ) ≤ n ^ k := by
        rw [hf, ← hnk]
        gcongr
      calc γ * ((f w : ℝ) - α / 2 * n ^ k) ≤ γ * n ^ k := by
            gcongr
            have : 0 ≤ α / 2 * n ^ k := by positivity
            linarith
        _ ≤ (missingEdgeTuples E k (possibleVertices E J z w i)).card := hS _ h
        _ ≤ f' w := by exact_mod_cast hf' w
    · have h1 : (f w : ℝ) ≤ α / 2 * n ^ k := by
        rw [hf, ← hnk, ← mul_assoc]
        gcongr
      exact (mul_nonpos_of_nonneg_of_nonpos hγ (by linarith)).trans (Nat.cast_nonneg _)
  have hsum : ∑ w, (f w : ℝ) = n ^ k * B.card := by
    have h1 := sum_card_filter_update_mem i B
    rw [Fintype.card_fun, Fintype.card_fin] at h1
    rw [hn]
    exact_mod_cast h1
  have hsum' : ∑ w, (f' w : ℝ) = n ^ k * B'.card := by
    have h1 := sum_card_filter_update_mem i B'
    rw [Fintype.card_fun, Fintype.card_fin] at h1
    rw [hn]
    exact_mod_cast h1
  have hcard : (Fintype.card (ι → Fin k → V) : ℝ) = (n ^ k) ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hn]
    push_cast
    rfl
  have h1 := sum_le_sum fun w (_ : w ∈ univ) => hpoint w
  rw [← mul_sum, sum_sub_distrib, hsum, hsum', sum_const, card_univ, nsmul_eq_mul, hcard] at h1
  refine le_of_mul_le_mul_left ?_ hN
  refine le_trans ?_ h1
  have h2 : n ^ k * (α * (n ^ k) ^ Fintype.card ι) ≤ n ^ k * B.card := by gcongr
  calc _ = γ * (n ^ k * (α * (n ^ k) ^ Fintype.card ι)
        - (n ^ k) ^ Fintype.card ι * (α / 2 * n ^ k)) := by ring
    _ ≤ _ := by gcongr

/-- The arrays for `J = ∅` correspond to the ordered cliques with `m` vertices. -/
theorem card_partialMissingTuples_empty (z : Fin k) (A : Finset (ι → V))
    (hA : ∀ t ∈ A, Function.Injective t ∧ IsUniformClique E k (Set.range t)) :
    A.card * (Fintype.card V ^ (k - 1)) ^ Fintype.card ι
      ≤ (partialMissingTuples E (∅ : Finset ι) z).card := by
  classical
  let G : (ι → V) → Finset (ι → Fin k → V) := fun t =>
    Fintype.piFinset fun i => univ.filter fun x : Fin k → V => x z ∈ ({t i} : Finset V)
  have hG : ∀ t w, w ∈ G t ↔ ∀ i, w i z = t i := fun t w => by simp [G]
  have hGc : ∀ t, (G t).card = (Fintype.card V ^ (k - 1)) ^ Fintype.card ι := by
    intro t
    simp only [G, Fintype.card_piFinset, card_filter_apply_mem, card_singleton, one_mul,
      Fintype.card_fin, prod_const, card_univ]
  have hdis : (A : Set (ι → V)).PairwiseDisjoint G := by
    intro s _ t _ hst
    refine disjoint_left.mpr fun w hs ht => hst (funext fun i => ?_)
    rw [← (hG s w).mp hs i, (hG t w).mp ht i]
  rw [← sum_const_nat fun t (_ : t ∈ A) => hGc t, ← card_biUnion hdis]
  refine card_le_card fun w hw => ?_
  obtain ⟨t, ht, hwt⟩ := mem_biUnion.mp hw
  refine mem_partialMissingTuples.mpr ⟨by simp, fun a ha => ?_⟩
  have h : (fun i => w i (a i)) = t := funext fun i => by
    rw [ha i (notMem_empty i)]; exact (hG t w).mp hwt i
  rw [h]
  exact hA t ht

end Replace

/-! ### Large cliques -/

/-- The induction over the set `J` of rows that are missing edges. -/
theorem exists_isUniformClique_card_ge_of_partialMissingTuples {k : ℕ} (m : ℕ) (z : Fin k)
    (J : Finset (Fin m)) {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (E : Set (Finset V)),
      (¬ ∃ τ : Fin m → Finset V, IsCompleteMissingTuple E k τ) →
      α * ((Fintype.card V : ℝ) ^ k) ^ m ≤ (partialMissingTuples E J z).card →
      ∃ K : Finset V, IsUniformClique E k (K : Set V) ∧ β * Fintype.card V ≤ K.card := by
  classical
  have hk : 0 < k := z.pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  induction hd : (univ \ J).card generalizing J α with
  | zero =>
    refine ⟨1, one_pos, fun {V} _ _ _ E hE hJ => absurd ?_ hE⟩
    have hJu : J = univ := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hd
      exact univ_subset_iff.mp hd
    subst hJu
    have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have h1 : (0 : ℝ) < (partialMissingTuples E univ z).card :=
      lt_of_lt_of_le (by positivity) hJ
    obtain ⟨w, hw⟩ := card_pos.mp (by exact_mod_cast h1)
    exact ⟨_, isCompleteMissingTuple_of_mem_partialMissingTuples hw⟩
  | succ d ih =>
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (univ \ J).card)
    have hiJ : i ∉ J := (mem_sdiff.mp hi).2
    have hn0 : ∀ (V : Type _) [Fintype V] [Nonempty V], (0 : ℝ) < Fintype.card V := fun V _ _ => by
      exact_mod_cast Fintype.card_pos
    -- a nonempty set of arrays contains a clique with `m` vertices
    have hcl : ∀ {V : Type _} [Fintype V] [DecidableEq V] [Nonempty V] (E : Set (Finset V)),
        α * ((Fintype.card V : ℝ) ^ k) ^ m ≤ (partialMissingTuples E J z).card →
        ∃ K : Finset V, IsUniformClique E k (K : Set V) ∧ K.card = m := by
      intro V _ _ _ E hJ
      have hn := hn0 V
      have h1 : (0 : ℝ) < (partialMissingTuples E J z).card :=
        lt_of_lt_of_le (by positivity) hJ
      obtain ⟨w, hw⟩ := card_pos.mp (by exact_mod_cast h1)
      have h2 := (mem_partialMissingTuples.mp hw).2 (fun _ => z) fun _ _ => rfl
      refine ⟨univ.image fun i => w i z, by simpa using h2.2, ?_⟩
      rw [card_image_of_injective _ h2.1, card_univ, Fintype.card_fin]
    rcases lt_or_ge m k with hkm | hkm
    · refine ⟨1 / (2 * k), by positivity, fun {V} _ _ _ E hE hJ => ?_⟩
      by_contra hcon
      push Not at hcon
      have h1 := (card_missingEdgeTuples_ge hk hE one_pos le_rfl hcon (hcl E hJ)
        (S := univ) (by simp)).1
      omega
    -- the proportion of missing edges in a set with at least `α n / 2` vertices
    let γ : ℝ := (α / 2 / (2 * k * k)) ^ k / (k.factorial * m.choose k)
    have hc : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm
    have hγ : 0 < γ := by positivity
    obtain ⟨β, hβ, h⟩ := ih (insert i J) (α := γ * (α / 2)) (by positivity) (by
      rw [sdiff_insert, card_erase_of_mem hi, hd]; rfl)
    refine ⟨min β (α / 2 / (2 * k)), lt_min hβ (by positivity), fun {V} _ _ _ E hE hJ => ?_⟩
    by_contra hcon
    push Not at hcon
    have hstep := card_partialMissingTuples_insert_ge (E := E) (z := z) hiJ hα.le hγ.le
      (fun S hS => ?_) (by simpa using hJ)
    · obtain ⟨K, hK, hKc⟩ := h E hE (by simpa using hstep)
      refine absurd (hcon K hK) (not_lt.mpr (le_trans ?_ hKc))
      gcongr
      exact min_le_left _ _
    · exact (card_missingEdgeTuples_ge hk hE (by positivity) (min_le_right _ _) hcon
        (hcl E hJ) hS).2

/-- **Large cliques in hypergraphs without a complete tuple of missing edges**, for ordered cliques:
if at least `α n ^ m` of the `m`-tuples of vertices of a `k`-uniform hypergraph on `n` vertices
consist of distinct vertices that form a clique, and there is no complete `m`-tuple of missing
edges, then there is a clique with at least `β n` vertices. The constant `β > 0` depends only on
`k`, `m` and `α`. -/
theorem exists_isUniformClique_card_ge_of_card_tuples {k : ℕ} (hk : 0 < k) (m : ℕ) {α : ℝ}
    (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ {V : Type*} [Fintype V] (E : Set (Finset V)),
      (¬ ∃ τ : Fin m → Finset V, IsCompleteMissingTuple E k τ) →
      ∀ A : Finset (Fin m → V),
      (∀ t ∈ A, Function.Injective t ∧ IsUniformClique E k (Set.range t)) →
      α * (Fintype.card V : ℝ) ^ m ≤ A.card →
      ∃ K : Finset V, IsUniformClique E k (K : Set V) ∧ β * Fintype.card V ≤ K.card := by
  classical
  obtain ⟨β, hβ, h⟩ :=
    exists_isUniformClique_card_ge_of_partialMissingTuples m (⟨0, hk⟩ : Fin k) ∅ hα
  refine ⟨β, hβ, fun {V} _ E hE A hA hAc => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simpa using isUniformClique_empty hk, by simp⟩
  refine h E hE ?_
  have h1 := card_partialMissingTuples_empty (⟨0, hk⟩ : Fin k) A hA
  rw [Fintype.card_fin] at h1
  have h2 : (A.card * (Fintype.card V ^ (k - 1)) ^ m : ℝ)
      ≤ (partialMissingTuples E (∅ : Finset (Fin m)) (⟨0, hk⟩ : Fin k)).card := by
    exact_mod_cast h1
  refine le_trans ?_ h2
  calc α * ((Fintype.card V : ℝ) ^ k) ^ m
      = α * (Fintype.card V : ℝ) ^ m * ((Fintype.card V : ℝ) ^ (k - 1)) ^ m := by
        rw [mul_assoc, ← mul_pow, ← pow_succ', Nat.sub_add_cancel hk]
    _ ≤ _ := by gcongr

/-- **Large cliques in hypergraphs without a complete tuple of missing edges.** For all `k`, `m` and
`α > 0` there is `β > 0` such that every `k`-uniform hypergraph on `n ≥ m` vertices with at least
`α C(n, m)` cliques with `m` vertices and without a complete `m`-tuple of missing edges has a clique
with at least `β n` vertices. This is Lemma 3.1 of arXiv:1903.01068 and Theorem 1.2 of
A. F. Holmsen, *Large cliques in hypergraphs with forbidden substructures*, arXiv:1903.00245. -/
theorem exists_isUniformClique_card_ge (k m : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ {V : Type*} [Fintype V] (E : Set (Finset V)), m ≤ Fintype.card V →
      (¬ ∃ τ : Fin m → Finset V, IsCompleteMissingTuple E k τ) →
      ∀ A : Finset (Finset V),
      (∀ S ∈ A, S.card = m ∧ IsUniformClique E k (S : Set V)) →
      α * (Fintype.card V).choose m ≤ A.card →
      ∃ K : Finset V, IsUniformClique E k (K : Set V) ∧ β * Fintype.card V ≤ K.card := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, one_pos, fun {V} _ E hV _ A hA hAc => ⟨univ, fun e _ he => ?_, by simp⟩⟩
    have h1 : (0 : ℝ) < A.card :=
      lt_of_lt_of_le (mul_pos hα (by exact_mod_cast Nat.choose_pos hV)) hAc
    obtain ⟨S, hS⟩ := card_pos.mp (by exact_mod_cast h1)
    rw [card_eq_zero.mp he]
    exact (hA S hS).2 ∅ (by simp) card_empty
  have hf : (0 : ℝ) < (m : ℝ) ^ m * m.factorial := by
    have h1 : 0 < m ^ m * m.factorial := Nat.mul_pos (Nat.pow_self_pos) m.factorial_pos
    exact_mod_cast h1
  obtain ⟨β, hβ, h⟩ := exists_isUniformClique_card_ge_of_card_tuples hk m
    (α := α / ((m : ℝ) ^ m * m.factorial)) (by positivity)
  refine ⟨β, hβ, fun {V} _ E hV hE A hA hAc => ?_⟩
  let g : A → Fin m → V := fun S c => ((S : Finset V).equivFinOfCardEq (hA S S.2).1).symm c
  have hgr : ∀ S : A, Set.range (g S) = ((S : Finset V) : Set V) := by
    intro S
    have h1 : g S = Subtype.val ∘ ((S : Finset V).equivFinOfCardEq (hA S S.2).1).symm := rfl
    rw [h1, (Equiv.surjective _).range_comp]
    simp
  have hg : Function.Injective g := fun S T hST => Subtype.ext (coe_injective (by
    rw [← hgr S, ← hgr T, hST]))
  refine h E hE (univ.image g) (fun t ht => ?_) ?_
  · obtain ⟨S, -, rfl⟩ := mem_image.mp ht
    refine ⟨Subtype.val_injective.comp (Equiv.injective _), ?_⟩
    rw [hgr]
    exact (hA S S.2).2
  · rw [card_image_of_injective _ hg, card_univ, Fintype.card_coe]
    refine le_trans ?_ hAc
    calc α / ((m : ℝ) ^ m * m.factorial) * (Fintype.card V : ℝ) ^ m
        = α * (((Fintype.card V : ℝ) / m) ^ m / m.factorial) := by
          rw [div_pow]; field_simp
      _ ≤ _ := by
          gcongr
          exact div_pow_div_factorial_le_choose hV

/-- For `k ≥ 2` the condition `n ≥ m` of `exists_isUniformClique_card_ge` is not needed: if
`n < m`, a single vertex is a clique with at least `n / m` vertices. This is the form in which
Lemma 3.1 of arXiv:1903.01068 is stated. -/
theorem exists_isUniformClique_card_ge_of_one_lt {k : ℕ} (hk : 1 < k) (m : ℕ) {α : ℝ}
    (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ {V : Type*} [Fintype V] (E : Set (Finset V)),
      (¬ ∃ τ : Fin m → Finset V, IsCompleteMissingTuple E k τ) →
      ∀ A : Finset (Finset V),
      (∀ S ∈ A, S.card = m ∧ IsUniformClique E k (S : Set V)) →
      α * (Fintype.card V).choose m ≤ A.card →
      ∃ K : Finset V, IsUniformClique E k (K : Set V) ∧ β * Fintype.card V ≤ K.card := by
  obtain ⟨β, hβ, h⟩ := exists_isUniformClique_card_ge k m hα
  refine ⟨min β (1 / (m + 1)), lt_min hβ (by positivity), fun {V} _ E hE A hA hAc => ?_⟩
  rcases le_or_gt m (Fintype.card V) with hV | hV
  · obtain ⟨K, hK, hKc⟩ := h E hV hE A hA hAc
    refine ⟨K, hK, le_trans ?_ hKc⟩
    gcongr
    exact min_le_left _ _
  rcases isEmpty_or_nonempty V with hV0 | ⟨⟨v⟩⟩
  · exact ⟨∅, by simpa using isUniformClique_empty (by omega), by simp⟩
  refine ⟨{v}, fun e he hek => ?_, ?_⟩
  · have h1 := card_le_card (coe_subset.mp he)
    rw [hek, card_singleton] at h1
    omega
  · have h1 : (Fintype.card V : ℝ) ≤ m := by exact_mod_cast hV.le
    calc min β (1 / (m + 1)) * (Fintype.card V : ℝ) ≤ 1 / (m + 1) * (m + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = (({v} : Finset V).card : ℝ) := by
          rw [card_singleton, one_div_mul_cancel (by positivity), Nat.cast_one]

end TopComb
