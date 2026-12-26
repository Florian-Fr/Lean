module

public import TopComb.Leray.ColorfulHelly
public import TopComb.Leray.TopologicalHelly
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# The fractional Helly property of Leray complexes and of good covers

For every `d` and `a > 0` there is a `b > 0` such that every `d`-Leray complex on `n ≥ d + 1`
vertices in which at least `a · C(n, d + 1)` of the sets of `d + 1` vertices are faces has a face
with at least `b n` vertices (`TopComb.Leray.exists_large_face_of_isLeray`). In particular the
fractional Helly theorem holds for good covers: finite families of open sets in a real vector space
of dimension `d` all of whose nonempty intersections are contractible
(`TopComb.Leray.topological_fractional_helly`).

The proof derives the fractional Helly property from the colorful Helly property by counting, after
A. F. Holmsen. Let `k = d + 1`. The complex has two properties: a set of vertices whose subsets with
at most `k` elements are faces is a face, and there are no `k` disjoint nonfaces such that all sets
with one vertex from each of them are faces. If a complex with these properties has no large faces,
then every large set of vertices contains many nonfaces with at most `k` vertices
(`TopComb.Leray.pow_card_le_mul_card_nonfaces`). If in addition many sets of `k` vertices are faces,
then the vertices of such a set can be replaced, one at a time, by nonfaces, and this gives `k`
nonfaces as in the second property (`TopComb.Leray.exists_nonfaces_of_dense`).

The best possible value `b = 1 - (1 - a)^(1 / (d + 1))` is available for `d`-collapsible complexes
and for convex sets (`TopComb.Leray.IsCollapsible.exists_card_ge`,
`TopComb.Leray.fractional_helly_of_convex`).

## References

* A. F. Holmsen, *Large cliques in hypergraphs with forbidden substructures*, arXiv:1903.00245.
* G. Kalai, *Intersection patterns of convex sets*, Israel J. Math. 48 (1984), 161–174.
* N. Alon, G. Kalai, J. Matoušek, R. Meshulam, *Transversal numbers for hypergraphs arising in
  geometry*, Adv. in Appl. Math. 29 (2002), 79–101.
-/

@[expose] public section

noncomputable section

open Finset Module TopComb.SetChain

namespace TopComb.Leray

variable {V : Type*} [Fintype V]

/-! ### Counting -/

omit [Fintype V] in
/-- A nonempty finite set with at most `k` elements is the set of values of a sequence of length
`k`. -/
theorem exists_image_univ_eq [DecidableEq V] {k : ℕ} {s : Finset V} (hs : s.Nonempty)
    (hk : #s ≤ k) :
    ∃ w : Fin k → V, univ.image w = s := by
  obtain ⟨x, hx⟩ := hs
  refine ⟨fun i => if h : (i : ℕ) < #s then (s.equivFin.symm ⟨i, h⟩ : V) else x, ?_⟩
  ext y
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    split_ifs with h
    · exact (s.equivFin.symm ⟨i, h⟩).2
    · exact hx
  · intro hy
    refine ⟨⟨s.equivFin ⟨y, hy⟩, (s.equivFin ⟨y, hy⟩).2.trans_le hk⟩, ?_⟩
    rw [dite_eq_left (s.equivFin ⟨y, hy⟩).2, Fin.eta, Equiv.symm_apply_apply]

/-- **Replacing an element by a sequence.** Let `E` be a relation between finite sets `A` and `V`
that holds for a proportion `a` of all pairs, and let `N` be a set of sequences of length `k` in `V`
such that every subset of `V` of proportion `a / 2` contains a proportion `c` of all sequences as
members of `N`. Then for some sequence `w` in `N` a proportion `a c / 2` of the elements of `A` is
related to all members of `w`. -/
theorem exists_common_sequence {A : Type*} [Fintype A] [Nonempty A] [Nonempty V] {k : ℕ}
    (E : A → V → Prop) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (N : Finset (Fin k → V))
    (hE : a * (Fintype.card A * Fintype.card V) ≤ ∑ x, (({v | E x v} : Set V).ncard : ℝ))
    (hN : ∀ U : Finset V, a / 2 * Fintype.card V ≤ #U →
      c * Fintype.card V ^ k ≤ ({w | w ∈ N ∧ ∀ i, w i ∈ U} : Set (Fin k → V)).ncard) :
    ∃ w ∈ N, a / 2 * c * Fintype.card A ≤ ({x | ∀ i, E x (w i)} : Set A).ncard := by
  classical
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at hE hN ⊢
  have hV : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hA : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  -- many elements of `A` are related to many elements of `V`
  let B : Finset A := univ.filter fun x => a / 2 * Fintype.card V ≤ #(univ.filter fun v => E x v)
  have hB : a / 2 * Fintype.card A ≤ #B := by
    have h1 : ∑ x, (#(univ.filter fun v => E x v) : ℝ) ≤
        ∑ x, ((if x ∈ B then (Fintype.card V : ℝ) else 0) + a / 2 * Fintype.card V) := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ B
      · rw [ite_eq_left hx]
        have : (#(univ.filter fun v => E x v) : ℝ) ≤ Fintype.card V := by
          exact_mod_cast card_le_univ _
        have : 0 < a / 2 * Fintype.card V := by positivity
        linarith
      · rw [ite_eq_right hx, zero_add]
        exact (not_le.1 fun h => hx (mem_filter.2 ⟨mem_univ x, h⟩)).le
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, univ_inter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, card_univ] at h1
    refine le_of_mul_le_mul_right ?_ hV
    nlinarith [hE.trans h1]
  -- double counting of the pairs of an element of `A` and a sequence
  have h2 : ∑ w ∈ N, (#(univ.filter fun x => ∀ i, E x (w i)) : ℝ) =
      ∑ x, (#(univ.filter fun w => w ∈ N ∧ ∀ i, E x (w i)) : ℝ) := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := N)
      (t := (univ : Finset A)) fun w x => ∀ i, E x (w i)
    have h' : ∀ x, univ.filter (fun w => w ∈ N ∧ ∀ i, E x (w i)) =
        N.filter fun w => ∀ i, E x (w i) := fun x => by ext w; simp
    simp only [h']
    exact_mod_cast h
  have h3 : a / 2 * Fintype.card A * (c * Fintype.card V ^ k) ≤
      ∑ x, (#(univ.filter fun w => w ∈ N ∧ ∀ i, E x (w i)) : ℝ) := by
    calc a / 2 * Fintype.card A * (c * (Fintype.card V : ℝ) ^ k)
        ≤ #B * (c * (Fintype.card V : ℝ) ^ k) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = ∑ x ∈ B, c * (Fintype.card V : ℝ) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ B, (#(univ.filter fun w => w ∈ N ∧ ∀ i, E x (w i)) : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have := hN (univ.filter fun v => E x v) (mem_filter.1 hx).2
          simpa only [mem_filter, mem_univ, true_and] using this
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ => by positivity
  rw [← h2] at h3
  have hNne : N.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.sum_empty] at h3
    exact absurd h3 (not_le.2 (by positivity))
  refine Finset.exists_le_of_sum_le hNne (le_trans ?_ h3)
  rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : (#N : ℝ) ≤ Fintype.card V ^ k := by
    have := card_le_univ N
    rw [Fintype.card_fun, Fintype.card_fin] at this
    exact_mod_cast this
  calc (#N : ℝ) * (a / 2 * c * Fintype.card A)
      ≤ Fintype.card V ^ k * (a / 2 * c * Fintype.card A) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by ring

/-- **Replacing all elements by sequences.** Fix `k`, `m`, `c > 0` and `a > 0`. There is an `e > 0`
with the following property. Let `N` be a set of sequences of length `k` in a finite set `V` such
that every subset `U` of `V` of proportion at least `e` contains at least `c |U|^k` members of `N`.
Then for every set `T` that contains a proportion `a` of all sequences of length `m` there are
members `W 1, …, W m` of `N` such that all sequences with `i`-th member in `W i` lie in `T`. -/
theorem exists_nonfaces_of_dense (k : ℕ) {c : ℝ} (hc : 0 < c) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ e : ℝ, 0 < e ∧ ∀ {V : Type*} [Fintype V] [Nonempty V] (N : Finset (Fin k → V)),
      (∀ U : Finset V, e * Fintype.card V ≤ #U →
        c * #U ^ k ≤ ({w | w ∈ N ∧ ∀ i, w i ∈ U} : Set (Fin k → V)).ncard) →
      ∀ T : Set (Fin m → V), a * Fintype.card V ^ m ≤ T.ncard →
        ∃ W : Fin m → Fin k → V, (∀ i, W i ∈ N) ∧
          ∀ φ : Fin m → Fin k, (fun i => W i (φ i)) ∈ T := by
  induction m generalizing a with
  | zero =>
    refine ⟨1, one_pos, fun {V} _ _ N _ T hT => ?_⟩
    have h1 : 0 < (T.ncard : ℝ) := lt_of_lt_of_le (by simpa using ha) hT
    obtain ⟨t, ht⟩ := (Set.ncard_pos (Set.toFinite T)).1 (by exact_mod_cast h1)
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun φ => by convert ht⟩
  | succ m ih =>
    let c' := c * (a / 2) ^ k
    have hc' : 0 < c' := by positivity
    obtain ⟨e, he, h⟩ := ih (a := a / 2 * c') (by positivity)
    refine ⟨min (a / 2) e, by positivity, fun {V} _ _ N hN T hT => ?_⟩
    classical
    have hV : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hE : a * (Fintype.card (Fin m → V) * Fintype.card V) ≤
        ∑ x : Fin m → V, (({v | (Fin.cons v x : Fin (m + 1) → V) ∈ T} : Set V).ncard : ℝ) := by
      -- the proportion of `T`, sorted by the first member of the sequences
      have h1 : T.ncard =
          ∑ x : Fin m → V, ({v | (Fin.cons v x : Fin (m + 1) → V) ∈ T} : Set V).ncard := by
        simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
        rw [← Finset.card_sigma]
        refine Finset.card_bij' (fun t _ => ⟨Fin.tail t, t 0⟩) (fun p _ => Fin.cons p.2 p.1)
          ?_ ?_ ?_ ?_
        · intro t ht
          simpa using ht
        · intro p hp
          simpa using hp
        · intro t _
          simp
        · intro p _
          simp
      rw [← Nat.cast_sum, ← h1, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_succ]
      exact hT
    have hN' : ∀ U : Finset V, a / 2 * Fintype.card V ≤ #U →
        c' * Fintype.card V ^ k ≤ ({w | w ∈ N ∧ ∀ i, w i ∈ U} : Set (Fin k → V)).ncard := by
      intro U hU
      refine le_trans ?_ (hN U (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hV.le) hU))
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU k) hc.le
    obtain ⟨w, hw, hcard⟩ := exists_common_sequence (A := Fin m → V)
      (fun x v => (Fin.cons v x : Fin (m + 1) → V) ∈ T) ha hc' N hE hN'
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hcard
    obtain ⟨W, hW, hφ⟩ := h N (fun U hU => hN U (le_trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hV.le) hU)) _ hcard
    refine ⟨Fin.cons w W, fun i => Fin.cases hw hW i, fun φ => ?_⟩
    convert hφ (fun i => φ i.succ) (φ 0) using 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-! ### Complexes without large faces -/

/-- **Many nonfaces.** Let `X` be a family of sets of vertices with the empty set such that a set
whose subsets with at most `k` elements are in `X` is in `X`, and such that there are no `k`
nonfaces for which all choices of one vertex from each of them give a face with `k` vertices. If all
faces in `U` have fewer than `|U| / 2` vertices, then at least `|U|^k / (2 k²)^k` of the sequences
of length `k` in `U` have a nonface as set of values. -/
theorem pow_card_le_mul_card_nonfaces [DecidableEq V] {k : ℕ} (hk : 0 < k) {X : Set (Finset V)}
    (hempty : ∅ ∈ X) (hhelly : ∀ U : Finset V, (∀ s ⊆ U, #s ≤ k → s ∈ X) → U ∈ X)
    (hcol : ∀ W : Fin k → Fin k → V, (∀ i, univ.image (W i) ∉ X) →
      ∃ φ : Fin k → Fin k, #(univ.image fun i => W i (φ i)) = k →
        univ.image (fun i => W i (φ i)) ∉ X)
    {U : Finset V} (hU : ∀ s ⊆ U, s ∈ X → 2 * #s < #U) :
    #U ^ k ≤ (2 * k ^ 2) ^ k *
      ({w | univ.image w ∉ X ∧ ∀ i, w i ∈ U} : Set (Fin k → V)).ncard := by
  classical
  -- a largest family of disjoint nonfaces with at most `k` vertices
  let 𝓕 : Finset (Finset (Finset V)) := univ.filter fun P =>
    (∀ s ∈ P, s ⊆ U ∧ s ∉ X ∧ #s ≤ k) ∧ (P : Set (Finset V)).PairwiseDisjoint id
  obtain ⟨P, hP, hmax⟩ := 𝓕.exists_max_image card ⟨∅, by simp [𝓕]⟩
  obtain ⟨hP1, hP2⟩ := (mem_filter.1 hP).2
  -- the other vertices form a face
  have hrest : U \ P.biUnion id ∈ X := by
    refine hhelly _ fun s hs hsk => ?_
    by_contra hsX
    have hsne : s.Nonempty := nonempty_iff_ne_empty.2 fun h => hsX (h ▸ hempty)
    have hdisj : ∀ t ∈ P, Disjoint s t := fun t ht => disjoint_left.2 fun x hx hxt =>
      (mem_sdiff.1 (hs hx)).2 (mem_biUnion.2 ⟨t, ht, hxt⟩)
    have hsP : s ∉ P := fun h => by
      obtain ⟨x, hx⟩ := hsne
      exact disjoint_left.1 (hdisj s h) hx hx
    have h1 := hmax (insert s P) (mem_filter.2 ⟨mem_univ _, fun t ht => ?_, ?_⟩)
    · rw [card_insert_of_notMem hsP] at h1
      omega
    · rcases mem_insert.1 ht with rfl | ht
      · exact ⟨hs.trans sdiff_subset, hsX, hsk⟩
      · exact hP1 t ht
    · rw [coe_insert]
      exact hP2.insert fun t ht _ => hdisj t ht
  have hcard : #U < 2 * k * #P := by
    have h1 := hU _ sdiff_subset hrest
    have h2 : #(P.biUnion id) ≤ #P * k := card_biUnion_le_card_mul _ _ _ fun s hs => (hP1 s hs).2.2
    have h3 := card_le_card_sdiff_add_card (s := U) (t := P.biUnion id)
    nlinarith
  rcases lt_or_ge (#P) k with hPk | hPk
  · -- few vertices
    have h1 : #U ^ k ≤ (2 * k ^ 2) ^ k := Nat.pow_le_pow_left (by nlinarith) k
    refine h1.trans (Nat.le_mul_of_pos_right _ ((Set.ncard_pos (Set.toFinite _)).2 ?_))
    have h2 : U ∉ X := fun h => by have := hU U (Subset.refl U) h; omega
    obtain ⟨s, hsU, hsk, hsX⟩ : ∃ s ⊆ U, #s ≤ k ∧ s ∉ X := by
      by_contra hcon
      push Not at hcon
      exact h2 (hhelly U hcon)
    have hsne : s.Nonempty := nonempty_iff_ne_empty.2 fun h => hsX (h ▸ hempty)
    obtain ⟨w, rfl⟩ := exists_image_univ_eq hsne hsk
    exact ⟨w, hsX, fun i => hsU (mem_image_of_mem w (mem_univ i))⟩
  · -- a nonface for every choice of `k` members of the family
    have hw : ∀ s : P, ∃ w : Fin k → V, univ.image w = s.1 := fun s =>
      exists_image_univ_eq (nonempty_iff_ne_empty.2 fun h =>
        (hP1 s.1 s.2).2.1 (by rw [h]; exact hempty)) (hP1 s.1 s.2).2.2
    choose w hw using hw
    have hφ : ∀ σ : Fin k ↪ P, ∃ φ : Fin k → Fin k,
        univ.image (fun i => w (σ i) (φ i)) ∉ X := fun σ => by
      obtain ⟨φ, hφ⟩ := hcol (fun i => w (σ i)) fun i => by rw [hw]; exact (hP1 _ (σ i).2).2.1
      refine ⟨φ, hφ ?_⟩
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro i j hij
      by_contra hne
      have h1 : (σ i).1 ≠ (σ j).1 := fun h => hne (σ.injective (Subtype.ext h))
      have h2 : Disjoint (σ i).1 (σ j).1 := hP2 (σ i).2 (σ j).2 h1
      have h3 : w (σ i) (φ i) ∈ (σ i).1 := hw (σ i) ▸ mem_image_of_mem _ (mem_univ _)
      refine disjoint_left.1 h2 h3 ?_
      rw [show w (σ i) (φ i) = w (σ j) (φ j) from hij]
      exact hw (σ j) ▸ mem_image_of_mem _ (mem_univ _)
    choose φ hφ using hφ
    have hmem : ∀ σ : Fin k ↪ P, ∀ i, w (σ i) (φ σ i) ∈ (σ i).1 := fun σ i => by
      have h1 : w (σ i) (φ σ i) ∈ univ.image (w (σ i)) := mem_image_of_mem _ (mem_univ _)
      rwa [hw] at h1
    have h1 : (#P).descFactorial k ≤
        ({w | univ.image w ∉ X ∧ ∀ i, w i ∈ U} : Set (Fin k → V)).ncard := by
      have h2 : Fintype.card (Fin k ↪ P) = (#P).descFactorial k := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
      rw [← h2, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      refine Set.ncard_le_ncard_of_injOn (fun σ i => w (σ i) (φ σ i))
        (fun σ _ => ⟨hφ σ, fun i => (hP1 _ (σ i).2).1 (hmem σ i)⟩) (fun σ _ τ _ h => ?_)
        (Set.toFinite _)
      refine DFunLike.ext _ _ fun i => Subtype.ext ?_
      by_contra hne
      refine disjoint_left.1 (hP2 (σ i).2 (τ i).2 hne) (hmem σ i) ?_
      rw [show w (σ i) (φ σ i) = w (τ i) (φ τ i) from congrFun h i]
      exact hmem τ i
    have h3 : #P ≤ k * (#P + 1 - k) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hPk
      rw [hm, show k + m + 1 - k = m + 1 by omega]
      nlinarith
    calc #U ^ k ≤ (2 * k * (k * (#P + 1 - k))) ^ k :=
          Nat.pow_le_pow_left (hcard.le.trans (Nat.mul_le_mul_left _ h3)) k
      _ = (2 * k ^ 2) ^ k * (#P + 1 - k) ^ k := by rw [← mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_sub_le_descFactorial _ _).trans h1)

/-- **Large faces from the colorful Helly property** (after A. F. Holmsen, *Large cliques in
hypergraphs with forbidden substructures*, arXiv:1903.00245). For every `k ≥ 1` and `a > 0` there is
a `b > 0` with the following property. Let `X` be a family of subsets of a set with `n ≥ k` elements
that contains the empty set, such that a set whose subsets with at most `k` elements are in `X` is
in `X`, and such that there are no `k` sets outside `X` for which all choices of one element from
each of them give a member of `X` with `k` elements. If at least `a · C(n, k)` sets with `k`
elements are in `X`, then a set with at least `b n` elements is in `X`. -/
theorem exists_large_face_of_colorful {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {X : Set (Finset V)}, ∅ ∈ X →
      (∀ U : Finset V, (∀ s ⊆ U, #s ≤ k → s ∈ X) → U ∈ X) →
      (∀ W : Fin k → Fin k → V, (∀ i, univ.image (W i) ∉ X) →
        ∃ φ : Fin k → Fin k, #(univ.image fun i => W i (φ i)) = k →
          univ.image (fun i => W i (φ i)) ∉ X) →
      k ≤ Fintype.card V → a * (Fintype.card V).choose k ≤ (faces X k).ncard →
      ∃ s ∈ X, b * Fintype.card V ≤ #s := by
  let c : ℝ := ((2 * (k : ℝ) ^ 2) ^ k)⁻¹
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hc : 0 < c := by positivity
  let a' : ℝ := a / (k ^ k * k.factorial)
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  obtain ⟨e, he, h⟩ := exists_nonfaces_of_dense k hc k (a := a') (by positivity)
  refine ⟨e / 2, by positivity, fun {V} _ _ {X} hempty hhelly hcol hn hX => ?_⟩
  by_contra hcon
  push Not at hcon
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  -- the sequences that enumerate the faces with `k` vertices
  let T : Set (Fin k → V) := {t | #(univ.image t) = k ∧ univ.image t ∈ X}
  have hT : a' * (Fintype.card V : ℝ) ^ k ≤ T.ncard := by
    have h1 : (faces X k).ncard ≤ T.ncard := by
      have h2 : faces X k ⊆ (fun t : Fin k → V => univ.image t) '' T := fun s hs => by
        obtain ⟨t, rfl⟩ := exists_image_univ_eq (k := k) (card_pos.1 (hs.2 ▸ hk)) hs.2.le
        exact ⟨t, ⟨hs.2, hs.1⟩, rfl⟩
      exact (Set.ncard_le_ncard h2 (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    have h3 : (Fintype.card V : ℝ) ^ k ≤ k ^ k * k.factorial * (Fintype.card V).choose k := by
      have h4 := Nat.pow_sub_le_descFactorial (Fintype.card V) k
      rw [Nat.descFactorial_eq_factorial_mul_choose] at h4
      have h5 : Fintype.card V ≤ k * (Fintype.card V + 1 - k) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
        rw [hm, show k + m + 1 - k = m + 1 by omega]
        nlinarith
      have h6 := (Nat.pow_le_pow_left h5 k).trans
        ((mul_pow _ _ _).le.trans (Nat.mul_le_mul_left (k ^ k) h4))
      rw [← mul_assoc] at h6
      exact_mod_cast h6
    calc a' * (Fintype.card V : ℝ) ^ k
        ≤ a' * (k ^ k * k.factorial * (Fintype.card V).choose k) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = a * (Fintype.card V).choose k := by
          simp only [a']
          field_simp
      _ ≤ T.ncard := hX.trans (by exact_mod_cast h1)
  classical
  have hN : ∀ U : Finset V, e * Fintype.card V ≤ #U → c * #U ^ k ≤
      ({w | w ∈ univ.filter (fun w : Fin k → V => univ.image w ∉ X) ∧ ∀ i, w i ∈ U} :
        Set (Fin k → V)).ncard := by
    intro U hU
    have h1 := pow_card_le_mul_card_nonfaces hk hempty hhelly hcol (U := U) fun s _ hsX => by
      have h2 := hcon s hsX
      have h3 : (2 * #s : ℝ) < #U := by linarith
      exact_mod_cast h3
    simp only [mem_filter, mem_univ, true_and]
    rw [inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast h1
  obtain ⟨W, hW, hφ⟩ := h _ hN T hT
  obtain ⟨φ, hφ'⟩ := hcol W fun i => (mem_filter.1 (hW i)).2
  exact hφ' (hφ φ).1 (hφ φ).2

/-! ### Leray complexes and good covers -/

/-- The colorful Helly property of a `d`-Leray complex for nonfaces that are given as sets of values
of sequences. -/
theorem IsLeray.exists_transversal_notMem {K : Type*} [Field K] [LinearOrder V] {d : ℕ}
    {X : Set (Finset V)} (hd : IsLeray K d X) (hX : IsLowerSet X) (hne : X.Nonempty)
    (W : Fin (d + 1) → Fin (d + 1) → V) (hW : ∀ i, univ.image (W i) ∉ X) :
    ∃ φ : Fin (d + 1) → Fin (d + 1), #(univ.image fun i => W i (φ i)) = d + 1 →
      univ.image (fun i => W i (φ i)) ∉ X := by
  classical
  by_contra hcon
  push Not at hcon
  -- the sets are disjoint
  have hdisj : ∀ i j a b, W i a = W j b → i = j := by
    intro i j a b hab
    by_contra hij
    have h1 := (hcon fun l => if l = i then a else b).1
    have h2 : Function.Injective fun l => W l (if l = i then a else b) := by
      rw [← Set.injOn_univ, ← coe_univ]
      exact card_image_iff.1 (by rw [h1, card_univ, Fintype.card_fin])
    refine hij (h2 ?_)
    change W i (if i = i then a else b) = W j (if j = i then a else b)
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hij), hab]
  -- the complex on the union of the sets, colored by the sets
  let Y := {v : V // ∃ i a, W i a = v}
  let col : Y → Fin (d + 1) := fun v => v.2.choose
  have hcol : ∀ v : Y, ∃ a, W (col v) a = v.1 := fun v => v.2.choose_spec
  have hYne : (Leray.preimage (Subtype.val : Y → V) X).Nonempty := by
    obtain ⟨s, hs⟩ := hne
    refine ⟨∅, ?_⟩
    rw [mem_preimage, image_empty]
    exact hX (empty_subset s) hs
  have htr : ∀ s : Finset Y, Set.BijOn col s Set.univ →
      s ∈ Leray.preimage (Subtype.val : Y → V) X := by
    intro s hs
    have h1 : ∀ i, ∃ a, ∃ v ∈ s, col v = i ∧ W i a = v.1 := fun i => by
      obtain ⟨v, hv, rfl⟩ := hs.surjOn (Set.mem_univ i)
      obtain ⟨a, ha⟩ := hcol v
      exact ⟨a, v, hv, rfl, ha⟩
    choose φ hφ using h1
    rw [mem_preimage]
    convert (hcon φ).2 using 1
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨v', hv', h2, h3⟩ := hφ (col v)
      exact ⟨col v, by rw [h3, hs.injOn hv' hv h2]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨v, hv, -, h3⟩ := hφ i
      exact ⟨v, hv, h3.symm⟩
  obtain ⟨i, hi⟩ := (hd.preimage (f := (Subtype.val : Y → V))
    Subtype.val_injective).exists_colorClass_mem (isLowerSet_preimage hX _) hYne (by simp) col
      htr
  refine hW i (hX (fun v hv => ?_) hi)
  obtain ⟨a, -, rfl⟩ := mem_image.1 hv
  refine mem_image.2 ⟨⟨W i a, i, a, rfl⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
  obtain ⟨b, hb⟩ := hcol ⟨W i a, i, a, rfl⟩
  exact hdisj _ _ _ _ hb

/-- **The fractional Helly property of `d`-Leray complexes** (N. Alon, G. Kalai, J. Matoušek, R.
Meshulam, *Transversal numbers for hypergraphs arising in geometry* (2002)). For every `d` and `a >
0` there is a `b > 0` such that every complex on `n ≥ d + 1` vertices that is `d`-Leray over a field
and in which at least `a · C(n, d + 1)` of the sets of `d + 1` vertices are faces has a face with at
least `b n` vertices. -/
theorem exists_large_face_of_isLeray (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ (K : Type*) [Field K] {V : Type*} [Fintype V] [LinearOrder V]
      {X : Set (Finset V)}, IsLowerSet X → IsLeray K d X → d + 1 ≤ Fintype.card V →
      a * (Fintype.card V).choose (d + 1) ≤ (faces X (d + 1)).ncard →
      ∃ s ∈ X, b * Fintype.card V ≤ #s := by
  obtain ⟨b, hb, h⟩ := exists_large_face_of_colorful d.succ_pos ha
  refine ⟨b, hb, fun K _ {V} _ _ {X} hX hd hn hcard => ?_⟩
  have hne : X.Nonempty := by
    have h1 : 0 < ((faces X (d + 1)).ncard : ℝ) :=
      (mul_pos ha (by exact_mod_cast Nat.choose_pos hn)).trans_le hcard
    obtain ⟨s, hs⟩ := (Set.ncard_pos (Set.toFinite _)).1 (by exact_mod_cast h1)
    exact ⟨s, hs.1⟩
  obtain ⟨s₀, hs₀⟩ := hne
  exact h (hX (empty_subset s₀) hs₀) (fun U hU => hd.mem_of_forall_card_le hU)
    (fun W hW => hd.exists_transversal_notMem hX ⟨s₀, hs₀⟩ W hW) hn hcard

/-- **The fractional Helly theorem for good covers** (N. Alon, G. Kalai, J. Matoušek, R. Meshulam,
*Transversal numbers for hypergraphs arising in geometry* (2002)). For every `d` and `a > 0` there
is a `b > 0` with the following property. Let `U i` be `n ≥ d + 1` open sets in a real normed space
of dimension `d` all of whose nonempty intersections are contractible. If at least `a · C(n, d + 1)`
of the families of `d + 1` sets have a common point, then some point lies in at least `b n` of the
sets. -/
theorem topological_fractional_helly (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {ι : Type*} [Fintype ι] {U : ι → Set E}, finrank ℝ E = d → (∀ i, IsOpen (U i)) →
      (∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty → ContractibleSpace ↥(⋂ i ∈ s, U i)) →
      d + 1 ≤ Fintype.card ι →
      a * (Fintype.card ι).choose (d + 1) ≤
        {s : Finset ι | #s = d + 1 ∧ (⋂ i ∈ s, U i).Nonempty}.ncard →
      ∃ x, b * Fintype.card ι ≤ {i | x ∈ U i}.ncard := by
  obtain ⟨b, hb, h⟩ := exists_large_face_of_isLeray d ha
  refine ⟨b, hb, fun {E} _ _ _ {ι} _ {U} hE hU hcon hn hcard => ?_⟩
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hset : {s : Finset ι | #s = d + 1 ∧ (⋂ i ∈ s, U i).Nonempty} =
      faces (nerveFaces U) (d + 1) := by
    ext s
    exact and_comm
  rw [hset] at hcard
  obtain ⟨s, ⟨x, hx⟩, hs⟩ := h ℚ (isLowerSet_nerveFaces U)
    (hE ▸ isLeray_nerveFaces_of_contractibleSpace ℚ hU hcon) hn hcard
  refine ⟨x, hs.trans ?_⟩
  have h1 : #s ≤ {i | x ∈ U i}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun i hi => Set.mem_iInter₂.1 hx i hi) (Set.toFinite _)
  exact_mod_cast h1

end TopComb.Leray
