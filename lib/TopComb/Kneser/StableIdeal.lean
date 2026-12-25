module

public import TopComb.Combinatorics.NikodymIdeal
public import TopComb.Kneser.StableConjecture

/-!
# An ideal with the Nikodým property that is not nonatomic

N. Alon, L. Drewnowski and T. Łuczak, *Stable Kneser hypergraphs and ideals in ℕ with the Nikodým
property* (2009), construct a family `F` of finite subsets of `ℕ` such that the ideal of the sets
`A` with `|A ∩ F n| / |F n| → 0` has the Nikodým property and is not nonatomic. The members of `F`
are the edges of the stable Kneser hypergraphs with vertices the `r`-stable `r ^ 3`-subsets of a
cyclically ordered set with `r ^ 4 + r ^ 2` elements, for the powers `r = 2, 4, 8, …`.

* `exists_monochromatic_edge`: since the chromatic number of this hypergraph is larger than `r`,
  every coloring of the vertices with at most `r` colors has a monochromatic edge.
* `exists_window`: Lemma 3.1 of the paper. For nonnegative weights and `q ≤ r`, the vertices that
  meet a suitable set of `q` cyclically consecutive points carry at least the proportion `q m / n`
  of the weight, and at most `q` members of an edge are among them.
* `exists_not_isNonatomicIdeal_hasNikodymProperty`: Theorem 2.3 of the paper.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

namespace StableIdeal

/-- The uniformity `r = 2 ^ (k + 1)` of the `k`-th hypergraph. -/
def unif (k : ℕ) : ℕ := 2 ^ (k + 1)

/-- The size `r ^ 3` of the vertices of the `k`-th hypergraph. -/
def size (k : ℕ) : ℕ := unif k ^ 3

/-- The size `r ^ 4 + r ^ 2` of the ground set of the `k`-th hypergraph. -/
def ground (k : ℕ) : ℕ := unif k * size k + unif k ^ 2

theorem two_le_unif (k : ℕ) : 2 ≤ unif k := by
  rw [unif, pow_succ]
  have := Nat.one_le_two_pow (n := k)
  omega

theorem size_pos (k : ℕ) : 0 < size k := pow_pos (by have := two_le_unif k; omega) _

theorem ground_pos (k : ℕ) : 0 < ground k :=
  Nat.add_pos_right _ (pow_pos (by have := two_le_unif k; omega) _)

/-- The vertices of the `k`-th hypergraph: the `r`-stable `r ^ 3`-subsets of the ground set. -/
abbrev Vertex (k : ℕ) : Type := {σ : Finset (Fin (ground k)) // σ.card = size k ∧
  IsStable (unif k) σ}

instance (k : ℕ) : Fintype (Vertex k) := Fintype.ofFinite _

/-- The edges of all hypergraphs: sets of `r` pairwise disjoint vertices of one hypergraph. -/
abbrev Edge : Type := {e : Σ k, Finset (Vertex k) // e.2.card = unif e.1 ∧
  ∀ σ ∈ e.2, ∀ τ ∈ e.2, σ ≠ τ → Disjoint σ.1 τ.1}

/-- An edge as a set of points of the disjoint union of the vertex sets. -/
def edgeSet (e : Edge) : Finset (Σ k, Vertex k) :=
  e.1.2.map (Function.Embedding.sigmaMk e.1.1)

theorem mem_edgeSet {e : Edge} {v : Σ k, Vertex k} :
    v ∈ edgeSet e ↔ ∃ σ ∈ e.1.2, (⟨e.1.1, σ⟩ : Σ k, Vertex k) = v := by
  rw [edgeSet, mem_map]
  rfl

theorem edgeSet_nonempty (e : Edge) : (edgeSet e).Nonempty := by
  rw [edgeSet, map_nonempty, ← card_pos, e.2.1]
  have := two_le_unif e.1.1
  omega

theorem edgeSet_injective : Function.Injective edgeSet := by
  rintro ⟨⟨k, s⟩, hs⟩ ⟨⟨l, t⟩, ht⟩ h
  obtain ⟨v, hv⟩ := edgeSet_nonempty ⟨⟨k, s⟩, hs⟩
  obtain ⟨σ, -, hσ⟩ := mem_edgeSet.mp hv
  rw [h] at hv
  obtain ⟨τ, -, hτ⟩ := mem_edgeSet.mp hv
  have hkl : l = k := congrArg Sigma.fst (hτ.trans hσ.symm)
  subst hkl
  have : s = t := Finset.map_injective _ h
  subst this
  rfl

/-- **A monochromatic edge.** The chromatic number of the `k`-th hypergraph is larger than its
uniformity `r`, because `r` is a power of two (Corollary 3.4 of N. Alon, L. Drewnowski and
T. Łuczak (2009)). -/
theorem exists_monochromatic_edge (k : ℕ) {κ : Type*} [Finite κ] (hκ : Nat.card κ ≤ unif k)
    (c : Vertex k → κ) : ∃ e : Edge, e.1.1 = k ∧ ∃ b, ∀ σ : Vertex k,
      (⟨k, σ⟩ : Σ k, Vertex k) ∈ edgeSet e → c σ = b := by
  classical
  have hr := two_le_unif k
  have hnot : ¬ FamilyColorable (unif k) (unif k)
      {σ | σ ∈ kSets (ground k) (size k) ∧ IsStable (unif k) σ} := by
    intro h
    have h1 := familyChromatic_le h
    rw [show familyChromatic (unif k) {σ | σ ∈ kSets (ground k) (size k) ∧ IsStable (unif k) σ} =
      _ from stableKneserConjecture_two_pow (Nat.succ_pos k) (ground k) (size k) (size_pos k)
      (Nat.le_add_right _ _)] at h1
    have h2 : ground k - unif k * (size k - 1) = unif k + unif k ^ 2 := by
      have h3 : unif k * size k = unif k * (size k - 1) + unif k := by
        rw [← Nat.mul_succ]
        congr 1
        have := size_pos k
        omega
      rw [ground, h3]
      omega
    change (ground k - unif k * (size k - 1) + unif k - 2) / (unif k - 1) ≤ unif k at h1
    rw [h2, ← not_lt, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by omega)] at h1
    apply h1
    obtain ⟨s, hs⟩ : ∃ s, unif k = s + 2 := ⟨unif k - 2, by omega⟩
    rw [hs, show s + 2 - 1 = s + 1 by omega,
      show s + 2 + (s + 2) ^ 2 + (s + 2) - 2 = (s + 2).succ * (s + 1) + (2 * s + 3) by
        simp only [Nat.succ_eq_add_one]
        ring_nf
        omega]
    exact Nat.le_add_right _ _
  let f : κ ≃ Fin (Nat.card κ) := Finite.equivFin κ
  have hv0 : ¬ IsEmpty (Vertex k) := by
    intro h
    refine hnot ⟨fun _ => 0, fun σ hσ => (h.false ⟨σ, hσ⟩).elim, fun σ hσ _ =>
      (h.false ⟨σ ⟨0, by omega⟩, hσ _⟩).elim⟩
  obtain ⟨v₀⟩ := not_isEmpty_iff.mp hv0
  obtain ⟨σ, hσ, hd, hm⟩ := not_familyColorable_iff.mp hnot
    (fun σ => if h : σ.card = size k ∧ IsStable (unif k) σ then (f (c ⟨σ, h⟩)).val
      else 0) (fun σ hσ => by
      rw [dite_eq_left (show σ.card = size k ∧ IsStable (unif k) σ from hσ)]
      exact (f _).isLt.trans_le hκ)
  let τ : Fin (unif k) → Vertex k := fun i => ⟨σ i, hσ i⟩
  have hτ : Function.Injective τ := by
    intro i j hij
    by_contra hne
    have h1 := hd i j hne
    rw [show σ j = σ i from (congrArg Subtype.val hij).symm, disjoint_self_iff_empty] at h1
    have h2 : (σ i).card = size k := (hσ i).1
    rw [h1, card_empty] at h2
    exact absurd (size_pos k) (by omega)
  have hcol : ∀ i j, c (τ i) = c (τ j) := by
    intro i j
    have h1 := hm i j
    rw [dite_eq_left (show (σ i).card = size k ∧ IsStable (unif k) (σ i) from hσ i),
      dite_eq_left (show (σ j).card = size k ∧ IsStable (unif k) (σ j) from hσ j)] at h1
    exact f.injective (Fin.ext h1)
  refine ⟨⟨⟨k, univ.image τ⟩, ?_, ?_⟩, rfl, c (τ ⟨0, by omega⟩), ?_⟩
  · rw [card_image_of_injective _ hτ, card_univ, Fintype.card_fin]
  · intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := mem_image.mp hb
    exact hd i j fun h => hab (h ▸ rfl)
  · intro ρ hρ
    obtain ⟨ρ', hρ', h⟩ := mem_edgeSet.mp hρ
    obtain ⟨i, -, rfl⟩ := mem_image.mp hρ'
    rw [← eq_of_heq (Sigma.mk.inj h).2]
    exact hcol _ _

/-- The cyclic distance from `s` to `i` in the ground set `ℤ/n`. -/
def offset {n : ℕ} (s i : Fin n) : ℕ := (i.val + n - s.val) % n

theorem offset_injective {n : ℕ} (s : Fin n) : Function.Injective (offset s) := by
  intro i j h
  have hs := s.isLt
  have hi := i.isLt
  have hj := j.isLt
  have key : ∀ i : Fin n, offset s i = if s.val ≤ i.val then i.val - s.val
      else i.val + n - s.val := fun i => by
    have hi := i.isLt
    rw [offset]
    split_ifs with h
    · rw [show i.val + n - s.val = i.val - s.val + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [key, key] at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- A stable set has at most one element among `q ≤ r` cyclically consecutive points. -/
theorem eq_of_offset_lt {n r q : ℕ} (hq : q ≤ r) {σ : Finset (Fin n)} (hσ : IsStable r σ)
    {s i j : Fin n} (hi : i ∈ σ) (hj : j ∈ σ) (his : offset s i < q) (hjs : offset s j < q) :
    i = j := by
  have key : ∀ i j : Fin n, i ∈ σ → j ∈ σ → offset s i < q → offset s j < q → i ≠ j →
      offset s i < offset s j → False := by
    intro i j hi hj his hjs hij hlt
    have h1 := hσ i hi j hj hij
    have hs := s.isLt
    have hi' := i.isLt
    have hj' := j.isLt
    have h2 : (j.val + n - i.val) % n = offset s j - offset s i := by
      have h3 : (offset s i + (j.val + n - i.val)) % n = offset s j % n := by
        rw [offset, offset, Nat.mod_add_mod, Nat.mod_mod,
          show i.val + n - s.val + (j.val + n - i.val) = j.val + n - s.val + n by omega,
          Nat.add_mod_right]
      have h4 : offset s j < n := Nat.mod_lt _ (by omega)
      have h5 : (j.val + n - i.val) ≡ offset s j - offset s i [MOD n] := by
        refine Nat.ModEq.add_left_cancel' (offset s i) ?_
        rw [Nat.add_sub_cancel' hlt.le]
        exact h3
      rw [h5, Nat.mod_eq_of_lt (by omega)]
    omega
  by_contra hij
  rcases lt_trichotomy (offset s i) (offset s j) with h | h | h
  · exact key i j hi hj his hjs hij h
  · exact hij (offset_injective s h)
  · exact key j i hj hi hjs his (Ne.symm hij) h

/-- A point lies in at least `q ≤ n` sets of `q` cyclically consecutive points. -/
theorem le_card_filter_offset {n q : ℕ} (hq : q ≤ n) (i : Fin n) :
    q ≤ (univ.filter fun s : Fin n => offset s i < q).card := by
  have hi := i.isLt
  let f : ℕ → Fin n := fun j => ⟨(i.val + n - j) % n, Nat.mod_lt _ (by omega)⟩
  have hf : ∀ j < q, offset (f j) i = j := by
    intro j hj
    change (i.val + n - (i.val + n - j) % n) % n = j
    rcases le_or_gt j i.val with h | h
    · rw [show i.val + n - j = i.val - j + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show i.val - j < n by omega),
        show i.val + n - (i.val - j) = j + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (show i.val + n - j < n by omega),
        show i.val + n - (i.val + n - j) = j by omega, Nat.mod_eq_of_lt (by omega)]
  calc q = (range q).card := (card_range q).symm
    _ ≤ _ := card_le_card_of_injOn f (fun j hj => by
        have hj' := mem_range.mp hj
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by rw [hf j hj']; exact hj'⟩))
        fun a ha b hb hab => by
          rw [← hf a (mem_range.mp ha), ← hf b (mem_range.mp hb), hab]

open Classical in
/-- **Lemma 3.1 of N. Alon, L. Drewnowski and T. Łuczak** (2009): for nonnegative weights on the
`r`-stable `m`-subsets of `ℤ/n` and `q ≤ r`, there are `q` consecutive points such that the sets
that meet them carry at least the proportion `q m / n` of the weight. -/
theorem exists_window {n r q m : ℕ} (hn : 0 < n) (hq : q ≤ r) (hqn : q ≤ n)
    [Fintype {σ : Finset (Fin n) // σ.card = m ∧ IsStable r σ}]
    (y : {σ : Finset (Fin n) // σ.card = m ∧ IsStable r σ} → ℝ) (hy : ∀ σ, 0 ≤ y σ) :
    ∃ s : Fin n, (q * m : ℝ) / n * ∑ σ, y σ ≤
      ∑ σ with ∃ i ∈ σ.1, offset s i < q, y σ := by
  have hcount : ∀ σ : {σ : Finset (Fin n) // σ.card = m ∧ IsStable r σ},
      q * m ≤ (univ.filter fun s : Fin n => ∃ i ∈ σ.1, offset s i < q).card := by
    intro σ
    have h1 : (univ.filter fun s : Fin n => ∃ i ∈ σ.1, offset s i < q) =
        σ.1.biUnion fun i => univ.filter fun s : Fin n => offset s i < q := by
      ext s
      simp
    rw [h1, card_biUnion fun i hi j hj hij => ?_]
    · calc q * m = ∑ _i ∈ σ.1, q := by rw [sum_const, σ.2.1, smul_eq_mul, Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun i _ => le_card_filter_offset hqn i
    · refine disjoint_left.mpr fun s hs hs' => hij ?_
      exact eq_of_offset_lt hq σ.2.2 hi hj (mem_filter.mp hs).2 (mem_filter.mp hs').2
  have hsum : ∑ _s : Fin n, (q * m : ℝ) / n * ∑ σ, y σ ≤
      ∑ s : Fin n, ∑ σ with ∃ i ∈ σ.1, offset s i < q, y σ := by
    have h1 : ∑ s : Fin n, ∑ σ with ∃ i ∈ σ.1, offset s i < q, y σ =
        ∑ σ, ((univ.filter fun s : Fin n => ∃ i ∈ σ.1, offset s i < q).card : ℝ) * y σ := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_div_cancel₀ _ (by exact_mod_cast hn.ne'), mul_sum]
    refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right ?_ (hy σ)
    exact_mod_cast hcount σ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, -, hs⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨s, hs⟩

/-- The edges satisfy the criterion for the Nikodým property. -/
theorem hasSparseHeavySets_edgeSet : HasSparseHeavySets edgeSet := by
  classical
  refine ⟨fun v => ?_, fun a ha => ?_⟩
  · -- a vertex lies only in edges of its own hypergraph
    refine Set.Finite.of_finite_image (f := Subtype.val)
      ((Set.finite_range fun s : Finset (Vertex v.1) =>
        (⟨v.1, s⟩ : Σ k, Finset (Vertex k))).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨σ, -, rfl⟩ := mem_edgeSet.mp he
    exact ⟨e.1.2, rfl⟩
  set b : ℝ := min a 1 / 2 with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 / 2 := by have := min_le_right a 1; linarith
  have hba : 2 * b ≤ a := by have := min_le_left a 1; linarith
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / b)
  refine ⟨(range k₀).sigma fun _ => univ, b / 2, by positivity, fun x hx E hE => ?_⟩
  let q : ℕ → ℕ := fun k => ⌈b * unif k⌉₊
  have hqr : ∀ k, q k ≤ unif k := fun k => Nat.ceil_le.mpr (by
    have : (0 : ℝ) ≤ unif k := by positivity
    nlinarith)
  have hr0 : ∀ k, (2 : ℝ) ≤ unif k := fun k => by exact_mod_cast two_le_unif k
  have hqn : ∀ k, q k ≤ ground k := fun k => (hqr k).trans (by
    have h1 : unif k * 1 ≤ unif k * size k := Nat.mul_le_mul_left _ (size_pos k)
    have h2 := Nat.le_add_right (unif k * size k) (unif k ^ 2)
    rw [ground]
    omega)
  let y : ∀ k, Vertex k → ℝ := fun k σ => if (⟨k, σ⟩ : Σ k, Vertex k) ∈ E then x ⟨k, σ⟩ else 0
  choose s hs using fun k => exists_window (ground_pos k) (hqr k) (hqn k) (y k) (fun σ => by
    simp only [y]
    split_ifs
    exacts [hx _, le_rfl])
  let W := E.filter fun v => ∃ i ∈ v.2.1, offset (s v.1) i < q v.1
  refine ⟨W, filter_subset _ _, fun e => ?_, ?_⟩
  · -- the relative density in an edge
    by_cases hek : e.1.1 < k₀
    · have h0 : (W : Set (Σ k, Vertex k)) ∩ edgeSet e = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun v hv => ?_
        obtain ⟨σ, -, hσ⟩ := mem_edgeSet.mp (mem_coe.mp hv.2)
        refine disjoint_left.mp hE (mem_filter.mp (mem_coe.mp hv.1)).1
          (mem_sigma.mpr ⟨mem_range.mpr ?_, mem_univ _⟩)
        rw [← hσ]
        exact hek
      rw [h0]
      simp only [Set.ncard_empty, Nat.cast_zero]
      positivity
    · have hcard : ((W : Set (Σ k, Vertex k)) ∩ edgeSet e).ncard ≤ q e.1.1 := by
        have h1 : (W : Set (Σ k, Vertex k)) ∩ edgeSet e ⊆ ((e.1.2.filter fun σ => ∃ i ∈ σ.1,
            offset (s e.1.1) i < q e.1.1).map (Function.Embedding.sigmaMk e.1.1) :
            Finset (Σ k, Vertex k)) := by
          rintro v ⟨hvW, hve⟩
          obtain ⟨σ, hσ, rfl⟩ := mem_edgeSet.mp (mem_coe.mp hve)
          exact mem_coe.mpr (mem_map.mpr
            ⟨σ, mem_filter.mpr ⟨hσ, (mem_filter.mp (mem_coe.mp hvW)).2⟩, rfl⟩)
        refine (Set.ncard_le_ncard h1 (finite_toSet _)).trans ?_
        rw [Set.ncard_coe_finset, card_map]
        have hex : ∀ σ ∈ e.1.2.filter fun σ => ∃ i ∈ σ.1, offset (s e.1.1) i < q e.1.1,
            ∃ i ∈ σ.1, offset (s e.1.1) i < q e.1.1 := fun σ hσ => (mem_filter.mp hσ).2
        have : Nonempty (Fin (ground e.1.1)) := ⟨⟨0, ground_pos _⟩⟩
        choose! p hp hpq using hex
        refine (card_le_card_of_injOn (t := range (q e.1.1))
          (fun σ => offset (s e.1.1) (p σ)) (fun σ hσ => mem_coe.mpr (mem_range.mpr
            (hpq σ (mem_coe.mp hσ)))) fun σ hσ τ hτ h => ?_).trans (card_range _).le
        by_contra hne
        have h2 : p σ = p τ := offset_injective _ h
        refine disjoint_left.mp (e.2.2 σ (mem_filter.mp (mem_coe.mp hσ)).1 τ
          (mem_filter.mp (mem_coe.mp hτ)).1 hne) (hp σ (mem_coe.mp hσ)) ?_
        rw [h2]
        exact hp τ (mem_coe.mp hτ)
      have hce : (edgeSet e).card = unif e.1.1 := by rw [edgeSet, card_map, e.2.1]
      rw [hce]
      have h2 : (q e.1.1 : ℝ) < b * unif e.1.1 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 : 1 ≤ b * unif e.1.1 := by
        have h4 : (e.1.1 : ℝ) ≤ unif e.1.1 := by
          exact_mod_cast (Nat.lt_two_pow_self (n := e.1.1)).le.trans
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
        have h5 : (k₀ : ℝ) ≤ e.1.1 := by exact_mod_cast not_lt.mp hek
        have h6 : 1 / b ≤ unif e.1.1 := (hk₀.le.trans h5).trans h4
        rwa [div_le_iff₀ hb0, mul_comm] at h6
      have h4 : (((W : Set (Σ k, Vertex k)) ∩ edgeSet e).ncard : ℝ) ≤ q e.1.1 := by
        exact_mod_cast hcard
      have h5 : (0 : ℝ) ≤ unif e.1.1 := by positivity
      nlinarith
  · -- the weight
    have hle : ∀ k, b / 2 * ∑ σ, y k σ ≤
        ∑ σ with ∃ i ∈ σ.1, offset (s k) i < q k, y k σ := by
      intro k
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun σ _ => ?_)) (hs k)
      · have hr := hr0 k
        have hg : (ground k : ℝ) = unif k ^ 4 + unif k ^ 2 := by
          rw [ground, size]
          push_cast
          ring
        have hz : (size k : ℝ) = unif k ^ 3 := by rw [size]; push_cast; ring
        rw [hg, hz, le_div_iff₀ (by positivity)]
        have h1 : b * unif k ≤ q k := Nat.le_ceil _
        have h2 : (unif k : ℝ) ^ 2 ≤ unif k ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc b / 2 * ((unif k : ℝ) ^ 4 + unif k ^ 2) ≤ b / 2 * (unif k ^ 4 + unif k ^ 4) := by
              gcongr
          _ = b * unif k * unif k ^ 3 := by ring
          _ ≤ _ := by gcongr
      · simp only [y]
        split_ifs
        exacts [hx _, le_rfl]
    let N := E.sup Sigma.fst + 1
    have hEN : ∀ v ∈ E, v ∈ (range N).sigma fun k => (univ : Finset (Vertex k)) := fun v hv =>
      mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Sigma.fst) hv)), mem_univ _⟩
    have hsE : ∑ v ∈ E, x v = ∑ k ∈ range N, ∑ σ, y k σ := by
      rw [sum_sigma' (range N) (fun _ => univ) (fun k σ => y k σ), ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext v
      rw [mem_filter]
      exact ⟨fun hv => ⟨hEN v hv, hv⟩, fun hv => hv.2⟩
    have hsW : ∑ v ∈ W, x v =
        ∑ k ∈ range N, ∑ σ with ∃ i ∈ σ.1, offset (s k) i < q k, y k σ := by
      rw [sum_congr rfl fun k _ => sum_filter _ _,
        sum_sigma' (range N) (fun _ => univ) (fun k (σ : Vertex k) =>
          if ∃ i ∈ σ.1, offset (s k) i < q k then y k σ else 0), ← sum_filter]
      simp only [y]
      rw [← sum_filter, filter_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext v
      rw [mem_filter, mem_filter]
      exact ⟨fun hv => ⟨hEN v hv.1, hv.2, hv.1⟩, fun hv => ⟨hv.2.2, hv.2.1⟩⟩
    rw [hsE, hsW, mul_sum]
    exact sum_le_sum fun k _ => hle k

/-- For every finite coloring of the vertices of all hypergraphs, infinitely many edges are
monochromatic. -/
theorem isRamseyFor_edgeSet : IsRamseyFor edgeSet Set.univ := by
  intro κ _ c
  have key : ∀ k, Nat.card κ ≤ k → ∃ e : Edge, e.1.1 = k ∧ ∃ b, ∀ v ∈ edgeSet e, c v = b := by
    intro k hk
    have hk' : Nat.card κ ≤ unif k := hk.trans ((Nat.lt_two_pow_self (n := k)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)))
    obtain ⟨e, rfl, b, hb⟩ := exists_monochromatic_edge k hk' fun σ => c ⟨k, σ⟩
    refine ⟨e, rfl, b, fun v hv => ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := mem_edgeSet.mp hv
    exact hb σ hv
  refine Set.Infinite.of_image (fun e : Edge => e.1.1)
    ((Set.Ici_infinite (Nat.card κ)).mono fun k hk => ?_)
  obtain ⟨e, he, b, hb⟩ := key k hk
  exact ⟨e, ⟨Set.subset_univ _, b, hb⟩, he⟩

end StableIdeal

open StableIdeal in
/-- **Theorem 2.3 of N. Alon, L. Drewnowski and T. Łuczak**, *Stable Kneser hypergraphs and ideals
in ℕ with the Nikodým property* (2009): there is a sequence `F` of distinct finite subsets of `ℕ`
such that the ideal of the sets `A ⊆ ℕ` with `|A ∩ F n| / |F n| → 0` is not nonatomic and has the
Nikodým property. -/
theorem exists_not_isNonatomicIdeal_hasNikodymProperty :
    ∃ F : ℕ → Finset ℕ, Function.Injective F ∧ ¬ IsNonatomicIdeal (densityIdeal F) ∧
      HasNikodymProperty ℝ (densityIdeal F) ∧ HasNikodymProperty ℂ (densityIdeal F) ∧
      HasPositiveSummability (densityIdeal F) := by
  classical
  have hinf : Infinite Edge := by
    have h := isRamseyFor_edgeSet PUnit fun _ => PUnit.unit
    exact Set.infinite_univ_iff.mp (h.mono (Set.subset_univ _))
  have hinfV : Infinite (Σ k, Vertex k) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact (Infinite.of_injective _ edgeSet_injective).not_finite inferInstance
  obtain ⟨g⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Edge)
  obtain ⟨f⟩ := nonempty_equiv_of_countable (α := Σ k, Vertex k) (β := ℕ)
  have hsp := hasSparseHeavySets_edgeSet.map f g
  have hR := isRamseyFor_edgeSet.map f g
  have hN := hasNikodymProperty_densityIdeal ℝ hsp
  exact ⟨fun j => (edgeSet (g j)).map f.toEmbedding,
    (Finset.map_injective _).comp (edgeSet_injective.comp g.injective),
    not_isNonatomicIdeal_densityIdeal (fun j => (edgeSet_nonempty (g j)).map) hR, hN,
    hasNikodymProperty_densityIdeal ℂ hsp,
    hN.hasPositiveSummability fun A hA => finite_mem_densityIdeal hsp.1 hA⟩

end TopComb
