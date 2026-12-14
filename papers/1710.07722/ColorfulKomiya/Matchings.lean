module

public import PaperLib.Combinatorics.Hypergraph.FractionalRyser
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fractional matchings: balanced collections, Lemma 4.2, Theorem 4.1 (partite half)

Hypergraphs are Mathlib's `Hypergraph V` with the matching notions of the vendored PaperLib
modules: `IsFracMatching'` (fractional matchings), `fracMatchingWeight`, `vertexLoad`,
`IsMatching`, `matchingNum` (`ν`) and `IsPartite`.

* `IsPerfectFracMatching H w`: a fractional matching with load exactly `1` at every vertex.
* `lemma_4_2`: a perfect fractional matching of a hypergraph of rank `d` has weight `≥ |V|/d`.
* `theorem_4_1_partite`: Füredi's bound `ν ≥ ν*/(d − 1)` for `d`-partite hypergraphs, `d ≥ 2`
  (the vendored `Hypergraph.IsPartite.fracMatchingWeight_le_of_matchingNum_le`).
* `familyHypergraph E` and `familyWeight E μ`: the hypergraph with the edges `E i` of a finite
  family, and the edge weights `w(e) = ∑_{E i = e} μ i`.
* Balanced collections give perfect fractional matchings:
  `isPerfectFracMatching_of_balanced_simplex` (faces `T_i` of `Δ_k` whose barycenters have the
  barycenter of `Δ_k` in their convex hull) and `isPerfectFracMatching_of_balanced_prod`
  (vertices of `(Δ_k)^d` with the center of `(Δ_k)^d` in their convex hull).
* `exists_large_matching_of_balanced_prod`: the combinatorial core of Theorem 1.3(2).
-/

noncomputable section

open Set Finset Hypergraph

namespace ColorfulKomiya

/-! ## Perfect fractional matchings and Lemma 4.2 -/

section Lemma42

variable {V : Type*} [Fintype V]

/-- A **perfect fractional matching**: a fractional matching whose load at every vertex of `H` is
exactly `1`. -/
def IsPerfectFracMatching (H : Hypergraph V) (w : Set V → ℝ) : Prop :=
  H.IsFracMatching' w ∧ ∀ v ∈ V(H), H.vertexLoad w v = 1

private lemma sum_incEdges_eq_sum_ite (H : Hypergraph V) (w : Set V → ℝ) (v : V) :
    ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, w e =
      ∑ e ∈ (Set.toFinite E(H)).toFinset,
        @ite ℝ (v ∈ e) (Classical.propDecidable _) (w e) 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp [mem_incEdges_iff, and_comm]

/-- **Lemma 4.2 of arXiv:1710.07722.** If a hypergraph of rank at most `d` has a perfect fractional
matching `w`, then `ν*(H) ≥ w(E) ≥ |V|/d`. -/
theorem lemma_4_2 {d : ℕ} (H : Hypergraph V) (hrank : ∀ e ∈ E(H), e.ncard ≤ d)
    {w : Set V → ℝ} (hw : IsPerfectFracMatching H w) :
    (V(H).ncard : ℝ) / d ≤ H.fracMatchingWeight w := by
  classical
  have hw0 : ∀ e, 0 ≤ w e := hw.1.nonneg
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using hw.1.fracMatchingWeight_nonneg
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  -- double counting: `|V| = ∑_v load(v) = ∑_e |e| w(e) ≤ d ∑_e w(e)`
  have hV : (V(H).ncard : ℝ) = ∑ v ∈ (Set.toFinite V(H)).toFinset, H.vertexLoad w v := by
    rw [Finset.sum_congr rfl fun v hv => hw.2 v ((Set.Finite.mem_toFinset _).1 hv)]
    simp [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  rw [hV]
  simp only [vertexLoad_apply, sum_incEdges_eq_sum_ite]
  rw [Finset.sum_comm, fracMatchingWeight_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  have heE : e ∈ E(H) := (Set.Finite.mem_toFinset _).1 he
  calc ∑ v ∈ (Set.toFinite V(H)).toFinset, @ite ℝ (v ∈ e) (Classical.propDecidable _) (w e) 0
      ≤ ∑ v : V, @ite ℝ (v ∈ e) (Classical.propDecidable _) (w e) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun v _ _ => by split_ifs <;> simp [hw0 e]
    _ = w e * e.ncard := by
        have hf : (Finset.univ.filter fun v => v ∈ e) = e.toFinset := by ext; simp
        rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_comm,
          Set.ncard_eq_toFinset_card' e]
    _ ≤ w e * d := mul_le_mul_of_nonneg_left (by exact_mod_cast hrank e heE) (hw0 e)

/-- A maximum matching exists: some matching has `ν(H)` edges. -/
theorem exists_isMatching_encard_eq_matchingNum (H : Hypergraph V) :
    ∃ M, H.IsMatching M ∧ M.encard = H.matchingNum := by
  have hne : (Set.encard '' {M : Set (Set V) | H.IsMatching M}).Nonempty :=
    ⟨_, ∅, isMatching_empty H, rfl⟩
  obtain ⟨M, hM, h⟩ := hne.csSup_mem (Set.toFinite _)
  exact ⟨M, hM, h.trans (matchingNum_def H).symm⟩

/-- **Theorem 4.1 of arXiv:1710.07722, partite half (Füredi).** If `H` is `d`-partite, `d ≥ 2`, then
`ν(H) ≥ ν*(H)/(d − 1)`: every fractional matching has weight at most `(d − 1) ν(H)`. -/
theorem theorem_4_1_partite {d : ℕ} (hd : 2 ≤ d) {H : Hypergraph V} (hH : H.IsPartite d)
    {w : Set V → ℝ} (hw : H.IsFracMatching' w) :
    H.fracMatchingWeight w / (d - 1) ≤ H.matchingNum.toNat := by
  have h := hH.fracMatchingWeight_le_toNat_matchingNum hd hw
  have hd1 : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [div_le_iff₀ hd1, mul_comm]
  have : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  calc H.fracMatchingWeight w ≤ (((d - 1) * H.matchingNum.toNat : ℕ) : ℝ) := h
    _ = ((d : ℝ) - 1) * H.matchingNum.toNat := by rw [Nat.cast_mul, this]

end Lemma42

/-! ## The hypergraph of a finite family of edges -/

section Family

open scoped Classical

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- The hypergraph on all of `V` whose edges are the sets `E i`. -/
def familyHypergraph (E : ι → Set V) : Hypergraph V where
  vertexSet := univ
  edgeSet := range E
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => subset_univ _

/-- The edge weights `w(e) = ∑_{E i = e} μ i`. -/
def familyWeight (E : ι → Set V) (μ : ι → ℝ) : Set V → ℝ :=
  fun e => ∑ i ∈ Finset.univ.filter (fun i => E i = e), μ i

theorem vertexLoad_familyWeight (E : ι → Set V) (μ : ι → ℝ) (v : V) :
    (familyHypergraph E).vertexLoad (familyWeight E μ) v =
      ∑ i ∈ Finset.univ.filter (fun i => v ∈ E i), μ i := by
  classical
  rw [vertexLoad_apply]
  symm
  refine (Finset.sum_fiberwise_of_maps_to (g := E) (t := (Set.toFinite _).toFinset)
    (fun i hi => ?_) μ).symm.trans (Finset.sum_congr rfl fun e he => ?_)
  · exact (Set.Finite.mem_toFinset _).2 ⟨mem_range_self i, (Finset.mem_filter.1 hi).2⟩
  · have hve : v ∈ e := ((Set.Finite.mem_toFinset _).1 he).2
    simp only [familyWeight, Finset.filter_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hve, h⟩

theorem fracMatchingWeight_familyWeight (E : ι → Set V) (μ : ι → ℝ) :
    (familyHypergraph E).fracMatchingWeight (familyWeight E μ) = ∑ i, μ i := by
  classical
  rw [fracMatchingWeight_def]
  refine (Finset.sum_fiberwise_of_maps_to (g := E) (s := univ) (t := (Set.toFinite _).toFinset)
    (fun i _ => (Set.Finite.mem_toFinset _).2 (mem_range_self i)) μ).symm.trans ?_ |>.symm
  · rfl

/-- A family with nonnegative weights whose load is `1` at every vertex gives a perfect fractional
matching of its hypergraph. -/
theorem isPerfectFracMatching_familyWeight {E : ι → Set V} {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hload : ∀ v, ∑ i ∈ Finset.univ.filter (fun i => v ∈ E i), μ i = 1) :
    IsPerfectFracMatching (familyHypergraph E) (familyWeight E μ) := by
  classical
  refine ⟨isFracMatching_iff'.2 ⟨fun e => Finset.sum_nonneg fun i _ => hμ i, fun e he => ?_,
    fun v => ?_⟩,
    fun v _ => by rw [vertexLoad_familyWeight, hload]⟩
  · refine Finset.sum_eq_zero fun i hi => absurd ?_ he
    exact (Finset.mem_filter.1 hi).2 ▸ mem_range_self i
  · have := vertexLoad_familyWeight E μ v
    rw [vertexLoad_apply] at this
    rw [this, hload]

omit [Fintype ι] in
/-- From a matching of `familyHypergraph E`, choose pairwise distinct indices with pairwise
disjoint edges. -/
theorem exists_indices_of_isMatching {E : ι → Set V} {M : Set (Set V)}
    (hM : (familyHypergraph E).IsMatching M) :
    ∃ c : Fin (Set.toFinite M).toFinset.card → ι, Function.Injective c ∧
      Pairwise fun a b => Disjoint (E (c a)) (E (c b)) := by
  classical
  set e := ((Set.toFinite M).toFinset.equivFin).symm
  have hmem : ∀ a, (e a : Set V) ∈ range E := fun a =>
    hM.1 ((Set.Finite.mem_toFinset _).1 (e a).2)
  choose c hc using hmem
  have hinj : Function.Injective fun a => (e a : Set V) := fun a b h =>
    e.injective (Subtype.ext h)
  refine ⟨c, fun a b h => hinj ?_, fun a b hab => ?_⟩
  · simp only; rw [← hc a, ← hc b, h]
  · show Disjoint (E (c a)) (E (c b))
    rw [hc a, hc b]
    exact hM.2 ((Set.Finite.mem_toFinset _).1 (e a).2) ((Set.Finite.mem_toFinset _).1 (e b).2)
      fun h => hab (hinj h)

end Family

/-! ## Balanced collections of faces of `Δ_k` -/

section Simplex

variable {k : ℕ} {ι : Type*} [Fintype ι]

/-- The barycenter of the face of `Δ_k` spanned by `T`. -/
def faceBarycenter (T : Finset (Fin (k + 1))) : Fin (k + 1) → ℝ :=
  fun j => if j ∈ T then 1 / (T.card : ℝ) else 0

/-- **Balanced collections give perfect fractional matchings** (simplex; Section 4 of
arXiv:1710.07722). If the barycenter of `Δ_k` is the convex combination `∑ λ_i b(T_i)` of the
barycenters of the faces `T_i`, then `w(T) = (k + 1) ∑_{T_i = T} λ_i / |T|` is a perfect fractional
matching of `([k+1], {T_i})`. -/
theorem isPerfectFracMatching_of_balanced_simplex (T : ι → Finset (Fin (k + 1))) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hbal : ∑ i, lam i • faceBarycenter (T i) = fun _ => 1 / (k + 1 : ℝ)) :
    IsPerfectFracMatching (familyHypergraph fun i => (T i : Set (Fin (k + 1))))
      (familyWeight (fun i => (T i : Set (Fin (k + 1))))
        fun i => (k + 1) * lam i / (T i).card) := by
  classical
  refine isPerfectFracMatching_familyWeight
    (fun i => div_nonneg (mul_nonneg (by positivity) (hlam i)) (by positivity)) fun j => ?_
  have h := congrFun hbal j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, faceBarycenter] at h
  simp only [Finset.mem_coe]
  rw [Finset.sum_filter]
  calc ∑ i, (if j ∈ T i then (k + 1) * lam i / (T i).card else 0)
      = (k + 1) * ∑ i, lam i * (if j ∈ T i then 1 / ((T i).card : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    _ = 1 := by rw [h]; field_simp

end Simplex

/-! ## Balanced collections of vertices of `(Δ_k)^d` -/

section Product

variable {k d : ℕ} {ι : Type*} [Fintype ι]

/-- The vertex `e_{T_0} × ⋯ × e_{T_{d-1}}` of `(Δ_k)^d` for a `d`-tuple `T ∈ [k+1]^d`. -/
def prodVertex (T : Fin d → Fin (k + 1)) : Fin d → Fin (k + 1) → ℝ :=
  fun t j => if T t = j then 1 else 0

/-- The edge `{(t, T_t) | t ∈ [d]}` of the `d`-partite hypergraph on `[d] × [k+1]`. -/
def tupleEdge (T : Fin d → Fin (k + 1)) : Set (Fin d × Fin (k + 1)) :=
  range fun t => (t, T t)

theorem mem_tupleEdge {T : Fin d → Fin (k + 1)} {t : Fin d} {j : Fin (k + 1)} :
    (t, j) ∈ tupleEdge T ↔ T t = j := by
  simp only [tupleEdge, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨s, rfl, h⟩; exact h
  · intro h; exact ⟨t, rfl, h⟩

theorem disjoint_tupleEdge_iff {T T' : Fin d → Fin (k + 1)} :
    Disjoint (tupleEdge T) (tupleEdge T') ↔ ∀ t, T t ≠ T' t := by
  constructor
  · intro h t heq
    exact Set.disjoint_left.1 h (mem_tupleEdge.2 rfl) (mem_tupleEdge.2 heq.symm)
  · intro h
    refine Set.disjoint_left.2 fun ⟨t, j⟩ h1 h2 => h t ?_
    rw [mem_tupleEdge.1 h1, mem_tupleEdge.1 h2]

theorem ncard_tupleEdge (T : Fin d → Fin (k + 1)) : (tupleEdge T).ncard = d := by
  rw [tupleEdge, ← Set.image_univ, Set.ncard_image_of_injective _ fun s t h => (Prod.mk.inj h).1]
  simp

omit [Fintype ι] in
/-- The hypergraph of a family of `d`-tuples is `d`-partite, with parts `{t} × [k+1]`. -/
theorem isPartite_familyHypergraph_tupleEdge (T : ι → Fin d → Fin (k + 1)) :
    (familyHypergraph fun i => tupleEdge (T i)).IsPartite d := by
  refine ⟨fun t => {v | v.1 = t}, fun s t hst => ?_, ?_, ?_⟩
  · exact Set.disjoint_left.2 fun v h1 h2 => hst (h1.symm.trans h2)
  · ext v; simp [familyHypergraph]
  · rintro e ⟨i, rfl⟩ t
    refine ⟨(t, T i t), ⟨mem_tupleEdge.2 rfl, rfl⟩, ?_⟩
    rintro ⟨s, j⟩ ⟨h1, rfl⟩
    rw [mem_tupleEdge.1 h1]

/-- **Balanced collections give perfect fractional matchings** (product; proof of Theorem 1.3(2) of
arXiv:1710.07722). If the center of `(Δ_k)^d` is the convex combination `∑ λ_i v(T_i)` of vertices,
then the weights `(k + 1) λ_i` on the edges `{(t, (T_i)_t)}` form a perfect fractional matching of
the `d`-partite hypergraph on `[d] × [k+1]`. -/
theorem isPerfectFracMatching_of_balanced_prod (T : ι → Fin d → Fin (k + 1)) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hbal : ∑ i, lam i • prodVertex (T i) = fun _ _ => 1 / (k + 1 : ℝ)) :
    IsPerfectFracMatching (familyHypergraph fun i => tupleEdge (T i))
      (familyWeight (fun i => tupleEdge (T i)) fun i => (k + 1) * lam i) := by
  classical
  refine isPerfectFracMatching_familyWeight
    (fun i => mul_nonneg (by positivity) (hlam i)) fun ⟨t, j⟩ => ?_
  have h := congrFun (congrFun hbal t) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prodVertex] at h
  simp only [mem_tupleEdge]
  rw [Finset.sum_filter]
  calc ∑ i, (if T i t = j then (k + 1) * lam i else 0)
      = (k + 1) * ∑ i, lam i * (if T i t = j then 1 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    _ = 1 := by rw [h]; field_simp

/-- **Combinatorial core of Theorem 1.3(2) of arXiv:1710.07722.** If the center of `(Δ_k)^d` is a
convex combination of the vertices `v(T_i)`, `d ≥ 2`, then there are `m ≥ (k + 1)/(d − 1)` pairwise
distinct indices whose `d`-tuples differ pairwise in every coordinate. -/
theorem exists_large_matching_of_balanced_prod (hd : 2 ≤ d) (T : ι → Fin d → Fin (k + 1))
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hbal : ∑ i, lam i • prodVertex (T i) = fun _ _ => 1 / (k + 1 : ℝ)) :
    ∃ (m : ℕ) (c : Fin m → ι), Function.Injective c ∧
      (Pairwise fun a b => ∀ t, T (c a) t ≠ T (c b) t) ∧ (k + 1 : ℝ) / (d - 1) ≤ m := by
  classical
  set H := familyHypergraph fun i => tupleEdge (T i)
  set w := familyWeight (fun i => tupleEdge (T i)) fun i => (k + 1) * lam i
  have hw := isPerfectFracMatching_of_balanced_prod T hlam hbal
  -- Lemma 4.2: `ν* ≥ |V|/d = k + 1`
  have h42 := lemma_4_2 (d := d) H (by rintro e ⟨i, rfl⟩; exact (ncard_tupleEdge _).le) hw
  have hV : (V(H).ncard : ℝ) / d = k + 1 := by
    have hd0 : (d : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      positivity
    simp only [H, familyHypergraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  -- Theorem 4.1 (partite): `ν ≥ ν*/(d − 1)`
  have h41 := theorem_4_1_partite hd (isPartite_familyHypergraph_tupleEdge T) hw.1
  obtain ⟨M, hM, hMcard⟩ := exists_isMatching_encard_eq_matchingNum H
  obtain ⟨c, hc, hdisj⟩ := exists_indices_of_isMatching hM
  refine ⟨_, c, hc, fun a b hab => disjoint_tupleEdge_iff.1 (hdisj hab), ?_⟩
  have hm : ((Set.toFinite M).toFinset.card : ℕ∞) = H.matchingNum := by
    rw [← hMcard, (Set.toFinite M).encard_eq_coe_toFinset_card]
  have hm' : H.matchingNum.toNat = (Set.toFinite M).toFinset.card := by
    rw [← hm, ENat.toNat_natCast]
  rw [← hm']
  have hd1 : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  calc (k + 1 : ℝ) / (d - 1) ≤ H.fracMatchingWeight w / (d - 1) :=
        div_le_div_of_nonneg_right (hV ▸ h42) hd1.le
    _ ≤ _ := h41

end Product

end ColorfulKomiya
