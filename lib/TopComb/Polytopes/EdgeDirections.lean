module

public import TopComb.Polytopes.CellularStrings
public import TopComb.Polytopes.CyclicFaceVectors
public import TopComb.Polytopes.SimpleForms

/-!
# The h-vector of a simple polytope by directed edges

Let `P` be a simple polytope of dimension `d`, and let `f` be a linear functional that is not
constant on any edge of `P`. Every edge is directed from its lower to its upper endpoint. Let `h_i`
be the number of the vertices at which exactly `i` edges go up.

* `TopComb.Polytopes.existsUnique_lowest_vertex`: every nonempty face has exactly one lowest
  vertex.
* `TopComb.Polytopes.IsSimpleVertex.ncard_faces_lowest`: a vertex at which `i` edges go up is the
  lowest vertex of `binom i k` faces of dimension `k`.
* `TopComb.Polytopes.ncard_isKFace_eq_sum_upDegreeCount`: **`f_k = ∑ i, binom i k * h_i`**.
* `TopComb.Polytopes.upDegreeCount_eq_sum_ncard_isKFace`: the inverse formula for `h_j` in terms of
  the numbers `f_k`.
* `TopComb.Polytopes.upDegreeCount_eq`, `TopComb.Polytopes.upDegreeCount_sub`: **the numbers `h_i`
  do not depend on the functional, and `h_i = h_{d-i}`**.
* `TopComb.Polytopes.upDegreeCount_eq_hNumber`: **they are the h-vector of the boundary complex of
  a polar simplicial polytope**.

## References

* G. Kalai, *A simple way to tell a simple polytope from its graph*, J. Combin. Theory Ser. A 49
  (1988), 381-383.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.5.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F : Set E} {f g : E →ₗ[ℝ] ℝ}
  {v w : E} {d i k : ℕ}

/-- The upper endpoints of the edges of `P` that go up from the vertex `v`, when the height is
measured by `f`. -/
def upNeighbors (P : Set E) (f : E →ₗ[ℝ] ℝ) (v : E) : Set E := {w ∈ neighbors P v | f v < f w}

/-- The number of the vertices of `P` at which exactly `i` edges go up, when the height is measured
by `f`. -/
noncomputable def upDegreeCount (P : Set E) (f : E →ₗ[ℝ] ℝ) (i : ℕ) : ℕ :=
  {v ∈ P.extremePoints ℝ | (upNeighbors P f v).ncard = i}.ncard

theorem upNeighbors_subset (P : Set E) (f : E →ₗ[ℝ] ℝ) (v : E) :
    upNeighbors P f v ⊆ neighbors P v := fun _ h => h.1

variable [FiniteDimensional ℝ E]

/-- A vertex `v` of a face `F` is the lowest vertex of `F` if and only if all edges of `F` at `v` go
up. -/
theorem forall_le_iff_neighbors_inter_subset (hP : IsPolytope P) (hf : IsGeneric P f)
    (hv : v ∈ P.extremePoints ℝ) (hF : IsFace P F) (hvF : v ∈ F) :
    (∀ x ∈ F, f v ≤ f x) ↔ neighbors P v ∩ F ⊆ upNeighbors P f v := by
  constructor
  · exact fun h w hw => ⟨hw.1, lt_of_le_of_ne (h w hw.2) (hf v w hw.1)⟩
  · intro h x hx
    by_contra hlt
    obtain ⟨w, hw, hvw⟩ := exists_adj_lt (hP.of_isFace hF) ((mem_extremePoints_face hF).2 ⟨hv, hvF⟩)
      (-f) hx (neg_lt_neg (not_le.1 hlt))
    rw [neighbors_face hP hF hvF] at hw
    exact lt_asymm (h hw).2 (neg_lt_neg_iff.1 hvw)

/-- **Every nonempty face has exactly one lowest vertex.** -/
theorem existsUnique_lowest_vertex (hP : IsPolytope P) (hf : IsGeneric P f) (hF : IsFace P F)
    (hne : F.Nonempty) : ∃! v, v ∈ P.extremePoints ℝ ∧ v ∈ F ∧ ∀ x ∈ F, f v ≤ f x := by
  have hFP := hP.of_isFace hF
  let G : Set E := {x ∈ F | ∀ y ∈ F, f x ≤ f y}
  have hG : IsFace F G := by
    intro _
    refine ⟨-f.toContinuousLinearMap, Set.ext fun x => and_congr_right fun _ => ?_⟩
    exact forall₂_congr fun y _ => neg_le_neg_iff.symm
  have hGne : G.Nonempty := by
    obtain ⟨x, hx, hmin⟩ := hFP.isCompact.exists_isMinOn hne
      f.continuous_of_finiteDimensional.continuousOn
    exact ⟨x, hx, fun y hy => hmin hy⟩
  have hGP : IsFace P G := hF.trans hP hG
  obtain ⟨v, hv⟩ := (hP.of_isFace hGP).isCompact.extremePoints_nonempty hGne
  have hv' := (mem_extremePoints_face hGP).1 hv
  have hGv : G = {v} := by
    by_contra hcon
    obtain ⟨x, hx, hlt⟩ := exists_lt_of_ne_singleton hP hf hv'.1 hGP hv'.2 hcon
      fun x hx => hv'.2.2 x hx.1
    exact hlt.not_ge (hx.2 v hv'.2.1)
  refine ⟨v, ⟨hv'.1, hv'.2.1, hv'.2.2⟩, fun w hw => ?_⟩
  have hwG : w ∈ G := ⟨hw.2.1, hw.2.2⟩
  rwa [hGv] at hwG

/-- **A simple vertex at which `i` edges go up is the lowest vertex of `binom i k` faces of
dimension `k`.** -/
theorem IsSimpleVertex.ncard_faces_lowest (hP : IsPolytope P) (hf : IsGeneric P f)
    (h : IsSimpleVertex P v) (k : ℕ) :
    {F | IsKFace P k F ∧ v ∈ F ∧ ∀ x ∈ F, f v ≤ f x}.ncard =
      (upNeighbors P f v).ncard.choose k := by
  classical
  have hfin : (upNeighbors P f v).Finite :=
    (finite_neighbors hP v).subset (upNeighbors_subset P f v)
  rw [ncard_eq_toFinset_card _ hfin, ← Finset.card_powersetCard, ← ncard_coe_finset]
  symm
  refine ncard_congr (fun T _ => P ∩ affineSpan ℝ (insert v (T : Set E))) (fun T hT => ?_)
    (fun S T hS hT hST => ?_) fun F hF => ?_
  · rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
    have hT' : (T : Set E) ⊆ upNeighbors P f v := fun x hx => hfin.mem_toFinset.1 (hT.1 hx)
    obtain ⟨h1, h2, h3⟩ := h.isFace_span hP (hT'.trans (upNeighbors_subset P f v))
    have hv : v ∈ P ∩ affineSpan ℝ (insert v (T : Set E)) :=
      ⟨h.1.1, mem_affineSpan ℝ (mem_insert v _)⟩
    refine ⟨⟨h1, ⟨v, hv⟩, ?_⟩, hv, ?_⟩
    · rw [h2, ncard_coe_finset, hT.2]
    · rw [forall_le_iff_neighbors_inter_subset hP hf h.1 h1 hv, h3]
      exact hT'
  · rw [Finset.mem_coe, Finset.mem_powersetCard] at hS hT
    have h1 := (h.isFace_span hP fun x hx =>
      (upNeighbors_subset P f v) (hfin.mem_toFinset.1 (hS.1 hx))).2.2
    have h2 := (h.isFace_span hP fun x hx =>
      (upNeighbors_subset P f v) (hfin.mem_toFinset.1 (hT.1 hx))).2.2
    rw [show P ∩ affineSpan ℝ (insert v (S : Set E)) =
      P ∩ affineSpan ℝ (insert v (T : Set E)) from hST, h2] at h1
    exact Finset.coe_injective h1.symm
  · obtain ⟨hF, hvF, hmin⟩ := hF
    have h1 := (forall_le_iff_neighbors_inter_subset hP hf h.1 hF.1 hvF).1 hmin
    have hfin' : (neighbors P v ∩ F).Finite := hfin.subset h1
    refine ⟨hfin'.toFinset, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_powersetCard, ← ncard_eq_toFinset_card _ hfin',
        h.ncard_neighbors_inter hP hF.1 hvF]
      exact ⟨fun x hx => hfin.mem_toFinset.2 (h1 (hfin'.mem_toFinset.1 hx)), hF.2.2⟩
    · rw [hfin'.coe_toFinset]
      have hT : neighbors P v ∩ F ⊆ neighbors P v := inter_subset_left
      obtain ⟨h2, -, h3⟩ := h.isFace_span hP hT
      exact (h.existsUnique_face hP hT).unique
        ⟨h2, ⟨h.1.1, mem_affineSpan ℝ (mem_insert v _)⟩, h3⟩ ⟨hF.1, hvF, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- At most `d` edges go up from a vertex of a simple polytope of dimension `d`. -/
theorem IsSimple.ncard_upNeighbors_le (hP : IsPolytope P) (hs : IsSimple P)
    (hv : v ∈ P.extremePoints ℝ) : (upNeighbors P f v).ncard ≤ affineDim P := by
  rw [← hs v hv]
  exact ncard_le_ncard (upNeighbors_subset P f v) (finite_neighbors hP v)

omit [FiniteDimensional ℝ E] in
/-- The numbers `h_i` vanish for `i > d`. -/
theorem upDegreeCount_eq_zero (hP : IsPolytope P) (hs : IsSimple P) (hi : affineDim P < i) :
    upDegreeCount P f i = 0 := by
  rw [upDegreeCount, ncard_eq_zero (hP.extremePoints_finite.subset (sep_subset _ _)),
    eq_empty_iff_forall_notMem]
  rintro v ⟨hv, h⟩
  have := hs.ncard_upNeighbors_le (f := f) hP hv
  omega

/-- **The numbers of faces of a simple polytope and the directions of its edges**: the number of
faces of dimension `k` is `∑ i, binom i k * h_i`, where `h_i` is the number of vertices at which
exactly `i` edges go up. -/
theorem ncard_isKFace_eq_sum_upDegreeCount (hP : IsPolytope P) (hs : IsSimple P)
    (hf : IsGeneric P f) (k : ℕ) :
    {F | IsKFace P k F}.ncard =
      ∑ i ∈ Finset.range (affineDim P + 1), i.choose k * upDegreeCount P f i := by
  classical
  have hfin := hP.extremePoints_finite
  have hfinF : {F | IsKFace P k F}.Finite := hP.finite_faces.subset fun F hF => hF.1
  choose! m hm hmu using fun F (hF : IsKFace P k F) =>
    existsUnique_lowest_vertex hP hf hF.1 hF.2.1
  have h1 : {F | IsKFace P k F}.ncard =
      ∑ v ∈ hfin.toFinset, (upNeighbors P f v).ncard.choose k := by
    rw [ncard_eq_toFinset_card _ hfinF, Finset.card_eq_sum_card_fiberwise (f := m)
      (t := hfin.toFinset) fun F hF => ?_]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [← (hs.isSimpleVertex (hfin.mem_toFinset.1 hv)).ncard_faces_lowest hP hf k,
        ← ncard_coe_finset]
      congr 1
      ext F
      rw [Finset.mem_coe, Finset.mem_filter, hfinF.mem_toFinset]
      refine and_congr_right fun hF => ⟨?_, fun h => ?_⟩
      · rintro rfl
        exact (hm F hF).2
      · exact (hmu F hF v ⟨hfin.mem_toFinset.1 hv, h⟩).symm
    · exact hfin.mem_toFinset.2 (hm F (hfinF.mem_toFinset.1 hF)).1
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun v => (upNeighbors P f v).ncard)
    (t := Finset.range (affineDim P + 1)) fun v hv => Finset.mem_range.2
      (Nat.lt_succ_of_le (hs.ncard_upNeighbors_le hP (hfin.mem_toFinset.1 hv)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2], Finset.sum_const,
    smul_eq_mul, mul_comm, upDegreeCount, ← ncard_coe_finset]
  congr 2
  ext v
  rw [Finset.mem_coe, Finset.mem_filter, hfin.mem_toFinset]
  rfl

/-- The numbers `∑ i ≤ d, binom i k * c_i`, `k ≤ d`, determine `c_0, …, c_d`. -/
theorem eq_of_forall_sum_choose_mul_eq {a b : ℕ → ℤ}
    (h : ∀ k ≤ d, ∑ i ∈ Finset.range (d + 1), (i.choose k : ℤ) * a i =
      ∑ i ∈ Finset.range (d + 1), (i.choose k : ℤ) * b i) : ∀ i ≤ d, a i = b i := by
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using h 0 le_rfl
  | succ d ih =>
    have h1 : a (d + 1) = b (d + 1) := by
      have h2 := h (d + 1) le_rfl
      have h3 : ∀ c : ℕ → ℤ,
          ∑ i ∈ Finset.range (d + 1), (i.choose (d + 1) : ℤ) * c i = 0 := fun c =>
        Finset.sum_eq_zero fun i hi => by
          rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi), Nat.cast_zero, zero_mul]
      rwa [Finset.sum_range_succ, Finset.sum_range_succ _ (d + 1), h3, h3, Nat.choose_self,
        Nat.cast_one, one_mul, one_mul, zero_add, zero_add] at h2
    intro i hi
    rcases Nat.lt_or_ge d i with h2 | h2
    · obtain rfl : i = d + 1 := by omega
      exact h1
    · refine ih (fun k hk => ?_) i h2
      have h3 := h k (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ (d + 1), h1] at h3
      exact add_right_cancel h3

/-- Binomial inversion: if `b_k = ∑ i ≤ d, binom i k * a_i` for `k ≤ d`, then
`a_j = ∑ k ≤ d, (-1)^(k-j) * binom k j * b_k`. The terms with `k < j` are `0`. -/
theorem eq_sum_neg_one_pow_mul_choose_of_forall {a b : ℕ → ℤ}
    (h : ∀ k ≤ d, b k = ∑ i ∈ Finset.range (d + 1), (i.choose k : ℤ) * a i) {j : ℕ} (hj : j ≤ d) :
    a j = ∑ k ∈ Finset.range (d + 1), (-1) ^ (k - j) * (k.choose j : ℤ) * b k := by
  have key : ∀ i ≤ d, ∑ k ∈ Finset.range (d + 1), (-1) ^ (k - j) * (k.choose j : ℤ) * i.choose k =
      if i = j then 1 else 0 := by
    intro i hi
    have h1 : (Polynomial.X : Polynomial ℤ) ^ i =
        ∑ k ∈ Finset.range (i + 1), (Polynomial.X + Polynomial.C (-1)) ^ k *
          Polynomial.C (i.choose k : ℤ) := by
      conv_lhs => rw [show (Polynomial.X : Polynomial ℤ) =
        (Polynomial.X + Polynomial.C (-1)) + 1 by simp, add_pow]
      exact Finset.sum_congr rfl fun k _ => by simp
    have h2 := congrArg (fun p => p.coeff j) h1
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_add_C_pow] at h2
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi)) fun k _ hk => by
      rw [(Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hk; omega) : i.choose k = 0),
        Nat.cast_zero, mul_zero]]
    rw [Nat.succ_eq_add_one, ← h2]
    simp only [eq_comm]
  have h3 : ∑ k ∈ Finset.range (d + 1), (-1) ^ (k - j) * (k.choose j : ℤ) * b k =
      ∑ i ∈ Finset.range (d + 1), (if i = j then 1 else 0) * a i := by
    rw [Finset.sum_congr rfl fun k hk => by
      rw [h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), Finset.mul_sum], Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← key i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h3]
  simp [Nat.lt_succ_of_le hj]

/-- **The numbers `h_j` in terms of the numbers of faces**:
`h_j = ∑ k ≤ d, (-1)^(k-j) * binom k j * f_k`. -/
theorem upDegreeCount_eq_sum_ncard_isKFace (hP : IsPolytope P) (hs : IsSimple P)
    (hf : IsGeneric P f) {j : ℕ} (hj : j ≤ affineDim P) :
    (upDegreeCount P f j : ℤ) = ∑ k ∈ Finset.range (affineDim P + 1),
      (-1) ^ (k - j) * (k.choose j : ℤ) * {F | IsKFace P k F}.ncard :=
  eq_sum_neg_one_pow_mul_choose_of_forall (a := fun i => (upDegreeCount P f i : ℤ))
    (b := fun k => ({F | IsKFace P k F}.ncard : ℤ)) (fun k _ => by
      exact_mod_cast ncard_isKFace_eq_sum_upDegreeCount hP hs hf k) hj

/-- **The numbers `h_i` do not depend on the functional.** -/
theorem upDegreeCount_eq (hP : IsPolytope P) (hs : IsSimple P) (hf : IsGeneric P f)
    (hg : IsGeneric P g) (i : ℕ) : upDegreeCount P f i = upDegreeCount P g i := by
  rcases Nat.lt_or_ge (affineDim P) i with hi | hi
  · rw [upDegreeCount_eq_zero hP hs hi, upDegreeCount_eq_zero hP hs hi]
  have h := eq_of_forall_sum_choose_mul_eq (d := affineDim P)
    (a := fun i => (upDegreeCount P f i : ℤ)) (b := fun i => (upDegreeCount P g i : ℤ))
    (fun k _ => by
      exact_mod_cast (ncard_isKFace_eq_sum_upDegreeCount hP hs hf k).symm.trans
        (ncard_isKFace_eq_sum_upDegreeCount hP hs hg k)) i hi
  exact_mod_cast h

omit [FiniteDimensional ℝ E] in
/-- When the functional is reversed, `h_i` and `h_{d-i}` are interchanged. -/
theorem upDegreeCount_neg (hP : IsPolytope P) (hs : IsSimple P) (hf : IsGeneric P f)
    (hi : i ≤ affineDim P) : upDegreeCount P (-f) (affineDim P - i) = upDegreeCount P f i := by
  rw [upDegreeCount, upDegreeCount]
  congr 1
  ext v
  refine and_congr_right fun hv => ?_
  have h1 : upNeighbors P (-f) v = neighbors P v \ upNeighbors P f v := by
    ext w
    constructor
    · exact fun hw => ⟨hw.1, fun h => lt_asymm h.2 (neg_lt_neg_iff.1 hw.2)⟩
    · exact fun hw => ⟨hw.1, neg_lt_neg (lt_of_le_of_ne (not_lt.1 fun h => hw.2 ⟨hw.1, h⟩)
        (hf v w hw.1).symm)⟩
  have h2 := ncard_sdiff_add_ncard_of_subset (upNeighbors_subset P f v) (finite_neighbors hP v)
  rw [← h1, hs v hv] at h2
  omega

/-- **The Dehn–Sommerville equations for simple polytopes**: `h_i = h_{d-i}`. -/
theorem upDegreeCount_sub (hP : IsPolytope P) (hs : IsSimple P) (hf : IsGeneric P f)
    (hi : i ≤ affineDim P) : upDegreeCount P f (affineDim P - i) = upDegreeCount P f i := by
  rw [← upDegreeCount_neg hP hs hf hi, upDegreeCount_eq hP hs hf hf.neg]

/-- Exactly one vertex has no edge that goes down: `h_d = 1`. -/
theorem upDegreeCount_affineDim (hP : IsPolytope P) (hs : IsSimple P) (hf : IsGeneric P f)
    (hne : P.Nonempty) : upDegreeCount P f (affineDim P) = 1 := by
  have h := ncard_isKFace_eq_sum_upDegreeCount hP hs hf (affineDim P)
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi), zero_mul], zero_add, Nat.choose_self,
    one_mul, ← fVector_succ, fVector_affineDim hP hne] at h
  exact h.symm

/-- Exactly one vertex has no edge that goes up: `h_0 = 1`. -/
theorem upDegreeCount_zero (hP : IsPolytope P) (hs : IsSimple P) (hf : IsGeneric P f)
    (hne : P.Nonempty) : upDegreeCount P f 0 = 1 := by
  rw [← upDegreeCount_sub hP hs hf (Nat.zero_le _), Nat.sub_zero,
    upDegreeCount_affineDim hP hs hf hne]

/-- **The numbers `h_i` of a simple polytope are the h-vector of a polar simplicial polytope.** -/
theorem upDegreeCount_eq_hNumber {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {Q : Set E'} (hP : IsPolytope P) (hs : IsSimple P)
    (hf : IsGeneric P f) (hQ : IsPolytope Q) (h : IsCombinatoriallyPolar P Q)
    (hd : 1 ≤ affineDim P) (hi : i ≤ affineDim P) :
    (upDegreeCount P f i : ℤ) = (boundaryComplex Q).hNumber (affineDim P) i := by
  have hs' : IsSimplicial Q := (h.isSimple_iff hP hQ).1 hs
  have hdim : affineDim Q = affineDim P := (h.affineDim_eq hP hQ).symm
  have hQne := nonempty_of_affineDim_pos (P := Q) (by omega)
  rw [← hNumber_sub_boundaryComplex hQ hs' hdim hd i hi]
  refine eq_of_forall_sum_choose_mul_eq (d := affineDim P)
    (a := fun i => (upDegreeCount P f i : ℤ))
    (b := fun i => (boundaryComplex Q).hNumber (affineDim P) (affineDim P - i))
    (fun k hk => ?_) i hi
  have h1 : fVector Q (affineDim P - k) = fVector P (k + 1) :=
    h.fVector_eq hP hQ (by rw [faceRank_of_nonempty hQne]; omega)
  rw [fVector_succ, fVector_eq_augFaceCount hQ hs' (by omega)] at h1
  have h2 : (∑ i ∈ Finset.range (affineDim P + 1), (i.choose k : ℤ) * upDegreeCount P f i) =
      ({F | IsKFace P k F}.ncard : ℤ) := by
    exact_mod_cast (ncard_isKFace_eq_sum_upDegreeCount hP hs hf k).symm
  rw [h2, ← h1, PreAbstractSimplicialComplex.augFaceCount_eq_sum_hNumber (Nat.sub_le _ _),
    ← Finset.sum_range_reflect
      fun i => (i.choose k : ℤ) * (boundaryComplex Q).hNumber (affineDim P) (affineDim P - i)]
  rw [← Finset.sum_subset (Finset.range_mono (by omega :
    affineDim P - k + 1 ≤ affineDim P + 1))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [show affineDim P + 1 - 1 - j = affineDim P - j by omega,
      show affineDim P - (affineDim P - j) = j by omega,
      Nat.choose_symm_of_eq_add (by omega : affineDim P - j = affineDim P - k - j + k)]
  · intro j hj hj'
    rw [Finset.mem_range] at hj hj'
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

end TopComb.Polytopes
