module

public import TopComb.HyperplaneSections.UpperBound
public import TopComb.Polytopes.CompleteGraphs

/-!
# Hyperplane sections of cyclic polytopes

* `TopComb.HyperplaneSections.sectionVertexNumbers_cyclicPolytope`: **the numbers of vertices of the
  sections of a cyclic polytope of dimension at least four**.
* `TopComb.HyperplaneSections.graph_cyclicPolytope_three_adj_iff`: the edges of a cyclic polytope of
  dimension three.
* `TopComb.HyperplaneSections.sectionVertexNumbers_cyclicPolytope_three`: **the numbers of vertices
  of the sections of a cyclic polytope of dimension three with `n` vertices are `1, …, 2 (n - 2)`**.
* `TopComb.HyperplaneSections.isGreatest_section_three`,
  `TopComb.HyperplaneSections.isGreatest_section_of_four_le`: **the maximal number of vertices of a
  hyperplane section of a polytope of dimension `d` with `n` vertices**.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Theorem 1.1 and Section 2.
-/

@[expose] public section

open Set Convex Polynomial TopComb.Polytopes TopComb.Polytope TopComb.PolytopeTverberg

namespace TopComb.HyperplaneSections

/-! ### Linear functionals from polynomials -/

/-- A polynomial of degree at most `D` that is not constant gives a linear functional and a level
such that the points of the moment curve are below, on or above the level according to the sign of
the polynomial. -/
theorem exists_functional_of_polynomial {D : ℕ} (q : ℝ[X]) (hq : q.natDegree ≤ D)
    (hne : ∃ s s', q.eval s ≠ q.eval s') :
    ∃ (l : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] ℝ) (c : ℝ), l ≠ 0 ∧
      ∀ s, (l (momentPt D s) < c ↔ q.eval s < 0) ∧ (c < l (momentPt D s) ↔ 0 < q.eval s) := by
  have h (s : ℝ) := eval_eq_coeff_zero_add hq s
  refine ⟨(polyFunctional D q).toLinearMap, -q.coeff 0, fun h0 => ?_, fun s => ?_⟩
  · obtain ⟨s, s', hs⟩ := hne
    refine hs ?_
    have h1 (y : EuclideanSpace ℝ (Fin D)) : polyFunctional D q y = 0 := LinearMap.congr_fun h0 y
    rw [h, h, h1, h1]
  · rw [h s]
    change (polyFunctional D q _ < _ ↔ _) ∧ (_ < polyFunctional D q _ ↔ _)
    constructor <;> constructor <;> intro h' <;> linarith

section Cyclic

variable {N D : ℕ} {t : Fin (N + 1) → ℝ}

/-- The vertices of a cyclic polytope, numbered along the moment curve. -/
noncomputable def cyclicVertexEquiv (ht : StrictMono t) (hD : 2 ≤ D) :
    Fin (N + 1) ≃ (cyclicPolytope D t).extremePoints ℝ :=
  (Equiv.ofInjective _ (cyclicPts_injective (by omega) ht)).trans
    (Set.equivOfEq (extremePoints_cyclicPolytope ht hD).symm)

@[simp] theorem coe_cyclicVertexEquiv (ht : StrictMono t) (hD : 2 ≤ D) (i : Fin (N + 1)) :
    (cyclicVertexEquiv ht hD i : EuclideanSpace ℝ (Fin D)) = momentPt D (t i) := rfl

/-- The cut numbers of a cyclic polytope in terms of the points on the moment curve. -/
theorem cutNumber_cyclicPolytope (ht : StrictMono t) (hD : 2 ≤ D)
    (l : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] ℝ) (c : ℝ) :
    cutNumber (graph (cyclicPolytope D t)) (fun v => l v) c =
      cutNumber ((graph (cyclicPolytope D t)).comap (cyclicVertexEquiv ht hD))
        (fun i => l (momentPt D (t i))) c :=
  (cutNumber_comp_iso (SimpleGraph.Iso.comap (cyclicVertexEquiv ht hD)
    (graph (cyclicPolytope D t))) (fun v => l v) c).symm

/-- A hyperplane contains at most `D` vertices of a cyclic polytope of dimension `D`. -/
theorem ncard_level_le (ht : StrictMono t) {l : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] ℝ} (hl : l ≠ 0)
    (c : ℝ) : {i | l (momentPt D (t i)) = c}.ncard ≤ D := by
  classical
  have hl' : l.toContinuousLinearMap ≠ 0 := fun h => hl (by
    ext x
    exact DFunLike.congr_fun h x)
  have h0 := functionalPoly_ne_zero hl' c
  have h1 : {i | l (momentPt D (t i)) = c}.ncard ≤ (functionalPoly D l.toContinuousLinearMap
      c).roots.toFinset.card := by
    rw [← ncard_coe_finset]
    refine ncard_le_ncard_of_injOn t (fun i hi => ?_) ht.injective.injOn (Finset.finite_toSet _)
    have h2 := eval_functionalPoly l.toContinuousLinearMap c (t i)
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0, IsRoot.def, h2]
    exact sub_eq_zero.2 hi
  exact h1.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    (natDegree_functionalPoly_le _ _)))

private theorem ncard_fin_interval {n p q : ℕ} (hq : q ≤ n) :
    {j : Fin n | p ≤ (j : ℕ) ∧ (j : ℕ) < q}.ncard = q - p := by
  rw [← ncard_image_of_injective _ Fin.val_injective]
  have h : Fin.val '' {j : Fin n | p ≤ (j : ℕ) ∧ (j : ℕ) < q} = Finset.Ico p q := by
    ext x
    simp only [mem_image, mem_ofPred_eq, Finset.coe_Ico, Set.mem_Ico]
    exact ⟨fun ⟨j, hj, hx⟩ => hx ▸ hj, fun hx => ⟨⟨x, hx.2.trans_le hq⟩, hx, rfl⟩⟩
  rw [h, ncard_coe_finset, Nat.card_Ico]

/-- The prescribed numbers of vertices of a cyclic polytope below, above and on a hyperplane. -/
theorem exists_functional_of_card (ht : StrictMono t) {a b i : ℕ} (hD : 1 ≤ D) (ha : a ≤ N)
    (hb : b ≤ N) (hi : i ≤ D) (h : a + b + i = N + 1) :
    ∃ (l : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] ℝ) (c : ℝ), l ≠ 0 ∧
      {j | l (momentPt D (t j)) < c}.ncard = a ∧ {j | c < l (momentPt D (t j))}.ncard = b ∧
        {j | l (momentPt D (t j)) = c}.ncard = i := by
  classical
  -- a point `r` of the line after `a` parameters, which is a parameter if `0 < i`
  let e : ℕ := if i = 0 then 0 else 1
  have he : a + e + b ≤ N + 1 := by
    simp only [e]
    split_ifs <;> omega
  have hae : a + e ≤ N + 1 := by omega
  obtain ⟨r, hr1, hr2, hr3⟩ : ∃ r, (∀ j : Fin (N + 1), (j : ℕ) < a → t j < r) ∧
      (∀ j : Fin (N + 1), a + e ≤ j → r < t j) ∧ (0 < i → r = t ⟨a, by omega⟩) := by
    by_cases h0 : i = 0
    · refine ⟨(t ⟨a - 1, by omega⟩ + t ⟨a, by omega⟩) / 2, fun j hj => ?_, fun j hj => ?_,
        fun h => absurd h0 h.ne'⟩
      · have h1 : t j ≤ t ⟨a - 1, by omega⟩ := ht.monotone (Fin.le_def.2 (by simp only; omega))
        have h2 : t ⟨a - 1, by omega⟩ < t ⟨a, by omega⟩ := ht (Fin.lt_def.2 (by simp only; omega))
        linarith
      · have h1 : t ⟨a, by omega⟩ ≤ t j := ht.monotone (Fin.le_def.2 (by simp only; omega))
        have h2 : t ⟨a - 1, by omega⟩ < t ⟨a, by omega⟩ := ht (Fin.lt_def.2 (by simp only; omega))
        linarith
    · refine ⟨t ⟨a, by omega⟩, fun j hj => ht (Fin.lt_def.2 hj), fun j hj => ht (Fin.lt_def.2 ?_),
        fun _ => rfl⟩
      simp only [e, ite_eq_right h0] at hj
      simpa using hj
  let K : Finset (Fin (N + 1)) := Finset.univ.filter fun j => a + e + b ≤ (j : ℕ)
  have hK : K.card = N + 1 - (a + e + b) := by
    rw [← ncard_coe_finset, ← ncard_fin_interval (n := N + 1) le_rfl]
    congr 1
    ext j
    simp only [K, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq, j.isLt, and_true]
  let q : ℝ[X] := (Polynomial.X - C r) * ∏ k ∈ K, (C (t k) - Polynomial.X)
  have hdeg : q.natDegree ≤ D := by
    have h1 : (∏ k ∈ K, (C (t k) - Polynomial.X)).natDegree ≤ K.card := by
      refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans
        (by simp))
      exact (natDegree_sub_le _ _).trans (by simp)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C]
    refine (Nat.add_le_add_left h1 1).trans ?_
    rw [hK]
    simp only [e]
    split_ifs <;> omega
  have hev (s : ℝ) : q.eval s = (s - r) * ∏ k ∈ K, (t k - s) := by simp [q, eval_prod]
  have hpos {s : ℝ} (hs : ∀ k ∈ K, s < t k) : 0 < ∏ k ∈ K, (t k - s) :=
    Finset.prod_pos fun k hk => sub_pos.2 (hs k hk)
  obtain ⟨l, c, hl, hlc⟩ := exists_functional_of_polynomial q hdeg (by
    refine ⟨min r (t 0) - 1, r, ?_⟩
    rw [hev, hev, sub_self, zero_mul]
    have h1 := min_le_left r (t 0)
    refine mul_ne_zero (by linarith) (hpos fun k _ => ?_).ne'
    have h2 := min_le_right r (t 0)
    have h3 := ht.monotone (Fin.zero_le k)
    linarith)
  have h1 (j : Fin (N + 1)) (hj : (j : ℕ) < a) : q.eval (t j) < 0 := by
    rw [hev]
    refine mul_neg_of_neg_of_pos (sub_neg.2 (hr1 j hj)) (hpos fun k hk => ht (Fin.lt_def.2 ?_))
    have := (Finset.mem_filter.1 hk).2
    omega
  have h2 (j : Fin (N + 1)) (hj : a + e ≤ (j : ℕ)) (hj' : (j : ℕ) < a + e + b) :
      0 < q.eval (t j) := by
    rw [hev]
    refine mul_pos (sub_pos.2 (hr2 j hj)) (hpos fun k hk => ht (Fin.lt_def.2 ?_))
    have := (Finset.mem_filter.1 hk).2
    omega
  have h3 (j : Fin (N + 1)) (hj : a ≤ (j : ℕ)) (hj' : (j : ℕ) < a + e ∨ a + e + b ≤ j) :
      q.eval (t j) = 0 := by
    rw [hev]
    rcases hj' with hj' | hj'
    · have hi0 : 0 < i := by
        by_contra h0
        have h0 : e = 0 := ite_eq_left (by omega)
        omega
      have h4 : e = 1 := ite_eq_right hi0.ne'
      rw [hr3 hi0, show j = ⟨a, by omega⟩ from Fin.ext (by simp only; omega), sub_self, zero_mul]
    · rw [Finset.prod_eq_zero (i := j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'⟩) (sub_self _),
        mul_zero]
  have h4 : {j | l (momentPt D (t j)) < c} = {j : Fin (N + 1) | 0 ≤ (j : ℕ) ∧ (j : ℕ) < a} := by
    ext j
    simp only [mem_ofPred_eq, (hlc _).1, Nat.zero_le, true_and]
    refine ⟨fun h => ?_, h1 j⟩
    by_contra hj
    rcases lt_or_ge (j : ℕ) (a + e) with h5 | h5
    · exact h.ne (h3 j (by omega) (Or.inl h5))
    · rcases lt_or_ge (j : ℕ) (a + e + b) with h6 | h6
      · exact lt_asymm h (h2 j h5 h6)
      · exact h.ne (h3 j (by omega) (Or.inr h6))
  have h5 : {j | c < l (momentPt D (t j))} =
      {j : Fin (N + 1) | a + e ≤ (j : ℕ) ∧ (j : ℕ) < a + e + b} := by
    ext j
    simp only [mem_ofPred_eq, (hlc _).2]
    refine ⟨fun h => ?_, fun h => h2 j h.1 h.2⟩
    by_contra hj
    rcases lt_or_ge (j : ℕ) a with h5 | h5
    · exact lt_asymm h (h1 j h5)
    · exact h.ne' (h3 j h5 (by omega))
  have h6 := ncard_lt_add_ncard_gt_add_ncard_eq (fun j => l (momentPt D (t j))) c
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h6
  have h7 : {j | l (momentPt D (t j)) < c}.ncard = a := by
    rw [h4, ncard_fin_interval (by omega), Nat.sub_zero]
  have h8 : {j | c < l (momentPt D (t j))}.ncard = b := by
    rw [h5, ncard_fin_interval he, Nat.add_sub_cancel_left]
  exact ⟨l, c, hl, h7, h8, by omega⟩

/-! ### Dimension at least four -/

/-- The cut numbers of a cyclic polytope of dimension at least four. -/
theorem cutNumber_cyclicPolytope_of_four_le (ht : StrictMono t) (hD : 4 ≤ D)
    (l : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] ℝ) (c : ℝ) :
    cutNumber (graph (cyclicPolytope D t)) (fun v => l v) c =
      {j | l (momentPt D (t j)) < c}.ncard * {j | c < l (momentPt D (t j))}.ncard +
        {j | l (momentPt D (t j)) = c}.ncard := by
  rw [cutNumber_cyclicPolytope ht (by omega),
    graph_eq_top_of_isNeighborly (isNeighborly_cyclicPolytope ht hD), ← cutNumber_top]
  congr 1
  ext i j
  simp

/-- **The vertex numbers of the sections of a cyclic polytope of dimension at least four**
(arXiv:2412.12419, Theorem 2.3). The cyclic polytope of dimension `D` with `N + 1` vertices has a
nonempty section with `m` vertices if and only if `m = a b + i` with `a, b ∈ {0, …, N}`,
`i ∈ {0, …, D}` and `a + b + i = N + 1`. -/
theorem sectionVertexNumbers_cyclicPolytope (ht : StrictMono t) (hD : 4 ≤ D) :
    sectionVertexNumbers (cyclicPolytope D t) =
      {m | ∃ a b i, a ≤ N ∧ b ≤ N ∧ i ≤ D ∧ a + b + i = N + 1 ∧ m = a * b + i} := by
  ext m
  rw [mem_sectionVertexNumbers_iff' (isPolytope_cyclicPolytope D t)]
  constructor
  · rintro ⟨hm, l, c, hl, rfl⟩
    rw [cutNumber_cyclicPolytope_of_four_le ht hD] at hm ⊢
    have h1 := ncard_lt_add_ncard_gt_add_ncard_eq (fun j => l (momentPt D (t j))) c
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    refine ⟨_, _, _, ?_, ?_, ncard_level_le ht hl c, h1, rfl⟩
    · by_contra! h
      rw [show {j | c < l (momentPt D (t j))}.ncard = 0 by omega,
        show {j | l (momentPt D (t j)) = c}.ncard = 0 by omega] at hm
      omega
    · by_contra! h
      rw [show {j | l (momentPt D (t j)) < c}.ncard = 0 by omega,
        show {j | l (momentPt D (t j)) = c}.ncard = 0 by omega] at hm
      omega
  · rintro ⟨a, b, i, ha, hb, hi, h, rfl⟩
    obtain ⟨l, c, hl, h1, h2, h3⟩ := exists_functional_of_card ht (by omega) ha hb hi h
    refine ⟨?_, l, c, hl, ?_⟩
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · have := Nat.mul_pos (by omega : 0 < a) (by omega : 0 < b)
        omega
      · omega
    · rw [cutNumber_cyclicPolytope_of_four_le ht hD, h1, h2, h3]

/-! ### Dimension three -/

/-- If the segment between two points of the moment curve is a face of a cyclic polytope of
dimension three, then the first or the last vertex is one of them, or they are consecutive. -/
private theorem of_isFace_segment (ht : StrictMono t) {i j : Fin (N + 1)} (hij : i < j)
    (h : IsFace (cyclicPolytope 3 t) (segment ℝ (momentPt 3 (t i)) (momentPt 3 (t j)))) :
    i = 0 ∨ j = Fin.last N ∨ (j : ℕ) = i + 1 := by
  by_contra! hcon
  obtain ⟨h0, hN, h1⟩ := hcon
  have hmem (k : Fin (N + 1)) : momentPt 3 (t k) ∈ cyclicPolytope 3 t :=
    subset_convexHull ℝ _ ⟨k, rfl⟩
  obtain ⟨l, hl⟩ := h ⟨_, left_mem_segment ℝ _ _⟩
  have hi := left_mem_segment ℝ (momentPt 3 (t i)) (momentPt 3 (t j))
  have hj := right_mem_segment ℝ (momentPt 3 (t i)) (momentPt 3 (t j))
  rw [hl] at hi hj
  -- the polynomial of the functional is negative in the other parameters
  let Q := functionalPoly 3 l (l (momentPt 3 (t i)))
  have hQ (k : Fin (N + 1)) : Q.eval (t k) = l (momentPt 3 (t k)) - l (momentPt 3 (t i)) :=
    eval_functionalPoly _ _ _
  have hneg {k : Fin (N + 1)} (hki : k ≠ i) (hkj : k ≠ j) : Q.eval (t k) < 0 := by
    rw [hQ, sub_neg]
    refine lt_of_le_of_ne (hi.2 _ (hmem k)) fun heq => ?_
    have h2 : momentPt 3 (t k) ∈ segment ℝ (momentPt 3 (t i)) (momentPt 3 (t j)) := by
      rw [hl]
      exact ⟨hmem k, fun y hy => (hi.2 y hy).trans_eq heq.symm⟩
    have h3 : momentPt 3 (t k) ∈ (cyclicPolytope 3 t).extremePoints ℝ := by
      rw [extremePoints_cyclicPolytope ht (by omega)]
      exact ⟨k, rfl⟩
    have h4 : momentPt 3 (t k) ∈
        (segment ℝ (momentPt 3 (t i)) (momentPt 3 (t j))).extremePoints ℝ :=
      (mem_extremePoints_face h).2 ⟨h3, h2⟩
    have hinj := cyclicPts_injective (D := 3) (by omega) ht
    rw [extremePoints_segment_eq] at h4
    rcases h4 with h4 | h4
    · exact hki (hinj h4)
    · exact hkj (hinj h4)
  have hQi : Q.IsRoot (t i) := by rw [IsRoot.def, hQ, sub_self]
  have hQj : Q.IsRoot (t j) := by
    rw [IsRoot.def, hQ, sub_eq_zero]
    exact le_antisymm (hi.2 _ (hmem j)) (hj.2 _ (hmem i))
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 hQi
  have hRj : R.IsRoot (t j) := by
    rw [IsRoot.def, hR, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at hQj
    exact hQj.resolve_left (sub_ne_zero.2 (ht hij).ne')
  obtain ⟨T, hT⟩ := dvd_iff_isRoot.2 hRj
  have hQ0 : Q ≠ 0 := fun h => by
    have := hneg h0.symm (Fin.pos_of_ne_zero (fun h' => by simp [h'] at hij)).ne
    rw [h, eval_zero] at this
    exact lt_irrefl _ this
  have hdeg : T.natDegree ≤ 1 := by
    have h2 : Q.natDegree ≤ 3 := natDegree_functionalPoly_le _ _
    have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hQ0)
    rw [hR, natDegree_mul (X_sub_C_ne_zero _) hR0, natDegree_X_sub_C, hT,
      natDegree_mul (X_sub_C_ne_zero _) (right_ne_zero_of_mul (hT ▸ hR0)),
      natDegree_X_sub_C] at h2
    omega
  obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
  have hev (s : ℝ) : Q.eval s = (s - t i) * ((s - t j) * (a * s + b)) := by
    rw [hR, hT, hab]
    simp
  -- three parameters in which the linear factor has alternating signs
  have hj' : (j : ℕ) < N := by
    have := j.isLt
    exact lt_of_le_of_ne (by omega) fun h => hN (Fin.ext h)
  have hij' : (i : ℕ) < j := hij
  let w : Fin (N + 1) := ⟨i + 1, by omega⟩
  have hiw : t i < t w := ht (Fin.lt_def.2 (Nat.lt_succ_self _))
  have hwj : t w < t j := ht (Fin.lt_def.2 (by simp only [w]; omega))
  have h0i : t 0 < t i := ht (Fin.pos_of_ne_zero h0)
  have hjN : t j < t (Fin.last N) := ht (Fin.lt_def.2 hj')
  have e1 := hneg h0.symm (fun h => by rw [← h] at hij; exact not_lt_zero hij)
  have e2 := hneg (k := w) (fun h => hiw.ne' (congrArg t h)) fun h => hwj.ne (congrArg t h)
  have e3 := hneg (k := Fin.last N) (fun h => (h0i.trans (hiw.trans (hwj.trans hjN))).ne'
    (by rw [h] at hjN; exact absurd (hiw.trans hwj) hjN.not_gt)) fun h => hjN.ne' (congrArg t h)
  rw [hev] at e1 e2 e3
  have f1 : a * t 0 + b < 0 := by
    by_contra! h
    exact absurd e1 (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) h)))
  have f2 : 0 < a * t w + b := by
    by_contra! h
    exact absurd e2 (not_lt.2 (mul_nonneg (by linarith)
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) h)))
  have f3 : a * t (Fin.last N) + b < 0 := by
    by_contra! h
    exact absurd e3 (not_lt.2 (mul_nonneg (by linarith) (mul_nonneg (by linarith) h)))
  have g1 : 0 < a := by nlinarith
  have g2 : a < 0 := by nlinarith
  exact lt_asymm g1 g2

private theorem isFace_segment_of_polynomial {i j : Fin (N + 1)} (q : ℝ[X])
    (hq : q.natDegree ≤ 3) (hpos : ∀ v, 0 ≤ q.eval (t v)) (hzero : ∀ v, q.eval (t v) = 0 ↔
      v = i ∨ v = j) (hN : 2 ≤ N) :
    IsFace (cyclicPolytope 3 t) (segment ℝ (momentPt 3 (t i)) (momentPt 3 (t j))) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, v ∉ ({i, j} : Finset (Fin (N + 1))) := by
    by_contra! h
    have h1 := Finset.card_le_card (fun v _ => h v : (Finset.univ : Finset (Fin (N + 1))) ⊆ {i, j})
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ({i, j} : Finset (Fin (N + 1))).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨ℓ, -, c, hc⟩ := isExactFace_cyclicPts_of_poly (D := 3) (σ := {i, j}) hq hpos
    (fun v => by rw [hzero]; simp) ⟨i, by simp⟩ ⟨v, hv⟩
  have h := isFace_convexHull_image (σ := {i, j}) ⟨i, by simp⟩ ℓ (fun v => (hc v).1)
    fun v => by rw [(hc v).2]; simp
  rwa [image_pair, convexHull_pair] at h

/-- **The edges of a cyclic polytope of dimension three**: two vertices are adjacent if and only if
one of them is the first or the last vertex, or they are consecutive. -/
theorem graph_cyclicPolytope_three_adj_iff (ht : StrictMono t) (hN : 2 ≤ N) {i j : Fin (N + 1)}
    (hij : i < j) :
    (graph (cyclicPolytope 3 t)).Adj (cyclicVertexEquiv ht (by omega) i)
      (cyclicVertexEquiv ht (by omega) j) ↔ i = 0 ∨ j = Fin.last N ∨ (j : ℕ) = i + 1 := by
  rw [graph_adj, coe_cyclicVertexEquiv, coe_cyclicVertexEquiv]
  refine ⟨fun h => of_isFace_segment ht hij h.2, fun h =>
    ⟨(cyclicVertexEquiv ht _).injective.ne hij.ne, ?_⟩⟩
  have hsq (a s : ℝ) : ((Polynomial.X - C a) ^ 2 : ℝ[X]).eval s = (s - a) ^ 2 := by simp
  have hdeg (p : ℝ[X]) (hp : p.natDegree ≤ 1) (a : ℝ) :
      (p * (Polynomial.X - C a) ^ 2).natDegree ≤ 3 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow, natDegree_X_sub_C]
    omega
  rcases h with rfl | rfl | h
  · refine isFace_segment_of_polynomial ((Polynomial.X - C (t 0)) * (Polynomial.X - C (t j)) ^ 2)
      (hdeg _ (natDegree_X_sub_C_le _) _) (fun v => ?_) (fun v => ?_) hN
    · rw [eval_mul, hsq]
      refine mul_nonneg ?_ (sq_nonneg _)
      simpa using ht.monotone (Fin.zero_le v)
    · rw [eval_mul, hsq, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, ht.injective.eq_iff]
      simp [sub_eq_zero, ht.injective.eq_iff]
  · rw [segment_symm]
    refine isFace_segment_of_polynomial
      ((C (t (Fin.last N)) - Polynomial.X) * (Polynomial.X - C (t i)) ^ 2)
      (hdeg _ ((natDegree_sub_le _ _).trans (by simp)) _) (fun v => ?_) (fun v => ?_) hN
    · rw [eval_mul, hsq]
      refine mul_nonneg ?_ (sq_nonneg _)
      simpa using ht.monotone (Fin.le_last v)
    · rw [eval_mul, hsq, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, ht.injective.eq_iff]
      simp [sub_eq_zero, ht.injective.eq_iff, eq_comm]
  · refine isFace_segment_of_polynomial ((Polynomial.X - C (t i)) * (Polynomial.X - C (t j)))
      (natDegree_mul_le.trans (by simp)) (fun v => ?_) (fun v => ?_) hN
    · simp only [eval_mul, eval_sub, eval_X, eval_C]
      rcases le_or_gt v i with hv | hv
      · have h1 := ht.monotone hv
        have h2 := ht hij
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have h1 : t j ≤ t v := ht.monotone (Fin.le_def.2 (by have : (i : ℕ) < v := hv; omega))
        have h2 := ht hij
        exact mul_nonneg (by linarith) (by linarith)
    · simp [sub_eq_zero, ht.injective.eq_iff]

/-- The hyperplanes that meet the moment curve in the parameters `r ≤ r'`. -/
private theorem exists_functional_of_interval {r r' : ℝ} (hr : r ≤ r') (hD : 2 ≤ D) :
    ∃ (l : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] ℝ) (c : ℝ), l ≠ 0 ∧
      ∀ s, (l (momentPt D s) < c ↔ r < s ∧ s < r') ∧ (l (momentPt D s) = c ↔ s = r ∨ s = r') := by
  have hev (s : ℝ) : ((Polynomial.X - C r) * (Polynomial.X - C r')).eval s =
        (s - r) * (s - r') := by
    simp
  obtain ⟨l, c, hl, h⟩ := exists_functional_of_polynomial (D := D)
    ((Polynomial.X - C r) * (Polynomial.X - C r')) (natDegree_mul_le.trans (by simpa using hD))
    ⟨r, r - 1, by rw [hev, hev]; nlinarith⟩
  refine ⟨l, c, hl, fun s => ⟨?_, ?_⟩⟩
  · rw [(h s).1, hev, mul_neg_iff]
    constructor
    · rintro (h | h)
      · exact ⟨by linarith, by linarith⟩
      · exact absurd h.2 (by linarith [h.1])
    · exact fun h => Or.inl ⟨by linarith, by linarith⟩
  · have h1 : l (momentPt D s) = c ↔ ((Polynomial.X - C r) * (Polynomial.X - C r')).eval s = 0 := by
      rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt, (h s).1,
        (h s).2]
    rw [h1, hev, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The number of vertices of a section that separates `k` consecutive vertices from the others. -/
private theorem exists_section_interval (ht : StrictMono t) {p k : ℕ} (hN : 2 ≤ N) (hp : 1 ≤ p)
    (hk : 1 ≤ k) (hpk : p + k ≤ N) :
    2 * k + (if 2 ≤ p then 1 else 0) + (if p + k < N then 1 else 0) ∈
      sectionVertexNumbers (cyclicPolytope 3 t) := by
  classical
  rw [mem_sectionVertexNumbers_iff' (isPolytope_cyclicPolytope 3 t)]
  refine ⟨by omega, ?_⟩
  -- the plane through two points of the curve between consecutive vertices
  let r : ℝ := (t ⟨p - 1, by omega⟩ + t ⟨p, by omega⟩) / 2
  let r' : ℝ := (t ⟨p + k - 1, by omega⟩ + t ⟨p + k, by omega⟩) / 2
  have h1 : t ⟨p - 1, by omega⟩ < t ⟨p, by omega⟩ := ht (Fin.lt_def.2 (by simp only; omega))
  have h2 : t ⟨p + k - 1, by omega⟩ < t ⟨p + k, by omega⟩ := ht (Fin.lt_def.2 (by simp only; omega))
  have h3 : t ⟨p, by omega⟩ ≤ t ⟨p + k - 1, by omega⟩ :=
    ht.monotone (Fin.le_def.2 (by simp only; omega))
  have hlow (j : Fin (N + 1)) (hj : (j : ℕ) < p) : t j < r := by
    have : t j ≤ t ⟨p - 1, by omega⟩ := ht.monotone (Fin.le_def.2 (by simp only; omega))
    simp only [r]; linarith
  have hhigh (j : Fin (N + 1)) (hj : p + k ≤ (j : ℕ)) : r' < t j := by
    have : t ⟨p + k, by omega⟩ ≤ t j := ht.monotone (Fin.le_def.2 hj)
    simp only [r']; linarith
  have hin (j : Fin (N + 1)) (hj : p ≤ (j : ℕ)) (hj' : (j : ℕ) < p + k) : r < t j ∧ t j < r' := by
    have h4 : t ⟨p, by omega⟩ ≤ t j := ht.monotone (Fin.le_def.2 hj)
    have h5 : t j ≤ t ⟨p + k - 1, by omega⟩ := ht.monotone (Fin.le_def.2 (by simp only; omega))
    simp only [r, r']; constructor <;> linarith
  have hrr : r < r' := by simp only [r, r']; linarith
  obtain ⟨l, c, hl, h⟩ := exists_functional_of_interval (D := 3) hrr.le (by omega)
  refine ⟨l, c, hl, ?_⟩
  have hlt (j : Fin (N + 1)) : l (momentPt 3 (t j)) < c ↔ p ≤ (j : ℕ) ∧ (j : ℕ) < p + k := by
    rw [(h _).1]
    refine ⟨fun h' => ⟨?_, ?_⟩, fun h' => hin j h'.1 h'.2⟩
    · by_contra! hj
      exact lt_asymm h'.1 (hlow j hj)
    · by_contra! hj
      exact lt_asymm h'.2 (hhigh j hj)
  have heq (j : Fin (N + 1)) : l (momentPt 3 (t j)) ≠ c := by
    rw [Ne, (h _).2]
    rcases lt_or_ge (j : ℕ) p with hj | hj
    · have := hlow j hj
      rintro (h' | h') <;> linarith
    · rcases lt_or_ge (j : ℕ) (p + k) with hj' | hj'
      · have := hin j hj hj'
        rintro (h' | h') <;> linarith [this.1, this.2]
      · have := hhigh j hj'
        rintro (h' | h') <;> linarith
  have hgt (j : Fin (N + 1)) : c < l (momentPt 3 (t j)) ↔ (j : ℕ) < p ∨ p + k ≤ j := by
    rw [← not_iff_not, not_lt, le_iff_lt_or_eq, or_iff_left (heq j), hlt]
    omega
  rw [cutNumber_cyclicPolytope ht (by omega), cutNumber,
    show {j | l (momentPt 3 (t j)) = c} = ∅ from eq_empty_of_forall_notMem heq, ncard_empty,
    zero_add]
  -- the edges that cross the plane
  have hadj (i j : Fin (N + 1)) : ((graph (cyclicPolytope 3 t)).comap
      (cyclicVertexEquiv ht (by omega))).Adj i j ↔ i ≠ j ∧ ((i : ℕ) = 0 ∨ (j : ℕ) = 0 ∨
        (i : ℕ) = N ∨ (j : ℕ) = N ∨ (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) := by
    have hi := i.isLt
    have hj := j.isLt
    rcases lt_trichotomy i j with h' | rfl | h'
    · have h5 : (i : ℕ) < j := h'
      rw [SimpleGraph.comap_adj, graph_cyclicPolytope_three_adj_iff ht hN h', Fin.ext_iff,
        Fin.ext_iff, Fin.val_zero, Fin.val_last]
      simp only [h'.ne, ne_eq, not_false_eq_true, true_and]
      omega
    · simp
    · have h5 : (j : ℕ) < i := h'
      rw [SimpleGraph.comap_adj, SimpleGraph.adj_comm, graph_cyclicPolytope_three_adj_iff ht hN h',
        Fin.ext_iff, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      simp only [h'.ne', ne_eq, not_false_eq_true, true_and]
      omega
  let a : Fin (N + 1) := ⟨p, by omega⟩
  let a' : Fin (N + 1) := ⟨p - 1, by omega⟩
  let b : Fin (N + 1) := ⟨p + k - 1, by omega⟩
  let b' : Fin (N + 1) := ⟨p + k, by omega⟩
  let U : Finset (Fin (N + 1) × Fin (N + 1)) :=
    (Finset.univ.filter fun j : Fin (N + 1) => p ≤ (j : ℕ) ∧ (j : ℕ) < p + k) ×ˢ {0, Fin.last N}
  let A : Finset (Fin (N + 1) × Fin (N + 1)) := if 2 ≤ p then {(a, a')} else ∅
  let B : Finset (Fin (N + 1) × Fin (N + 1)) := if p + k < N then {(b, b')} else ∅
  have hA (x : Fin (N + 1) × Fin (N + 1)) : x ∈ A ↔ 2 ≤ p ∧ (x.1 : ℕ) = p ∧ (x.2 : ℕ) = p - 1 := by
    simp only [A]
    split_ifs with h' <;> simp [h', Prod.ext_iff, Fin.ext_iff, a, a']
  have hB (x : Fin (N + 1) × Fin (N + 1)) :
      x ∈ B ↔ p + k < N ∧ (x.1 : ℕ) = p + k - 1 ∧ (x.2 : ℕ) = p + k := by
    simp only [B]
    split_ifs with h' <;> simp [h', Prod.ext_iff, Fin.ext_iff, b, b']
  have hU (x : Fin (N + 1) × Fin (N + 1)) :
      x ∈ U ↔ (p ≤ (x.1 : ℕ) ∧ (x.1 : ℕ) < p + k) ∧ ((x.2 : ℕ) = 0 ∨ (x.2 : ℕ) = N) := by
    rw [Finset.mem_product, Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  have hset : {x : Fin (N + 1) × Fin (N + 1) | ((graph (cyclicPolytope 3 t)).comap
      (cyclicVertexEquiv ht (by omega))).Adj x.1 x.2 ∧ l (momentPt 3 (t x.1)) < c ∧
        c < l (momentPt 3 (t x.2))} = ((U ∪ A ∪ B : Finset _) : Set _) := by
    ext x
    have hx1 := x.1.isLt
    have hx2 := x.2.isLt
    rw [mem_ofPred_eq, hadj, hlt, hgt, Finset.mem_coe, Finset.mem_union, Finset.mem_union, hA, hB,
      hU, Ne, Fin.ext_iff]
    omega
  have hAc : A.card = if 2 ≤ p then 1 else 0 := by
    simp only [A]; split_ifs <;> simp
  have hBc : B.card = if p + k < N then 1 else 0 := by
    simp only [B]; split_ifs <;> simp
  have h0N : (0 : Fin (N + 1)) ≠ Fin.last N := by
    rw [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    omega
  have hUc : U.card = 2 * k := by
    rw [Finset.card_product, Finset.card_pair h0N, mul_comm, ← ncard_coe_finset,
      Finset.coe_filter_univ, ncard_fin_interval (by omega), Nat.add_sub_cancel_left]
  rw [hset, ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, hAc,
    hBc, hUc]
  · rw [Finset.disjoint_left]
    intro x h1 h2
    rw [hU] at h1
    rw [hA] at h2
    omega
  · rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_union, hU, hA] at h1
    rw [hB] at h2
    omega

/-- A cyclic polytope of dimension three with a plane that contains one or two vertices and supports
the polytope. -/
private theorem exists_section_support (ht : StrictMono t) {j : Fin (N + 1)}
    (hj : (j : ℕ) ≤ 1) : (j : ℕ) + 1 ∈ sectionVertexNumbers (cyclicPolytope 3 t) := by
  rw [mem_sectionVertexNumbers_iff' (isPolytope_cyclicPolytope 3 t)]
  refine ⟨by omega, ?_⟩
  obtain ⟨l, c, hl, h⟩ := exists_functional_of_interval (D := 3) (ht.monotone (Fin.zero_le j))
    (by omega)
  refine ⟨l, c, hl, ?_⟩
  have h1 : {x : Fin (N + 1) × Fin (N + 1) | ((graph (cyclicPolytope 3 t)).comap
      (cyclicVertexEquiv ht (by omega))).Adj x.1 x.2 ∧ l (momentPt 3 (t x.1)) < c ∧
        c < l (momentPt 3 (t x.2))} = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have h2 := ((h _).1.1 hx.2.1)
    have h3 : 0 < x.1 := ht.lt_iff_lt.1 h2.1
    have h4 : x.1 < j := ht.lt_iff_lt.1 h2.2
    rw [Fin.lt_def] at h3 h4
    rw [Fin.val_zero] at h3
    omega
  have h2 : {i | l (momentPt 3 (t i)) = c} = {i : Fin (N + 1) | 0 ≤ (i : ℕ) ∧ (i : ℕ) < j + 1} := by
    ext i
    simp only [mem_ofPred_eq, (h _).2, ht.injective.eq_iff, Fin.ext_iff, Fin.val_zero]
    omega
  rw [cutNumber_cyclicPolytope ht (by omega), cutNumber, h1, h2, ncard_empty,
    ncard_fin_interval (by omega), add_zero, Nat.sub_zero]

/-- **The vertex numbers of the sections of a cyclic polytope of dimension three**
(arXiv:2412.12419, Theorem 2.3): the numbers of vertices of the nonempty plane sections of a cyclic
polytope of dimension three with `N + 1` vertices are the numbers `1, …, 2 (N - 1)`. -/
theorem sectionVertexNumbers_cyclicPolytope_three (ht : StrictMono t) (hN : 3 ≤ N) :
    sectionVertexNumbers (cyclicPolytope 3 t) = Finset.Icc 1 (2 * (N - 1)) := by
  have hP := isPolytope_cyclicPolytope 3 t
  have hd : affineDim (cyclicPolytope 3 t) = 3 :=
    FaceNumbers.finrank_vectorSpan_hull_cyclicPts ht hN
  ext m
  rw [Finset.coe_Icc, Set.mem_Icc]
  constructor
  · intro h
    refine ⟨((mem_sectionVertexNumbers_iff' hP).1 h).1, ?_⟩
    obtain ⟨l, c, hl, -, rfl⟩ := h
    refine (ncard_extremePoints_section_le_of_three hP hd
      (exists_mem_apply_ne (by simpa using hd) hl c)).trans_eq ?_
    rw [ncard_extremePoints_cyclicPolytope ht (by omega)]
    omega
  · rintro ⟨h1, h2⟩
    rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | h3
    · exact exists_section_support ht (j := 0) (by simp)
    · exact exists_section_support ht (j := ⟨1, by omega⟩) (by simp)
    · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · rcases (by omega : k = N - 1 ∨ k ≤ N - 2) with rfl | hk
        · have := exists_section_interval ht (p := 1) (k := N - 1) (by omega) le_rfl (by omega)
            (by omega)
          rwa [ite_eq_right (by omega), ite_eq_right (by omega)] at this
        · have := exists_section_interval ht (p := 2) (k := k - 1) (by omega) (by omega) (by omega)
            (by omega)
          rw [ite_eq_left le_rfl, ite_eq_left (by omega)] at this
          convert this using 1
          omega
      · have := exists_section_interval ht (p := 1) (k := k) (by omega) le_rfl (by omega) (by omega)
        rwa [ite_eq_right (by omega), ite_eq_left (by omega), add_zero] at this

end Cyclic

/-! ### The maximum over all polytopes -/

/-- A cyclic polytope of dimension three with `N + 1` vertices has a plane section with
`2 (N - 1)` vertices, and this is the maximum. -/
theorem isGreatest_cyclicPolytope_three {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (hN : 3 ≤ N) : IsGreatest (sectionVertexNumbers (cyclicPolytope 3 t)) (2 * (N - 1)) := by
  rw [sectionVertexNumbers_cyclicPolytope_three ht hN, Finset.coe_Icc]
  exact isGreatest_Icc (by omega)

/-- A cyclic polytope of dimension `D ≥ 4` with `N + 1` vertices has a hyperplane section with
`⌊(N + 1) / 2⌋ ⌈(N + 1) / 2⌉` vertices, and this is the maximum. -/
theorem isGreatest_cyclicPolytope_of_four_le {N D : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (hD : 4 ≤ D) (hN : D ≤ N) :
    IsGreatest (sectionVertexNumbers (cyclicPolytope D t)) ((N + 1) / 2 * ((N + 1 + 1) / 2)) := by
  refine ⟨?_, ?_⟩
  · rw [sectionVertexNumbers_cyclicPolytope ht hD]
    exact ⟨_, _, 0, by omega, by omega, by omega, by omega, rfl⟩
  · rintro _ ⟨l, c, hl, -, rfl⟩
    have hd : affineDim (cyclicPolytope D t) = D :=
      FaceNumbers.finrank_vectorSpan_hull_cyclicPts ht hN
    refine (ncard_extremePoints_section_le (isPolytope_cyclicPolytope D t)
      (exists_mem_apply_ne (by simpa using hd) hl c)).trans_eq ?_
    rw [ncard_extremePoints_cyclicPolytope ht (by omega)]

/-- **The maximal number of vertices of a plane section in dimension three** (arXiv:2412.12419,
Theorem 1.1). For `n ≥ 4` the maximal number of vertices of a section of a polytope of dimension
three with `n` vertices by a plane is `2 (n - 2)`. Planes that contain vertices of the polytope are
admitted. The maximum is attained by every cyclic polytope
(`isGreatest_cyclicPolytope_three`). -/
theorem isGreatest_section_three {n : ℕ} (hn : 4 ≤ n) :
    IsGreatest {m | ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
      (P.extremePoints ℝ).ncard = n ∧ m ∈ sectionVertexNumbers P} (2 * (n - 2)) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · have ht : StrictMono fun i : Fin (N + 1) => ((i : ℕ) : ℝ) := fun i j h => Nat.cast_lt.2 h
    refine ⟨cyclicPolytope 3 _, isPolytope_cyclicPolytope 3 _,
      FaceNumbers.finrank_vectorSpan_hull_cyclicPts ht (by omega),
      ncard_extremePoints_cyclicPolytope ht (by omega), ?_⟩
    exact (isGreatest_cyclicPolytope_three ht (by omega)).1
  · rintro _ ⟨P, hP, hd, hn, l, c, hl, -, rfl⟩
    rw [← hn]
    exact ncard_extremePoints_section_le_of_three hP hd
      (exists_mem_apply_ne (by simpa using hd) hl c)

/-- **The maximal number of vertices of a hyperplane section in dimension at least four**
(arXiv:2412.12419, Theorem 1.1). For `4 ≤ d < n` the maximal number of vertices of a section of a
polytope of dimension `d` with `n` vertices by a hyperplane is `⌊n / 2⌋ ⌈n / 2⌉`. Hyperplanes that
contain vertices of the polytope are admitted. The maximum is attained by every cyclic polytope
(`isGreatest_cyclicPolytope_of_four_le`). -/
theorem isGreatest_section_of_four_le {d n : ℕ} (hd : 4 ≤ d) (hn : d < n) :
    IsGreatest {m | ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ affineDim P = d ∧
      (P.extremePoints ℝ).ncard = n ∧ m ∈ sectionVertexNumbers P} (n / 2 * ((n + 1) / 2)) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · have ht : StrictMono fun i : Fin (N + 1) => ((i : ℕ) : ℝ) := fun i j h => Nat.cast_lt.2 h
    refine ⟨cyclicPolytope d _, isPolytope_cyclicPolytope d _,
      FaceNumbers.finrank_vectorSpan_hull_cyclicPts ht (by omega),
      ncard_extremePoints_cyclicPolytope ht (by omega), ?_⟩
    exact (isGreatest_cyclicPolytope_of_four_le ht hd (by omega)).1
  · rintro _ ⟨P, hP, hdP, hn, l, c, hl, -, rfl⟩
    rw [← hn]
    exact ncard_extremePoints_section_le hP (exists_mem_apply_ne (by simpa using hdP) hl c)

/-- **Cyclic polytopes maximize the number of vertices of a section** (arXiv:2412.12419,
Theorem 2.4): `ν(P) ≤ ν(C_d(n))` for every polytope `P` of dimension `d ≥ 3` with `n = N + 1`
vertices, and `ν(C_d(n))` is `2 (n - 2)` for `d = 3` and `⌊n / 2⌋ ⌈n / 2⌉` for `d ≥ 4`. -/
theorem maxSectionVertices_le_cyclicPolytope {d N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (hd : 3 ≤ d) {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P) (hdP : affineDim P = d)
    (hn : (P.extremePoints ℝ).ncard = N + 1) :
    maxSectionVertices P ≤ maxSectionVertices (cyclicPolytope d t) ∧
      maxSectionVertices (cyclicPolytope d t) =
        if d = 3 then 2 * (N + 1 - 2) else (N + 1) / 2 * ((N + 1 + 1) / 2) := by
  have hdN := TopComb.Polytope.affineDim_lt_ncard_extremePoints hP
    (nonempty_iff_ne_empty.2 (by rintro rfl; simp at hdP; omega))
  rw [hdP, hn] at hdN
  have hle {M : ℕ} (h : ∀ m ∈ sectionVertexNumbers P, m ≤ M) : maxSectionVertices P ≤ M := by
    rw [maxSectionVertices]
    rcases (sectionVertexNumbers P).eq_empty_or_nonempty with h0 | h0
    · rw [h0, csSup_empty]
      exact Nat.zero_le _
    · exact csSup_le h0 h
  split_ifs with h3
  · subst h3
    have h1 := maxSectionVertices_eq (isGreatest_cyclicPolytope_three ht (by omega))
    have h2 := isGreatest_section_three (n := N + 1) (by omega)
    exact ⟨h1 ▸ hle fun m hm => h2.2 ⟨P, hP, hdP, hn, hm⟩, h1⟩
  · have h1 := maxSectionVertices_eq (isGreatest_cyclicPolytope_of_four_le ht (by omega)
      (by omega : d ≤ N))
    have h2 := isGreatest_section_of_four_le (d := d) (n := N + 1) (by omega) (by omega)
    exact ⟨h1 ▸ hle fun m hm => h2.2 ⟨P, hP, hdP, hn, hm⟩, h1⟩

end TopComb.HyperplaneSections
