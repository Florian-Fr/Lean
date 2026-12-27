module

public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.Polytopes.PolyhedronDiameter

/-!
# The graphs of pointed polyhedra in the plane

The largest diameter of the graph of a pointed polyhedron of dimension two with at most `n` facets
is `n - 2`.

* `TopComb.Polytopes.diam_graph_add_two_le`: a pointed polyhedron of dimension two has at least two
  facets more than the diameter of its graph.
* `TopComb.Polytopes.parabolaPolyhedron n`: the points `(x, y)` with
  `(2 i + 1) x - i (i + 1) ≤ y` for `0 ≤ i < n`. Its vertices are the points `(i, i²)` with
  `1 ≤ i ≤ n - 1`, and its graph is a path.
* `TopComb.Polytopes.maxDiamPolyhedron_two`: **`Δ_u(2, n) = n - 2`** for `n ≥ 2`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, p. 83.
-/

@[expose] public section

open Set Convex Module

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P H : Set E}

/-! ### The upper bound -/

/-- A convex set of dimension one with the extreme points `u ≠ v` is the segment between them. -/
theorem eq_segment_of_convex_of_affineDim_eq_one (hH : Convex ℝ H) (hd : affineDim H = 1) {u v : E}
    (hu : u ∈ H.extremePoints ℝ) (hv : v ∈ H.extremePoints ℝ) (huv : u ≠ v) :
    H = segment ℝ u v := by
  refine Subset.antisymm (fun x hx => ?_) (hH.segment_subset hu.1 hv.1)
  have h0 : (⟨v - u, vsub_mem_vectorSpan ℝ hv.1 hu.1⟩ : vectorSpan ℝ H) ≠ 0 := fun h =>
    huv (sub_eq_zero.1 (congrArg Subtype.val h)).symm
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_ne_zero' _ h0).1 hd
    ⟨x - u, vsub_mem_vectorSpan ℝ hx hu.1⟩
  have hs' : s • (v - u) = x - u := congrArg Subtype.val hs
  have hxs : x = u + s • (v - u) := by rw [hs', add_sub_cancel]
  rw [segment_eq_image']
  refine ⟨s, ⟨?_, ?_⟩, hxs.symm⟩
  · by_contra! hs0
    have h1 : (1 - s) ≠ 0 := by linarith
    refine huv (hu.2 hv.1 hx ⟨-s / (1 - s), 1 / (1 - s), div_pos (by linarith) (by linarith),
      div_pos one_pos (by linarith), ?_, ?_⟩).symm
    · rw [← add_div, div_eq_one_iff_eq h1]
      ring
    · have h2 : (-s / (1 - s)) • v + (1 / (1 - s)) • x =
          (1 - s)⁻¹ • ((-s) • v + (u + s • (v - u))) := by
        rw [← hxs, smul_add, smul_smul, div_eq_inv_mul, div_eq_inv_mul, mul_one]
      rw [h2, show (-s) • v + (u + s • (v - u)) = (1 - s) • u by module, smul_smul,
        inv_mul_cancel₀ h1, one_smul]
  · by_contra! hs1
    have h1 : s ≠ 0 := by linarith
    refine huv (hv.2 hu.1 hx ⟨(s - 1) / s, 1 / s, div_pos (by linarith) (by linarith),
      div_pos one_pos (by linarith), ?_, ?_⟩)
    · rw [← add_div, div_eq_one_iff_eq h1]
      ring
    · have h2 : ((s - 1) / s) • u + (1 / s) • x = s⁻¹ • ((s - 1) • u + (u + s • (v - u))) := by
        rw [← hxs, smul_add, smul_smul, div_eq_inv_mul, div_eq_inv_mul, mul_one]
      rw [h2, show (s - 1) • u + (u + s • (v - u)) = s • v by module, smul_smul,
        inv_mul_cancel₀ h1, one_smul]

/-- The vertices of `P` on an edge of `P` are its end points. -/
theorem eq_or_eq_of_mem_segment {u v w : P.extremePoints ℝ}
    (h : (w : E) ∈ segment ℝ (u : E) v) : w = u ∨ w = v := by
  rcases (mem_extremePoints_iff_forall_segment.1 w.2).2 u u.2.1 v v.2.1 h with h | h
  · exact Or.inl (Subtype.ext h.symm)
  · exact Or.inr (Subtype.ext h.symm)

variable [FiniteDimensional ℝ E]

/-- **Distances in dimension two**: a pointed polyhedron of dimension two has at least two facets
more than the distance of two of its vertices. -/
theorem dist_graph_add_two_le (hP : IsPointedPolyhedron P) (hd : affineDim P = 2)
    (u v : P.extremePoints ℝ) : (graph P).dist u v + 2 ≤ {H | IsFacet P H}.ncard := by
  classical
  have hfin := finite_facets_of_isConvexPolyhedron hP.1
  have hconv := hP.1.convex
  have htwo : ∀ w : P.extremePoints ℝ, 2 ≤ {H | IsFacet P H ∧ (w : E) ∈ H}.ncard := fun w =>
    hd ▸ affineDim_le_ncard_facets_of_mem_extremePoints hP.1 w.2
  rcases eq_or_ne u v with rfl | huv
  · rw [SimpleGraph.dist_self, zero_add]
    exact (htwo u).trans (ncard_le_ncard (fun _ h => h.1) hfin)
  obtain ⟨p, hp, hpl⟩ :=
    ((connected_graph_of_isPointedPolyhedron hP).preconnected u v).exists_path_of_dist
  have hinj : ∀ {i j}, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j :=
    fun hi hj h => hp.getVert_injOn hi hj h
  have hpos : 0 < p.length := by
    rw [hpl]
    exact ((connected_graph_of_isPointedPolyhedron hP).pos_dist_of_ne huv)
  -- the edges of the path are facets
  let e : ℕ → Set E := fun i => segment ℝ (p.getVert i : E) (p.getVert (i + 1))
  have hadj : ∀ i < p.length, (graph P).Adj (p.getVert i) (p.getVert (i + 1)) :=
    fun i hi => p.adj_getVert_succ hi
  have he : ∀ i < p.length, IsFacet P (e i) := by
    intro i hi
    have h1 := affineDim_segment fun h => (hadj i hi).1 (Subtype.ext h)
    refine ⟨(hadj i hi).2, ⟨_, left_mem_segment ℝ _ _⟩, fun h => ?_, by rw [h1, hd]⟩
    rw [show segment ℝ _ _ = P from h, hd] at h1
    omega
  have hmem : ∀ i < p.length, ∀ j ≤ p.length, (p.getVert j : E) ∈ e i → j = i ∨ j = i + 1 := by
    intro i hi j hj h
    rcases eq_or_eq_of_mem_segment h with h | h
    · exact Or.inl (hinj hj hi.le h)
    · exact Or.inr (hinj hj hi h)
  have hu0 : (p.getVert 0 : E) = u := by rw [p.getVert_zero]
  have hv0 : (p.getVert p.length : E) = v := by rw [p.getVert_length]
  -- a second facet at each end
  obtain ⟨A, ⟨hA, huA⟩, hA0⟩ := exists_ne_of_one_lt_ncard (htwo u) (e 0)
  obtain ⟨B, ⟨hB, hvB⟩, hB0⟩ := exists_ne_of_one_lt_ncard (htwo v) (e (p.length - 1))
  have hAe : ∀ i < p.length, A ≠ e i := by
    rintro i hi rfl
    rw [← hu0] at huA
    rcases hmem i hi 0 (Nat.zero_le _) huA with h | h
    · exact hA0 (by rw [← h])
    · omega
  have hBe : ∀ i < p.length, B ≠ e i := by
    rintro i hi rfl
    rw [← hv0] at hvB
    rcases hmem i hi _ le_rfl hvB with h | h
    · omega
    · exact hB0 (by rw [h, Nat.add_sub_cancel])
  have hAB : A ≠ B := by
    rintro rfl
    have hext : ∀ {w : P.extremePoints ℝ}, (w : E) ∈ A → (w : E) ∈ A.extremePoints ℝ := fun h =>
      (mem_extremePoints_face hA.1).2 ⟨Subtype.property _, h⟩
    have hAd : affineDim A = 1 := by
      have := hA.2.2.2
      omega
    have hA' := eq_segment_of_convex_of_affineDim_eq_one (hA.1.convex hconv) hAd
      (hext huA) (hext hvB)
      fun h => huv (Subtype.ext h)
    have hadj' : (graph P).Adj u v := ⟨huv, hA' ▸ hA.1⟩
    have h1 : p.length = 1 := by rw [hpl, SimpleGraph.dist_eq_one_iff_adj.2 hadj']
    refine hAe 0 hpos (hA'.trans ?_)
    change _ = segment ℝ (p.getVert 0 : E) (p.getVert (0 + 1))
    rw [hu0, zero_add, ← h1, hv0]
  have hset : insert A (insert B (e '' Iio p.length)) ⊆ {H | IsFacet P H} := by
    rintro H (rfl | rfl | ⟨i, hi, rfl⟩)
    · exact hA
    · exact hB
    · exact he i hi
  have h1 := ncard_le_ncard hset hfin
  have h2 : (e '' Iio p.length).ncard = p.length := by
    rw [InjOn.ncard_image, ← Finset.coe_range, ncard_coe_finset, Finset.card_range]
    intro i hi j hj hij
    have hi' : i < p.length := hi
    have hj' : j < p.length := hj
    have h3 := hmem j hj' i hi'.le (hij ▸ left_mem_segment ℝ _ _)
    have h4 := hmem i hi' j hj'.le (hij.symm ▸ left_mem_segment ℝ _ _)
    omega
  have hfin' : (e '' Iio p.length).Finite := (finite_Iio _).image e
  rw [ncard_insert_of_notMem (by
      rintro (h | ⟨i, hi, h⟩)
      · exact hAB h
      · exact hAe i hi h.symm) (hfin'.insert B),
    ncard_insert_of_notMem (by
      rintro ⟨i, hi, h⟩
      exact hBe i hi h.symm) hfin', h2, hpl] at h1
  exact h1

/-- **Diameters in dimension two**: a pointed polyhedron of dimension two has at least two facets
more than the diameter of its graph. -/
theorem diam_graph_add_two_le (hP : IsPointedPolyhedron P) (hd : affineDim P = 2) :
    (graph P).diam + 2 ≤ {H | IsFacet P H}.ncard := by
  obtain ⟨u, hu⟩ := hP.nonempty_extremePoints
  have h0 := dist_graph_add_two_le hP hd ⟨u, hu⟩ ⟨u, hu⟩
  have h := (diam_graph_le_iff_of_isPointedPolyhedron hP
    (k := {H | IsFacet P H}.ncard - 2)).2 fun u v => by
      have := dist_graph_add_two_le hP hd u v
      omega
  omega

/-! ### A polyhedron above chords of a parabola -/

/-- The linear functional `(x, y) ↦ (2 i + 1) x - y`. -/
noncomputable def parabolaFunctional (i : ℕ) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (2 * (i : ℝ) + 1) • EuclideanSpace.proj 0 - EuclideanSpace.proj 1

/-- The affine functional `(x, y) ↦ (2 i + 1) x - i (i + 1) - y`. It vanishes at `(i, i²)` and at
`(i + 1, (i + 1)²)`. -/
noncomputable def parabolaRow (i : ℕ) : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
  functionalSub (parabolaFunctional i) (i * (i + 1))

theorem parabolaRow_apply (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    parabolaRow i x = (2 * i + 1) * x 0 - x 1 - i * (i + 1) := rfl

/-- **An unbounded polyhedron in the plane** whose graph is a path: it lies above the lines
through the points `(i, i²)` and `(i + 1, (i + 1)²)` of the parabola for `0 ≤ i < n`. -/
def parabolaPolyhedron (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin n, parabolaRow i x ≤ 0}

variable {n : ℕ} {x : EuclideanSpace ℝ (Fin 2)}

theorem parabolaPolyhedron_eq (n : ℕ) : parabolaPolyhedron n =
    {x | x ∈ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) ∧ ∀ i : Fin n,
      parabolaRow i x ≤ 0} := by
  ext x
  simp [parabolaPolyhedron]

theorem parabolaRow_le_of_mem (hx : x ∈ parabolaPolyhedron n) {i : ℕ} (hi : i < n) :
    (2 * i + 1) * x 0 - x 1 - i * (i + 1) ≤ 0 := hx ⟨i, hi⟩

theorem isConvexPolyhedron_parabolaPolyhedron (n : ℕ) :
    TauCeti.IsConvexPolyhedron (parabolaPolyhedron n) :=
  TauCeti.isConvexPolyhedron_setOf_forall _

theorem affineDim_parabolaPolyhedron (n : ℕ) : affineDim (parabolaPolyhedron n) = 2 := by
  have h := affineSpan_eq_of_strict (parabolaPolyhedron_eq n)
    ⟨!₂[0, 1], AffineSubspace.mem_top _ _ _, fun i => by
      rw [parabolaRow_apply]
      have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith⟩
  rw [affineDim, ← direction_affineSpan, h, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin]

theorem ncard_facets_parabolaPolyhedron_le (n : ℕ) :
    {H | IsFacet (parabolaPolyhedron n) H}.ncard ≤ n :=
  (ncard_facets_le_card (parabolaPolyhedron_eq n)).trans_eq
    ((Nat.card_eq_fintype_card).trans (Fintype.card_fin n))

/-- The points `(i, i²)` with `1 ≤ i < n` are vertices. -/
theorem parabolaPoint_mem_extremePoints {i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    !₂[(i : ℝ), (i : ℝ) ^ 2] ∈ (parabolaPolyhedron n).extremePoints ℝ := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [parabolaRow_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h : 0 ≤ ((i : ℝ) - (j : ℕ)) * ((i : ℝ) - (j : ℕ) - 1) := by
      rcases Nat.lt_or_ge j.1 i with h | h
      · have : ((j : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast h
        exact mul_nonneg (by linarith) (by linarith)
      · have : (i : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    nlinarith
  · rintro y hy z hz ⟨a, b, ha, hb, hab, h⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_add, Nat.cast_one] at h0 h1
    have hy1 := parabolaRow_le_of_mem hy hin
    have hz1 := parabolaRow_le_of_mem hz hin
    have hy2 := parabolaRow_le_of_mem hy (Nat.lt_of_succ_lt hin)
    have hz2 := parabolaRow_le_of_mem hz (Nat.lt_of_succ_lt hin)
    push_cast at hy1 hz1
    obtain rfl : b = 1 - a := by linarith
    -- both inequalities are equations at `y`
    have e1 : (2 * ((j : ℝ) + 1) + 1) * y 0 - y 1 - (j + 1) * (j + 1 + 1) = 0 := by
      refine le_antisymm hy1 ?_
      by_contra! hlt
      have h2 := mul_neg_of_pos_of_neg ha hlt
      have h3 := mul_nonpos_of_nonneg_of_nonpos hb.le hz1
      nlinarith
    have e2 : (2 * (j : ℝ) + 1) * y 0 - y 1 - j * (j + 1) = 0 := by
      refine le_antisymm hy2 ?_
      by_contra! hlt
      have h2 := mul_neg_of_pos_of_neg ha hlt
      have h3 := mul_nonpos_of_nonneg_of_nonpos hb.le hz2
      nlinarith
    have e3 : y 0 = j + 1 := by linarith
    have e4 : y 1 = (j + 1) ^ 2 := by
      rw [e3] at e2
      linarith
    ext k
    fin_cases k
    · simpa using e3
    · simpa using e4

theorem isPointedPolyhedron_parabolaPolyhedron (hn : 2 ≤ n) :
    IsPointedPolyhedron (parabolaPolyhedron n) :=
  ⟨isConvexPolyhedron_parabolaPolyhedron n, _, parabolaPoint_mem_extremePoints le_rfl hn⟩

/-- Adjacent vertices lie on one of the lines. -/
theorem exists_parabolaRow_eq_zero {u v : (parabolaPolyhedron n).extremePoints ℝ}
    (h : (graph (parabolaPolyhedron n)).Adj u v) :
    ∃ i < n, parabolaRow i u = 0 ∧ parabolaRow i v = 0 := by
  have hne : segment ℝ (u : EuclideanSpace ℝ (Fin 2)) v ≠ parabolaPolyhedron n := by
    intro h'
    set T : ℝ := |(u : EuclideanSpace ℝ (Fin 2)) 1| + |(v : EuclideanSpace ℝ (Fin 2)) 1| with hT
    have h1 : !₂[0, T + 1] ∈ parabolaPolyhedron n := by
      intro i
      rw [parabolaRow_apply]
      have h2 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have h3 : 0 ≤ T := by positivity
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    rw [← h'] at h1
    have h2 : segment ℝ (u : EuclideanSpace ℝ (Fin 2)) v ⊆
        {x | EuclideanSpace.proj (𝕜 := ℝ) 1 x ≤ T} :=
      (convex_halfSpace_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap.isLinear T)
        |>.segment_subset
          ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
          ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
    have h3 : T + 1 ≤ T := h2 h1
    linarith
  obtain ⟨i, hi, -⟩ := exists_inequality_of_isFace (parabolaPolyhedron_eq n) h.2
    ⟨_, left_mem_segment ℝ _ _⟩ hne
  exact ⟨i, i.2, hi _ (left_mem_segment ℝ _ _), hi _ (right_mem_segment ℝ _ _)⟩

/-- The first coordinate, restricted to the interval `[1, n - 1]`. -/
noncomputable def parabolaHeight (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max 1 (min (x 0) (n - 1))

/-- On the line with the number `i` the restricted first coordinate lies in `[i, i + 1]`; on the
first and on the last line it is constant. -/
theorem parabolaHeight_mem (hn : 2 ≤ n) (hx : x ∈ parabolaPolyhedron n) {i : ℕ} (hi : i < n)
    (h : parabolaRow i x = 0) : parabolaHeight n x ∈ Icc (max 1 (i : ℝ)) (min (i + 1) (n - 1)) := by
  rw [parabolaRow_apply] at h
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have h1 : 1 ≤ i → (i : ℝ) ≤ x 0 := by
    intro h1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have h2 := parabolaRow_le_of_mem hx (Nat.lt_of_succ_lt hi)
    push_cast at h ⊢
    linarith
  have h2 : i + 1 < n → x 0 ≤ i + 1 := by
    intro h2
    have h3 := parabolaRow_le_of_mem hx h2
    push_cast at h3
    linarith
  rw [parabolaHeight]
  constructor
  · rcases Nat.eq_zero_or_pos i with rfl | h3
    · simp
    · exact max_le_max le_rfl (le_min (h1 h3) (by linarith))
  · refine max_le (le_min ?_ (by linarith)) (le_min ?_ (min_le_right _ _))
    · have : (0 : ℝ) ≤ i := i.cast_nonneg
      linarith
    · rcases Nat.lt_or_ge (i + 1) n with h3 | h3
      · exact (min_le_left _ _).trans (h2 h3)
      · have h4 : (n : ℝ) ≤ i + 1 := by exact_mod_cast h3
        exact (min_le_right _ _).trans (by linarith)

/-- Along a walk the restricted first coordinate grows by at most one in each step. -/
theorem parabolaHeight_le_add_length (hn : 2 ≤ n) {u v : (parabolaPolyhedron n).extremePoints ℝ}
    (p : (graph (parabolaPolyhedron n)).Walk u v) :
    parabolaHeight n v ≤ parabolaHeight n u + p.length := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    obtain ⟨i, hi, hu, hv⟩ := exists_parabolaRow_eq_zero h
    have h1 := (parabolaHeight_mem hn u.2.1 hi hu).1
    have h2 := (parabolaHeight_mem hn v.2.1 hi hv).2
    have h3 := (le_max_right (1 : ℝ) i).trans h1
    have h4 := h2.trans (min_le_left _ _)
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    linarith

/-- The graph of the polyhedron above the chords of the parabola has diameter at least `n - 2`. -/
theorem le_diam_graph_parabolaPolyhedron (hn : 2 ≤ n) :
    n - 2 ≤ (graph (parabolaPolyhedron n)).diam := by
  have hP := isPointedPolyhedron_parabolaPolyhedron hn
  have hu := parabolaPoint_mem_extremePoints (n := n) le_rfl hn
  have hv := parabolaPoint_mem_extremePoints (n := n) (i := n - 1) (by omega) (by omega)
  refine le_trans ?_ (dist_le_diam_of_isPointedPolyhedron hP ⟨_, hu⟩ ⟨_, hv⟩)
  obtain ⟨p, hp⟩ := ((connected_graph_of_isPointedPolyhedron hP).preconnected ⟨_, hu⟩
    ⟨_, hv⟩).exists_walk_length_eq_dist
  rw [← hp]
  have h := parabolaHeight_le_add_length hn p
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h1 : parabolaHeight n !₂[((1 : ℕ) : ℝ), ((1 : ℕ) : ℝ) ^ 2] = 1 := by
    simp only [parabolaHeight, Matrix.cons_val_zero, Nat.cast_one]
    rw [min_eq_left (by linarith), max_self]
  have h2 : parabolaHeight n !₂[((n - 1 : ℕ) : ℝ), ((n - 1 : ℕ) : ℝ) ^ 2] = n - 1 := by
    simp only [parabolaHeight, Matrix.cons_val_zero, hcast]
    rw [min_self, max_eq_right (by linarith)]
  rw [h1, h2] at h
  have h3 : (n : ℝ) ≤ p.length + 2 := by linarith
  have h4 : n ≤ p.length + 2 := by exact_mod_cast h3
  omega

/-- **`Δ_u(2, n) = n - 2`** for `n ≥ 2` (G. M. Ziegler, *Lectures on Polytopes*, p. 83). -/
theorem maxDiamPolyhedron_two (hn : 2 ≤ n) : maxDiamPolyhedron 2 n = n - 2 := by
  refine le_antisymm (maxDiamPolyhedron_le_iff.2 fun P hP hd hPn => ?_) ?_
  · have := diam_graph_add_two_le hP hd
    omega
  · exact (le_diam_graph_parabolaPolyhedron hn).trans (maxDiamPolyhedron_le_iff.1 le_rfl _
      (isPointedPolyhedron_parabolaPolyhedron hn) (affineDim_parabolaPolyhedron n)
      (ncard_facets_parabolaPolyhedron_le n))

end TopComb.Polytopes
