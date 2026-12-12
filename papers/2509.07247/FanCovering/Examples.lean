module

public import FanCovering.Corollaries
public import TopComb.Embedding.Complexes

@[expose] public section

/-!
# Radon, van Kampen and Flores from Theorem 2.5: Examples 3.4–3.6

* Example 3.4: the caps `{y | yᵢ ≥ (e+2)^{−1/2}}` form an antipodal covering of `S^{e+1}`
  (`capCover`); Radon's lemma and the topological Radon theorem follow from Theorems 1.2 and 2.5.
* Example 3.5: van Kampen's theorem, for continuous maps `Δ_{2k+2} → ℝ^{2k}` and for point sets.
* Example 3.6: Flores' theorem for the join `threeJoin k` of `k + 1` three-point spaces.

For Examples 3.5 and 3.6 the coverings are `AntipodalCover.ofOdd` for linear functions with
vanishing sums over blocks of indices, so that `card_le_of_sum_eq_zero` bounds the number of sets
of a block that meet.
-/

noncomputable section

open Set Finset TopComb TopComb.Examples
open TopComb.Embedding (threeJoin threeJoin_eq_rainbowComplex)

namespace FanCovering

/-- The coordinate `yᵢ` of a point of `Sⁿ ⊆ ℝ^{n+1}`, as a continuous function. -/
def coord {n : ℕ} (i : Fin (n + 1)) : C(Sphere n, ℝ) :=
  ⟨fun y => (y : EuclideanSpace ℝ (Fin (n + 1))) i,
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val⟩

@[simp] theorem coord_apply {n : ℕ} (i : Fin (n + 1)) (y : Sphere n) :
    coord i y = (y : EuclideanSpace ℝ (Fin (n + 1))) i := rfl

theorem coord_neg {n : ℕ} (i : Fin (n + 1)) (y : Sphere n) : coord i (-y) = -coord i y := by
  simp

theorem exists_coord_ne_zero {n : ℕ} (y : Sphere n) : ∃ i, coord i y ≠ 0 :=
  Function.ne_iff.1 (sphere_coords_ne_zero y)

theorem sum_coord_sq {n : ℕ} (y : Sphere n) : ∑ i, coord i y ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (y : EuclideanSpace ℝ (Fin (n + 1)))
  rw [norm_eq_of_mem_sphere y, one_pow] at h
  simpa using h.symm

/-! ### Example 3.4 -/

/-- The caps `Aᵢ = {y ∈ S^{e+1} | yᵢ ≥ (e+2)^{−1/2}}` of Example 3.4. -/
def capCover (e : ℕ) : AntipodalCover (e + 1) (e + 1) where
  A i := {y | 1 / √(e + 2 : ℝ) ≤ coord i y}
  closed i := isClosed_le continuous_const (coord i).continuous
  disj i y hy hy' := by
    simp only [mem_ofPred_eq, coord_neg] at hy hy'
    have : 0 < 1 / √(e + 2 : ℝ) := by positivity
    linarith
  cover y := by
    have hpos : (0 : ℝ) < e + 2 := by positivity
    obtain ⟨i, hi⟩ : ∃ i, 1 / (e + 2 : ℝ) ≤ coord i y ^ 2 := by
      by_contra h
      push Not at h
      have hlt := Finset.sum_lt_sum_of_nonempty univ_nonempty fun i _ => h i
      rw [sum_coord_sq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      push_cast at hlt
      rw [show (e : ℝ) + 1 + 1 = e + 2 by ring, mul_one_div_cancel hpos.ne'] at hlt
      exact lt_irrefl _ hlt
    have habs : 1 / √(e + 2 : ℝ) ≤ |coord i y| := by
      rw [← Real.sqrt_sq_eq_abs, one_div, ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (by rwa [one_div] at hi)
    refine ⟨i, ?_⟩
    rcases le_or_gt 0 (coord i y) with h | h
    · left; rw [abs_of_nonneg h] at habs; exact habs
    · right; simp only [mem_ofPred_eq, coord_neg]; rwa [abs_of_neg h] at habs

/-- **Example 3.4**, Radon's lemma: among any `e + 2` points of `ℝᵉ` there is a Radon partition,
from Theorem 1.2 and the caps `capCover`. Example 3.4 of arXiv:2509.07247. -/
theorem example_3_4_radon {e : ℕ} (x : Fin (e + 2) → Fin e → ℝ) :
    ∃ S T : Finset (Fin (e + 2)), S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
      (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty := by
  obtain ⟨S, T, hS, hT, hST, hmeet, -⟩ := theorem_1_2_nonempty (capCover e) x
  exact ⟨S, T, hS, hT, hST, hmeet⟩

/-- **Example 3.4**, the topological Radon theorem: every continuous map `Δ_{e+1} → ℝᵉ` maps two
disjoint faces to sets that meet. Example 3.4 of arXiv:2509.07247. -/
theorem example_3_4 {e : ℕ} (h : (Fin (e + 2) → ℝ) → Fin e → ℝ)
    (hh : ContinuousOn h (Simplex (e + 1))) :
    ∃ σ τ : Finset (Fin (e + 2)), σ.Nonempty ∧ τ.Nonempty ∧ Disjoint σ τ ∧
      (h '' face σ ∩ h '' face τ).Nonempty := by
  obtain ⟨σ, τ, hσ, hτ, hστ, hmeet, -⟩ := theorem_2_5 (capCover e) h hh
  exact ⟨σ, τ, hσ, hτ, hστ, hmeet⟩

/-! ### Example 3.5 -/

/-- The functions `y₀, …, y_{2k+1}, −∑ yⱼ` on `S^{2k+1}`; they sum to zero. -/
def vkFun (k : ℕ) (i : Fin (2 * k + 2 + 1)) : C(Sphere (2 * k + 1), ℝ) :=
  Fin.lastCases (motive := fun _ => C(Sphere (2 * k + 1), ℝ)) (-∑ j, coord j) (fun j => coord j) i

theorem vkFun_neg (k : ℕ) (i : Fin (2 * k + 2 + 1)) (y : Sphere (2 * k + 1)) :
    vkFun k i (-y) = -vkFun k i y := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [vkFun, Finset.sum_neg_distrib]
  · simp [vkFun]

theorem vkFun_ne_zero (k : ℕ) (y : Sphere (2 * k + 1)) : ∃ i, vkFun k i y ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_coord_ne_zero y
  exact ⟨Fin.castSucc j, by simpa [vkFun] using hj⟩

theorem sum_vkFun (k : ℕ) (y : Sphere (2 * k + 1)) : ∑ i, vkFun k i y = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [vkFun]

/-- The covering of `S^{2k+1}` by the sets `{fᵢ = max_j |f_j|}` of `vkFun`; no `k + 2` of them
meet. -/
def vkCover (k : ℕ) : AntipodalCover (2 * k + 1) (2 * k + 2) :=
  AntipodalCover.ofOdd (vkFun k) (vkFun_neg k) (vkFun_ne_zero k)

theorem card_le_of_mem_vkCover {k : ℕ} {σ : Finset (Fin (2 * k + 2 + 1))} {y : Sphere (2 * k + 1)}
    (hy : ∀ i ∈ σ, y ∈ (vkCover k).A i) : #σ ≤ k + 1 := by
  have := card_le_of_sum_eq_zero (subset_univ σ) (sum_vkFun k y) hy
  rw [card_univ, Fintype.card_fin] at this
  omega

/-- **Example 3.5**, van Kampen's theorem: every continuous map `Δ_{2k+2} → ℝ^{2k}` maps two
disjoint faces with `k + 1` vertices each to sets that meet. Example 3.5 of arXiv:2509.07247. -/
theorem example_3_5 {k : ℕ} (h : (Fin (2 * k + 3) → ℝ) → Fin (2 * k) → ℝ)
    (hh : ContinuousOn h (Simplex (2 * k + 2))) :
    ∃ σ τ : Finset (Fin (2 * k + 3)), #σ = k + 1 ∧ #τ = k + 1 ∧ Disjoint σ τ ∧
      (h '' face σ ∩ h '' face τ).Nonempty := by
  obtain ⟨σ, τ, -, -, hστ, hmeet, y, hy, hy'⟩ := theorem_2_5 (vkCover k) h hh
  -- pad `σ` and `τ` to disjoint sets of exactly `k + 1` vertices
  obtain ⟨ρ, ⟨hcard, hdisj⟩, hsub⟩ := TopComb.exists_pad (N := 2 * k + 2)
    (dd := fun _ : Fin 2 => k) (σ := ![σ, τ])
    (Fin.forall_fin_two.2 ⟨card_le_of_mem_vkCover hy, card_le_of_mem_vkCover hy'⟩)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      exacts [(hij rfl).elim, hστ, hστ.symm, (hij rfl).elim])
    (by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega)
  exact ⟨ρ 0, ρ 1, hcard 0, hcard 1, hdisj 0 1 (by decide),
    hmeet.mono (inter_subset_inter (image_mono (face_mono (hsub 0)))
      (image_mono (face_mono (hsub 1))))⟩

/-- **Example 3.5**, van Kampen's theorem for point sets: any `2k + 3` points of `ℝ^{2k}` contain
two disjoint sets of `k + 1` points whose convex hulls meet. Example 3.5 of arXiv:2509.07247. -/
theorem example_3_5_points {k : ℕ} (x : Fin (2 * k + 3) → Fin (2 * k) → ℝ) :
    ∃ S T : Finset (Fin (2 * k + 3)), #S = k + 1 ∧ #T = k + 1 ∧ Disjoint S T ∧
      (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty := by
  obtain ⟨S, T, hS, hT, hST, hmeet⟩ := example_3_5 (affMap x) (continuous_affMap x).continuousOn
  rw [affMap_image_face, affMap_image_face] at hmeet
  exact ⟨S, T, hS, hT, hST, hmeet⟩

/-! ### Example 3.6 -/

/-- The coordinate `yₙ` of a point of `S^{2k+1}`, and `0` for `n ≥ 2k + 2`. -/
def coordAt {k : ℕ} (n : ℕ) : C(Sphere (2 * k + 1), ℝ) :=
  if h : n < 2 * k + 2 then coord ⟨n, h⟩ else 0

theorem coordAt_neg {k : ℕ} (n : ℕ) (y : Sphere (2 * k + 1)) :
    coordAt n (-y) = -coordAt n y := by
  unfold coordAt; split_ifs <;> simp

/-- On the block `{3a, 3a + 1, 3a + 2}` of vertices: the functions `u`, `v`, `−u − v` of the
coordinates `(u, v) = (y_{2a}, y_{2a+1})`. They sum to zero on each block. -/
def floresFun (k : ℕ) (i : Fin (3 * k + 2 + 1)) : C(Sphere (2 * k + 1), ℝ) :=
  if i.val % 3 = 0 then coordAt (2 * (i.val / 3))
  else if i.val % 3 = 1 then coordAt (2 * (i.val / 3) + 1)
  else -(coordAt (2 * (i.val / 3)) + coordAt (2 * (i.val / 3) + 1))

theorem floresFun_neg (k : ℕ) (i : Fin (3 * k + 2 + 1)) (y : Sphere (2 * k + 1)) :
    floresFun k i (-y) = -floresFun k i y := by
  unfold floresFun
  split_ifs
  · simp [coordAt_neg]
  · simp [coordAt_neg]
  · simp [coordAt_neg]; ring

theorem floresFun_ne_zero (k : ℕ) (y : Sphere (2 * k + 1)) : ∃ i, floresFun k i y ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_coord_ne_zero y
  have hjk := j.2
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h
  · refine ⟨⟨3 * (j.val / 2), by omega⟩, ?_⟩
    have e1 : 3 * (j.val / 2) % 3 = 0 := by omega
    have e2 : 2 * (3 * (j.val / 2) / 3) = j.val := by omega
    have e3 : 2 * (j.val / 2) = j.val := by omega
    simpa [floresFun, e1, e2, e3, coordAt, hjk] using hj
  · refine ⟨⟨3 * (j.val / 2) + 1, by omega⟩, ?_⟩
    have e1 : (3 * (j.val / 2) + 1) % 3 = 1 := by omega
    have e2 : 2 * ((3 * (j.val / 2) + 1) / 3) + 1 = j.val := by omega
    have e3 : (3 * (j.val / 2) + 1) / 3 = j.val / 2 := by omega
    have e4 : 2 * (j.val / 2) + 1 = j.val := by omega
    simpa [floresFun, e1, e2, e3, e4, coordAt, hjk] using hj

/-- The covering of `S^{2k+1}` for Flores' theorem; within each block the sets are pairwise
disjoint. -/
def floresCover (k : ℕ) : AntipodalCover (2 * k + 1) (3 * k + 2) :=
  AntipodalCover.ofOdd (floresFun k) (floresFun_neg k) (floresFun_ne_zero k)

/-- The block `{3a, 3a + 1, 3a + 2}`. -/
theorem block_eq {k a : ℕ} (ha : a ≤ k) :
    (univ.filter fun i : Fin (3 * k + 2 + 1) => i.val / 3 = a) =
      {⟨3 * a, by omega⟩, ⟨3 * a + 1, by omega⟩, ⟨3 * a + 2, by omega⟩} := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  omega

theorem sum_floresFun_block {k a : ℕ} (ha : a ≤ k) (y : Sphere (2 * k + 1)) :
    ∑ i ∈ univ.filter (fun i : Fin (3 * k + 2 + 1) => i.val / 3 = a), floresFun k i y = 0 := by
  rw [block_eq ha, sum_insert (by simp [Fin.ext_iff]), sum_insert (by simp [Fin.ext_iff]),
    sum_singleton]
  have e0 : 3 * a % 3 = 0 := by omega
  have e1 : (3 * a + 1) % 3 = 1 := by omega
  have e2 : (3 * a + 2) % 3 = 2 := by omega
  have d0 : 3 * a / 3 = a := by omega
  have d1 : (3 * a + 1) / 3 = a := by omega
  have d2 : (3 * a + 2) / 3 = a := by omega
  simp only [floresFun, e0, e1, e2, d0, d1, d2]
  simp

theorem card_block {k a : ℕ} (ha : a ≤ k) :
    #(univ.filter fun i : Fin (3 * k + 2 + 1) => i.val / 3 = a) = 3 := by
  rw [block_eq ha]
  rw [card_insert_of_notMem (by simp [Fin.ext_iff]), card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_singleton]

theorem mem_threeJoin_of_floresCover {k : ℕ} {σ : Finset (Fin (3 * k + 2 + 1))}
    (hσ : σ.Nonempty) {y : Sphere (2 * k + 1)} (hy : ∀ i ∈ σ, y ∈ (floresCover k).A i) :
    σ ∈ (threeJoin k).faces := by
  rw [threeJoin_eq_rainbowComplex]
  refine ⟨hσ, fun v hv w hw hvw' => ?_⟩
  have hvw : v.val / 3 = w.val / 3 := congrArg Fin.val hvw'
  by_contra hne
  have ha : v.val / 3 ≤ k := by omega
  have hsub : ({v, w} : Finset _) ⊆
      univ.filter fun i : Fin (3 * k + 2 + 1) => i.val / 3 = v.val / 3 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [hvw]
  have := card_le_of_sum_eq_zero hsub (sum_floresFun_block ha y) fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hy _ hv
    · exact hy _ hw
  rw [card_block ha, card_pair hne] at this
  omega

/-- **Example 3.6**, Flores' theorem: for every continuous map from the `(k + 1)`-fold join of a
three-point space to `ℝ^{2k}`, two disjoint faces have images that meet. Example 3.6 of
arXiv:2509.07247. -/
theorem example_3_6 {k : ℕ} (h : (Fin (3 * k + 3) → ℝ) → Fin (2 * k) → ℝ)
    (hh : ContinuousOn h (threeJoin k).space) :
    ∃ σ ∈ (threeJoin k).faces, ∃ τ ∈ (threeJoin k).faces, Disjoint σ τ ∧
      (h '' face σ ∩ h '' face τ).Nonempty := by
  obtain ⟨H, hH, hHh⟩ := exists_continuous_extension (threeJoin k).isClosed_space hh
  obtain ⟨σ, τ, hσ, hτ, hστ, hmeet, y, hy, hy'⟩ :=
    theorem_2_5 (floresCover k) H hH.continuousOn
  have hσK := mem_threeJoin_of_floresCover hσ hy
  have hτK := mem_threeJoin_of_floresCover hτ hy'
  refine ⟨σ, hσK, τ, hτK, hστ, ?_⟩
  rwa [← (hHh.mono ((threeJoin k).face_subset_space hσK)).image_eq,
    ← (hHh.mono ((threeJoin k).face_subset_space hτK)).image_eq]

/-- **Example 3.6**, non-embeddability: no map from the `(k + 1)`-fold join of a three-point space
to `ℝ^{2k}` that is continuous on its polyhedron is injective there. Example 3.6 of
arXiv:2509.07247. -/
theorem example_3_6_not_injOn {k : ℕ} (h : (Fin (3 * k + 3) → ℝ) → Fin (2 * k) → ℝ)
    (hh : ContinuousOn h (threeJoin k).space) : ¬ Set.InjOn h (threeJoin k).space := by
  obtain ⟨σ, hσ, τ, hτ, hστ, _, ⟨a, ha, rfl⟩, b, hb, hab⟩ := example_3_6 h hh
  intro hinj
  obtain rfl : b = a := hinj ((threeJoin k).face_subset_space hτ hb)
    ((threeJoin k).face_subset_space hσ ha) hab
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex hb.1
  exact disjoint_left.1 hστ (ha.2 hv) (hb.2 hv)

end FanCovering
