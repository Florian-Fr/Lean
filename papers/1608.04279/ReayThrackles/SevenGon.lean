module

public import ReayThrackles.PlanarDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# The seven-gon example before Conjecture 4.1

Section 4 of arXiv:1608.04279 notes that the naive conjecture, that convex polygons in the plane
on a total of `n` vertices with pairwise nonempty intersections number at most `n`, fails:
the twenty-one triangles on the vertices of a regular `7`-gon that contain precisely one edge of
the `7`-gon intersect pairwise.

* `sevenGonTriangles`: the vertex sets of these triangles, `card_sevenGonTriangles`: there are
  `21` of them;
* `sevenGon_example`: their convex hulls are pairwise distinct and intersect pairwise;
* `not_naiveConjecture`: the naive conjecture fails.

Two of the triangles either share a vertex or have interleaving vertices `a < b < c < d` along
the `7`-gon (`sevenGon_share_or_interleave`, a finite check); in the second case the diagonals
`[a, c]` and `[b, d]` cross (`segment_inter_nonempty_of_cross`), since four points on a circle in
counterclockwise order have positive orientations (`orient_circlePt_pos`).
-/

noncomputable section

open Finset Real

namespace ReayThrackles

/-! ### Orientation and crossing segments -/

/-- The orientation `det(y − x, z − x)` of three planar points (twice the signed area). -/
def orient (x y z : PlanarPoint) : ℝ := planeCross (y - x) (z - x)

/-- Two segments `[a, c]` and `[b, d]` meet when `a, b, c, d` have the orientations of four
points in convex position in counterclockwise order. -/
theorem segment_inter_nonempty_of_cross {a b c d : PlanarPoint} (habc : 0 < orient a b c)
    (hacd : 0 < orient a c d) (habd : 0 < orient a b d) (hbcd : 0 < orient b c d) :
    (segment ℝ a c ∩ segment ℝ b d).Nonempty := by
  have hS : orient b c d + orient a b d = orient a c d + orient a b c := by
    simp only [orient, planeCross, PiLp.sub_apply]
    ring
  have hvec : orient b c d • a + orient a b d • c = orient a c d • b + orient a b c • d := by
    ext i
    fin_cases i <;>
    · simp only [orient, planeCross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one]
      ring
  set S := orient a c d + orient a b c with hSdef
  have hSpos : 0 < S := by positivity
  refine ⟨(orient b c d / S) • a + (orient a b d / S) • c, ⟨orient b c d / S, orient a b d / S,
    by positivity, by positivity, by rw [← add_div, hS, div_self hSpos.ne'], rfl⟩, ?_⟩
  refine ⟨orient a c d / S, orient a b c / S, by positivity, by positivity,
    by rw [← add_div, div_self hSpos.ne'], ?_⟩
  simp only [div_eq_inv_mul, mul_smul, ← smul_add, hvec]

/-! ### Points on the unit circle -/

/-- The point `(cos θ, sin θ)` of the unit circle. -/
def circlePt (θ : ℝ) : PlanarPoint := !₂[Real.cos θ, Real.sin θ]

@[simp] theorem circlePt_zero (θ : ℝ) : circlePt θ 0 = Real.cos θ := rfl

@[simp] theorem circlePt_one (θ : ℝ) : circlePt θ 1 = Real.sin θ := rfl

theorem planeCross_circlePt (α β : ℝ) :
    planeCross (circlePt α) (circlePt β) = Real.sin (β - α) := by
  simp only [planeCross, circlePt_zero, circlePt_one, Real.sin_sub]
  ring

theorem orient_circlePt (α β γ : ℝ) :
    orient (circlePt α) (circlePt β) (circlePt γ) =
      Real.sin (β - α) + Real.sin (γ - β) - Real.sin (γ - α) := by
  simp only [orient, planeCross_sub_left, planeCross_sub_right, planeCross_circlePt, sub_self,
    Real.sin_zero]
  rw [show α - β = -(β - α) by ring, Real.sin_neg]
  ring

/-- `sin 2u + sin 2v − sin (2u + 2v) = 4 sin u sin v sin (u + v)`. -/
theorem sin_add_sin_sub_sin_add (u v : ℝ) :
    Real.sin (2 * u) + Real.sin (2 * v) - Real.sin (2 * u + 2 * v) =
      4 * Real.sin u * Real.sin v * Real.sin (u + v) := by
  have hu := Real.sin_sq_add_cos_sq u
  have hv := Real.sin_sq_add_cos_sq v
  simp only [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (-4 * Real.sin u * Real.cos u) * hv + (-4 * Real.sin v * Real.cos v) * hu

/-- Three points of the unit circle in counterclockwise order, at angles
`α < β < γ < α + 2π`, have positive orientation. -/
theorem orient_circlePt_pos {α β γ : ℝ} (h1 : α < β) (h2 : β < γ) (h3 : γ < α + 2 * π) :
    0 < orient (circlePt α) (circlePt β) (circlePt γ) := by
  rw [orient_circlePt]
  have key := sin_add_sin_sub_sin_add ((β - α) / 2) ((γ - β) / 2)
  rw [show 2 * ((β - α) / 2) = β - α by ring, show 2 * ((γ - β) / 2) = γ - β by ring,
    show β - α + (γ - β) = γ - α by ring] at key
  rw [key]
  have hu : 0 < Real.sin ((β - α) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hv : 0 < Real.sin ((γ - β) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have huv : 0 < Real.sin ((β - α) / 2 + (γ - β) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

theorem norm_circlePt (θ : ℝ) : ‖circlePt θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

theorem inner_circlePt (α β : ℝ) :
    inner ℝ (circlePt α) (circlePt β) = Real.cos (α - β) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [circlePt, Real.cos_sub]
  ring

/-- A point of the unit circle that lies in the convex hull of finitely many points of the unit
circle is one of them. -/
theorem mem_of_mem_convexHull_circle {x : PlanarPoint} (hx : ‖x‖ = 1) {T : Finset PlanarPoint}
    (hT : ∀ y ∈ T, ‖y‖ = 1) (h : x ∈ convexHull ℝ (T : Set PlanarPoint)) : x ∈ T := by
  by_contra hxT
  have hlt : ∀ y ∈ T, inner ℝ x y < 1 := by
    intro y hy
    have hle : inner ℝ x y ≤ 1 := by
      have := real_inner_le_norm x y
      rw [hx, hT y hy, one_mul] at this
      exact this
    refine lt_of_le_of_ne hle fun heq => hxT ?_
    have hsq : ‖x - y‖ ^ 2 = 0 := by
      rw [@norm_sub_sq_real, hx, hT y hy, heq]
      ring
    have : x - y = 0 := norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq)
    rw [sub_eq_zero.mp this]
    exact hy
  have hne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp at h
    · exact hne
  obtain ⟨y₀, hy₀, hmax⟩ := T.exists_max_image (fun y => inner ℝ x y) hne
  have hsub : convexHull ℝ (T : Set PlanarPoint) ⊆ {z | inner ℝ x z ≤ inner ℝ x y₀} :=
    convexHull_min (fun y hy => hmax y hy)
      (convex_halfSpace_le (innerₛₗ ℝ x).isLinear _)
  have := hsub h
  simp only [Set.mem_ofPred_eq, real_inner_self_eq_norm_sq, hx] at this
  linarith [hlt y₀ hy₀]

/-! ### The regular `7`-gon -/

/-- The vertex `k` of the regular `7`-gon, at angle `2πk/7` on the unit circle. -/
def heptagonVertex (k : Fin 7) : PlanarPoint := circlePt (2 * π * k / 7)

theorem heptagonVertex_injective : Function.Injective heptagonVertex := by
  intro i j h
  have h1 : inner ℝ (heptagonVertex i) (heptagonVertex j) = 1 := by
    rw [h, real_inner_self_eq_norm_sq, heptagonVertex, norm_circlePt, one_pow]
  rw [heptagonVertex, heptagonVertex, inner_circlePt, Real.cos_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hn' : (n : ℝ) * 7 = (i : ℝ) - j := by
    have hpi := Real.pi_pos
    field_simp at hn
    nlinarith
  have hi : (i : ℕ) < 7 := i.isLt
  have hj : (j : ℕ) < 7 := j.isLt
  have hz : n * 7 = (i : ℤ) - j := by exact_mod_cast hn'
  have : n = 0 := by omega
  subst this
  exact Fin.ext (by omega)

/-- Three vertices of the `7`-gon in increasing order have positive orientation. -/
theorem orient_heptagonVertex_pos {i j k : Fin 7} (hij : i < j) (hjk : j < k) :
    0 < orient (heptagonVertex i) (heptagonVertex j) (heptagonVertex k) := by
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
  have hk : (k : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hpi := Real.pi_pos
  apply orient_circlePt_pos
  · rw [div_lt_div_iff_of_pos_right (by norm_num)]
    exact mul_lt_mul_of_pos_left hij' (by positivity)
  · rw [div_lt_div_iff_of_pos_right (by norm_num)]
    exact mul_lt_mul_of_pos_left hjk' (by positivity)
  · rw [div_add' _ _ _ (by norm_num), div_lt_div_iff_of_pos_right (by norm_num)]
    nlinarith

/-! ### The twenty-one triangles -/

/-- The vertex sets of the triangles on the vertices of the `7`-gon that contain precisely one
edge `{k, k + 1}` of the `7`-gon. -/
def sevenGonTriangles : Finset (Finset (Fin 7)) :=
  univ.filter fun t => t.card = 3 ∧ (univ.filter fun k : Fin 7 => {k, k + 1} ⊆ t).card = 1

/-- There are twenty-one such triangles. -/
theorem card_sevenGonTriangles : sevenGonTriangles.card = 21 := by
  decide +kernel

/-- Two of the triangles share a vertex, or their vertices interleave along the `7`-gon. -/
theorem sevenGon_share_or_interleave :
    ∀ t ∈ sevenGonTriangles, ∀ t' ∈ sevenGonTriangles, (∃ v ∈ t, v ∈ t') ∨
      ∃ a ∈ t, ∃ c ∈ t, ∃ b ∈ t', ∃ d ∈ t',
        (a < b ∧ b < c ∧ c < d) ∨ (b < a ∧ a < d ∧ d < c) := by
  decide +kernel

/-- The convex hull of a triangle of the `7`-gon. -/
def sevenGonHull (t : Finset (Fin 7)) : Set PlanarPoint :=
  planarHull (t.image heptagonVertex)

theorem segment_subset_sevenGonHull {t : Finset (Fin 7)} {a c : Fin 7} (ha : a ∈ t)
    (hc : c ∈ t) : segment ℝ (heptagonVertex a) (heptagonVertex c) ⊆ sevenGonHull t :=
  segment_subset_convexHull (mem_coe.2 (mem_image_of_mem _ ha))
    (mem_coe.2 (mem_image_of_mem _ hc))

/-- Two segments between vertices of the `7`-gon with interleaving endpoints `a < b < c < d`
meet. -/
theorem segment_inter_nonempty_heptagon {a b c d : Fin 7} (hab : a < b) (hbc : b < c)
    (hcd : c < d) :
    (segment ℝ (heptagonVertex a) (heptagonVertex c) ∩
      segment ℝ (heptagonVertex b) (heptagonVertex d)).Nonempty :=
  segment_inter_nonempty_of_cross (orient_heptagonVertex_pos hab hbc)
    (orient_heptagonVertex_pos (hab.trans hbc) hcd)
    (orient_heptagonVertex_pos hab (hbc.trans hcd)) (orient_heptagonVertex_pos hbc hcd)

/-- **The seven-gon example before Conjecture 4.1** of arXiv:1608.04279: the `21` triangles on
the vertices of a regular `7`-gon that contain precisely one edge of the `7`-gon have pairwise
distinct convex hulls, and any two of them intersect. -/
theorem sevenGon_example :
    sevenGonTriangles.card = 21 ∧ (univ.image heptagonVertex).card = 7 ∧
      Set.InjOn sevenGonHull sevenGonTriangles ∧
      ∀ t ∈ sevenGonTriangles, ∀ t' ∈ sevenGonTriangles,
        (sevenGonHull t ∩ sevenGonHull t').Nonempty := by
  refine ⟨card_sevenGonTriangles, by rw [card_image_of_injective _ heptagonVertex_injective]; rfl,
    ?_, ?_⟩
  · intro t _ t' _ h
    have hsub : ∀ {s s' : Finset (Fin 7)}, sevenGonHull s = sevenGonHull s' → s ⊆ s' := by
      intro s s' h v hv
      have hmem : heptagonVertex v ∈ sevenGonHull s' :=
        h ▸ subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ hv))
      have := mem_of_mem_convexHull_circle (x := heptagonVertex v)
        (T := s'.image heptagonVertex) (norm_circlePt _)
        (fun y hy => by
          obtain ⟨w, -, rfl⟩ := mem_image.mp hy
          exact norm_circlePt _) hmem
      obtain ⟨w, hw, hwv⟩ := mem_image.mp this
      exact heptagonVertex_injective hwv ▸ hw
    exact Subset.antisymm (hsub h) (hsub h.symm)
  · intro t ht t' ht'
    rcases sevenGon_share_or_interleave t ht t' ht' with ⟨v, hv, hv'⟩ |
      ⟨a, ha, c, hc, b, hb, d, hd, ⟨hab, hbc, hcd⟩ | ⟨hba, had, hdc⟩⟩
    · exact ⟨heptagonVertex v, subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ hv)),
        subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ hv'))⟩
    · obtain ⟨x, hx, hx'⟩ := segment_inter_nonempty_heptagon hab hbc hcd
      exact ⟨x, segment_subset_sevenGonHull ha hc hx, segment_subset_sevenGonHull hb hd hx'⟩
    · obtain ⟨x, hx, hx'⟩ := segment_inter_nonempty_heptagon hba had hdc
      exact ⟨x, segment_subset_sevenGonHull ha hc hx', segment_subset_sevenGonHull hb hd hx⟩

/-- The naive conjecture of Section 4 of arXiv:1608.04279: if `m` distinct convex hulls of
subsets of a set `V` of `n` points in the plane intersect pairwise, then `m ≤ n`. -/
def NaiveConjecture : Prop :=
  ∀ (m : ℕ) (V : Finset PlanarPoint) (S : Fin m → Finset PlanarPoint), (∀ i, S i ⊆ V) →
    Function.Injective (fun i => planarHull (S i)) →
    (∀ i j, (planarHull (S i) ∩ planarHull (S j)).Nonempty) → m ≤ V.card

/-- **The naive conjecture fails** (Section 4 of arXiv:1608.04279), by the seven-gon example:
`21` triangles on the `7` vertices of a regular `7`-gon intersect pairwise. -/
theorem not_naiveConjecture : ¬ NaiveConjecture := by
  intro h
  obtain ⟨h21, h7, hinj, hmeet⟩ := sevenGon_example
  let e : Fin 21 ≃ sevenGonTriangles := (sevenGonTriangles.equivFinOfCardEq h21).symm
  have := h 21 (univ.image heptagonVertex) (fun i => (e i).1.image heptagonVertex)
    (fun i => image_subset_image (subset_univ _))
    (fun i j hij => by
      have := hinj (e i).2 (e j).2 hij
      exact e.injective (Subtype.ext this))
    (fun i j => hmeet _ (e i).2 _ (e j).2)
  rw [h7] at this
  omega

end ReayThrackles
