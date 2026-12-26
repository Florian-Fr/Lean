module

public import TopComb.PlanarColoredTverberg.Cases

@[expose] public section

/-!
# The exchange lemma for rainbow triangles around a disk

Two or three rainbow triples in the plane touch the unit disk from outside in points `u i` such that
the origin is a positive combination of the `u i`. Then the points can be redistributed to rainbow
triples such that all convex hulls have distance at most one from the origin, and one of them has
distance less than one (`improves_three`, `improves_two`).

For three triples, a permutation of the colors and of the triples leads to one of the cases of
`TopComb.PlanarColoredTverberg.Cases`. An odd permutation of the triples changes the sign of the
tangent directions.
-/

namespace TopComb.PlanarColoredTverberg

open scoped InnerProductSpace

/-! ### Permutations of the colors and of the triples -/

theorem Improves.of_perm {m : ℕ} {p : Fin 3 → Fin m → Plane} (κ : Equiv.Perm (Fin 3))
    (ι : Equiv.Perm (Fin m)) (h : Improves fun c i => p (κ c) (ι i)) : Improves p := by
  obtain ⟨π, h1, i, h2⟩ := h
  refine ⟨fun c => (π (κ.symm c)).trans ι, fun j => ?_, i, ?_⟩
  · rintro ⟨w, hw, h⟩
    exact h1 j ⟨w, hw, fun c => by simpa using h (κ c)⟩
  · rintro ⟨w, hw, h⟩
    exact h2 ⟨w, hw, fun c => by simpa using h (κ c)⟩

/-- The rotation of the plane by a right angle. -/
def rot (v : Plane) : Plane := !₂[-v 1, v 0]

/-- The determinant of two vectors of the plane. -/
def det (v w : Plane) : ℝ := v 0 * w 1 - v 1 * w 0

theorem inner_rot (v w : Plane) : ⟪rot v, w⟫_ℝ = det v w := by
  simp [inner_eq, rot, det]; ring

/-- A vector is determined by its inner products with a nonzero vector and its rotation. -/
theorem eq_smul_rot {u v : Plane} (hu : ‖u‖ = 1) (h : ⟪v, u⟫_ℝ = 0) :
    v = ⟪v, rot u⟫_ℝ • rot u := by
  have h1 : u 0 * u 0 + u 1 * u 1 = 1 := by
    rw [← inner_eq, real_inner_self_eq_norm_sq, hu, one_pow]
  rw [inner_eq] at h
  ext i
  fin_cases i <;> simp [inner_eq, rot]
  · linear_combination (-(v 0)) * h1 + u 0 * h
  · linear_combination (-(v 1)) * h1 + u 1 * h

/-- The type of a triple that touches the unit disk in the point `u`. -/
theorem exists_type {u τ : Plane} {q : Fin 3 → Plane} (hu : ‖u‖ = 1) (hτ0 : τ ≠ 0)
    (hτ : ∀ v, ⟪v, u⟫_ℝ = 0 → ∃ r : ℝ, v = r • τ) (hq : ∀ c, 1 ≤ ⟪q c, u⟫_ℝ) {w : Fin 3 → ℝ}
    (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1) (hwq : ∑ c, w c • q c = u) :
    ∃ k : Fin 3 × Fin 3, ∃ t s : ℝ, 0 ≤ t ∧ 0 ≤ s ∧ (k.1 = k.2 ∨ (0 < t ∧ 0 < s)) ∧
      q k.1 = u + t • τ ∧ q k.2 = u - s • τ := by
  have h1 : ∑ c, w c * (⟪q c, u⟫_ℝ - 1) = 0 := by
    have h := congrArg (fun v => ⟪v, u⟫_ℝ) hwq
    simp only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at h
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1, h]
    norm_num
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
    mul_nonneg (hw c) (sub_nonneg.2 (hq c))).1 h1
  have h3 : ∀ c, ∃ r : ℝ, w c ≠ 0 → q c = u + r • τ := by
    intro c
    by_cases hc : w c = 0
    · exact ⟨0, fun h => (h hc).elim⟩
    · obtain ⟨r, hr⟩ := hτ (q c - u) (by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow]
        exact (mul_eq_zero.1 (h2 c (Finset.mem_univ c))).resolve_left hc)
      exact ⟨r, fun _ => by rw [← hr]; abel⟩
  choose r hr using h3
  have h4 : ∑ c, w c * r c = 0 := by
    have h : (∑ c, w c * r c) • τ = 0 := by
      have h5 : ∀ c, w c • q c = w c • u + (w c * r c) • τ := by
        intro c
        by_cases hc : w c = 0
        · simp [hc]
        · rw [hr c hc, smul_add, smul_smul]
      simp only [h5, Finset.sum_add_distrib, ← Finset.sum_smul, hw1, one_smul] at hwq
      simpa using hwq
    exact (smul_eq_zero.1 h).resolve_right hτ0
  by_cases h5 : ∃ c, w c ≠ 0 ∧ r c = 0
  · obtain ⟨c, hc, h6⟩ := h5
    exact ⟨(c, c), 0, 0, le_rfl, le_rfl, .inl rfl, by simp [hr c hc, h6], by simp [hr c hc, h6]⟩
  push Not at h5
  obtain ⟨c₀, hc₀⟩ : ∃ c, w c ≠ 0 := by
    by_contra! h
    simp [h] at hw1
  have h6 : ∃ c ∈ Finset.univ, w c * r c ≠ 0 := ⟨c₀, Finset.mem_univ _, mul_ne_zero hc₀ (h5 _ hc₀)⟩
  obtain ⟨c, -, hc⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ h4 h6
  obtain ⟨c', -, hc'⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (s := Finset.univ)
    (fun c => -(w c * r c)) (by simp [h4]) (by simpa using h6)
  have hwc : w c ≠ 0 := by rintro h; simp [h] at hc
  have hwc' : w c' ≠ 0 := by rintro h; simp [h] at hc'
  have h7 : 0 < r c := pos_of_mul_pos_right hc (hw c)
  have h8 : 0 < -r c' := pos_of_mul_pos_right (a := w c') (by linarith) (hw c')
  exact ⟨(c, c'), r c, -r c', h7.le, h8.le, .inr ⟨h7, h8⟩, hr c hwc, by simp [hr c' hwc']⟩

/-! ### Three triples -/

/-- Three unit vectors with a positive relation. -/
structure Tri (u : Fin 3 → Plane) (l : Fin 3 → ℝ) : Prop where
  norm_u : ∀ i, ‖u i‖ = 1
  l_pos : ∀ i, 0 < l i
  sum_eq : l 0 • u 0 + l 1 • u 1 + l 2 • u 2 = 0
  det_ne : det (l 0 • u 0) (l 1 • u 1) ≠ 0

section Tri

variable {u : Fin 3 → Plane} {l : Fin 3 → ℝ}

theorem det_self (v : Plane) : det v v = 0 := by simp [det, mul_comm]

theorem det_swap (v w : Plane) : det w v = -det v w := by simp [det]; ring

theorem Tri.det_one_two (T : Tri u l) :
    det (l 1 • u 1) (l 2 • u 2) = det (l 0 • u 0) (l 1 • u 1) := by
  rw [eq_neg_of_add_eq_zero_right T.sum_eq]
  simp [det]
  ring

theorem Tri.det_two_zero (T : Tri u l) :
    det (l 2 • u 2) (l 0 • u 0) = det (l 0 • u 0) (l 1 • u 1) := by
  rw [eq_neg_of_add_eq_zero_right T.sum_eq]
  simp [det]
  ring

/-- The coordinates given by three unit vectors with a positive relation. -/
noncomputable def Tri.frame (T : Tri u l) : Frame 3 g3 e3 where
  u := u
  τ i := (det (l 0 • u 0) (l 1 • u 1))⁻¹ • rot (l i • u i)
  x := (innerSL ℝ (l 0 • u 0)).toLinearMap
  y := (innerSL ℝ (l 1 • u 1)).toLinearMap
  l := l
  norm_u := T.norm_u
  l_pos := T.l_pos
  inner_u i v := by
    have h := congrArg (fun w => ⟪w, v⟫_ℝ) T.sum_eq
    simp only [inner_add_left, inner_zero_left] at h
    simp only [real_inner_smul_left] at h
    simp only [real_inner_comm v] at h
    fin_cases i <;> simp [g3, real_inner_comm v]
    linarith
  x_τ i := by
    have h : det (l 0 • u 0) (l 1 • u 1) ≠ 0 := T.det_ne
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    rw [real_inner_comm, real_inner_smul_left, inner_rot, inv_mul_eq_iff_eq_mul₀ h]
    fin_cases i <;> simp only [e3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    · rw [det_self]; ring
    · rw [det_swap]; ring
    · rw [T.det_two_zero]; ring
  y_τ i := by
    have h : det (l 0 • u 0) (l 1 • u 1) ≠ 0 := T.det_ne
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    rw [real_inner_comm, real_inner_smul_left, inner_rot, inv_mul_eq_iff_eq_mul₀ h]
    fin_cases i <;> simp only [e3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    · ring
    · rw [det_self]; ring
    · rw [det_swap, T.det_one_two]; ring
  inner_τ i := by
    rw [real_inner_smul_left, inner_rot]
    simp only [det, PiLp.smul_apply, smul_eq_mul]
    ring
  span w := by
    have h : det (l 0 • u 0) (l 1 • u 1) ≠ 0 := T.det_ne
    refine ⟨det w (l 1 • u 1) / det (l 0 • u 0) (l 1 • u 1),
      det (l 0 • u 0) w / det (l 0 • u 0) (l 1 • u 1), fun v => ?_⟩
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    field_simp
    simp only [inner_eq, det]
    ring

/-- The permutations of three elements, with `true` for the even ones. -/
def perms : List (Bool × Equiv.Perm (Fin 3)) :=
  [(true, ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩),
    (true, ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩),
    (true, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩),
    (false, ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩),
    (false, ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩),
    (false, ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩)]

theorem Tri.perm (T : Tri u l) {ι : Bool × Equiv.Perm (Fin 3)} (hι : ι ∈ perms) :
    ∃ T' : Tri (fun i => u (ι.2 i)) (fun i => l (ι.2 i)),
      ∀ i, T'.frame.τ i = (if ι.1 then (1 : ℝ) else -1) • T.frame.τ (ι.2 i) := by
  have h : l (ι.2 0) • u (ι.2 0) + l (ι.2 1) • u (ι.2 1) + l (ι.2 2) • u (ι.2 2) = 0 ∧
      det (l (ι.2 0) • u (ι.2 0)) (l (ι.2 1) • u (ι.2 1)) =
        (if ι.1 then (1 : ℝ) else -1) * det (l 0 • u 0) (l 1 • u 1) := by
    have h1 := T.sum_eq
    have h2 := T.det_one_two
    have h3 := T.det_two_zero
    simp only [perms, List.mem_cons, List.not_mem_nil, or_false] at hι
    rcases hι with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by first | (rw [← h1]; simp; done) | (rw [← h1]; simp; abel), ?_⟩ <;> simp
    · exact h2
    · exact h3
    · rw [det_swap, h3]
    · rw [det_swap]
    · rw [det_swap, h2]
  have hs : (if ι.1 then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  refine ⟨⟨fun i => T.norm_u _, fun i => T.l_pos _, h.1, ?_⟩, fun i => ?_⟩
  · rw [h.2]
    exact mul_ne_zero hs T.det_ne
  · simp only [Tri.frame]
    rw [h.2, smul_smul, mul_inv]
    congr 2
    split_ifs <;> norm_num

/-- The kinds of triples in the lemmas of `TopComb.PlanarColoredTverberg.Cases`. -/
def kinds : List (Fin 3 → Fin 3 × Fin 3) :=
  [![(0, 0), (1, 1), (2, 2)], ![(0, 0), (1, 1), (1, 2)], ![(0, 0), (1, 1), (2, 1)],
    ![(0, 0), (0, 0), (1, 2)], ![(0, 0), (1, 2), (1, 2)], ![(0, 0), (1, 2), (2, 1)],
    ![(0, 0), (1, 2), (0, 2)], ![(0, 0), (1, 2), (2, 0)], ![(0, 0), (2, 1), (0, 2)],
    ![(0, 0), (2, 1), (2, 0)], ![(0, 0), (0, 2), (0, 1)], ![(0, 0), (0, 2), (1, 0)],
    ![(0, 0), (2, 0), (0, 1)], ![(0, 0), (2, 0), (1, 0)], ![(1, 2), (1, 2), (0, 2)],
    ![(1, 2), (2, 1), (0, 2)], ![(2, 1), (1, 2), (0, 2)], ![(2, 1), (2, 1), (0, 2)],
    ![(1, 2), (2, 0), (0, 1)], ![(2, 1), (0, 2), (1, 0)], ![(1, 2), (0, 2), (1, 0)],
    ![(1, 2), (2, 0), (1, 0)]]

/-- The exchange of the two sides of a tangent, for `false`. -/
def side : Bool → Fin 3 × Fin 3 → Fin 3 × Fin 3
  | true, k => k
  | false, k => k.swap

/-- A number for a pair of colors. -/
def code (x : Fin 3 × Fin 3) : ℕ := 3 * x.1.val + x.2.val

theorem code_injective : Function.Injective code := by decide

/-- A test for all elements of `Fin 3`. -/
def allFin (f : Fin 3 → Bool) : Bool := f 0 && (f 1 && f 2)

theorem allFin_iff {f : Fin 3 → Bool} : allFin f = true ↔ ∀ i, f i = true := by
  simp [allFin, Fin.forall_fin_succ]

/-- Either a color is free in all three triples, or permutations of the colors and of the triples
lead to one of the `kinds`. -/
def reducible (k : Fin 3 → Fin 3 × Fin 3) : Bool :=
  (!allFin fun c => !allFin fun i => !(c.val == (k i).1.val) && !(c.val == (k i).2.val)) ||
  kinds.any fun k' => perms.any fun κ => perms.any fun ι => allFin fun i =>
    code (side ι.1 (k (ι.2 i))) == code (κ.2 (k' i).1, κ.2 (k' i).2)

/-- The pairs of colors. -/
def pairs : List (Fin 3 × Fin 3) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

theorem mem_pairs : ∀ x, x ∈ pairs := by decide

theorem reducible_pairs :
    (pairs.all fun a => pairs.all fun b => pairs.all fun c => reducible ![a, b, c]) = true := by
  decide +kernel

theorem exists_kind (k : Fin 3 → Fin 3 × Fin 3) :
    (∃ c, ∀ i, c ≠ (k i).1 ∧ c ≠ (k i).2) ∨
      ∃ k' ∈ kinds, ∃ κ ∈ perms, ∃ ι ∈ perms, ∀ i,
        side ι.1 (k (ι.2 i)) = (κ.2 (k' i).1, κ.2 (k' i).2) := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 reducible_pairs (k 0)
    (mem_pairs _)) (k 1) (mem_pairs _)) (k 2) (mem_pairs _)
  have hk : ![k 0, k 1, k 2] = k := by ext i <;> fin_cases i <;> rfl
  rw [hk, reducible, Bool.or_eq_true] at h
  refine h.imp (fun h => ?_) fun h => ?_
  · by_contra! h1
    rw [Bool.not_eq_true', ← Bool.not_eq_true, allFin_iff] at h
    refine h fun c => ?_
    rw [Bool.not_eq_true', ← Bool.not_eq_true, allFin_iff]
    intro h2
    obtain ⟨i, hi⟩ := h1 c
    have h3 := h2 i
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, Fin.val_inj] at h3
    exact h3.2 (hi h3.1)
  · simp only [List.any_eq_true, allFin_iff, beq_iff_eq] at h
    obtain ⟨k', h1, κ, h2, ι, h3, h4⟩ := h
    exact ⟨k', h1, κ, h2, ι, h3, fun i => code_injective (h4 i)⟩

theorem improves_of_mem_kinds {F : Frame 3 g3 e3} {p : Fin 3 → Fin 3 → Plane}
    {k : Fin 3 → Fin 3 × Fin 3} (H : Setup F p k) (hk : k ∈ kinds) : Improves p := by
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [case_ppp H, case_pp_plus H, case_pp_minus H, case_pp_same H, case_p_same_plus H,
    case_p_same_minus H, case_p_diff_one H, case_p_diff_two H, case_p_diff_three H,
    case_p_diff_four H, case_p_none_one H, case_p_none_two H, case_p_none_three H,
    case_p_none_four H, case_two_plus_plus H, case_two_plus_minus H, case_two_minus_plus H,
    case_two_minus_minus H, case_none_one H, case_none_two H, case_none_three H,
    case_none_four H]

/-- **The exchange lemma for three triples.** Three rainbow triples touch the unit disk from outside
in points `u i` that have a positive relation and span the plane. Then the nine points can be
redistributed. -/
theorem improves_three (T : Tri u l) {p : Fin 3 → Fin 3 → Plane}
    (hp : ∀ i c, 1 ≤ ⟪p c i, u i⟫_ℝ)
    (hu : ∀ i, ∃ w : Fin 3 → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ ∑ c, w c • p c i = u i) :
    Improves p := by
  by_contra hI
  have hτ : ∀ i, T.frame.τ i ≠ 0 := by
    intro i h
    have h1 := T.frame.x_τ i
    have h2 := T.frame.y_τ i
    rw [h, map_zero] at h1 h2
    fin_cases i <;> simp [e3] at h1 h2
  have hspan : ∀ i v, ⟪v, u i⟫_ℝ = 0 → ∃ r : ℝ, v = r • T.frame.τ i := by
    intro i v hv
    have hl := (T.l_pos i).ne'
    refine ⟨⟪v, rot (u i)⟫_ℝ * (l i)⁻¹ * det (l 0 • u 0) (l 1 • u 1), ?_⟩
    have h1 : rot (l i • u i) = l i • rot (u i) := by
      ext j; fin_cases j <;> simp [rot]
    simp only [Tri.frame]
    rw [h1, smul_smul, smul_smul]
    nth_rw 1 [eq_smul_rot (T.norm_u i) hv]
    congr 1
    have := T.det_ne
    field_simp
  have hk : ∀ i, ∃ k, IsType T.frame p i k := by
    intro i
    obtain ⟨w, h1, h2, h3⟩ := hu i
    obtain ⟨k, h⟩ := exists_type (T.norm_u i) (hτ i) (hspan i) (hp i) h1 h2 h3
    exact ⟨k, h, hp i⟩
  choose k hk using hk
  have H := setup_of_not_improves hk hI
  rcases exists_kind k with ⟨c, hc⟩ | ⟨k', h1, κ, h2, ι, h3, h4⟩
  · obtain ⟨a, b, -, h⟩ := H.free c 0 (hc 0).1 (hc 0).2
    linarith [pos0 (h 0 (hc 0).1 (hc 0).2), pos1 (h 1 (hc 1).1 (hc 1).2),
      pos2 (h 2 (hc 2).1 (hc 2).2)]
  · obtain ⟨T', hT'⟩ := T.perm h3
    refine hI (.of_perm κ.2 ι.2 (improves_of_mem_kinds (F := T'.frame) (k := k')
      (setup_of_not_improves (fun i => ⟨?_, fun c => hp _ _⟩) fun h => hI (.of_perm _ _ h)) h1))
    obtain ⟨⟨t, s, ht, hs, hts, h5, h6⟩, -⟩ := hk (ι.2 i)
    have h7 := h4 i
    rcases hb : ι.1 with _ | _
    · simp only [hb, side, Prod.ext_iff, Prod.fst_swap, Prod.snd_swap] at h7
      refine ⟨s, t, hs, ht, ?_, ?_, ?_⟩
      · refine hts.imp (fun h => κ.2.injective ?_) And.symm
        rw [← h7.1, ← h7.2, h]
      · simp only [hT', hb]
        rw [← h7.1, h6]
        simp [Tri.frame, sub_eq_add_neg]
      · simp only [hT', hb]
        rw [← h7.2, h5]
        simp [Tri.frame]
    · simp only [hb, side, Prod.ext_iff] at h7
      refine ⟨t, s, ht, hs, ?_, ?_, ?_⟩
      · refine hts.imp (fun h => κ.2.injective ?_) id
        rw [← h7.1, ← h7.2, h]
      · simp only [hT', hb]
        rw [← h7.1, h5]
        simp [Tri.frame]
      · simp only [hT', hb]
        rw [← h7.2, h6]
        simp [Tri.frame]

end Tri

/-! ### Two triples -/

/-- Signs of determinants. -/
local macro "det" : tactic => `(tactic| first | linarith | nlinarith)

/-- Coordinates of the inner products with two opposite points of contact. -/
def g2 : Fin 2 → ℝ × ℝ := ![(0, 1), (0, -1)]

/-- Coordinates of the tangent directions at two opposite points of contact. -/
def e2 : Fin 2 → ℝ × ℝ := ![(1, 0), (-1, 0)]

/-- The coordinates given by a unit vector `u` and its rotation, for the points of contact `u` and
`-u`. -/
noncomputable def frameTwo {u : Plane} (hu : ‖u‖ = 1) : Frame 2 g2 e2 where
  u := ![u, -u]
  τ := ![rot u, -rot u]
  x := (innerSL ℝ (rot u)).toLinearMap
  y := (innerSL ℝ u).toLinearMap
  l _ := 1
  norm_u i := by fin_cases i <;> simp [hu]
  l_pos _ := one_pos
  inner_u i v := by fin_cases i <;> simp [g2, real_inner_comm v]
  x_τ i := by
    have h : ⟪rot u, rot u⟫_ℝ = 1 := by
      rw [inner_eq]
      have h1 := real_inner_self_eq_norm_sq u
      rw [hu, inner_eq] at h1
      simp [rot]; linarith
    fin_cases i <;> simp [e2, -inner_self_eq_norm_sq_to_K, h]
  y_τ i := by
    have h : ⟪u, rot u⟫_ℝ = 0 := by simp [inner_eq, rot]; ring
    fin_cases i <;> simp [e2, h]
  inner_τ i := by
    have h : ⟪rot u, u⟫_ℝ = 0 := by simp [inner_eq, rot]; ring
    fin_cases i <;> simp [h]
  span w := by
    refine ⟨⟪rot u, w⟫_ℝ, ⟪u, w⟫_ℝ, fun v => ?_⟩
    have h1 := real_inner_self_eq_norm_sq u
    rw [hu, inner_eq] at h1
    simp [inner_eq, rot]
    linear_combination (-(v 0 * w 0) - v 1 * w 1) * h1

section Two

variable {F : Frame 2 g2 e2} {p : Fin 3 → Fin 2 → Plane}

theorem Improves.mk2 (s t : Fin 2 → Fin 2)
    (hs : Function.Injective s) (ht : Function.Injective t)
    (h₀ : Meets (tri p 0 (s 0) (t 0))) (h₁ : Meets (tri p 1 (s 1) (t 1)))
    (r : Fin 2) (h : Strict (tri p r (s r) (t r))) : Improves p :=
  .mk s t hs ht (by intro r; fin_cases r <;> assumption) ⟨r, h⟩

/-- A point on the far side of a tangent lies on the near side of the opposite tangent. -/
theorem Setup.lt_two {k : Fin 2 → Fin 3 × Fin 3} (H : Setup F p k) (c : Fin 3) {i j : Fin 2}
    (hij : i ≠ j) : ⟪p c i, F.u j⟫_ℝ < 1 := by
  have h1 := (H.type i).2 c
  have h2 := F.inner_u i (p c i)
  have h3 := F.inner_u j (p c i)
  have h4 : F.l j * ⟪p c i, F.u j⟫_ℝ = -(F.l i * ⟪p c i, F.u i⟫_ℝ) := by
    rw [h2, h3]
    fin_cases i <;> fin_cases j <;> simp [g2] at hij ⊢
  by_contra! h5
  nlinarith [mul_pos (F.l_pos i) (zero_lt_one.trans_le h1),
    mul_pos (F.l_pos j) (zero_lt_one.trans_le h5)]

/-- One of the two points of contact is a point. -/
theorem two_case_point (H : Setup F p ![(0, 0), (1, 2)]) : Improves p := by
  obtain ⟨b1x, b1y, b1, hb1⟩ := H.free 1 0 (by decide) (by decide)
  obtain ⟨c1x, c1y, c1, hc1⟩ := H.free 2 0 (by decide) (by decide)
  obtain ⟨a2x, a2y, a2, ha2⟩ := H.free 0 1 (by decide) (by decide)
  have b10 : 0 < b1y := by simpa [g2] using hb1 0 (by decide) (by decide)
  have c10 : 0 < c1y := by simpa [g2] using hc1 0 (by decide) (by decide)
  have a21 : a2y < 0 := by simpa [g2] using ha2 1 (by decide) (by decide)
  have b2 : F.Dir (p 1 1) (-1) 0 := by simpa [e2] using (H.type 1).plus
  have c2 : F.Dir (p 2 1) 1 0 := by simpa [e2] using (H.type 1).minus
  rcases le_or_gt 0 (a2x * c1y - a2y * c1x) with h | h
  · refine .mk2 ![0, 1] ![1, 0] (by decide) (by decide) ((H.type 0).meets rfl rfl)
      (F.meets_neg a2.dir b2 c1.dir ?_ ?_ ?_ ?_)
      0 ((H.type 0).strict rfl rfl 2 (H.lt_two 2 (by decide)))
    all_goals det
  rcases le_or_gt 0 (b1x * a2y - b1y * a2x) with h' | h'
  · refine .mk2 ![1, 0] ![0, 1] (by decide) (by decide) ((H.type 0).meets rfl rfl)
      (F.meets_neg a2.dir b1.dir c2 ?_ ?_ ?_ ?_)
      0 ((H.type 0).strict rfl rfl 1 (H.lt_two 1 (by decide)))
    all_goals det
  have e : 0 < b1x * c1y - b1y * c1x := by
    by_contra! e
    nlinarith [mul_nonneg_of_nonpos_of_nonpos e a21.le, mul_pos b10 (neg_pos.2 h),
      mul_pos c10 (neg_pos.2 h')]
  refine .mk2 ![1, 0] ![1, 0] (by decide) (by decide) ((H.type 0).meets rfl rfl)
    (F.meets_pos a2.dir b1.dir c1.dir ?_ ?_ ?_ ?_)
    0 ((H.type 0).strict rfl rfl 1 (H.lt_two 1 (by decide)))
  all_goals det

/-- Two points of the same color on the two tangents, on the same side. -/
theorem two_case_parallel (H : Setup F p ![(1, 2), (0, 2)]) : Improves p := by
  obtain ⟨a1x, a1y, a1, ha1⟩ := H.free 0 0 (by decide) (by decide)
  obtain ⟨b2x, b2y, b2, hb2⟩ := H.free 1 1 (by decide) (by decide)
  have a10 : 0 < a1y := by simpa [g2] using ha1 0 (by decide) (by decide)
  have b21 : b2y < 0 := by simpa [g2] using hb2 1 (by decide) (by decide)
  have c1 : F.Dir (p 2 0) (-1) 0 := by simpa [e2] using (H.type 0).minus
  have c2 : F.Dir (p 2 1) 1 0 := by simpa [e2] using (H.type 1).minus
  rcases le_or_gt 0 (b2x * a1y - b2y * a1x) with h | h
  · refine .mk2 ![1, 0] ![0, 1] (by decide) (by decide)
      (F.meets_neg a1.dir b2.dir c1 ?_ ?_ ?_ ?_) ((H.type 1).meets rfl rfl)
      1 ((H.type 1).strict rfl rfl 1 (H.lt_two 1 (by decide)))
    all_goals det
  · refine .mk2 ![1, 0] ![1, 0] (by decide) (by decide)
      (F.meets_pos a1.dir b2.dir c2 ?_ ?_ ?_ ?_) ((H.type 0).meets rfl rfl)
      1 ((H.type 0).strict rfl rfl 0 (H.lt_two 0 (by decide)))
    all_goals det

/-- The mirror image of `two_case_parallel`. -/
theorem two_case_parallel' (H : Setup F p ![(2, 1), (2, 0)]) : Improves p := by
  obtain ⟨a1x, a1y, a1, ha1⟩ := H.free 0 0 (by decide) (by decide)
  obtain ⟨b2x, b2y, b2, hb2⟩ := H.free 1 1 (by decide) (by decide)
  have a10 : 0 < a1y := by simpa [g2] using ha1 0 (by decide) (by decide)
  have b21 : b2y < 0 := by simpa [g2] using hb2 1 (by decide) (by decide)
  have c1 : F.Dir (p 2 0) 1 0 := by simpa [e2] using (H.type 0).plus
  have c2 : F.Dir (p 2 1) (-1) 0 := by simpa [e2] using (H.type 1).plus
  rcases le_or_gt 0 (a1x * b2y - a1y * b2x) with h | h
  · refine .mk2 ![1, 0] ![0, 1] (by decide) (by decide)
      (F.meets_pos a1.dir b2.dir c1 ?_ ?_ ?_ ?_) ((H.type 1).meets rfl rfl)
      1 ((H.type 1).strict rfl rfl 1 (H.lt_two 1 (by decide)))
    all_goals det
  · refine .mk2 ![1, 0] ![1, 0] (by decide) (by decide)
      (F.meets_neg a1.dir b2.dir c2 ?_ ?_ ?_ ?_) ((H.type 0).meets rfl rfl)
      1 ((H.type 0).strict rfl rfl 0 (H.lt_two 0 (by decide)))
    all_goals det

/-- Two points of the same color on the two tangents, on opposite sides. -/
theorem two_case_opposite (H : Setup F p ![(1, 2), (2, 0)]) : Improves p := by
  obtain ⟨a1x, a1y, a1, ha1⟩ := H.free 0 0 (by decide) (by decide)
  obtain ⟨b2x, b2y, b2, hb2⟩ := H.free 1 1 (by decide) (by decide)
  have b1 : F.Dir (p 1 0) 1 0 := by simpa [e2] using (H.type 0).plus
  have c1 : F.Dir (p 2 0) (-1) 0 := by simpa [e2] using (H.type 0).minus
  have a2 : F.Dir (p 0 1) 1 0 := by simpa [e2] using (H.type 1).minus
  have c2 : F.Dir (p 2 1) (-1) 0 := by simpa [e2] using (H.type 1).plus
  exact .mk2 ![0, 1] ![1, 0] (by decide) (by decide)
    (F.meets_of_relation (α := 0) (β := 1) (γ := 1) a1.dir b1 c2 le_rfl zero_le_one zero_le_one
      (by norm_num) (by ring) (by ring))
    (F.meets_of_relation (α := 1) (β := 0) (γ := 1) a2 b2.dir c1 zero_le_one le_rfl zero_le_one
      (by norm_num) (by ring) (by ring))
    0 ((H.type 0).strict_of_dir (c := 1) (c' := 2) rfl (by simpa [e2, tri] using c2)
      (H.lt_two 2 (by decide)))

/-- Either a color is free in both triples, or permutations of the colors and of the triples lead
to one of the four cases above. -/
theorem exists_kind_two : ∀ k₀ k₁ : Fin 3 × Fin 3, (∃ c, (c ≠ k₀.1 ∧ c ≠ k₀.2) ∧
    c ≠ k₁.1 ∧ c ≠ k₁.2) ∨ ∃ κ ∈ perms, ∃ b : Bool, ∃ k ∈
      [((0, 0), (1, 2)), ((1, 2), (0, 2)), ((2, 1), (2, 0)), (((1, 2), (2, 0)) :
        (Fin 3 × Fin 3) × (Fin 3 × Fin 3))],
      (if b then k₀ else k₁) = (κ.2 k.1.1, κ.2 k.1.2) ∧
        (if b then k₁ else k₀) = (κ.2 k.2.1, κ.2 k.2.2) := by
  decide +kernel

/-- **The exchange lemma for two triples.** Two rainbow triples touch the unit disk from outside in
opposite points. Then the six points can be redistributed. -/
theorem improves_two {u : Fin 2 → Plane} (hu1 : ‖u 0‖ = 1) (hu2 : u 1 = -u 0)
    {p : Fin 3 → Fin 2 → Plane} (hp : ∀ i c, 1 ≤ ⟪p c i, u i⟫_ℝ)
    (hu : ∀ i, ∃ w : Fin 3 → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ ∑ c, w c • p c i = u i) :
    Improves p := by
  by_contra hI
  -- the types of the two triples, for both choices of the first triple
  have hk : ∀ i, ∃ k : Fin 3 × Fin 3, ∃ t s : ℝ, 0 ≤ t ∧ 0 ≤ s ∧ (k.1 = k.2 ∨ (0 < t ∧ 0 < s)) ∧
      p k.1 i = u i + t • rot (u i) ∧ p k.2 i = u i - s • rot (u i) := by
    intro i
    have hi : ‖u i‖ = 1 := by fin_cases i <;> simp [hu1, hu2]
    obtain ⟨w, h1, h2, h3⟩ := hu i
    refine exists_type hi (fun h => ?_) (fun v hv => ⟨_, eq_smul_rot hi hv⟩) (hp i) h1 h2 h3
    have h4 := congrArg (fun v : Plane => v 0) h
    have h5 := congrArg (fun v : Plane => v 1) h
    have h6 := real_inner_self_eq_norm_sq (u i)
    rw [hi, inner_eq] at h6
    simp [rot] at h4 h5
    simp [h4, h5] at h6
  choose k hk using hk
  have key : ∀ (ι : Equiv.Perm (Fin 2)) (κ : Equiv.Perm (Fin 3)) (k' : Fin 2 → Fin 3 × Fin 3),
      (∀ i, k (ι i) = (κ (k' i).1, κ (k' i).2)) →
      ∃ F : Frame 2 g2 e2, Setup F (fun c i => p (κ c) (ι i)) k' := by
    intro ι κ k' h
    have hi : ‖u (ι 0)‖ = 1 := by
      generalize ι 0 = i
      fin_cases i <;> simp [hu1, hu2]
    have h1 : u (ι 1) = -u (ι 0) := by
      have : ι 0 ≠ ι 1 := ι.injective.ne (by decide)
      generalize ι 0 = i at *
      generalize ι 1 = j at *
      fin_cases i <;> fin_cases j <;> simp_all
    have h2 : ∀ i, (frameTwo hi).u i = u (ι i) := by
      intro i; fin_cases i <;> simp [frameTwo, h1]
    have h3 : ∀ i, (frameTwo hi).τ i = rot (u (ι i)) := by
      intro i
      fin_cases i <;> simp [frameTwo, h1]
      ext j; fin_cases j <;> simp [rot]
    refine ⟨frameTwo hi, setup_of_not_improves (fun i => ⟨?_, fun c => ?_⟩)
      fun h => hI (.of_perm κ ι h)⟩
    · obtain ⟨t, s, ht, hs, h4, h5, h6⟩ := hk (ι i)
      rw [h i] at h4 h5 h6
      exact ⟨t, s, ht, hs, h4.imp_left fun h => κ.injective h, by rw [h2, h3]; exact h5,
        by rw [h2, h3]; exact h6⟩
    · rw [h2]; exact hp _ _
  rcases exists_kind_two (k 0) (k 1) with ⟨c, h1, h2⟩ | ⟨κ, -, b, k', hk', h1, h2⟩
  · obtain ⟨F, H⟩ := key 1 1 k (fun i => rfl)
    obtain ⟨a, b, -, h⟩ := H.free c 0 h1.1 h1.2
    have h3 := h 0 h1.1 h1.2
    have h4 := h 1 h2.1 h2.2
    simp [g2] at h3 h4
    linarith
  · obtain ⟨F, H⟩ := key (if b then 1 else Equiv.swap 0 1) κ.2 ![k'.1, k'.2] (by
      intro i
      cases b <;> fin_cases i <;> simpa using by first | exact h1 | exact h2)
    refine hI (.of_perm κ.2 (if b then 1 else Equiv.swap 0 1) ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl | rfl | rfl
    exacts [two_case_point H, two_case_parallel H, two_case_parallel' H, two_case_opposite H]

end Two

end TopComb.PlanarColoredTverberg
