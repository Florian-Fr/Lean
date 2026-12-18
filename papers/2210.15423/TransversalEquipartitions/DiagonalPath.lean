module

public import TransversalEquipartitions.DiagonalCoordinates

/-!
# A path through one antipodal pair of zeros

Write the last coordinate of a point on the sphere as `s`. Keep every sign coordinate,
multiply each remaining coordinate except the last by an odd function of `s`, and use
`2ts² - 1` in the last slot. The odd function is constant near the north pole, so the
first coordinates recover the point there. The last slot then recovers the time.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Examples Set Topology

namespace TransversalEquipartitions.DiagonalPath

variable {N : ℕ} (χ : Fin (N + 1) → Finset (Fin 2))

def clip (s : ℝ) := max (-1) (min 1 (2 * s))

private theorem clip_neg (s : ℝ) : clip (-s) = -clip s := by
  unfold clip
  grind

private theorem clip_ne {s : ℝ} (hs : s ≠ 0) : clip s ≠ 0 := by
  unfold clip
  grind

/-- A path between two nonvanishing maps, in the character coordinates of the diagonal. -/
def path (p : unitInterval × Sphere N) : Fin (N + 1) → ℝ :=
  Fin.snoc (fun i : Fin N => if 0 ∈ χ i.castSucc then p.2.val i.castSucc
    else clip (p.2.val (Fin.last N)) * p.2.val i.castSucc)
    (2 * p.1.val * p.2.val (Fin.last N) ^ 2 - 1)

theorem continuous_path : Continuous (path χ) := by
  refine continuous_pi fun j => Fin.lastCases ?_ (fun i => ?_) j
  · simp only [path, Fin.snoc_last]
    fun_prop
  · simp only [path, Fin.snoc_castSucc]
    by_cases hi : 0 ∈ χ i.castSucc <;> simp [hi, clip] <;> fun_prop

theorem path_neg (hχ : χ (Fin.last N) = ∅) (t : unitInterval) (x : Sphere N)
    (j : Fin (N + 1)) :
    path χ (t, -x) j = (if 0 ∈ χ j then -1 else 1) * path χ (t, x) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [path, hχ]
  · by_cases h : 0 ∈ χ i.castSucc <;> simp [path, h, clip_neg]

private theorem sphere_eq (x : Sphere N) :
    (∑ i : Fin N, x.val i.castSucc ^ 2) + x.val (Fin.last N) ^ 2 = 1 := by
  rw [← Fin.sum_univ_castSucc (fun j => x.val j ^ 2), ← EuclideanSpace.real_norm_sq_eq]
  simp

theorem path_zero {t : unitInterval} {x : Sphere N} (h : path χ (t, x) = 0) :
    (∀ i : Fin N, x.val i.castSucc = 0) ∧ x.val (Fin.last N) ^ 2 = 1 ∧ t.val = 1/2 := by
  have hl := congrFun h (Fin.last N)
  simp only [path, Fin.snoc_last, Pi.zero_apply] at hl
  have hs : x.val (Fin.last N) ≠ 0 := by
    intro he
    norm_num [he] at hl
  have hz (i : Fin N) : x.val i.castSucc = 0 := by
    have hi := congrFun h i.castSucc
    by_cases hc : 0 ∈ χ i.castSucc <;> simpa [path, hc, clip_ne hs] using hi
  have hx : x.val (Fin.last N) ^ 2 = 1 := by simpa [hz] using sphere_eq x
  rw [hx] at hl
  exact ⟨hz, hx, by linarith⟩

theorem path_end {t : unitInterval} (ht : t = 0 ∨ t = 1) (x : Sphere N) :
    path χ (t,x) ≠ 0 := by
  intro h
  have := (path_zero χ h).2.2
  rcases ht with rfl | rfl <;> norm_num at this

/-- The north pole of the first factor. -/
def pole (N : ℕ) : Sphere N :=
  ⟨EuclideanSpace.single (Fin.last N) 1, by simp⟩

@[simp] theorem pole_last : (pole N).val (Fin.last N) = 1 := by simp [pole]

theorem path_pole {t : unitInterval} (ht : t.val = 1/2) :
    path χ (t, pole N) = 0 := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · norm_num [path, ht]
  · simp [path, pole]

theorem pole_eq {x : Sphere N} (h : 0 ≤ x.val (Fin.last N)) {t : unitInterval}
    (hz : path χ (t, x) = 0) : x = pole N := by
  obtain ⟨ha, hb, _⟩ := path_zero χ hz
  apply Subtype.ext
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [pole_last]
    nlinarith
  · simp [ha, pole]

theorem path_inj {x y : Sphere N} {t u : unitInterval}
    (hx : 1/2 < x.val (Fin.last N)) (hy : 1/2 < y.val (Fin.last N))
    (he : path χ (t,x) = path χ (u,y)) : x = y ∧ t = u := by
  have hclip (s : ℝ) (hs : 1/2 < s) : clip s = 1 := by
    rw [clip, min_eq_left (by linarith), max_eq_right (by norm_num)]
  have ha (i : Fin N) : x.val i.castSucc = y.val i.castSucc := by
    simpa [path, hclip _ hx, hclip _ hy] using congrFun he i.castSucc
  have heq := sphere_eq x
  simp_rw [ha] at heq
  have hb : x.val (Fin.last N) = y.val (Fin.last N) := by
    nlinarith [sphere_eq y]
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · ext j
    exact Fin.lastCases hb ha j
  · have hl := congrFun he (Fin.last N)
    simp only [path, Fin.snoc_last, hb, sub_left_inj] at hl
    have hne : y.val (Fin.last N) ≠ 0 := by linarith
    exact mul_left_cancel₀ two_ne_zero (mul_right_cancel₀ (pow_ne_zero 2 hne) hl)

end TransversalEquipartitions.DiagonalPath
