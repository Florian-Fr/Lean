module

public import Drawable.Encircle
public import Drawable.Stationary

/-! # The total-dissection obstruction

Theorem 4.6 of arXiv:2004.01049, for open and closed unit disks. The proof uses tangent
centers and compactness to produce finite encircling sets near the dissecting rays.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace Drawable

theorem frame_at_ray (O e : P) (L u v : ℝ) :
    frame (O + L • e) e u v = frame O e (L + u) v := by
  simp [frame, add_smul, add_assoc]

theorem frame_at_ray_neg (O e : P) (L u v : ℝ) :
    frame (O + L • e) (-e) u v = frame O e (L - u) (-v) := by
  rw [frame_neg, frame_at_ray, sub_eq_add_neg]

theorem tangent_distance_sq (O e : P) (he : ‖e‖ = 1) (L θ : ℝ) :
    dist (frame O e L 1) (O + L • rotate (2 * θ) e) ^ 2 =
      1 - 4 * L * Real.sin θ * (Real.cos θ - L * Real.sin θ) := by
  rw [rotate_ray_frame, frame_dist_frame_sq O e he]
  have hc : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hc, Real.sin_two_mul]
  calc
    _ = 1 - 4 * L * Real.sin θ * (Real.cos θ - L * Real.sin θ) +
        4 * L ^ 2 * Real.sin θ ^ 2 *
          (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

theorem tangent_distance_neg_sq (O e : P) (he : ‖e‖ = 1) (L θ : ℝ) :
    dist (frame O e L (-1)) (O + L • rotate (-(2 * θ)) e) ^ 2 =
      1 - 4 * L * Real.sin θ * (Real.cos θ - L * Real.sin θ) := by
  have hp := tangent_distance_sq O e he L θ
  rw [rotate_ray_frame, frame_dist_frame_sq O e he] at hp ⊢
  rw [Real.cos_neg, Real.sin_neg]
  nlinarith

theorem tangent_distances_lt_one (O e : P) (he : ‖e‖ = 1) {L θ : ℝ}
    (hL : 0 < L) (hθ : 0 < θ) (hθπ : θ < Real.pi) (hbound : L < Real.cot θ) :
    dist (frame O e L 1) (O + L • rotate (2 * θ) e) < 1 ∧
      dist (frame O e L (-1)) (O + L • rotate (-(2 * θ)) e) < 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  rw [Real.cot_eq_cos_div_sin] at hbound
  have hgap : 0 < Real.cos θ - L * Real.sin θ := by
    have h := (lt_div_iff₀ hs).mp hbound
    linarith
  have hpos : 0 < 4 * L * Real.sin θ * (Real.cos θ - L * Real.sin θ) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hL) hs) hgap
  constructor
  · have h := tangent_distance_sq O e he L θ
    nlinarith [(dist_nonneg : 0 ≤ dist (frame O e L 1) (O + L • rotate (2 * θ) e))]
  · have h := tangent_distance_neg_sq O e he L θ
    nlinarith [(dist_nonneg : 0 ≤ dist (frame O e L (-1)) (O + L • rotate (-(2 * θ)) e))]

theorem TotalDissection.tangent_neighbors {A : Set P} {n : ℕ} {a b d L : ℝ}
    (H : TotalDissection A n a b d) (hn : 1 < n) (hL : 0 < L)
    (hbound : L < Real.cot (Real.pi / n)) :
    (∀ i, ∃ j, dist (H.center + L • H.direction i + perp (H.direction i))
        (H.center + L • H.direction j) < 1) ∧
      (∀ i, ∃ j, dist (H.center + L • H.direction i - perp (H.direction i))
        (H.center + L • H.direction j) < 1) := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hθ : 0 < Real.pi / n := div_pos Real.pi_pos (by linarith)
  have hθπ : Real.pi / n < Real.pi := by
    apply (div_lt_iff₀ (by linarith : (0 : ℝ) < n)).mpr
    nlinarith [Real.pi_pos]
  have hang : 2 * Real.pi / n = 2 * (Real.pi / n) := by ring
  constructor
  · intro i
    refine ⟨finRotate n i, ?_⟩
    rw [H.step, hang]
    simpa [frame] using
      (tangent_distances_lt_one H.center (H.direction i) (H.dissected i).1 hL hθ hθπ
        hbound).1
  · intro i
    refine ⟨(finRotate n).symm i, ?_⟩
    have hi := H.step ((finRotate n).symm i)
    simp only [Equiv.apply_symm_apply] at hi
    have hinv : H.direction ((finRotate n).symm i) =
        rotate (-(2 * (Real.pi / n))) (H.direction i) := by
      rw [hi, hang, rotate_neg_rotate]
    rw [hinv]
    simpa [frame, sub_eq_add_neg] using
      (tangent_distances_lt_one H.center (H.direction i) (H.dissected i).1 hL hθ hθπ
        hbound).2

theorem halfPatch_mem_iff_clockwise {A : Set P} {O e : P} {a b d L r : ℝ} {c : Bool}
    (h : Dissected A O e a b d c) (hra : r ≤ L - a) (hrb : r ≤ b - L) (hrd : r ≤ d)
    {x : P} (hx : x ∈ halfPatch (O + L • e) e r) : x ∈ A ↔ c = false := by
  obtain ⟨u, hu, v, hv, hv0, rfl⟩ := hx
  apply h.2.2
  rw [frame_at_ray]
  refine ⟨L + u, ⟨?_, ?_⟩, -v, ⟨by linarith, by linarith⟩, ?_⟩
  · have := (abs_lt.mp hu).1
    linarith
  · have := (abs_lt.mp hu).2
    linarith
  · simp

theorem halfPatch_mem_iff_counterclockwise {A : Set P} {O e : P}
    {a b d L r : ℝ} {c : Bool}
    (h : Dissected A O e a b d c) (hra : r ≤ L - a) (hrb : r ≤ b - L) (hrd : r ≤ d)
    {x : P} (hx : x ∈ halfPatch (O + L • e) (-e) r) : x ∈ A ↔ c = true := by
  obtain ⟨u, hu, v, hv, hv0, rfl⟩ := hx
  apply h.2.1
  rw [frame_at_ray_neg]
  refine ⟨L - u, ⟨?_, ?_⟩, -v, ⟨by linarith, by linarith⟩, rfl⟩
  · have := (abs_lt.mp hu).2
    linarith
  · have := (abs_lt.mp hu).1
    linarith

theorem halfPatch_subset_ball {O e : P} {r R : ℝ} (he : ‖e‖ = 1)
    (hr : 0 < r) (hR : 2 * r ≤ R) : halfPatch O e r ⊆ ball O R := by
  rintro x ⟨u, hu, v, hv, hv0, rfl⟩
  rw [mem_ball]
  have hsq := frame_dist_sq O e he u v
  have hu' : u ^ 2 < r ^ 2 := by
    have h1 := (abs_lt.mp hu).1
    have h2 := (abs_lt.mp hu).2
    nlinarith [mul_pos (show 0 < r - u by linarith) (show 0 < r + u by linarith)]
  have hv' : v ^ 2 < r ^ 2 := by
    nlinarith [mul_pos (show 0 < r - v by linarith) (show 0 < r + v by linarith)]
  have hdist : dist (frame O e u v) O < 2 * r := by
    nlinarith [(dist_nonneg : 0 ≤ dist (frame O e u v) O), sq_pos_of_pos hr]
  exact hdist.trans_le hR

theorem patchNeighborhood_mono {ι : Type*} (p : ι → P) {r s : ℝ} (hrs : r ≤ s) :
    patchNeighborhood p r ⊆ patchNeighborhood p s := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i, ball_subset_ball hrs hi⟩

/-- The total-dissection obstruction for any unit-disk convention between the open and
closed disks. -/
theorem not_drawableWith_of_totalDissection {K : P → Set P}
    (hinner : ∀ c, ball c 1 ⊆ K c) (houter : ∀ c, K c ⊆ closedBall c 1)
    {A : Set P} {n : ℕ} {a b d : ℝ} (H : TotalDissection A n a b d)
    (hn : 1 < n) (hbound : a < Real.cot (Real.pi / n)) :
    ¬ DrawableWith (neighborhood K) A := by
  classical
  obtain ⟨L, hLa, hL⟩ := exists_between (lt_min H.interval hbound)
  have hLb := (lt_min_iff.mp hL).1
  have hLbound := (lt_min_iff.mp hL).2
  have hLpos : 0 < L := H.nonnegative.trans_lt hLa
  have hneighbors := H.tangent_neighbors hn hLpos hLbound
  let p : Fin n → P := fun i => H.center + L • H.direction i
  let eB : Fin n → P := fun i => if H.color i then -H.direction i else H.direction i
  let eW : Fin n → P := fun i => if H.color i then H.direction i else -H.direction i
  have heB (i : Fin n) : ‖eB i‖ = 1 := by
    cases hc : H.color i <;> simp [eB, hc, (H.dissected i).1]
  have heW (i : Fin n) : ‖eW i‖ = 1 := by
    cases hc : H.color i <;> simp [eW, hc, (H.dissected i).1]
  have hnB : ∀ i, ∃ j, dist (p i + perp (eB i)) (p j) < 1 := by
    intro i
    cases hc : H.color i
    · simpa [p, eB, hc] using hneighbors.1 i
    · simpa [p, eB, hc, sub_eq_add_neg] using hneighbors.2 i
  have hnW : ∀ i, ∃ j, dist (p i + perp (eW i)) (p j) < 1 := by
    intro i
    cases hc : H.color i
    · simpa [p, eW, hc, sub_eq_add_neg] using hneighbors.2 i
    · simpa [p, eW, hc] using hneighbors.1 i
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply not_drawableWith_of_small_clouds K A (patchNeighborhood p)
  intro r hr
  let δ := min (L - a) (min (b - L) (min d (r / 2)))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (sub_pos.mpr hLa)
      (lt_min (sub_pos.mpr hLb) (lt_min H.thickness (half_pos hr)))
  have hδa : δ ≤ L - a := min_le_left _ _
  have hδb : δ ≤ b - L := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ d :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδr : 2 * δ ≤ r := by
    have : δ ≤ r / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hpatchB : ∀ i, halfPatch (p i) (eB i) δ ⊆ A ∩ patchNeighborhood p r := by
    intro i x hx
    refine ⟨?_, mem_iUnion.mpr ⟨i, halfPatch_subset_ball (heB i) hδ hδr hx⟩⟩
    cases hc : H.color i
    · have hmem := halfPatch_mem_iff_clockwise (H.dissected i) hδa hδb hδd
        (by simpa [p, eB, hc] using hx)
      simpa [hc] using hmem
    · have hmem := halfPatch_mem_iff_counterclockwise (H.dissected i) hδa hδb hδd
        (by simpa [p, eB, hc] using hx)
      simpa [hc] using hmem
  have hpatchW : ∀ i, halfPatch (p i) (eW i) δ ⊆ Aᶜ ∩ patchNeighborhood p r := by
    intro i x hx
    refine ⟨?_, mem_iUnion.mpr ⟨i, halfPatch_subset_ball (heW i) hδ hδr hx⟩⟩
    change x ∉ A
    cases hc : H.color i
    · have hmem := halfPatch_mem_iff_counterclockwise (H.dissected i) hδa hδb hδd
        (by simpa [p, eW, hc] using hx)
      simpa [hc] using hmem
    · have hmem := halfPatch_mem_iff_clockwise (H.dissected i) hδa hδb hδd
        (by simpa [p, eW, hc] using hx)
      simpa [hc] using hmem
  obtain ⟨B, hBne, hBsub, ρB, hρB, hBhit⟩ :=
    finite_encircling_cloud p eB heB hnB hδ hpatchB
  obtain ⟨W, hWne, hWsub, ρW, hρW, hWhit⟩ :=
    finite_encircling_cloud p eW heW hnW hδ hpatchW
  refine ⟨B, W, hBne, hWne, fun x hx => (hBsub hx).1, fun x hx => (hWsub hx).1,
    fun x hx => (hBsub hx).2, fun x hx => (hWsub hx).2,
    min ρB ρW, lt_min hρB hρW, ?_, ?_⟩
  · apply encirclesWith_of_strong hinner houter
    intro c y hy hyc
    exact hBhit c y (patchNeighborhood_mono p (min_le_left _ _) hy) hyc
  · apply encirclesWith_of_strong hinner houter
    intro c y hy hyc
    exact hWhit c y (patchNeighborhood_mono p (min_le_right _ _) hy) hyc

/-- Theorem 4.6 of arXiv:2004.01049. A total dissection whose inner radius is below
`cot (π / n)` obstructs drawability with open unit disks. -/
theorem theorem_4_6 {A : Set P} {n : ℕ} (hn : Even n) (hn0 : 0 < n) {a b d : ℝ}
    (hA : TotallyDissected A n a b d) (ha : a < Real.cot (Real.pi / n)) : ¬ Drawable A := by
  obtain ⟨_, _, ⟨H⟩⟩ := hA
  have hn1 : 1 < n := by obtain ⟨k, hk⟩ := hn; omega
  exact not_drawableWith_of_totalDissection (fun _ => Subset.rfl)
    (fun _ => ball_subset_closedBall) H hn1 ha

/-- The closed-disk form of Theorem 4.6 of arXiv:2004.01049, used there in the proof
of Theorem 1.2. -/
theorem theorem_4_6_le {A : Set P} {n : ℕ} (hn : Even n) (hn0 : 0 < n) {a b d : ℝ}
    (hA : TotallyDissected A n a b d) (ha : a < Real.cot (Real.pi / n)) : ¬ DrawableLe A := by
  obtain ⟨_, _, ⟨H⟩⟩ := hA
  have hn1 : 1 < n := by obtain ⟨k, hk⟩ := hn; omega
  exact not_drawableWith_of_totalDissection (fun _ => ball_subset_closedBall)
    (fun _ => Subset.rfl) H hn1 ha

end Drawable
