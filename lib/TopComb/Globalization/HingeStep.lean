module

public import TopComb.AlexandrovSpaces.LocalQuadruples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Comparison of long hinges from the comparison of short ones

A hinge is a pair of shortest paths from a common point `x`; the hinge comparison for curvature at
least `κ` says that the distance of the end points is at most the third side of the triangle in the
plane of curvature `κ` with the same two sides and the same angle. This file proves the lemma from
which the globalization theorem follows: if the comparison holds for hinges with sides of total
length less than `2ℓ / 3`, and if adjacent angles have sum at most `π`, then it holds for hinges
with sides of total length less than `ℓ`, where `ℓ ≤ π / √κ` if `κ > 0`.

The proof moves the vertex of the hinge along the longer side; the third side of the model triangle
does not increase, and the sum of the lengths decreases, until the hinge is short or almost
straight. The argument is due to U. Lang and V. Schroeder, *On Toponogov's comparison theorem for
Alexandrov spaces* (2013); see also S. Alexander, V. Kapovitch, A. Petrunin, *Alexandrov geometry:
foundations*.

## Main definitions

* `hingeHav κ a b θ`: the value of `hav κ` at the third side of a triangle in the plane of curvature
  `κ` with sides `a`, `b` and the angle `θ` between them (law of cosines).
* `HingeAt κ ℓ x`: the hinge comparison at `x` for sides of total length less than `ℓ`.
* `AdjacentAt x`: adjacent angles at `x` have sum at most `π`.

## Main result

* `hingeAt_of_forall_two_thirds`: the lemma.
-/

@[expose] public section

open Metric Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
open scoped Topology

namespace TopComb.Globalization

/-! ### The model -/

section Model

variable {κ a b h r θ θ' : ℝ}

/-- The law of cosines in the plane of curvature `κ`: the value of `hav κ` at the third side of a
triangle with sides `a` and `b` and the angle `θ` between them. For `κ = 0` this is
`(a ^ 2 + b ^ 2 - 2 * a * b * cos θ) / 4`. -/
noncomputable def hingeHav (κ a b θ : ℝ) : ℝ :=
  hav κ (a - b) + curvatureSine κ a * curvatureSine κ b * ((1 - cos θ) / 2)

theorem hingeHav_comm (κ a b θ : ℝ) : hingeHav κ a b θ = hingeHav κ b a θ := by
  rw [hingeHav, hingeHav, hav_sub_comm, mul_comm (curvatureSine κ a)]

@[simp] theorem hingeHav_zero_left (κ b θ : ℝ) : hingeHav κ 0 b θ = hav κ b := by
  simp [hingeHav]

@[simp] theorem hingeHav_zero_right (κ a θ : ℝ) : hingeHav κ a 0 θ = hav κ a := by
  simp [hingeHav]

@[simp] theorem hingeHav_pi (κ a b : ℝ) : hingeHav κ a b π = hav κ (a + b) := by
  rw [hingeHav, cos_pi]
  linarith [hav_add_sub_hav_sub κ a b]

/-- **One step along a side, in the model.** Let `x`, `p`, `q` be points with `x p = a`, `x q = b`,
and `y` the point of `[x, p]` at distance `h` from `x`, with `y q = r`. If the hinge comparison
holds at `x` for `y`, `q` with the angle `θ`, and at `y` for `x`, `q` with the angle `π - θ'`, then
the third side of the model hinge with sides `a - h`, `r` and angle `θ'` is at most that with sides
`a`, `b` and angle `θ`. -/
theorem hingeHav_step (hh : 0 < curvatureSine κ h) (ha : 0 ≤ curvatureSine κ a)
    (hah : 0 ≤ curvatureSine κ (a - h)) (h1 : hav κ r ≤ hingeHav κ h b θ)
    (h2 : hav κ b ≤ hingeHav κ h r (π - θ')) :
    hingeHav κ (a - h) r θ' ≤ hingeHav κ a b θ := by
  have e1 := stewart_aux κ b h (a - h)
  have e2 := stewart_aux' κ r h (a - h)
  rw [show h + (a - h) = a by ring] at e1 e2
  rw [hav_sub_comm κ b h, hav_sub_comm κ b a] at e1
  rw [hav_sub_comm κ r h, hav_sub_comm κ r (a - h)] at e2
  refine le_of_mul_le_mul_left ?_ hh
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have h4 := mul_le_mul_of_nonneg_left h2 hah
  rw [hingeHav] at h3 h4 ⊢
  rw [cos_pi_sub] at h4
  rw [hingeHav]
  linarith

/-- The third side of the model hinge with sides `a`, `b` is almost `a + b` if `r` is almost
`h + b`, with the notation of `hingeHav_step`. -/
theorem mul_hav_add_le (ha : 0 ≤ curvatureSine κ a) (h1 : hav κ r ≤ hingeHav κ h b θ) :
    curvatureSine κ h * hav κ (a + b) ≤ curvatureSine κ h * hingeHav κ a b θ +
      curvatureSine κ a * (hav κ (h + b) - hav κ r) := by
  have e1 := stewart_aux κ b h (a - h)
  have e2 := stewart_aux κ (-b) h (a - h)
  rw [show h + (a - h) = a by ring] at e1 e2
  rw [hav_sub_comm κ b h, hav_sub_comm κ b a] at e1
  rw [hav_neg, ← hav_neg κ (-b - h), ← hav_neg κ (-b - a), show -(-b - h) = h + b by ring,
    show -(-b - a) = a + b by ring] at e2
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  rw [hingeHav] at h3 ⊢
  linarith

end Model

/-! ### Hinges in a metric space -/

variable {X : Type*} [MetricSpace X] {κ ℓ : ℝ} {x p q : X} {γ η : ℝ → X} {a b : ℝ}

/-- **The hinge comparison at `x`** for curvature at least `κ` and sides of total length less than
`ℓ`: for shortest paths `γ`, `η` from `x` of lengths `a`, `b`, the distance of the end points is at
most the third side of the triangle in the plane of curvature `κ` with the sides `a`, `b` and the
same angle. -/
def HingeAt (κ ℓ : ℝ) (x : X) : Prop :=
  ∀ ⦃γ η : ℝ → X⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b < ℓ → IsShortestOn γ (Icc 0 a) →
    IsShortestOn η (Icc 0 b) → γ 0 = x → η 0 = x →
    hav κ (dist (γ a) (η b)) ≤ hingeHav κ a b (upperAngle γ η)

/-- **Adjacent angles at `x` have sum at most `π`**: a shortest path through `x` forms with a
shortest path from `x` two angles whose sum is at most `π`. -/
def AdjacentAt (x : X) : Prop :=
  ∀ ⦃σ ζ : ℝ → X⦄ ⦃a b c : ℝ⦄, 0 < a → 0 < b → 0 < c → IsShortestOn σ (Icc (-a) b) →
    IsShortestOn ζ (Icc 0 c) → σ 0 = x → ζ 0 = x →
    upperAngle σ ζ + upperAngle ζ (fun t => σ (-t)) ≤ π

theorem HingeAt.mono {ℓ' : ℝ} (h : HingeAt κ ℓ x) (hℓ : ℓ' ≤ ℓ) : HingeAt κ ℓ' x :=
  fun _ _ _ _ ha hb hab => h ha hb (hab.trans_le hℓ)

/-- One step along the longer side of a hinge. The number `h` is the length of the step. -/
private theorem exists_step [IsGeodesicSpace X] (hℓ' : √κ * ℓ ≤ π)
    (hH : ∀ y, dist y p + dist y q < ℓ → HingeAt κ (2 * ℓ / 3) y ∧ AdjacentAt y)
    (hb : 0 ≤ b) (hba : b ≤ a) (hab : a + b < ℓ) (hab' : 2 * ℓ / 3 ≤ a + b)
    (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0)
    (hp : γ a = p) (hq : η b = q) :
    ∃ h ∈ Icc (ℓ / 18) (2 * ℓ / 9), h < a ∧ h + b < ℓ ∧ ∃ (r : ℝ) (σ ζ : ℝ → X), 0 ≤ r ∧
      r ≤ h + b ∧ IsShortestOn σ (Icc 0 (a - h)) ∧ IsShortestOn ζ (Icc 0 r) ∧ σ 0 = ζ 0 ∧
      σ (a - h) = p ∧ ζ r = q ∧ hav κ r ≤ hingeHav κ h b (upperAngle γ η) ∧
      hingeHav κ (a - h) r (upperAngle σ ζ) ≤ hingeHav κ a b (upperAngle γ η) := by
  have hℓ : 0 < ℓ := by linarith
  have hs := sqrt_nonneg κ
  set h := (2 * ℓ / 3 - b) / 3
  have h1 : ℓ / 18 ≤ h := by simp only [h]; linarith
  have h2 : h ≤ 2 * ℓ / 9 := by simp only [h]; linarith
  have h3 : 3 * h = 2 * ℓ / 3 - b := by simp only [h]; ring
  have hpos : 0 < h := by linarith
  have hha : h < a := by linarith
  have mh : h ∈ Icc 0 a := ⟨hpos.le, hha.le⟩
  have hxp : dist (γ 0) p = a := by rw [← hp]; exact hγ.dist_zero ⟨mh.1.trans mh.2, le_rfl⟩
  have hxq : dist (γ 0) q = b := by rw [← hq, h0]; exact hη.dist_zero ⟨hb, le_rfl⟩
  have hyx : dist (γ 0) (γ h) = h := hγ.dist_zero mh
  have hyp : dist (γ h) p = a - h := by
    rw [← hp, hγ h mh a ⟨mh.1.trans mh.2, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith)]
  obtain ⟨g, hg⟩ := IsGeodesicSpace.exists_isGeodesicSegment (γ h) q
  obtain ⟨ζ, z1, z0, zq, -⟩ := exists_isShortestOn hg
  have hr : dist (γ h) q ≤ h + b := by
    have := dist_triangle_left (γ h) q (γ 0); rwa [hyx, hxq] at this
  have hr0 : 0 ≤ dist (γ h) q := dist_nonneg
  have hgood : dist (γ h) p + dist (γ h) q < ℓ := by linarith
  obtain ⟨Hx, -⟩ := hH (γ 0) (by linarith)
  obtain ⟨Hy, Ay⟩ := hH (γ h) hgood
  -- the shortest path from `γ 0` to `p` with parameter `0` at `γ h`
  have s1 : IsShortestOn (fun t => γ (h + t)) (Icc (-h) (a - h)) := fun u hu v hv => by
    rw [hγ _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ _ ⟨by linarith [hv.1], by linarith [hv.2]⟩]
    congr 1; ring
  have s2 : IsShortestOn (fun t => γ (h + -t)) (Icc 0 h) := fun u hu v hv => by
    rw [hγ _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      ← abs_neg]
    congr 1; ring
  have H1 := Hx hpos.le hb (by linarith) (hγ.mono (Icc_subset_Icc_right hha.le)) hη rfl h0.symm
  rw [hq] at H1
  have H2 := Hy hpos.le hr0 (by linarith) s2 z1 (by simp) z0
  simp only [add_neg_cancel] at H2
  rw [zq, hxq] at H2
  have hA : √κ * a < π := by
    rcases hs.eq_or_lt with h' | h'
    · rw [← h', zero_mul]; exact pi_pos
    · exact (mul_lt_mul_of_pos_left (by linarith) h').trans_le hℓ'
  have hle {c : ℝ} (hc : c ≤ a) : √κ * c < π := (mul_le_mul_of_nonneg_left hc hs).trans_lt hA
  have sh : 0 < curvatureSine κ h := sn_pos hpos (hle hha.le)
  have sa : 0 ≤ curvatureSine κ a := sn_nonneg (by linarith) hA.le
  have sah : 0 ≤ curvatureSine κ (a - h) := sn_nonneg (by linarith) (hle (by linarith)).le
  refine ⟨h, ⟨h1, h2⟩, hha, by linarith, dist (γ h) q, fun t => γ (h + t), ζ, hr0, hr,
    s1.mono (Icc_subset_Icc_left (by linarith)), z1, by simp [z0], ?_, zq, H1,
    hingeHav_step sh sa sah H1 (H2.trans ?_)⟩
  · simp only [add_sub_cancel]; exact hp
  rcases hr0.eq_or_lt with h' | h'
  · rw [← h']; simp
  have H3 := Ay hpos (sub_pos.2 hha) h' s1 z1 (by simp) z0
  rw [upperAngle_comm ζ] at H3
  have h4 := cos_le_cos_of_nonneg_of_le_pi (upperAngle_nonneg _ _)
    (sub_le_self π (upperAngle_nonneg _ _)) (le_sub_iff_add_le'.2 H3)
  have sr : 0 ≤ curvatureSine κ (dist (γ h) q) :=
    sn_nonneg hr0 ((mul_le_mul_of_nonneg_left (by linarith) hs).trans hℓ')
  rw [hingeHav, hingeHav]
  gcongr

/-- **The lemma of U. Lang and V. Schroeder.** In a geodesic space let `p`, `q` be points, let
`ℓ ≤ π / √κ` if `κ > 0`, and suppose that at the points `y` with `d(y, p) + d(y, q) < ℓ` the hinge
comparison holds for sides of total length less than `2ℓ / 3` and adjacent angles have sum at most
`π`. Then the comparison holds for all hinges with the end points `p`, `q` and sides of total length
less than `ℓ`. -/
theorem hav_dist_le_of_forall_two_thirds [IsGeodesicSpace X] (hℓ' : √κ * ℓ ≤ π)
    (hH : ∀ y, dist y p + dist y q < ℓ → HingeAt κ (2 * ℓ / 3) y ∧ AdjacentAt y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < ℓ) (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0) (hp : γ a = p) (hq : η b = q) :
    hav κ (dist p q) ≤ hingeHav κ a b (upperAngle γ η) := by
  have hℓ : 0 < ℓ := by linarith
  have hs := sqrt_nonneg κ
  have hsn : Continuous (curvatureSine κ) := (contDiff_curvatureSine κ).continuous
  -- bounds for the model functions
  obtain ⟨m, hm, hm'⟩ : ∃ m > 0, ∀ h ∈ Icc (ℓ / 18) (2 * ℓ / 9), m ≤ curvatureSine κ h := by
    obtain ⟨h₀, hh₀, hmin⟩ := (isCompact_Icc (a := ℓ / 18) (b := 2 * ℓ / 9)).exists_isMinOn
      (nonempty_Icc.2 (by linarith)) hsn.continuousOn
    refine ⟨_, sn_pos (by linarith [hh₀.1]) ?_, fun h hh => hmin hh⟩
    linarith [mul_le_mul_of_nonneg_left (show h₀ ≤ ℓ / 2 by linarith [hh₀.2]) hs, pi_pos]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := 0) (b := ℓ)).bddAbove_image hsn.continuousOn
  have hK' (c : ℝ) (hc : c ∈ Icc 0 ℓ) : curvatureSine κ c ≤ max K 1 :=
    (hK (mem_image_of_mem _ hc)).trans (le_max_left _ _)
  have hM : 0 < max K 1 := lt_max_of_lt_right one_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := 0) (b := ℓ)).uniformContinuousOn_of_continuous
      (continuous_hav κ).continuousOn) (ε * m / max K 1) (by positivity)
  -- induction on the number of steps
  suffices H : ∀ (N : ℕ) (p q : X) (γ η : ℝ → X) (a b : ℝ),
      (∀ y, dist y p + dist y q < ℓ → HingeAt κ (2 * ℓ / 3) y ∧ AdjacentAt y) → 0 ≤ a → 0 ≤ b →
      a + b < ℓ → a + b < 2 * ℓ / 3 + N * δ → IsShortestOn γ (Icc 0 a) → IsShortestOn η (Icc 0 b) →
      γ 0 = η 0 → γ a = p → η b = q → hav κ (dist p q) ≤ hingeHav κ a b (upperAngle γ η) + ε by
    obtain ⟨N, hN⟩ := exists_nat_gt (ℓ / δ)
    rw [div_lt_iff₀ hδ] at hN
    exact H N p q γ η a b hH ha hb hab (by linarith) hγ hη h0 hp hq
  clear! a b γ η p q
  intro N
  induction N with
  | zero =>
    intro p q γ η a b hH ha hb hab hab' hγ hη h0 hp hq
    have hxp : dist (γ 0) p = a := by rw [← hp]; exact hγ.dist_zero ⟨ha, le_rfl⟩
    have hxq : dist (γ 0) q = b := by rw [← hq, h0]; exact hη.dist_zero ⟨hb, le_rfl⟩
    have := (hH (γ 0) (by linarith)).1 ha hb (by simpa using hab') hγ hη rfl h0.symm
    rw [hp, hq] at this
    linarith
  | succ N ih =>
    intro p q γ η a b hH ha hb hab hab' hγ hη h0 hp hq
    wlog hba : b ≤ a generalizing p q γ η a b
    · have := this q p η γ b a (fun y hy => hH y (by rwa [add_comm])) hb ha (by rwa [add_comm])
        (by rwa [add_comm]) hη hγ h0.symm hq hp (le_of_not_ge hba)
      rwa [dist_comm, hingeHav_comm, upperAngle_comm]
    by_cases hsmall : a + b < 2 * ℓ / 3
    · have hxp : dist (γ 0) p = a := by rw [← hp]; exact hγ.dist_zero ⟨ha, le_rfl⟩
      have hxq : dist (γ 0) q = b := by rw [← hq, h0]; exact hη.dist_zero ⟨hb, le_rfl⟩
      have := (hH (γ 0) (by linarith)).1 ha hb hsmall hγ hη rfl h0.symm
      rw [hp, hq] at this
      linarith
    obtain ⟨h, hh, hha, hhb, r, σ, ζ, hr0, hr, hσ, hζ, h0', hp', hq', H1, H2⟩ :=
      exists_step hℓ' hH hb hba hab (not_lt.1 hsmall) hγ hη h0 hp hq
    have hh0 : 0 < h := by linarith [hh.1]
    by_cases hd : h + b - r < δ
    · -- the hinge is almost straight
      have hsh := hm' h hh
      have hsa : 0 ≤ curvatureSine κ a :=
        sn_nonneg ha ((mul_le_mul_of_nonneg_left (by linarith) hs).trans hℓ')
      have h1 := hδ' (h + b) ⟨by linarith, by linarith⟩ r ⟨hr0, by linarith⟩
        (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; exact hd)
      rw [Real.dist_eq] at h1
      have h2 := mul_hav_add_le (b := b) hsa H1
      have h3 : curvatureSine κ a * (hav κ (h + b) - hav κ r) ≤ ε * curvatureSine κ h := by
        calc _ ≤ max K 1 * (ε * m / max K 1) := by
              refine mul_le_mul (hK' a ⟨ha, by linarith⟩) ((le_abs_self _).trans h1.le) ?_ hM.le
              exact sub_nonneg.2 (hav_le_hav hr0 hr
                ((mul_le_mul_of_nonneg_left (by linarith) hs).trans hℓ'))
          _ = ε * m := by field_simp
          _ ≤ _ := by gcongr
      have h4 : hav κ (a + b) ≤ hingeHav κ a b (upperAngle γ η) + ε :=
        le_of_mul_le_mul_left (by linarith) (hm.trans_le hsh)
      refine (hav_le_hav dist_nonneg ?_ ((mul_le_mul_of_nonneg_left hab.le hs).trans hℓ')).trans h4
      have h5 := dist_triangle_left p q (γ 0)
      have hxp : dist (γ 0) p = a := by rw [← hp]; exact hγ.dist_zero ⟨ha, le_rfl⟩
      have hxq : dist (γ 0) q = b := by rw [← hq, h0]; exact hη.dist_zero ⟨hb, le_rfl⟩
      linarith
    · push_cast at hab'
      exact (ih p q σ ζ (a - h) r hH (by linarith) hr0 (by linarith) (by linarith) hσ hζ h0' hp'
        hq').trans (by linarith)

/-- If the hinge comparison for sides of total length less than `2ℓ / 3` holds at all points at
distance less than `2ℓ` from `x`, and adjacent angles have sum at most `π` there, then the hinge
comparison for sides of total length less than `ℓ` holds at `x`. For `κ > 0` it is assumed that
`ℓ ≤ π / √κ`. -/
theorem hingeAt_of_forall_two_thirds [IsGeodesicSpace X] (hℓ' : √κ * ℓ ≤ π)
    (hH : ∀ y, dist y x < 2 * ℓ → HingeAt κ (2 * ℓ / 3) y ∧ AdjacentAt y) : HingeAt κ ℓ x := by
  intro γ η a b ha hb hab hγ hη h0 h0'
  refine hav_dist_le_of_forall_two_thirds hℓ' (fun y hy => hH y ?_) ha hb hab hγ hη
    (h0.trans h0'.symm) rfl rfl
  have h1 := hγ.dist_zero ⟨ha, le_rfl⟩
  rw [h0, dist_comm] at h1
  linarith [dist_triangle y (γ a) x, dist_nonneg (x := y) (y := η b)]

end TopComb.Globalization
