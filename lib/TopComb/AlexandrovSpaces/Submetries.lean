module

public import TopComb.AlexandrovSpaces.Conditions
public import TopComb.LengthStructures.FiniteDistance
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Submetries and lower curvature bounds

A surjective map `f : X → Y` of metric spaces is a *submetry* if it maps every closed ball onto the
closed ball of the same radius about the image point, and a *weak submetry* if this holds for open
balls. The projection to the space of orbits of a group of isometries is a weak submetry.

A lower curvature bound passes from `X` to `Y`, because the quadruple condition does: a quadruple
`(p; a, b, c)` in `Y` has lifts for which the distances from `p` are almost the same and the other
three distances are not smaller.

* `IsWeakSubmetry.completeSpace`, `IsWeakSubmetry.isLengthSpace`, `IsSubmetry.isGeodesicSpace`:
  completeness, the length space property and the existence of shortest paths pass to `Y`.
* `IsWeakSubmetry.isSubmetry`: a weak submetry from a proper space to a metric space is a submetry.
* `IsWeakSubmetry.quadrupleOn_univ`, `IsWeakSubmetry.exists_quadrupleOn`: the quadruple condition in
  the large and near every point.
* `IsSubmetry.isAlexandrov`: **the image of an Alexandrov space of curvature at least `κ` under a
  submetry is an Alexandrov space of curvature at least `κ`**.
* `IsWeakSubmetry.curvatureGE`: the image of a locally compact length space of curvature at least
  `κ` under a weak submetry has curvature at least `κ`.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces
open scoped Topology ENNReal

namespace TopComb.AlexandrovSpaces

/-! ### Definitions -/

section Def

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}

/-- A **weak submetry**: a surjective map that maps every open ball onto the open ball of the same
radius about the image point. -/
structure IsWeakSubmetry (f : X → Y) : Prop where
  surjective : Function.Surjective f
  image_ball (x : X) (r : ℝ) : f '' ball x r = ball (f x) r

/-- A **submetry**: a surjective map that maps every closed ball onto the closed ball of the same
radius about the image point. -/
structure IsSubmetry (f : X → Y) : Prop where
  surjective : Function.Surjective f
  image_closedBall (x : X) (r : ℝ) : f '' closedBall x r = closedBall (f x) r

/-- A weak submetry does not increase distances. -/
theorem IsWeakSubmetry.dist_le (hf : IsWeakSubmetry f) (x y : X) : dist (f x) (f y) ≤ dist x y := by
  refine le_of_forall_gt fun r hr => ?_
  have : f y ∈ f '' ball x r := ⟨y, mem_ball'.2 hr, rfl⟩
  rw [hf.image_ball] at this
  exact mem_ball'.1 this

/-- Points can be lifted along a weak submetry with an arbitrarily small change of the distance. -/
theorem IsWeakSubmetry.exists_dist_lt (hf : IsWeakSubmetry f) {x : X} {q : Y} {r : ℝ}
    (h : dist (f x) q < r) : ∃ y, f y = q ∧ dist x y < r := by
  have : q ∈ ball (f x) r := mem_ball'.2 h
  rw [← hf.image_ball] at this
  obtain ⟨y, hy, rfl⟩ := this
  exact ⟨y, rfl, mem_ball'.1 hy⟩

/-- A map is a weak submetry if it does not increase distances and points can be lifted with an
arbitrarily small change of the distance. -/
theorem isWeakSubmetry_of (hs : Function.Surjective f) (h1 : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (h2 : ∀ x q r, dist (f x) q < r → ∃ y, f y = q ∧ dist x y < r) : IsWeakSubmetry f := by
  refine ⟨hs, fun x r => Subset.antisymm ?_ fun q hq => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact mem_ball.2 ((h1 y x).trans_lt hy)
  · obtain ⟨y, rfl, hy⟩ := h2 x q r (mem_ball'.1 hq)
    exact ⟨y, mem_ball'.2 hy, rfl⟩

/-- Points can be lifted along a submetry with the same distance. -/
theorem IsSubmetry.exists_dist_eq (hf : IsSubmetry f) (x : X) (q : Y) :
    ∃ y, f y = q ∧ dist x y = dist (f x) q := by
  have hle (u v : X) : dist (f u) (f v) ≤ dist u v := by
    have : f v ∈ f '' closedBall u (dist u v) := ⟨v, mem_closedBall'.2 le_rfl, rfl⟩
    rw [hf.image_closedBall] at this
    exact mem_closedBall'.1 this
  have : q ∈ closedBall (f x) (dist (f x) q) := mem_closedBall'.2 le_rfl
  rw [← hf.image_closedBall] at this
  obtain ⟨y, hy, rfl⟩ := this
  exact ⟨y, rfl, le_antisymm (mem_closedBall'.1 hy) (hle x y)⟩

theorem IsSubmetry.isWeakSubmetry (hf : IsSubmetry f) : IsWeakSubmetry f := by
  refine isWeakSubmetry_of hf.surjective (fun x y => ?_) fun x q r hr => ?_
  · have : f y ∈ f '' closedBall x (dist x y) := ⟨y, mem_closedBall'.2 le_rfl, rfl⟩
    rw [hf.image_closedBall] at this
    exact mem_closedBall'.1 this
  · obtain ⟨y, hy, hxy⟩ := hf.exists_dist_eq x q
    exact ⟨y, hy, hxy.trans_lt hr⟩

/-- A weak submetry is a submetry if points can be lifted with the same distance. -/
theorem IsWeakSubmetry.isSubmetry_of_exists (hf : IsWeakSubmetry f)
    (h : ∀ x q, ∃ y, f y = q ∧ dist x y ≤ dist (f x) q) : IsSubmetry f := by
  refine ⟨hf.surjective, fun x r => Subset.antisymm ?_ fun q hq => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact mem_closedBall.2 ((hf.dist_le y x).trans hy)
  · obtain ⟨y, rfl, hy⟩ := h x q
    exact ⟨y, mem_closedBall'.2 (hy.trans (mem_closedBall'.1 hq)), rfl⟩

theorem IsWeakSubmetry.lipschitzWith (hf : IsWeakSubmetry f) : LipschitzWith 1 f :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using hf.dist_le x y

theorem IsWeakSubmetry.continuous (hf : IsWeakSubmetry f) : Continuous f :=
  hf.lipschitzWith.continuous

/-- A weak submetry is an open map. -/
theorem IsWeakSubmetry.isOpenMap (hf : IsWeakSubmetry f) : IsOpenMap f := by
  refine IsOpenMap.of_nhds_le fun x => ?_
  rw [(nhds_basis_ball.map f).ge_iff]
  intro r hr
  rw [hf.image_ball]
  exact ball_mem_nhds _ hr

/-- The composition of two weak submetries. -/
theorem IsWeakSubmetry.comp {Z : Type*} [PseudoMetricSpace Z] {g : Y → Z} (hg : IsWeakSubmetry g)
    (hf : IsWeakSubmetry f) : IsWeakSubmetry (g ∘ f) :=
  ⟨hg.surjective.comp hf.surjective, fun x r => by
    rw [image_comp, hf.image_ball, hg.image_ball]; rfl⟩

/-- The projection to the metric quotient, in which points at distance zero are identified. -/
theorem isWeakSubmetry_separationQuotient :
    IsWeakSubmetry (SeparationQuotient.mk : Y → SeparationQuotient Y) :=
  isWeakSubmetry_of SeparationQuotient.surjective_mk
    (fun x y => (SeparationQuotient.dist_mk x y).le) fun x q r h => by
      obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
      exact ⟨y, rfl, by rwa [SeparationQuotient.dist_mk] at h⟩

/-! ### Completeness and lengths -/

/-- The image of a complete space under a weak submetry is complete. -/
theorem IsWeakSubmetry.completeSpace [CompleteSpace X] (hf : IsWeakSubmetry f) :
    CompleteSpace Y := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => by positivity) fun u hu => ?_
  -- lift the sequence step by step
  have hstep (n : ℕ) (x : {x : X // f x = u n}) :
      ∃ y : {y : X // f y = u (n + 1)}, dist (x : X) y < (1 / 2) ^ n := by
    obtain ⟨y, hy, h⟩ := hf.exists_dist_lt (x := x) (q := u (n + 1)) (r := (1 / 2) ^ n)
      (by rw [x.2]; exact hu n n (n + 1) le_rfl n.le_succ)
    exact ⟨⟨y, hy⟩, h⟩
  choose next hnext using hstep
  obtain ⟨x₀, hx₀⟩ := hf.surjective (u 0)
  let v : ∀ n, {x : X // f x = u n} := fun n => Nat.rec ⟨x₀, hx₀⟩ next n
  have hv (n : ℕ) : dist (v n).1 (v (n + 1)).1 ≤ 1 * (1 / 2) ^ n := by
    rw [one_mul]; exact (hnext n (v n)).le
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) hv)
  refine ⟨f x, ((hf.continuous.tendsto x).comp hx).congr fun n => (v n).2⟩

/-- The image of a length space under a weak submetry is a length space. -/
theorem IsWeakSubmetry.isLengthSpace [IsLengthSpace X] (hf : IsWeakSubmetry f) :
    IsLengthSpace Y := by
  refine IsLengthSpace.of_exists_eVariationOn_lt fun p q c hc => ?_
  obtain ⟨x, rfl⟩ := hf.surjective p
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  have hdt : d ≠ ∞ := (hdc.trans_le le_top).ne
  obtain ⟨y, rfl, hy⟩ := hf.exists_dist_lt (x := x) (q := q) (r := d.toReal)
    (by rw [edist_dist] at hd; exact (ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg hdt).1 hd)
  have hxy : edist x y < d := by
    rw [edist_dist]; exact (ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg hdt).2 hy
  rw [IsLengthSpace.edist_eq_iInf x y] at hxy
  simp only [iInf_lt_iff] at hxy
  obtain ⟨γ, hγ, hlen⟩ := hxy
  refine ⟨f ∘ γ, LengthStructures.isCurveJoining_comp hf.continuous hγ, lt_of_le_of_lt ?_
    (hlen.trans hdc)⟩
  simpa using (hf.lipschitzWith.lipschitzOnWith (s := univ)).comp_eVariationOn_le
    (mapsTo_univ γ (Icc 0 1))

/-- The image of a geodesic space under a submetry is a geodesic space. -/
theorem IsSubmetry.isGeodesicSpace [IsGeodesicSpace X] (hf : IsSubmetry f) :
    IsGeodesicSpace Y := by
  refine ⟨fun p q => ?_⟩
  obtain ⟨x, rfl⟩ := hf.surjective p
  obtain ⟨y, rfl, hy⟩ := hf.exists_dist_eq x q
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  refine ⟨f ∘ γ, isGeodesicSegment_of_dist_le_mul_abs (by simp [hγ.source]) (by simp [hγ.target])
    fun s hs t ht => (hf.isWeakSubmetry.dist_le _ _).trans ?_⟩
  rw [hγ.dist_eq s hs t ht, hy, mul_comm]

/-- The image of a locally compact space under a weak submetry is locally compact. -/
theorem IsWeakSubmetry.locallyCompactSpace [LocallyCompactSpace X] (hf : IsWeakSubmetry f) :
    LocallyCompactSpace Y :=
  (IsOpenQuotientMap.mk hf.surjective hf.continuous hf.isOpenMap).locallyCompactSpace

end Def

/-- A weak submetry from a proper space to a metric space is a submetry. -/
theorem IsWeakSubmetry.isSubmetry {X Y : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MetricSpace Y] {f : X → Y} (hf : IsWeakSubmetry f) : IsSubmetry f := by
  refine hf.isSubmetry_of_exists fun x q => ?_
  obtain ⟨y₀, hy₀⟩ := hf.surjective q
  obtain ⟨y, hy, h⟩ := (isClosed_singleton.preimage hf.continuous : IsClosed (f ⁻¹' {q}))
    |>.exists_infDist_eq_dist ⟨y₀, hy₀⟩ x
  refine ⟨y, hy, le_of_forall_gt fun r hr => ?_⟩
  obtain ⟨z, hz, hxz⟩ := hf.exists_dist_lt hr
  exact h ▸ (infDist_le_dist_of_mem (s := f ⁻¹' {q}) hz).trans_lt hxz

/-! ### Quadruples -/

variable {X Y : Type*} {κ : ℝ}

/-- The comparison angle does not decrease if the opposite side is replaced by a longer one. -/
theorem compAngle_le_compAngle_of_le {a b c c' : ℝ} (ha : 0 < curvatureSine κ a)
    (hb : 0 < curvatureSine κ b) (hc : 0 ≤ c) (hcc : c ≤ c') (h : √κ * c' ≤ π) :
    compAngle κ a b c ≤ compAngle κ a b c' :=
  arccos_le_arccos (by
    have := (compHav_le_compHav_iff ha hb hc (hc.trans hcc)
      ((mul_le_mul_of_nonneg_left hcc (sqrt_nonneg κ)).trans h) h).2 hcc
    linarith)

/-- If the quadruple condition holds for lifts of the points `a`, `b`, `c` whose distances from `p`
are almost the same, then it holds in the image. -/
private theorem IsWeakSubmetry.quadruple_le [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hf : IsWeakSubmetry f) {p : X} {a b c : Y} {ε : ℝ} (hε : 0 < ε)
    (H : ∀ a' b' c' : X, f a' = a → f b' = b → f c' = c → dist p a' < dist (f p) a + ε →
      dist p b' < dist (f p) b + ε → dist p c' < dist (f p) c + ε →
      (√κ * dist a' b' ≤ π ∧ √κ * dist b' c' ≤ π ∧ √κ * dist c' a' ≤ π) ∧
      (0 < dist p a' → 0 < dist p b' → 0 < dist p c' →
        compAngle κ (dist p a') (dist p b') (dist a' b') +
          compAngle κ (dist p b') (dist p c') (dist b' c') +
          compAngle κ (dist p c') (dist p a') (dist c' a') ≤ 2 * π))
    (hpa : 0 < dist (f p) a) (hpb : 0 < dist (f p) b) (hpc : 0 < dist (f p) c)
    (hab : √κ * (dist (f p) a + dist a b + dist b (f p)) < 2 * π)
    (hbc : √κ * (dist (f p) b + dist b c + dist c (f p)) < 2 * π)
    (hca : √κ * (dist (f p) c + dist c a + dist a (f p)) < 2 * π) :
    compAngle κ (dist (f p) a) (dist (f p) b) (dist a b) +
      compAngle κ (dist (f p) b) (dist (f p) c) (dist b c) +
      compAngle κ (dist (f p) c) (dist (f p) a) (dist c a) ≤ 2 * π := by
  -- lifts with an error that tends to zero
  have hlift (q : Y) : ∃ q' : ℕ → X, (∀ n, f (q' n) = q) ∧
      (∀ n, dist p (q' n) < dist (f p) q + ε) ∧
      Tendsto (fun n => dist p (q' n)) atTop (𝓝 (dist (f p) q)) := by
    have (n : ℕ) := hf.exists_dist_lt (x := p) (q := q)
      (r := dist (f p) q + ε * (1 / ((n : ℝ) + 1))) (by
        have : 0 < ε * (1 / ((n : ℝ) + 1)) := by positivity
        linarith)
    choose q' h1 h2 using this
    refine ⟨q', h1, fun n => (h2 n).trans_le ?_, ?_⟩
    · have h3 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds)
        (h := fun n : ℕ => dist (f p) q + ε * (1 / ((n : ℝ) + 1))) ?_
        (fun n => by simpa only [h1 n] using hf.dist_le p (q' n)) fun n => (h2 n).le
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε).const_add (dist (f p) q)
  obtain ⟨a', a1, a2, a3⟩ := hlift a
  obtain ⟨b', b1, b2, b3⟩ := hlift b
  obtain ⟨c', c1, c2, c3⟩ := hlift c
  have pa := sn_pos hpa (isModelTriangle_dist hab).lt₂
  have pb := sn_pos hpb (isModelTriangle_dist hbc).lt₂
  have pc := sn_pos hpc (isModelTriangle_dist hca).lt₂
  have hs : Continuous (curvatureSine κ) := (contDiff_curvatureSine κ).continuous
  refine le_of_tendsto (((tendsto_compAngle a3 b3 tendsto_const_nhds pa.ne' pb.ne').add
    (tendsto_compAngle b3 c3 tendsto_const_nhds pb.ne' pc.ne')).add
    (tendsto_compAngle c3 a3 tendsto_const_nhds pc.ne' pa.ne')) ?_
  filter_upwards [(tendsto_order.1 a3).1 0 hpa, (tendsto_order.1 b3).1 0 hpb,
    (tendsto_order.1 c3).1 0 hpc, (tendsto_order.1 ((hs.tendsto _).comp a3)).1 0 pa,
    (tendsto_order.1 ((hs.tendsto _).comp b3)).1 0 pb,
    (tendsto_order.1 ((hs.tendsto _).comp c3)).1 0 pc] with n ha hb hc sa sb sc
  obtain ⟨⟨d1, d2, d3⟩, h⟩ := H _ _ _ (a1 n) (b1 n) (c1 n) (a2 n) (b2 n) (c2 n)
  have e1 : dist a b ≤ dist (a' n) (b' n) := by simpa only [a1, b1] using hf.dist_le (a' n) (b' n)
  have e2 : dist b c ≤ dist (b' n) (c' n) := by simpa only [b1, c1] using hf.dist_le (b' n) (c' n)
  have e3 : dist c a ≤ dist (c' n) (a' n) := by simpa only [c1, a1] using hf.dist_le (c' n) (a' n)
  have := h ha hb hc
  have k1 := compAngle_le_compAngle_of_le sa sb dist_nonneg e1 d1
  have k2 := compAngle_le_compAngle_of_le sb sc dist_nonneg e2 d2
  have k3 := compAngle_le_compAngle_of_le sc sa dist_nonneg e3 d3
  linarith

/-- The image of an Alexandrov space of curvature at least `κ` under a weak submetry satisfies the
quadruple condition. -/
theorem IsWeakSubmetry.quadrupleOn_univ [MetricSpace X] [PseudoMetricSpace Y] [h : IsAlexandrov κ X]
    {f : X → Y} (hf : IsWeakSubmetry f) : QuadrupleOn κ (univ : Set Y) := by
  intro p _ a _ b _ c _
  obtain ⟨p, rfl⟩ := hf.surjective p
  exact hf.quadruple_le one_pos fun a' b' c' _ _ _ _ _ _ =>
    ⟨⟨h.sqrt_mul_dist_le _ _, h.sqrt_mul_dist_le _ _, h.sqrt_mul_dist_le _ _⟩,
      fun _ _ _ => h.quadruple κ p a' b' c'⟩

/-- If the quadruple condition holds near the points of `X`, then it holds near the points of the
image under a weak submetry. No shortest paths and no compactness are needed. -/
theorem IsWeakSubmetry.exists_quadrupleOn [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hf : IsWeakSubmetry f) (h : ∀ x : X, ∃ U ∈ 𝓝 x, QuadrupleOn κ U) (y : Y) :
    ∃ V ∈ 𝓝 y, QuadrupleOn κ V := by
  obtain ⟨x, rfl⟩ := hf.surjective y
  obtain ⟨U, hU, hq⟩ := h x
  obtain ⟨r₁, hr₁, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r₂, hr₂, hper⟩ := exists_ball_perimeter_lt κ x
  set r := min r₁ r₂ / 4
  have hr : 0 < r := by positivity
  have hsub₁ : ball x (4 * r) ⊆ U := (ball_subset_ball (by
    have := min_le_left r₁ r₂; simp only [r]; linarith)).trans hrU
  have hsub₂ : ball x (4 * r) ⊆ ball x r₂ := ball_subset_ball (by
    have := min_le_right r₁ r₂; simp only [r]; linarith)
  refine ⟨ball (f x) r, ball_mem_nhds _ hr, fun p hp a ha b hb c hc => ?_⟩
  rw [← hf.image_ball] at hp
  obtain ⟨p, hp, rfl⟩ := hp
  -- the lifts lie in the ball of radius `4 r`
  have hmem {q : Y} {q' : X} (hq : q ∈ ball (f x) r) (hd : dist p q' < dist (f p) q + r) :
      q' ∈ ball x (4 * r) := by
    have h1 := (hf.dist_le p x).trans_lt hp
    rw [mem_ball] at *
    linarith [dist_triangle_left q' x p, dist_triangle_right (f p) q (f x)]
  have hp' : p ∈ ball x (4 * r) := ball_subset_ball (by linarith) hp
  refine hf.quadruple_le hr fun a' b' c' _ _ _ h1 h2 h3 => ?_
  have ha' := hmem ha h1
  have hb' := hmem hb h2
  have hc' := hmem hc h3
  have hd {u v : X} (hu : u ∈ ball x (4 * r)) (hv : v ∈ ball x (4 * r)) : √κ * dist u v ≤ π := by
    have := hper u (hsub₂ hu) v (hsub₂ hv) u (hsub₂ hu)
    rw [dist_self, dist_comm v u] at this
    linarith
  exact ⟨⟨hd ha' hb', hd hb' hc', hd hc' ha'⟩, fun k1 k2 k3 =>
    hq p (hsub₁ hp') a' (hsub₁ ha') b' (hsub₁ hb') c' (hsub₁ hc') k1 k2 k3
      (hper _ (hsub₂ hp') _ (hsub₂ ha') _ (hsub₂ hb'))
      (hper _ (hsub₂ hp') _ (hsub₂ hb') _ (hsub₂ hc'))
      (hper _ (hsub₂ hp') _ (hsub₂ hc') _ (hsub₂ ha'))⟩

/-! ### Curvature bounds -/

variable [MetricSpace X] [MetricSpace Y] {f : X → Y}

/-- If `Y` is a geodesic space and the image of an Alexandrov space of curvature at least `κ` under
a weak submetry, then `Y` is an Alexandrov space of curvature at least `κ`. -/
theorem IsWeakSubmetry.isAlexandrov [h : IsAlexandrov κ X] [IsGeodesicSpace Y]
    (hf : IsWeakSubmetry f) : IsAlexandrov κ Y := by
  have := h.completeSpace
  have := hf.completeSpace
  refine (isAlexandrov_iff_quadrupleOn fun p q => ?_).2 hf.quadrupleOn_univ
  obtain ⟨x, rfl⟩ := hf.surjective p
  obtain ⟨y, rfl⟩ := hf.surjective q
  exact (mul_le_mul_of_nonneg_left (hf.dist_le x y) (sqrt_nonneg κ)).trans
    (h.sqrt_mul_dist_le x y)

/-- **Submetries preserve lower curvature bounds** in the large: the image of an Alexandrov space of
curvature at least `κ` under a submetry is an Alexandrov space of curvature at least `κ`. -/
theorem IsSubmetry.isAlexandrov [h : IsAlexandrov κ X] (hf : IsSubmetry f) : IsAlexandrov κ Y :=
  have := h.isGeodesicSpace
  have := hf.isGeodesicSpace
  hf.isWeakSubmetry.isAlexandrov

/-- **Weak submetries preserve lower curvature bounds** in the local sense: the image of a locally
compact length space of curvature at least `κ` has curvature at least `κ`. -/
theorem IsWeakSubmetry.curvatureGE [LocallyCompactSpace X] [IsLengthSpace X] [CurvatureGE κ X]
    (hf : IsWeakSubmetry f) : CurvatureGE κ Y :=
  have := hf.locallyCompactSpace
  have := hf.isLengthSpace
  curvatureGE_iff_quadrupleOn.2
    (hf.exists_quadrupleOn (curvatureGE_iff_quadrupleOn.1 inferInstance))

end TopComb.AlexandrovSpaces
