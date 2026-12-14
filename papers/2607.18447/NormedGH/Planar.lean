module

public import NormedGH.Intersection
public import TopComb.Convex.RadialContraction

/-!
# Lemma 4.3: normed planes have the intersection property

Lemma 4.3 of arXiv:2607.18447, proved by D. A. Ilyukhin (arXiv:2606.27583): every
two-dimensional normed space satisfies the intersection property. More precisely, for a nonempty
finite family of open balls `B(xᵢ; rᵢ)` with `rᵢ < R`, the set `(⋂ᵢ B(xᵢ; rᵢ)) ∖ B̄(0; R)` is
empty or contractible. The proof follows Ilyukhin:

* **One ball** (`contractibleSpace_ball_diff_closedBall`, any dimension). The homothety `H` with
  ratio `λ = R / r > 1` that maps `B̄(x; r)` onto `B̄(0; R)` has its center `c` outside `B̄(x; r)`
  when `B(x; r) ∖ B̄(0; R)` is nonempty. Every ray from `c` that meets `B(x; r)` meets
  `B(x; r) ∖ B̄(0; R)` in an interval (just after it enters the ball), so the radial contraction
  from `c` applies (`TopComb.contractibleSpace_of_convex_radialCone`).
* **The convex cone property in the plane** (`convex_cone_ball_diff_closedBall`). The cone from
  `0` over `B(x; r) ∖ B̄(0; R)` is preconnected (by the previous step) and contains no pair of
  opposite directions (two such points would be more than `2R` apart, inside a ball of radius
  `r < R`); in the plane, such a cone is convex
  (`TopComb.convex_of_isPreconnected_of_finrank_eq_two`).
* **Several balls.** A ray from `0` through a point of the segment between two points of
  `(⋂ᵢ B(xᵢ; rᵢ)) ∖ B̄(0; R)` meets each `B(xᵢ; rᵢ) ∖ B̄(0; R)`; the smallest of these parameters
  gives a point of the intersection outside `B̄(0; R)`. So the cone from `0` is convex, and the
  radial contraction from `0` applies.

Ilyukhin contracts each ray segment to its midpoint, using the continuity of entry and exit times;
here a continuous choice of a point on each ray comes from a partition of unity instead.
-/

@[expose] public section

noncomputable section

open Metric Set Module

namespace NormedGH

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A point of the open segment from a point of `B̄(x; r)` to a point of `B(x; r)`, or the second
endpoint, lies in `B(x; r)`. -/
private lemma mem_ball_of_mem_closedBall_of_mem_ball {x a b : V} {r θ : ℝ} (ha : a ∈ closedBall x r)
    (hb : b ∈ ball x r) (h0 : 0 < θ) (h1 : θ ≤ 1) : (1 - θ) • a + θ • b ∈ ball x r := by
  rw [mem_closedBall, dist_eq_norm] at ha
  rw [mem_ball, dist_eq_norm] at hb ⊢
  have : (1 - θ) • a + θ • b - x = (1 - θ) • (a - x) + θ • (b - x) := by module
  rw [this]
  calc ‖(1 - θ) • (a - x) + θ • (b - x)‖ ≤ (1 - θ) * ‖a - x‖ + θ * ‖b - x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0.le]
    _ < r := by nlinarith

/-- **One ball** (Lemma 3.1 of D. A. Ilyukhin, arXiv:2606.27583, for balls centered at `0`). In
a real normed space, for `r < R` the set `B(x; r) ∖ B̄(0; R)`, if nonempty, is contractible. -/
theorem contractibleSpace_ball_diff_closedBall {x : V} {r R : ℝ} (hrR : r < R)
    (hne : (ball x r \ closedBall (0 : V) R).Nonempty) :
    ContractibleSpace ↥(ball x r \ closedBall (0 : V) R) := by
  obtain ⟨y₀, hy₀A, hy₀B⟩ := hne
  have hr : 0 < r := pos_of_mem_ball hy₀A
  set l := R / r with hl
  have hl1 : 1 < l := (one_lt_div hr).2 hrR
  have hR : R = l * r := by rw [hl, div_mul_cancel₀ _ hr.ne']
  -- The center `c` of the homothety `y ↦ c + l • (y - c)` taking `B̄(x; r)` onto `B̄(0; R)`.
  set c : V := (l / (l - 1)) • x with hcdef
  have hnorm : ∀ y : V, ‖c + l • (y - c)‖ = l * ‖y - x‖ := by
    intro y
    have : c + l • (y - c) = l • (y - x) := by
      rw [hcdef]
      have : l - 1 ≠ 0 := by linarith
      match_scalars <;> field_simp
      ring
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
  have hB : ∀ (v : V) (s : ℝ),
      c + s • v ∈ closedBall (0 : V) R ↔ c + (s / l) • v ∈ closedBall x r := by
    intro v s
    have h : c + s • v = c + l • ((c + (s / l) • v) - c) := by
      rw [add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ (by linarith : l ≠ 0)]
    rw [mem_closedBall, mem_closedBall, dist_zero_right, h, hnorm, dist_eq_norm, hR]
    constructor
    · intro h'; exact le_of_mul_le_mul_left h' (by linarith)
    · intro h'; exact mul_le_mul_of_nonneg_left h' (by linarith)
  -- `c` lies outside `B̄(x; r)`, since otherwise `B(x; r) ⊆ B̄(0; R)`.
  have hc : c ∉ closedBall x r := by
    intro hc
    apply hy₀B
    have h1 : c + (1 : ℝ) • (y₀ - c) = y₀ := by rw [one_smul, add_sub_cancel]
    rw [← h1, hB]
    have := (convex_closedBall x r) hc (ball_subset_closedBall hy₀A)
      (a := 1 - 1 / l) (b := 1 / l) (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
      (by positivity) (by ring)
    convert this using 1
    module
  have hrayA := fun v ↦
    convex_iff_ordConnected.1 (TopComb.convex_ray_preimage (convex_ball x r) c v)
  have hrayB := fun v ↦
    convex_iff_ordConnected.1 (TopComb.convex_ray_preimage (convex_closedBall x r) c v)
  refine TopComb.contractibleSpace_of_convex_radialCone (isOpen_ball.sdiff isClosed_closedBall)
    ⟨y₀, hy₀A, hy₀B⟩ c (fun w ↦ ?_) ?_
  · -- On each ray from `c`, the set is an interval.
    refine convex_iff_ordConnected.2 ⟨fun τ₁ h₁ τ₃ h₃ τ₂ hτ₂ ↦ ⟨h₁.1.trans_le hτ₂.1, ?_, ?_⟩⟩
    · exact (hrayA (w - c)).out h₁.2.1 h₃.2.1 hτ₂
    · intro hB₂
      apply h₃.2.2
      rw [hB] at hB₂ ⊢
      have hτ₃ : 0 ≤ τ₃ := h₁.1.le.trans (hτ₂.1.trans hτ₂.2)
      exact (hrayB (w - c)).out hB₂ (ball_subset_closedBall h₃.2.1)
        ⟨div_le_div_of_nonneg_right hτ₂.2 (by linarith), div_le_self hτ₃ hl1.le⟩
  · -- The cone from `c` is the cone over `B(x; r)`, which is convex.
    convert TopComb.convex_radialCone (convex_ball x r) c using 1
    ext w
    refine ⟨fun ⟨τ, hτ, hmem⟩ ↦ ⟨τ, hτ, hmem.1⟩, fun ⟨τ₀, hτ₀, hmem⟩ ↦ ?_⟩
    set v := w - c
    -- The entry parameter `t₁` of the ray into `B̄(x; r)`.
    set T := {τ : ℝ | c + τ • v ∈ closedBall x r} ∩ Icc 0 τ₀ with hT
    have hTc : IsCompact T :=
      isCompact_Icc.inter_left (isClosed_closedBall.preimage (by fun_prop))
    obtain ⟨t₁, ⟨ht₁B, ht₁0, ht₁τ⟩, ht₁min⟩ :=
      hTc.exists_isLeast ⟨τ₀, ball_subset_closedBall hmem, hτ₀.le, le_rfl⟩
    have ht₁pos : 0 < t₁ := by
      refine lt_of_le_of_ne ht₁0 fun h ↦ hc ?_
      rw [← h] at ht₁B
      simpa using ht₁B
    set s := min τ₀ ((1 + l) * t₁ / 2) with hs
    have hspos : 0 < s := lt_min hτ₀ (by positivity)
    have hsl : s / l < t₁ := by
      rw [div_lt_iff₀ (by linarith)]
      calc s ≤ (1 + l) * t₁ / 2 := min_le_right _ _
        _ < t₁ * l := by nlinarith
    refine ⟨s, hspos, ?_, ?_⟩
    · rcases min_cases τ₀ ((1 + l) * t₁ / 2) with ⟨h, -⟩ | ⟨h, hlt⟩
      · rw [← hs, h] at *; exact hmem
      · rw [← hs] at h
        have hts : t₁ < s := by rw [h]; nlinarith
        have hτt : t₁ < τ₀ := by rw [← h] at hlt; linarith
        set θ := (s - t₁) / (τ₀ - t₁)
        have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
        have hθ1 : θ ≤ 1 :=
          (div_le_one (by linarith)).2 (by linarith [min_le_left τ₀ ((1 + l) * t₁ / 2)])
        have := mem_ball_of_mem_closedBall_of_mem_ball ht₁B hmem hθ0 hθ1
        convert this using 1
        have : τ₀ - t₁ ≠ 0 := by linarith
        match_scalars <;> simp only [θ] <;> field_simp <;> ring
    · rw [hB]
      intro hmem'
      have := ht₁min ⟨hmem', by positivity, (div_le_self hspos.le hl1.le).trans (min_le_left _ _)⟩
      linarith

/-- **The convex cone property of normed planes** (Lemma 3.3 of D. A. Ilyukhin, arXiv:2606.27583,
for balls centered at `0`). In a two-dimensional real normed space, for `r < R` the cone
from `0` over `B(x; r) ∖ B̄(0; R)` is convex. -/
theorem convex_cone_ball_diff_closedBall (h2 : finrank ℝ V = 2) {x : V} {r R : ℝ}
    (hrR : r < R) :
    Convex ℝ {w : V | ∃ τ : ℝ, 0 < τ ∧ τ • w ∈ ball x r \ closedBall (0 : V) R} := by
  set Z := ball x r \ closedBall (0 : V) R with hZ
  rcases Z.eq_empty_or_nonempty with hZe | hZne
  · have : {w : V | ∃ τ : ℝ, 0 < τ ∧ τ • w ∈ Z} = ∅ := by
      rw [hZe]; simp
    rw [this]
    exact convex_empty
  have hr : 0 < r := pos_of_mem_ball hZne.some_mem.1
  have hZc : ContractibleSpace Z := contractibleSpace_ball_diff_closedBall hrR hZne
  have hZp : IsPreconnected Z := isPreconnected_iff_preconnectedSpace.2 inferInstance
  refine TopComb.convex_of_isPreconnected_of_finrank_eq_two h2 ?_ ?_ ?_ ?_
  · -- The cone is the image of `(0, ∞) × Z` under `(s, z) ↦ s • z`.
    have : {w : V | ∃ τ : ℝ, 0 < τ ∧ τ • w ∈ Z} =
        (fun p : ℝ × V ↦ p.1 • p.2) '' (Ioi 0 ×ˢ Z) := by
      ext w
      constructor
      · rintro ⟨τ, hτ, hmem⟩
        exact ⟨(τ⁻¹, τ • w), ⟨inv_pos.2 hτ, hmem⟩, by simp [smul_smul, inv_mul_cancel₀ hτ.ne']⟩
      · rintro ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
        refine ⟨s⁻¹, inv_pos.2 hs, ?_⟩
        simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hs)] using hz
    rw [this]
    exact (isPreconnected_Ioi.prod hZp).image _ (by fun_prop)
  · rintro ⟨τ, -, -, h0⟩
    exact h0 (by simp [smul_zero]; linarith)
  · rintro w ⟨τ, hτ, hmem⟩ s hs
    exact ⟨τ / s, by positivity, by rwa [smul_smul, div_mul_cancel₀ _ hs.ne']⟩
  · -- No two opposite directions: such points would be more than `2R` apart.
    rintro w ⟨τ₁, hτ₁, hA₁, hB₁⟩ ⟨τ₂, hτ₂, hA₂, hB₂⟩
    rw [mem_closedBall, dist_zero_right, not_le] at hB₁ hB₂
    rw [mem_ball] at hA₁ hA₂
    have hd : dist (τ₁ • w) (τ₂ • -w) = ‖τ₁ • w‖ + ‖τ₂ • -w‖ := by
      have e : τ₁ • w - τ₂ • -w = (τ₁ + τ₂) • w := by module
      rw [dist_eq_norm, e, smul_neg, norm_neg, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hτ₁.le,
        Real.norm_of_nonneg hτ₂.le, add_mul]
    have := dist_triangle (τ₁ • w) x (τ₂ • -w)
    rw [dist_comm x] at this
    linarith

/-- **Intersections of balls in the plane** (Theorem 3.5 of D. A. Ilyukhin, arXiv:2606.27583). In
a two-dimensional real normed space, for a nonempty finite family of open balls `B(xᵢ; rᵢ)` with
`rᵢ < R`, the set `(⋂ᵢ B(xᵢ; rᵢ)) ∖ B̄(0; R)`, if nonempty, is contractible. -/
theorem contractibleSpace_iInter_ball_diff_closedBall_of_finrank_eq_two (h2 : finrank ℝ V = 2)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → V) (r : ι → ℝ) {R : ℝ}
    (hr : ∀ i ∈ s, r i < R) (hne : ((⋂ i ∈ s, ball (x i) (r i)) \ closedBall 0 R).Nonempty) :
    ContractibleSpace ↥((⋂ i ∈ s, ball (x i) (r i)) \ closedBall 0 R) := by
  set A := ⋂ i ∈ s, ball (x i) (r i) with hAdef
  have hAc : Convex ℝ A := convex_iInter₂ fun _ _ ↦ convex_ball _ _
  obtain ⟨i₀, hi₀⟩ := hs
  have hR : 0 < R := by
    obtain ⟨z, hz, -⟩ := hne
    exact (pos_of_mem_ball (mem_iInter₂.1 hz i₀ hi₀)).trans (hr i₀ hi₀)
  have hray := fun w : V ↦ convex_iff_ordConnected.1 (TopComb.convex_ray_preimage hAc 0 w)
  refine TopComb.contractibleSpace_of_convex_radialCone
    ((isOpen_biInter_finset fun i _ ↦ isOpen_ball).sdiff isClosed_closedBall) hne 0
    (fun w ↦ ?_) (TopComb.convex_radialCone_of ?_)
  · -- On each ray from `0`, the set is an interval.
    refine convex_iff_ordConnected.2 ⟨fun τ₁ h₁ τ₃ h₃ τ₂ hτ₂ ↦ ⟨h₁.1.trans_le hτ₂.1, ?_, ?_⟩⟩
    · exact (hray _).out h₁.2.1 h₃.2.1 hτ₂
    · have h₁' := h₁.2.2
      simp only [mem_closedBall, dist_zero_right, not_le, zero_add, sub_zero, norm_smul,
        Real.norm_of_nonneg h₁.1.le] at h₁' ⊢
      rw [Real.norm_of_nonneg (h₁.1.le.trans hτ₂.1)]
      nlinarith [norm_nonneg w, hτ₂.1]
  · -- The ray through a point of a segment of the set meets the set.
    intro p hp q hq a b ha hb hab
    set m := a • p + b • q with hm
    simp only [zero_add, sub_zero]
    have hmA : m ∈ A := hAc hp.1 hq.1 ha hb hab
    by_cases hmR : R < ‖m‖
    · exact ⟨1, one_pos, by simpa [mem_closedBall] using And.intro hmA hmR⟩
    replace hmR := not_lt.1 hmR
    -- For each ball, a parameter `τᵢ` with `τᵢ • m ∈ B(xᵢ; rᵢ) ∖ B̄(0; R)`.
    have hcone : ∀ i, ∃ τ : ℝ, i ∈ s →
        0 < τ ∧ τ • m ∈ ball (x i) (r i) \ closedBall (0 : V) R := by
      intro i
      by_cases hi : i ∈ s
      · have hpi : p ∈ ball (x i) (r i) \ closedBall (0 : V) R := ⟨mem_iInter₂.1 hp.1 i hi, hp.2⟩
        have hqi : q ∈ ball (x i) (r i) \ closedBall (0 : V) R := ⟨mem_iInter₂.1 hq.1 i hi, hq.2⟩
        obtain ⟨τ, hτ, hmem⟩ := convex_cone_ball_diff_closedBall h2 (hr i hi)
          ⟨1, one_pos, by simpa using hpi⟩ ⟨1, one_pos, by simpa using hqi⟩ ha hb hab
        exact ⟨τ, fun _ ↦ ⟨hτ, hmem⟩⟩
      · exact ⟨1, fun h ↦ absurd h hi⟩
    choose τ hτ using hcone
    obtain ⟨j, hj, hjmin⟩ := s.exists_min_image τ ⟨i₀, hi₀⟩
    obtain ⟨hτj, hAj, hBj⟩ := hτ j hj
    rw [mem_closedBall, dist_zero_right, not_le, norm_smul, Real.norm_of_nonneg hτj.le] at hBj
    have h1τ : 1 ≤ τ j := by
      by_contra h
      replace h := not_le.1 h
      nlinarith [norm_nonneg m]
    refine ⟨τ j, hτj, mem_iInter₂.2 fun i hi ↦ ?_, ?_⟩
    · have h1 : (1 : ℝ) ∈ {t : ℝ | (0 : V) + t • m ∈ ball (x i) (r i)} := by
        simpa using mem_iInter₂.1 hmA i hi
      have h2 : τ i ∈ {t : ℝ | (0 : V) + t • m ∈ ball (x i) (r i)} := by
        simpa using (hτ i hi).2.1
      have := (convex_iff_ordConnected.1
        (TopComb.convex_ray_preimage (convex_ball (x i) (r i)) 0 m)).out h1 h2 ⟨h1τ, hjmin i hi⟩
      simpa using this
    · rw [mem_closedBall, dist_zero_right, not_le, norm_smul, Real.norm_of_nonneg hτj.le]
      exact hBj

/-- **Lemma 4.3 of arXiv:2607.18447** (D. A. Ilyukhin). Every two-dimensional real normed space
satisfies the intersection property, with `t = ρ`. -/
theorem lemma_4_3 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (hV : finrank ℝ V = 2) :
    IntersectionProperty V := by
  intro ρ hρ
  refine ⟨ρ, hρ, fun t' ht' B hB hBρ ↦ ?_⟩
  rcases eq_empty_or_nonempty ((⋂ p ∈ B, ball p.1 p.2) \ closedBall (0 : V) t') with h | h
  · exact Or.inl h
  · exact Or.inr (contractibleSpace_iInter_ball_diff_closedBall_of_finrank_eq_two hV B hB
      Prod.fst Prod.snd (fun p hp ↦ (hBρ p hp).trans_lt ht') h)

end NormedGH
