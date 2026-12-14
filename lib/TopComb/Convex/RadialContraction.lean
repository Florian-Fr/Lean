module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Tactic.Module
public import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Radial contractions, cones in the plane and unions of products

Three general tools for showing that subsets of real normed spaces are contractible, used for
Ilyukhin's lemmas on intersections of balls (Lemmas 4.3 and 4.4 of arXiv:2607.18447).

* **Radial contraction.** Let `Z` be an open set and `c` a point. If every ray from `c` meets `Z`
  in a convex set of parameters, and the cone of the points `w` whose ray from `c` meets `Z` is
  convex, then `Z`, if nonempty, is contractible
  (`TopComb.contractibleSpace_of_convex_radialCone`). A continuous choice of a parameter on each
  ray (a partition of unity, `exists_continuous_forall_mem_convex_of_local_const`) gives a map
  from the cone back to `Z`; `Z` is deformed along the rays onto its image, and the convex cone is
  contracted.
* **Cones in the plane.** In a two-dimensional space, a preconnected set `K` closed under positive
  scaling, not containing `0` and containing no pair `w, -w`, is convex
  (`TopComb.convex_of_isPreconnected_of_finrank_eq_two`).
* **Unions of products.** If `Y ⊆ D` and `W ⊆ T` with `D`, `T` convex and `W` star-convex about a
  point of `W`, then `(Y × T) ∪ (D × W)` is contractible (`TopComb.contractibleSpace_prod_union`):
  first the second coordinate is pushed to the center of `W`, then the first is contracted in
  `D`. It serves where one would glue two contractible open sets along a contractible
  intersection.

## Main results

* `TopComb.contractibleSpace_of_convex_radialCone`
* `TopComb.convex_radialCone`, `TopComb.convex_radialCone_of`
* `TopComb.convex_of_isPreconnected_of_finrank_eq_two`
* `TopComb.contractibleSpace_prod_union`
-/

@[expose] public section

noncomputable section

open Set Topology Module
open scoped unitInterval

namespace TopComb

/-- A homotopy given by a continuous map on `I × X`. -/
private theorem homotopic_of_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : I × X → Y) (hH : Continuous H) (h0 : ∀ x, H (0, x) = f x)
    (h1 : ∀ x, H (1, x) = g x) : f.Homotopic g :=
  ⟨⟨⟨H, hH⟩, h0, h1⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The parameters of a ray `τ ↦ c + τ • v` that lie in a convex set form a convex set. -/
theorem convex_ray_preimage {S : Set E} (hS : Convex ℝ S) (c v : E) :
    Convex ℝ {τ : ℝ | c + τ • v ∈ S} := by
  intro τ₁ h₁ τ₂ h₂ a b ha hb hab
  have := hS h₁ h₂ ha hb hab
  obtain rfl : b = 1 - a := by linarith
  show c + _ • v ∈ S
  convert this using 1
  module

/-- **The radial cone is convex.** If for any two points `p, q` of `Z` and any point `m` of the
segment `[p, q]`, the ray from `c` through `m` meets `Z`, then the cone of the points `w` whose
ray from `c` meets `Z` is convex. -/
theorem convex_radialCone_of {Z : Set E} {c : E}
    (h : ∀ p ∈ Z, ∀ q ∈ Z, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ τ : ℝ, 0 < τ ∧ c + τ • ((a • p + b • q) - c) ∈ Z) :
    Convex ℝ {w : E | ∃ τ : ℝ, 0 < τ ∧ c + τ • (w - c) ∈ Z} := by
  rintro w₁ ⟨τ₁, hτ₁, h₁⟩ w₂ ⟨τ₂, hτ₂, h₂⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have hD : 0 < a * τ₂ + (1 - a) * τ₁ := by
    rcases ha.eq_or_lt with h | h
    · rw [← h]; simpa using hτ₁
    · nlinarith [mul_pos h hτ₂, mul_nonneg hb hτ₁.le]
  obtain ⟨D, hDdef⟩ : ∃ D, D = a * τ₂ + (1 - a) * τ₁ := ⟨_, rfl⟩
  rw [← hDdef] at hD
  have hD' := hD.ne'
  have hτ₁' := hτ₁.ne'
  have hτ₂' := hτ₂.ne'
  obtain ⟨τ, hτ, hmem⟩ := h _ h₁ _ h₂ (a * τ₂ / D) ((1 - a) * τ₁ / D) (by positivity)
    (by positivity) (by field_simp; linarith)
  refine ⟨τ * τ₁ * τ₂ / D, by positivity, ?_⟩
  convert hmem using 2
  match_scalars <;> field_simp
  rw [hDdef]; ring

/-- The cone from `c` over a convex set is convex. -/
theorem convex_radialCone {S : Set E} (hS : Convex ℝ S) (c : E) :
    Convex ℝ {w : E | ∃ τ : ℝ, 0 < τ ∧ c + τ • (w - c) ∈ S} :=
  convex_radialCone_of fun p hp q hq a b ha hb hab ↦
    ⟨1, one_pos, by simpa using hS hp hq ha hb hab⟩

/-- **Radial contraction.** Let `Z` be a nonempty open set and `c` a point such that the
parameters `τ > 0` with `c + τ • (w - c) ∈ Z` form a convex set for every `w`, and the cone of the
points `w` for which this set is nonempty is convex. Then `Z` is contractible. -/
theorem contractibleSpace_of_convex_radialCone {Z : Set E} (hZ : IsOpen Z) (hne : Z.Nonempty)
    (c : E) (hfib : ∀ w : E, Convex ℝ {τ : ℝ | 0 < τ ∧ c + τ • (w - c) ∈ Z})
    (hcone : Convex ℝ {w : E | ∃ τ : ℝ, 0 < τ ∧ c + τ • (w - c) ∈ Z}) :
    ContractibleSpace Z := by
  set K := {w : E | ∃ τ : ℝ, 0 < τ ∧ c + τ • (w - c) ∈ Z} with hKdef
  have hZK : ∀ z ∈ Z, z ∈ K := fun z hz ↦ ⟨1, one_pos, by simpa using hz⟩
  -- A continuous choice of a parameter on each ray of the cone.
  obtain ⟨sec, hsec⟩ : ∃ sec : C(K, ℝ),
      ∀ w : K, sec w ∈ {τ : ℝ | 0 < τ ∧ c + τ • ((w : E) - c) ∈ Z} := by
    refine exists_continuous_forall_mem_convex_of_local_const (fun w ↦ hfib w) fun w ↦ ?_
    obtain ⟨τ, hτ, hmem⟩ := w.2
    refine ⟨τ, ?_⟩
    have hopen : IsOpen {w' : K | c + τ • ((w' : E) - c) ∈ Z} :=
      hZ.preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds hmem] with w' hw'
    exact ⟨hτ, hw'⟩
  -- The map from the cone back to `Z`.
  let φ : C(K, Z) := ⟨fun w ↦ ⟨c + sec w • ((w : E) - c), (hsec w).2⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  obtain ⟨z₀, hz₀⟩ := hne
  let ι : C(Z, K) := ⟨fun z ↦ ⟨z, hZK z z.2⟩, continuous_subtype_val.subtype_mk _⟩
  refine (contractible_iff_id_nullhomotopic Z).2 ⟨φ ⟨z₀, hZK z₀ hz₀⟩, ?_⟩
  refine ContinuousMap.Homotopic.trans (g := φ.comp ι) ?_ ?_
  · -- Along the rays, from the identity to `φ`.
    have hmem : ∀ p : I × Z, c + ((1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * sec (ι p.2)) •
        ((p.2 : E) - c) ∈ Z := by
      intro p
      have h1 : (1 : ℝ) ∈ {τ : ℝ | 0 < τ ∧ c + τ • ((p.2 : E) - c) ∈ Z} :=
        ⟨one_pos, by simp⟩
      exact (hfib p.2 h1 (hsec (ι p.2)) (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)).2
    refine homotopic_of_continuous (fun p ↦ ⟨_, hmem p⟩)
      (Continuous.subtype_mk (by fun_prop) _) (fun z ↦ ?_) (fun z ↦ ?_)
    · ext; simp
    · ext; simp [φ, ι]
  · -- Contract the convex cone.
    refine homotopic_of_continuous
      (fun p ↦ φ ⟨(1 - (p.1 : ℝ)) • (p.2 : E) + (p.1 : ℝ) • z₀,
        hcone (hZK _ p.2.2) (hZK _ hz₀) (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)⟩)
      (φ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)) (fun z ↦ ?_) (fun z ↦ ?_)
    · ext; simp [φ, ι]
    · ext; simp [φ]

/-- **Cones in the plane.** In a two-dimensional real normed space, a preconnected set `K` that is
closed under multiplication by positive scalars, does not contain `0` and contains no pair `w`,
`-w`, is convex. -/
theorem convex_of_isPreconnected_of_finrank_eq_two (h2 : finrank ℝ E = 2) {K : Set E}
    (hK : IsPreconnected K) (h0 : (0 : E) ∉ K) (hsmul : ∀ w ∈ K, ∀ s : ℝ, 0 < s → s • w ∈ K)
    (hanti : ∀ w ∈ K, -w ∉ K) : Convex ℝ K := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ h2
  set b := Module.finBasisOfFinrankEq ℝ E h2
  -- The determinant form `ω(u, v)`.
  let ω : E → E →ₗ[ℝ] ℝ := fun u ↦ b.coord 0 u • b.coord 1 - b.coord 1 u • b.coord 0
  have hω : ∀ u v, ω u v = b.coord 0 u * b.coord 1 v - b.coord 1 u * b.coord 0 v := by
    intro u v; simp [ω]
  have hωcont : ∀ u, Continuous (ω u) := fun u ↦ (ω u).continuous_of_finiteDimensional
  have hanti_ω : ∀ u v, ω v u = - ω u v := by intro u v; rw [hω, hω]; ring
  have hlin₁ : ∀ (s t : ℝ) (u u' v : E), ω (s • u + t • u') v = s * ω u v + t * ω u' v := by
    intro s t u u' v; rw [hω, hω, hω]; simp only [map_add, map_smul, smul_eq_mul]; ring
  have hsmul₂ : ∀ (s : ℝ) (u v : E), ω u (s • v) = s * ω u v := by
    intro s u v; rw [map_smul, smul_eq_mul]
  -- `ω(u, v) = 0` with `u ≠ 0` makes `v` a multiple of `u`.
  have hpar : ∀ u v, u ≠ 0 → ω u v = 0 → ∃ μ : ℝ, v = μ • u := by
    intro u v hu huv
    rw [hω] at huv
    have hu' : b.coord 0 u ≠ 0 ∨ b.coord 1 u ≠ 0 := by
      by_contra! hc
      apply hu
      refine b.ext_elem fun i ↦ ?_
      fin_cases i
      · simpa [Basis.coord_apply] using hc.1
      · simpa [Basis.coord_apply] using hc.2
    rcases hu' with hu0 | hu1
    · refine ⟨b.coord 0 v / b.coord 0 u, b.ext_elem fun i ↦ ?_⟩
      fin_cases i
      · simp only [Basis.coord_apply] at hu0 ⊢
        simp [map_smul]; field_simp
      · simp only [Basis.coord_apply] at hu0 huv ⊢
        simp [map_smul]; field_simp; linarith
    · refine ⟨b.coord 1 v / b.coord 1 u, b.ext_elem fun i ↦ ?_⟩
      fin_cases i
      · simp only [Basis.coord_apply] at hu1 huv ⊢
        simp [map_smul]; field_simp; linarith
      · simp only [Basis.coord_apply] at hu1 ⊢
        simp [map_smul]; field_simp
  have hne0 : ∀ w ∈ K, w ≠ 0 := fun w hw h ↦ h0 (h ▸ hw)
  -- A point on the line through `u` lies in `K` only as a positive multiple or a negative one.
  have hneg : ∀ w ∈ K, ∀ μ : ℝ, μ < 0 → μ • w ∉ K := by
    intro w hw μ hμ hμw
    apply hanti w hw
    have := hsmul _ hμw (-μ)⁻¹ (by simpa using hμ)
    rwa [smul_smul, show (-μ)⁻¹ * μ = -1 by rw [inv_neg, neg_mul, inv_mul_cancel₀ hμ.ne],
      neg_one_smul] at this
  have hpos : ∀ w, ∀ μ : ℝ, 0 < μ → μ • w ∈ K → w ∈ K := by
    intro w μ hμ hμw
    have := hsmul _ hμw μ⁻¹ (by positivity)
    rwa [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul] at this
  -- The main step, for `ω(p, q) > 0`.
  have main : ∀ p ∈ K, ∀ q ∈ K, 0 < ω p q → ∀ a c : ℝ, 0 < a → 0 < c → a + c = 1 →
      a • p + c • q ∈ K := by
    intro p hp q hq hpq a c ha hc hac
    by_contra hm
    set m := a • p + c • q with hmdef
    have hmω : ∀ y, ω m y = a * ω p y + c * ω q y := fun y ↦ hlin₁ a c p q y
    have hm0 : m ≠ 0 := by
      intro h
      have h₁ := hmω q
      have h₂ : ω m q = 0 := by rw [h, hω]; simp
      have h₃ : ω q q = 0 := by have := hanti_ω q q; linarith
      rw [h₂, h₃] at h₁
      nlinarith [mul_pos ha hpq]
    set U₁ := {y : E | 0 < ω m y ∧ 0 < ω p y}
    set U₂ := {y : E | ω p y < 0 ∧ 0 < ω q y} ∪ {y : E | ω m y < 0 ∧ ω q y < 0}
    have hU₁ : IsOpen U₁ :=
      (isOpen_lt continuous_const (hωcont m)).inter (isOpen_lt continuous_const (hωcont p))
    have hU₂ : IsOpen U₂ :=
      ((isOpen_lt (hωcont p) continuous_const).inter (isOpen_lt continuous_const (hωcont q))).union
        ((isOpen_lt (hωcont m) continuous_const).inter (isOpen_lt (hωcont q) continuous_const))
    have hqp : ω q p = - ω p q := hanti_ω p q
    have hpp : ω p p = 0 := by have := hanti_ω p p; linarith
    have hqq : ω q q = 0 := by have := hanti_ω q q; linarith
    have hcover : K ⊆ U₁ ∪ U₂ := by
      intro y hy
      have hα := hmω y
      rcases lt_trichotomy (ω p y) 0 with hβ | hβ | hβ
      · rcases lt_trichotomy (ω q y) 0 with hγ | hγ | hγ
        · exact Or.inr (Or.inr
            ⟨by nlinarith [mul_pos ha (neg_pos.2 hβ), mul_pos hc (neg_pos.2 hγ)], hγ⟩)
        · exfalso
          obtain ⟨μ, rfl⟩ := hpar q y (hne0 q hq) hγ
          rw [hsmul₂] at hβ
          rcases lt_trichotomy μ 0 with hμ | hμ | hμ
          · exact hneg q hq μ hμ hy
          · subst hμ; exact hne0 _ hy (zero_smul ℝ q)
          · nlinarith
        · exact Or.inr (Or.inl ⟨hβ, hγ⟩)
      · obtain ⟨μ, rfl⟩ := hpar p y (hne0 p hp) hβ
        rcases lt_trichotomy μ 0 with hμ | hμ | hμ
        · exact (hneg p hp μ hμ hy).elim
        · subst hμ; exact (hne0 _ hy (zero_smul ℝ p)).elim
        · have h1 : ω m (μ • p) < 0 := by
            rw [hsmul₂, hmω, hpp, hqp]; nlinarith [mul_pos hμ (mul_pos hc hpq)]
          have h2 : ω q (μ • p) < 0 := by rw [hsmul₂, hqp]; nlinarith
          exact Or.inr (Or.inr ⟨h1, h2⟩)
      · rcases lt_trichotomy (ω m y) 0 with hα' | hα' | hα'
        · exact Or.inr (Or.inr ⟨hα', by nlinarith [mul_pos ha hβ]⟩)
        · exfalso
          obtain ⟨μ, rfl⟩ := hpar m y hm0 hα'
          rw [hsmul₂, hanti_ω m p, hmω, hpp, hqp] at hβ
          rcases lt_trichotomy μ 0 with hμ | hμ | hμ
          · nlinarith [mul_pos (neg_pos.2 hμ) (mul_pos hc hpq)]
          · subst hμ; exact hne0 _ hy (zero_smul ℝ m)
          · exact hm (hpos m μ hμ hy)
        · exact Or.inl ⟨hα', hβ⟩
    have hq₁ : q ∈ U₁ := ⟨by rw [hmω, hqq]; nlinarith, hpq⟩
    have hp₂ : p ∈ U₂ := Or.inr ⟨by rw [hmω, hpp, hqp]; nlinarith, by rw [hqp]; linarith⟩
    obtain ⟨y, -, hy₁, hy₂⟩ := hK U₁ U₂ hU₁ hU₂ hcover ⟨q, hq, hq₁⟩ ⟨p, hp, hp₂⟩
    rcases hy₂ with h | h
    · linarith [hy₁.2, h.1]
    · linarith [hy₁.1, h.1]
  intro p hp q hq a c ha hc hac
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hac; subst hac; simpa using hq
  rcases hc.eq_or_lt with rfl | hc'
  · rw [add_zero] at hac; subst hac; simpa using hp
  rcases lt_trichotomy (ω p q) 0 with hpq | hpq | hpq
  · rw [add_comm]
    exact main q hq p hp (by rw [hanti_ω]; linarith) c a hc' ha' (by linarith)
  · obtain ⟨μ, rfl⟩ := hpar p q (hne0 p hp) hpq
    rcases lt_trichotomy μ 0 with hμ | hμ | hμ
    · exact (hneg p hp μ hμ hq).elim
    · subst hμ; exact (hne0 _ hq (zero_smul ℝ p)).elim
    · rw [smul_smul, ← add_smul]
      exact hsmul p hp _ (by positivity)
  · exact main p hp q hq hpq a c ha' hc' hac

/-- **Unions of products.** Let `Y ⊆ D` and `W ⊆ T`, with `D` and `T` convex, `D` nonempty and
`W` star-convex about a point `z₀ ∈ W`. Then `(Y × T) ∪ (D × W)` is contractible: the second
coordinate is pushed to `z₀` (which keeps both pieces), and then the first is contracted in `D`. -/
theorem contractibleSpace_prod_union {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D Y : Set E} {T W : Set F} {z₀ : F} (hYD : Y ⊆ D) (hWI : W ⊆ T) (hD : Convex ℝ D)
    (hT : Convex ℝ T) (hW : StarConvex ℝ z₀ W) (hz₀ : z₀ ∈ W) (hDne : D.Nonempty) :
    ContractibleSpace ↥(Y ×ˢ T ∪ D ×ˢ W) := by
  set S := Y ×ˢ T ∪ D ×ˢ W with hS
  obtain ⟨u₀, hu₀⟩ := hDne
  have hfst : ∀ p : S, (p : E × F).1 ∈ D := by
    rintro ⟨p, hp | hp⟩
    exacts [hYD hp.1, hp.1]
  have h₁ : ∀ p : I × S,
      ((p.2 : E × F).1, (p.1 : ℝ) • z₀ + (1 - (p.1 : ℝ)) • (p.2 : E × F).2) ∈ S := by
    rintro ⟨s, ⟨p, hp | hp⟩⟩
    · exact Or.inl ⟨hp.1, hT (hWI hz₀) hp.2 s.2.1 (sub_nonneg.2 s.2.2) (by ring)⟩
    · exact Or.inr ⟨hp.1, hW hp.2 s.2.1 (sub_nonneg.2 s.2.2) (by ring)⟩
  have h₂ : ∀ p : I × S,
      ((1 - (p.1 : ℝ)) • (p.2 : E × F).1 + (p.1 : ℝ) • u₀, z₀) ∈ S := fun p ↦
    Or.inr ⟨hD (hfst p.2) hu₀ (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring), hz₀⟩
  let g : C(S, S) := ⟨fun p ↦ ⟨((p : E × F).1, z₀), Or.inr ⟨hfst p, hz₀⟩⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  refine (contractible_iff_id_nullhomotopic S).2 ⟨⟨(u₀, z₀), Or.inr ⟨hu₀, hz₀⟩⟩, ?_⟩
  refine ContinuousMap.Homotopic.trans (g := g) ?_ ?_
  · refine homotopic_of_continuous (fun p ↦ ⟨_, h₁ p⟩) (Continuous.subtype_mk (by fun_prop) _)
      (fun p ↦ ?_) (fun p ↦ ?_)
    · ext <;> simp
    · ext <;> simp [g]
  · refine homotopic_of_continuous (fun p ↦ ⟨_, h₂ p⟩) (Continuous.subtype_mk (by fun_prop) _)
      (fun p ↦ ?_) (fun p ↦ ?_)
    · ext <;> simp [g]
    · ext <;> simp

end TopComb
