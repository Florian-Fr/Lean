module

public import TopComb.Index.EquivHopf.RadialAction
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The join of a linear action and an action by homeomorphisms on spheres

Let a group `G` act by linear isometries on `A` and by homeomorphisms on the unit sphere `S(B)`,
where `A` and `B` are real inner product spaces. The unit sphere of the orthogonal sum `A ⊕ B` is
the join `S(A) * S(B)`, and `G` acts on it by the join of the two actions:
`g • (r u, s v) = (r (g u), s (g v))` for `u ∈ S(A)`, `v ∈ S(B)` and `r, s ≥ 0`. This action is used
in Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, §5.3 (p. 115).

* `TopComb.joinSphereAction`: the action on the unit sphere of `A ⊕ B`.
* `TopComb.joinSphereAction_smul`: its values on the points `(r u, s v)`.
* `TopComb.continuousConstSMul_joinSphereAction`: continuity.
* `TopComb.eq_one_or_snd_eq_zero`: if `G` acts freely on `S(B)`, a nontrivial element fixes only
  points of `S(A)`.
-/

@[expose] public section

noncomputable section

open Metric

namespace TopComb

open EquivHopf

section Radial

variable {G B : Type*} [Group G] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [MulAction G (sphere (0 : B) 1)] [ContinuousConstSMul G (sphere (0 : B) 1)]

/-- The radial extension of an action on the unit sphere to the vector space. -/
def radialSMul (g : G) : B ≃ₜ B :=
  radialHomeomorph (Homeomorph.smul g)

theorem radialSMul_zero (g : G) : radialSMul g (0 : B) = 0 :=
  radialHomeomorph_zero _

theorem radialSMul_smul (g : G) {r : ℝ} (hr : 0 ≤ r) (v : sphere (0 : B) 1) :
    radialSMul g (r • (v : B)) = r • ((g • v : sphere (0 : B) 1) : B) :=
  radialHomeomorph_smul _ hr v

omit [MulAction G (sphere (0 : B) 1)] [ContinuousConstSMul G (sphere (0 : B) 1)] in
/-- Every vector is zero or a positive multiple of a vector of norm one. -/
theorem eq_zero_or_exists_smul_sphere (y : B) :
    y = 0 ∨ ∃ (r : ℝ) (v : sphere (0 : B) 1), 0 < r ∧ y = r • (v : B) := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  have hn := norm_ne_zero_iff.mpr h
  exact ⟨‖y‖, ⟨‖y‖⁻¹ • y, by simp [norm_smul, hn]⟩, norm_pos_iff.mpr h, (smul_inv_smul₀ hn y).symm⟩

theorem norm_radialSMul (g : G) (y : B) : ‖radialSMul g y‖ = ‖y‖ := by
  obtain rfl | ⟨r, v, hr, rfl⟩ := eq_zero_or_exists_smul_sphere y
  · rw [radialSMul_zero]
  · rw [radialSMul_smul g hr.le, norm_smul, norm_smul, mem_sphere_zero_iff_norm.mp v.2,
      mem_sphere_zero_iff_norm.mp (g • v).2]

theorem radialSMul_one (y : B) : radialSMul (1 : G) y = y := by
  obtain rfl | ⟨r, v, hr, rfl⟩ := eq_zero_or_exists_smul_sphere y
  · exact radialSMul_zero 1
  · rw [radialSMul_smul 1 hr.le, one_smul]

theorem radialSMul_mul (g h : G) (y : B) :
    radialSMul (g * h) y = radialSMul g (radialSMul h y) := by
  obtain rfl | ⟨r, v, hr, rfl⟩ := eq_zero_or_exists_smul_sphere y
  · rw [radialSMul_zero, radialSMul_zero, radialSMul_zero]
  · rw [radialSMul_smul _ hr.le, radialSMul_smul _ hr.le, radialSMul_smul _ hr.le, mul_smul]

/-- For a free action on the sphere a nontrivial element fixes only the zero vector. -/
theorem eq_one_or_eq_zero_of_radialSMul_eq
    (hfree : ∀ (g : G) (v : sphere (0 : B) 1), g • v = v → g = 1) {g : G} {y : B}
    (h : radialSMul g y = y) : g = 1 ∨ y = 0 := by
  obtain rfl | ⟨r, v, hr, rfl⟩ := eq_zero_or_exists_smul_sphere y
  · exact Or.inr rfl
  · refine Or.inl (hfree g v (Subtype.ext ?_))
    rw [radialSMul_smul g hr.le] at h
    exact smul_right_injective B hr.ne' h

end Radial

variable {G A B : Type*} [Group G] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] (ρ : G →* (A ≃ₗᵢ[ℝ] A))
  [MulAction G (sphere (0 : B) 1)] [ContinuousConstSMul G (sphere (0 : B) 1)]

/-- **The join of a linear action on `S(A)` and an action on `S(B)`**, as an action on the unit
sphere of the orthogonal sum `A ⊕ B` (Kushkuley and Balanov, p. 115). -/
@[instance_reducible]
def joinSphereAction : MulAction G (sphere (0 : WithLp 2 (A × B)) 1) where
  smul g x := ⟨WithLp.toLp 2 (ρ g x.1.fst, radialSMul g x.1.snd), by
    have h := mem_sphere_zero_iff_norm.mp x.2
    rw [WithLp.prod_norm_eq_of_L2] at h
    rw [mem_sphere_zero_iff_norm, WithLp.prod_norm_eq_of_L2]
    simpa [norm_radialSMul] using h⟩
  one_smul x := by
    apply Subtype.ext
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext (by change ρ 1 _ = _; rw [map_one]; rfl) (radialSMul_one _)
  mul_smul g h x := by
    apply Subtype.ext
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext (by change ρ (g * h) _ = _; rw [map_mul]; rfl) (radialSMul_mul g h _)

theorem joinSphereAction_fst (g : G) (x : sphere (0 : WithLp 2 (A × B)) 1) :
    letI := joinSphereAction (B := B) ρ
    (g • x).1.fst = ρ g x.1.fst :=
  rfl

theorem joinSphereAction_snd (g : G) (x : sphere (0 : WithLp 2 (A × B)) 1) :
    letI := joinSphereAction (B := B) ρ
    (g • x).1.snd = radialSMul g x.1.snd :=
  rfl

/-- **The values of the join action** on the point `(r u, s v)` of the join. -/
theorem joinSphereAction_smul (g : G) (x : sphere (0 : WithLp 2 (A × B)) 1) (u : sphere (0 : A) 1)
    (v : sphere (0 : B) 1) {r s : ℝ} (hs : 0 ≤ s)
    (hx : x.1 = WithLp.toLp 2 (r • (u : A), s • (v : B))) :
    letI := joinSphereAction (B := B) ρ
    (g • x).1 = WithLp.toLp 2 (r • ρ g u, s • ((g • v : sphere (0 : B) 1) : B)) := by
  apply (WithLp.equiv 2 _).injective
  refine Prod.ext ?_ ?_
  · change ρ g x.1.fst = r • ρ g u
    rw [hx, ← map_smul]
    rfl
  · change radialSMul g x.1.snd = _
    rw [hx]
    exact radialSMul_smul g hs v

theorem continuousConstSMul_joinSphereAction :
    letI := joinSphereAction (B := B) ρ
    ContinuousConstSMul G (sphere (0 : WithLp 2 (A × B)) 1) := by
  let := joinSphereAction (B := B) ρ
  exact ⟨fun g => Continuous.subtype_mk ((WithLp.prod_continuous_toLp 2 A B).comp
    (((ρ g).continuous.comp (by fun_prop)).prodMk
      ((radialSMul g).continuous.comp (by fun_prop)))) _⟩

/-- If the action on `S(B)` is free, a nontrivial element of the group fixes only points of
`S(A)`. -/
theorem eq_one_or_snd_eq_zero (hfree : ∀ (g : G) (v : sphere (0 : B) 1), g • v = v → g = 1) (g : G)
    (x : sphere (0 : WithLp 2 (A × B)) 1) (h : letI := joinSphereAction (B := B) ρ; g • x = x) :
    ρ g x.1.fst = x.1.fst ∧ (g = 1 ∨ x.1.snd = 0) := by
  let := joinSphereAction (B := B) ρ
  refine ⟨?_, eq_one_or_eq_zero_of_radialSMul_eq hfree ?_⟩
  · rw [← joinSphereAction_fst, h]
  · rw [← joinSphereAction_snd ρ, h]

end TopComb
