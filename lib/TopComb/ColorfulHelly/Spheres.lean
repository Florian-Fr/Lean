module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.ColorfulHelly.LinearFamilies

/-!
# Colorful Helly numbers of spheres

A sphere in `ℝ ^ d` is the zero set of a function `a |x|² + ⟨v, x⟩ + b`. These functions form a
space of dimension at most `d + 2`. So the comatching number and the colorful Helly number of the
family of spheres are at most `d + 2`, and equality holds for `d ≥ 1`.

* `helly_numbers_spheres`: `τ = η = η^∞ = h = d + 2` and `τ' = d + 1`.
* `exists_sInter_nonempty_of_spheres`: the colorful Helly theorem for spheres.

## References

* C. Pohoata, K. Yang, S. Zhang, *Colorful Helly via induced matchings*, arXiv:2501.17149.
* H. Maehara, *Helly-type theorems for spheres*, Discrete Comput. Geom. 4 (1989), 279–285.
-/

@[expose] public section

open Finset Module TopComb.AbstractConvexity

namespace TopComb.ColorfulHelly

/-- The spheres of positive radius in a metric space. -/
def spheres (E : Type*) [MetricSpace E] : Set (Set E) := {A | ∃ c r, 0 < r ∧ A = Metric.sphere c r}

/-- The functions `a ‖x‖ ^ 2 + ⟪v, x⟫ + b` on a real inner product space. -/
noncomputable def quadraticFunctions (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (ℝ × E × ℝ) →ₗ[ℝ] E → ℝ where
  toFun q x := q.1 * ‖x‖ ^ 2 + inner ℝ q.2.1 x + q.2.2
  map_add' p q := by ext x; simp [inner_add_left]; ring
  map_smul' c q := by ext x; simp [inner_smul_left]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

/-- The sphere with center `c` and radius `√(ρ + ‖c‖ ^ 2)` is given by the equation
`‖x‖ ^ 2 - 2 ⟪c, x⟫ = ρ`. -/
theorem mem_sphere_iff_of_sq_eq {c x : E} {r ρ : ℝ} (hr : 0 ≤ r) (h : r ^ 2 = ρ + ‖c‖ ^ 2) :
    x ∈ Metric.sphere c r ↔ ‖x‖ ^ 2 - 2 * inner ℝ c x = ρ := by
  rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) hr, h, norm_sub_sq_real, real_inner_comm]
  constructor <;> intro h <;> linarith

theorem isLinearFamily_spheres : IsLinearFamily (fun x : E =>
    LinearMap.ker ((LinearMap.proj x).comp (quadraticFunctions E))) (spheres E) := by
  refine ⟨⟨(0, 0, 1), fun x => by simp [quadraticFunctions]⟩, ?_⟩
  rintro _ ⟨c, r, hr, rfl⟩
  refine ⟨(1, (-2 : ℝ) • c, ‖c‖ ^ 2 - r ^ 2), Set.ext fun x => ?_⟩
  rw [mem_sphere_iff_of_sq_eq hr.le (sub_add_cancel _ _).symm]
  simp only [quadraticFunctions, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.coe_mk, AddHom.coe_mk, inner_smul_left, conj_trivial, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- For `d ≥ 1` there are `d + 2` spheres in `ℝ ^ d` that form a comatching. The points are the
origin, the unit vectors and the point `(-1, …, -1)`. -/
theorem hasComatching_spheres (hd : 0 < d) :
    HasComatching (spheres (EuclideanSpace ℝ (Fin d))) (d + 2) := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let e : Fin (d + 2) ≃ Option (Option (Fin d)) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let p : Option (Option (Fin d)) → EuclideanSpace ℝ (Fin d) := fun o =>
    o.elim 0 fun o => o.elim (WithLp.toLp 2 fun _ => -1) fun i =>
      WithLp.toLp 2 fun j => if j = i then 1 else 0
  let c : Option (Option (Fin d)) → EuclideanSpace ℝ (Fin d) := fun o =>
    o.elim (WithLp.toLp 2 fun _ => (1 - d) / (2 * (d + 1))) fun o =>
      o.elim (WithLp.toLp 2 fun _ => 1 / 2) fun i =>
        WithLp.toLp 2 fun j => 1 / 2 - if j = i then (d : ℝ) else 0
  let ρ : Option (Option (Fin d)) → ℝ := fun o =>
    o.elim (1 - 2 * ((1 - d) / (2 * (d + 1)))) fun _ => 0
  have hρ : 1 - 2 * ((1 - d : ℝ) / (2 * (d + 1))) = 2 * d / (d + 1) := by field_simp; ring
  have hpos (o) : 0 < ρ o + ‖c o‖ ^ 2 := by
    rcases o with _ | o
    · exact add_pos_of_pos_of_nonneg ((by positivity : _ < _).trans_eq hρ.symm) (sq_nonneg _)
    · have : c (some o) ≠ 0 := fun h => by
        rcases o with _ | i
        · simpa [c] using congrArg (fun v => v.ofLp ⟨0, hd⟩) h
        · have h1 : (1 / 2 - d : ℝ) = 0 := by simpa [c] using congrArg (fun v => v.ofLp i) h
          linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
      have := norm_pos_iff.2 this
      simp only [ρ, Option.elim_some, zero_add]
      positivity
  have key (o o') : ‖p o‖ ^ 2 - 2 * inner ℝ (c o') (p o) = ρ o' ↔ o ≠ o' := by
    rcases o with _ | _ | i <;> rcases o' with _ | _ | j <;>
      simp [p, c, ρ, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, hρ, mul_sub]
    · exact (by positivity : 0 < 2 * (d : ℝ) / (d + 1)).ne
    · field_simp
      ring
    · exact (by positivity : 0 < (d : ℝ) + 2 * (d * 2⁻¹)).ne'
    · ring
    · rw [eq_comm (a := i)]
      exact ⟨fun h hij => hd.ne' (h hij), fun h hij => absurd hij h⟩
  exact ⟨fun i => p (e i), fun i => Metric.sphere (c (e i)) √(ρ (e i) + ‖c (e i)‖ ^ 2),
    fun i => ⟨_, _, Real.sqrt_pos.2 (hpos _), rfl⟩, fun i j => by
      rw [mem_sphere_iff_of_sq_eq (Real.sqrt_nonneg _) (Real.sq_sqrt (hpos _).le), key,
        e.injective.ne_iff]⟩

/-- **Spheres** (Proposition 2.2 and Section 3 of arXiv:2501.17149): for `d ≥ 1` the family of the
spheres in `ℝ ^ d` satisfies `τ = d + 2`, `τ' = d + 1` and `η = η^∞ = h = d + 2`. The value of the
Helly number `h` is due to H. Maehara. -/
theorem helly_numbers_spheres (hd : 0 < d) :
    let 𝓢 := spheres (EuclideanSpace ℝ (Fin d))
    comatchingNumber 𝓢 = (d + 2 : ℕ) ∧ comatchingNumberWithInter 𝓢 = (d + 1 : ℕ) ∧
      colorfulHellyNumber 𝓢 = (d + 2 : ℕ) ∧ infiniteColorfulHellyNumber 𝓢 = (d + 2 : ℕ) ∧
      hellyNumber 𝓢 = (d + 2 : ℕ) :=
  isLinearFamily_spheres.helly_numbers_eq (by simp; omega) (hasComatching_spheres hd)

/-- **Colorful Helly for spheres** (Theorem 2.1 of arXiv:2501.17149). Let `F i`, for `i < d + 2`, be
families of spheres in `ℝ ^ d`, `d ≥ 1`, which may be infinite. If every transversal has a common
point, then the members of one of the families have a common point. -/
theorem exists_sInter_nonempty_of_spheres (hd : 0 < d)
    {F : Fin (d + 2) → Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hF : ∀ i, ∀ A ∈ F i, ∃ c r, 0 < r ∧ A = Metric.sphere c r)
    (h : ∀ T : Fin (d + 2) → Set _, (∀ i, T i ∈ F i) → (⋂ i, T i).Nonempty) :
    ∃ i, (⋂₀ F i).Nonempty := by
  by_contra! hcon
  obtain ⟨T, hT, hT0⟩ := (infiniteColorfulHellyNumber_le_iff.1
    (helly_numbers_spheres hd).2.2.2.1.le).2 F hF (fun i => Set.nonempty_iff_ne_empty.2 fun h0 => by
      simpa [h0] using hcon i) hcon
  exact (h T hT).ne_empty hT0

end TopComb.ColorfulHelly
