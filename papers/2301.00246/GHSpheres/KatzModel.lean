module

public import GHSpheres.KatzVertices

@[expose] public section

/-!
# The matrix model of tetrahedra on the sphere

For Remark 5.7 of arXiv:2301.00246, an admissible matrix is equivalent to an ordered
tetrahedron and a positive real scale. Its four images of the reference vertices
sum to zero. The lengths divided by their sum are exactly the barycentric coordinates
of zero in the tetrahedron of unit directions.
-/

noncomputable section
namespace GHSpheres.Katz.Gram

open Finset Matrix
open scoped RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Scale" => Set.Ioi (0 : ℝ)

variable {q : ℝ} {M : Mat}

/-- Directions and scale of the four weighted vertices. -/
def direction (M : Mat) (i : Fin 4) : E := ‖vertices M i‖⁻¹ • vertices M i

def mass (M : Mat) : ℝ := ∑ i, ‖vertices M i‖

theorem mass_pos (h : Admissible q (Mᵀ * M)) : 0 < mass M :=
  sum_pos (fun i _ => norm_vertices_pos h i) univ_nonempty

theorem norm_smul_direction (h : Admissible q (Mᵀ * M)) (i : Fin 4) :
    ‖vertices M i‖ • direction M i = vertices M i :=
  smul_inv_smul₀ (norm_vertices_pos h i).ne' _

private theorem normal_weights (h : Admissible q (Mᵀ * M)) :
    (∑ i, ‖vertices M i‖ / mass M) = 1 ∧
      (∑ i, (‖vertices M i‖ / mass M) • direction M i) = 0 := by
  constructor
  · rw [← sum_div]
    exact div_self (mass_pos h).ne'
  simp only [div_eq_inv_mul, mul_smul, norm_smul_direction h, ← smul_sum, vertices_sum,
    smul_zero]

theorem direction_shape (h : Admissible q (Mᵀ * M)) : Shape q (direction M) := by
  refine ⟨fun i => ?_, fun i j => ?_, ?_⟩
  · rw [direction, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_vertices_pos h i).ne']
  · have hi := norm_vertices_pos h i
    have hj := norm_vertices_pos h j
    have hh := h.2 i j
    rw [sqrt_pairing, sqrt_pairing, ← inner_vertices] at hh
    rw [direction, direction, real_inner_smul_left, real_inner_smul_right]
    field_simp
    linarith
  · have hw := normal_weights h
    rw [← hw.2]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => div_nonneg (norm_nonneg _) (mass_pos h).le)
      hw.1 (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))

theorem continuous_direction (q : ℝ) : Continuous fun M : Weighted q => direction M.val := by
  apply continuous_pi
  intro i
  have hc := (vertices_continuous i).comp
    (continuous_subtype_val : Continuous (fun M : Weighted q => M.val))
  exact (hc.norm.inv₀ fun M => (norm_vertices_pos M.property i).ne').smul hc

theorem continuous_mass : Continuous mass :=
  continuous_finsetSum _ (fun i _ => (vertices_continuous i).norm)

/-- Give a spherical tetrahedron its prescribed mass. -/
def scaled (v : Fin 4 → E) (s : ℝ) (i : Fin 4) : E := (s * zeroWeights v i) • v i

theorem scaled_pos (hq : q < cutoff) (v : Ordered q) (s : Scale) (i : Fin 4) :
    0 < s.val * zeroWeights v.val i := mul_pos s.property ((v.property.zeroWeights_spec hq).1 i)

theorem vertices_scaled (hq : q < cutoff) (v : Ordered q) (s : Scale) :
    vertices (assemble (scaled v.val s.val)) = scaled v.val s.val := by
  apply vertices_assemble
  simp only [scaled, mul_smul, ← smul_sum, (v.property.zeroWeights_spec hq).2.2, smul_zero]

theorem scaled_mem (hq : q < cutoff) (v : Ordered q) (s : Scale) :
    Admissible q ((assemble (scaled v.val s.val))ᵀ * assemble (scaled v.val s.val)) :=
  admissible_of_shape hq v.property (scaled_pos hq v s)
    (fun i => congrFun (vertices_scaled hq v s) i)

theorem scaled_continuous (hq : q < cutoff) :
    Continuous fun x : Ordered q × Scale => scaled x.1.val x.2.val := by
  apply continuous_pi
  intro i
  exact ((continuous_subtype_val.comp continuous_snd).mul
    ((continuous_apply i).comp ((continuous_zeroWeights hq).comp continuous_fst))).smul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))

theorem scaled_direction (h : Admissible q (Mᵀ * M)) (hq : q < cutoff) :
    scaled (direction M) (mass M) = vertices M := by
  have he := (direction_shape h).zeroWeights_eq hq
    (normal_weights h).1 (normal_weights h).2
  funext i
  rw [scaled, he, mul_div_cancel₀ _ (mass_pos h).ne', norm_smul_direction h]

theorem norm_scaled (hq : q < cutoff) (v : Ordered q) (s : Scale) (i : Fin 4) :
    ‖scaled v.val s.val i‖ = s.val * zeroWeights v.val i := by
  rw [scaled, norm_smul, Real.norm_of_nonneg (scaled_pos hq v s i).le,
    v.property.1 i, mul_one]

theorem assemble_direction (hq : q < cutoff) (v : Ordered q) (s : Scale) :
    direction (assemble (scaled v.val s.val)) = v.val := by
  funext i
  rw [direction, vertices_scaled hq v s, norm_scaled hq v s i, scaled,
    inv_smul_smul₀ (scaled_pos hq v s i).ne']

theorem assemble_mass (hq : q < cutoff) (v : Ordered q) (s : Scale) :
    mass (assemble (scaled v.val s.val)) = s.val := by
  simp only [mass, vertices_scaled hq v s, norm_scaled hq v s, ← mul_sum,
    (v.property.zeroWeights_spec hq).2.1, mul_one]

/-- Ordered weighted matrix frames are ordered spherical tetrahedra with a positive scale. -/
def weightedModel (hq : q < cutoff) : Weighted q ≃ₜ (Ordered q × Scale) where
  toFun M := (⟨direction M.val, direction_shape M.property⟩, ⟨mass M.val, mass_pos M.property⟩)
  invFun x := ⟨assemble (scaled x.1.val x.2.val), scaled_mem hq x.1 x.2⟩
  left_inv M := by
    apply Subtype.ext
    apply vertices_injective
    exact (vertices_scaled hq (⟨direction M.val, direction_shape M.property⟩ : Ordered q)
      ⟨mass M.val, mass_pos M.property⟩).trans (scaled_direction M.property hq)
  right_inv x := Prod.ext (Subtype.ext (assemble_direction hq x.1 x.2))
    (Subtype.ext (assemble_mass hq x.1 x.2))
  continuous_toFun := ((continuous_direction q).subtype_mk _).prodMk
    ((continuous_mass.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_assemble.comp (scaled_continuous hq)).subtype_mk _

theorem weightedModel_perm (hq : q < cutoff) {M N : Weighted q} (e : Equiv.Perm (Fin 4))
    (h : M.val * (symmetries e).val = N.val) :
    (weightedModel hq N).1.val = (weightedModel hq M).1.val ∘ e ∧
      (weightedModel hq N).2 = (weightedModel hq M).2 := by
  constructor
  · change direction N.val = direction M.val ∘ e
    funext i
    simp only [← h, direction, vertices_perm, Function.comp_apply]
  · apply Subtype.ext
    change mass N.val = mass M.val
    simp only [← h, mass, vertices_perm]
    exact Equiv.sum_comp e (fun i => ‖vertices M.val i‖)

end GHSpheres.Katz.Gram
