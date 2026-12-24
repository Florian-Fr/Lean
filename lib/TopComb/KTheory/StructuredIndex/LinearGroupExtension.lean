module

public import TauCeti.Topology.Grassmannian.SphereBundle.Exact
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TopComb.Homotopy.GLPos

/-!
# Extensions of maps from a 2-sphere to the general linear groups over the reals

For `n ≥ 3` the second homotopy group of `SO(n)` is trivial
(`TopComb.subsingleton_homotopyGroup_two_specialOrthogonalGroup`). Hence each map from the unit
sphere of a real normed space of dimension three to the invertible real `n × n`-matrices extends to
the unit ball (`TopComb.exists_extension_det_ne_zero`).
-/

@[expose] public section

noncomputable section

open Module Matrix Metric Set TauCeti
open scoped Topology.Homotopy

namespace TopComb

/-- **The second homotopy group of `SO(n)` is trivial** for `n ≥ 3`, at every base point. -/
theorem subsingleton_homotopyGroup_two_specialOrthogonalGroup {n : ℕ} (hn : 3 ≤ n)
    (g : specialOrthogonalGroup (Fin n) ℝ) :
    Subsingleton (HomotopyGroup (Fin 2) (specialOrthogonalGroup (Fin n) ℝ) g) := by
  induction n, hn using Nat.le_induction with
  | base => exact subsingleton_homotopyGroup_specialOrthogonalGroup_three (by simp) g
  | succ n hn ih =>
    revert g
    rw [Nat.add_comm n 1]
    intro g
    have : NeZero n := ⟨by omega⟩
    have h1 : Subsingleton (HomotopyGroup (Fin 2) (specialOrthogonalGroup (Fin n) ℝ) 1) := ih 1
    have h2 : Subsingleton (HomotopyGroup (Fin 2)
        (sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1) (specialOrthogonalSphereMap n 1)) :=
      subsingleton_homotopyGroup_sphere_of_lt (n := n)
        (by rw [finrank_euclideanSpace_fin, Nat.add_comm]) (by simp; omega) _
    have h3 : Subsingleton (HomotopyGroup (Fin 2) (specialOrthogonalGroup (Fin (1 + n)) ℝ) 1) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨a', rfl⟩ := mem_range_homotopyGroupMap_fromBlocksOne_iff.2
        (Subsingleton.elim (HomotopyGroup.map (N := Fin 2) ⟨specialOrthogonalSphereMap n,
          continuous_specialOrthogonalSphereMap n⟩ rfl a) _)
      obtain ⟨b', rfl⟩ := mem_range_homotopyGroupMap_fromBlocksOne_iff.2
        (Subsingleton.elim (HomotopyGroup.map (N := Fin 2) ⟨specialOrthogonalSphereMap n,
          continuous_specialOrthogonalSphereMap n⟩ rfl b) _)
      rw [Subsingleton.elim a' b']
    exact (HomotopyGroup.homeomorphEquivOfEq (Homeomorph.mulLeft g) (mul_one g)).symm.subsingleton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open GLPos in
/-- Each map from the unit sphere of a real normed space of dimension three to the real matrices of
positive determinant is null-homotopic. -/
theorem nullhomotopic_glPos {n : ℕ} (hn : 3 ≤ n) (hE : finrank ℝ E = 3)
    (f : C(sphere (0 : E) 1, GLPos n)) : f.Nullhomotopic := by
  have h1 : (gsRetract.comp f).Nullhomotopic :=
    nullhomotopic_of_subsingleton_homotopyGroup (n := 2) hE _ fun y ↦
      subsingleton_homotopyGroup_two_specialOrthogonalGroup hn y
  obtain ⟨y, hy⟩ := h1.comp_right inclSO
  refine ⟨y, .trans ?_ hy⟩
  have h2 := (homotopic_incl_gsRetract (n := n)).comp (.refl f)
  rw [ContinuousMap.id_comp, ContinuousMap.comp_assoc] at h2
  exact h2.symm

/-- **Extension of maps to the general linear group.** For `n ≥ 3` each map from the unit sphere of
a real normed space of dimension three to the invertible real `n × n`-matrices extends to the unit
ball. -/
theorem exists_extension_det_ne_zero {n : ℕ} (hn : 3 ≤ n) (hE : finrank ℝ E = 3)
    (f : C(sphere (0 : E) 1, Matrix (Fin n) (Fin n) ℝ)) (hf : ∀ x, (f x).det ≠ 0) :
    ∃ F : C(closedBall (0 : E) 1, Matrix (Fin n) (Fin n) ℝ), (∀ x, (F x).det ≠ 0) ∧
      ∀ x : sphere (0 : E) 1, F ⟨x, sphere_subset_closedBall x.2⟩ = f x := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x₀, hx₀⟩ : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hconn : PreconnectedSpace (sphere (0 : E) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (mod_cast Module.lt_rank_of_lt_finrank (R := ℝ) (M := E) (n := 1) (by omega)) 0 1)
  let R := (f ⟨x₀, hx₀⟩)⁻¹
  have hR : R.det ≠ 0 :=
    ((isUnit_iff_isUnit_det R).1 (isUnit_nonsing_inv_iff.2
      ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hf _))))).ne_zero
  have hc : Continuous fun x ↦ (R * f x).det := (continuous_const.mul f.continuous).matrix_det
  have hpos (x : sphere (0 : E) 1) : 0 < (R * f x).det := by
    have h1 (x) : (R * f x).det ≠ 0 := by
      rw [det_mul]
      exact mul_ne_zero hR (hf x)
    have h2 : (R * f ⟨x₀, hx₀⟩).det = 1 := by
      rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hf _)), det_one]
    by_contra h3
    obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨x, not_lt.1 h3⟩
      ⟨⟨x₀, hx₀⟩, h2.symm ▸ (zero_le_one : (0 : ℝ) ≤ 1)⟩
    exact h1 z hz
  let g : C(sphere (0 : E) 1, GLPos n) :=
    ⟨fun x ↦ ⟨R * f x, hpos x⟩, (continuous_const.mul f.continuous).subtype_mk _⟩
  obtain ⟨G, hG⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall g).1
    (nullhomotopic_glPos hn hE g)
  refine ⟨⟨fun x ↦ f ⟨x₀, hx₀⟩ * (G x : Matrix (Fin n) (Fin n) ℝ),
    continuous_const.mul (continuous_subtype_val.comp G.continuous)⟩, fun x ↦ ?_, fun x ↦ ?_⟩
  · change (f ⟨x₀, hx₀⟩ * (G x : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0
    rw [det_mul]
    exact mul_ne_zero (hf _) (ne_of_gt (G x).2)
  · have h1 : ((G ⟨x, sphere_subset_closedBall x.2⟩ : GLPos n) : Matrix (Fin n) (Fin n) ℝ) =
        R * f x := congrArg Subtype.val (hG x)
    change f ⟨x₀, hx₀⟩ * _ = f x
    rw [h1, ← mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hf _)), one_mul]

end TopComb
