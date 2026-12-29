module

public import TopComb.BallDistance.Curve
public import TopComb.Homotopy.Freudenthal.Product

/-! # Odd continuous surjections of Euclidean unit balls

For Theorem 5.1 of arXiv:2609.09652, the map on a central diameter
traverses the target ball. An interpolation gives the prescribed
linear isometry on the boundary. The radial retraction preserves both
of these properties.
-/

@[expose] public section
noncomputable section
namespace TopComb.BallDistance

open Metric FrProd
open scoped RealInnerProductSpace

variable {m n : ℕ}

private theorem raw (L : Space n →ₗᵢ[ℝ] Space m) (hn : 1 ≤ n) :
    ∃ p : Space n → Space m, Continuous p ∧ (∀ x, p (-x) = -p x) ∧
      (∀ x, ‖x‖ = 1 → p x = L x) ∧ ∀ y : Ball m, ∃ x : Ball n, p x.val = y.val := by
  obtain ⟨g,hg,ho,hs⟩ := odd_curve m
  let a : Space n := EuclideanSpace.single ⟨0,hn⟩ 1
  have ha : ‖a‖ = 1 := by simp [a]
  let t (x : Space n) := max 0 (3*‖x‖-2)
  let p (x : Space n) := (1 - t x) • g ⟪x,a⟫ + t x • L x
  refine ⟨p,?_,?_,?_,?_⟩
  · unfold p t
    fun_prop
  · intro x
    simp [p,t,inner_neg_left,ho,add_comm]
  · intro x hx
    have ht : t x = 1 := by unfold t; rw [hx]; norm_num
    simp [p,ht]
  intro y
  obtain ⟨u,⟨hu,hu'⟩,he⟩ := hs y
  have hx : ‖u • a‖ = u := by rw [norm_smul,ha,mul_one,Real.norm_of_nonneg hu]
  have ht : t (u • a) = 0 := by unfold t; rw [hx,max_eq_left (by linarith)]
  have hi : ⟪u • a,a⟫ = u := by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,ha]
    ring
  refine ⟨⟨u • a,mem_closedBall_zero_iff.mpr (by rw [hx]; linarith)⟩,?_⟩
  change p (u • a) = y.val
  simp [p,ht,hi,he]

/-- Theorem 5.1 of arXiv:2609.09652, with a linear isometric boundary map.
The oddness condition uses negation in the ambient Euclidean spaces. -/
theorem odd_surjection (hm : n < m) (hn : 1 ≤ n) :
    ∃ (L : Space n →ₗᵢ[ℝ] Space m) (f : Ball n → Ball m),
      Continuous f ∧ Function.Surjective f ∧
      (∀ x y, y.val = -x.val → (f y).val = -(f x).val) ∧
      (∀ x, ‖x.val‖ = 1 → (f x).val = L x.val ∧ ‖(f x).val‖ = 1) := by
  obtain ⟨L⟩ : Nonempty (Space n →ₗᵢ[ℝ] Space m) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa [Space] using hm.le)
  obtain ⟨p,hp,ho,hb,hs⟩ := raw L hn
  let f (x : Ball n) : Ball m := ⟨ballRetract (p x.val),ballRetract_mem _⟩
  refine ⟨L,f,(continuous_ballRetract.comp (hp.comp continuous_subtype_val)).subtype_mk _,
    ?_,?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := hs y
    refine ⟨x,Subtype.ext ?_⟩
    change ballRetract (p x.val) = y.val
    rw [hx,ballRetract_of_mem y.property]
  · intro x y he
    change ballRetract (p y.val) = -ballRetract (p x.val)
    simp [he,ho,ballRetract]
  intro x hx
  have he : (f x).val = L x.val := by
    change ballRetract (p x.val) = _
    rw [hb _ hx,ballRetract_of_mem]
    exact mem_closedBall_zero_iff.mpr (by rw [L.norm_map,hx])
  exact ⟨he,by rw [he,L.norm_map,hx]⟩

end TopComb.BallDistance
