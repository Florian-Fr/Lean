module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Arrangement.Deligne.ReflectionArrangement
public import TopComb.ArtinGroups.CoxeterArrangement

/-!
# The arrangement of a finite Coxeter group is simplicial

Let a Coxeter group `W` with its reflection arrangement act on a real vector space `V` of finite
dimension, in the sense of `TopComb.ArtinGroups.CoxeterArrangement`. For every hyperplane of the
arrangement some element of `W` is a reflection at this hyperplane. The group is finite, so there is
an inner product on the dual space of `V` that is invariant under `W`. Hence the linear forms of the
arrangement are closed under orthogonal reflections up to factors, and the arrangement is
simplicial.

## Main results

* `CoxeterArrangement.exists_reflection`: every hyperplane has a reflection in the group;
* `CoxeterArrangement.isSimplicial`: **the arrangement of a finite Coxeter group is simplicial**.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitres 4 à 6, Hermann, 1968.
-/

public section

open scoped RealInnerProductSpace

namespace TopComb.ArtinGroups.CoxeterArrangement

open AffineArrangement

variable {ι B W V : Type*} [Group W] {M : CoxeterMatrix B} [AddCommGroup V] [Module ℝ V]
  {cs : CoxeterSystem M W} {l : ι → V →ₗ[ℝ] ℝ} (h : CoxeterArrangement cs l)
include h

/-- A simple reflection that crosses a hyperplane is a reflection at this hyperplane. -/
private theorem exists_simple_reflection {s : B} {j : ι} (hj : SignType.sign (l j h.base) ≠
    SignType.sign (l j (h.act (cs.simple s) h.base))) :
    ∃ u, l j u = 2 ∧ ∀ v, h.act (cs.simple s) v = v - l j v • u := by
  have ha := h.base_ne j
  set u := (l j h.base)⁻¹ • (h.base - h.act (cs.simple s) h.base) with hu
  have h1 : ∀ v, h.act (cs.simple s) v = v - l j v • u := fun v => by
    have h2 := h.simple_act s j hj (v - (l j v * (l j h.base)⁻¹) • h.base) (by
      rw [map_sub, map_smul, smul_eq_mul, inv_mul_cancel_right₀ ha, sub_self])
    rw [map_sub, map_smul, sub_eq_iff_eq_add] at h2
    rw [h2, hu, smul_smul, smul_sub]
    abel
  refine ⟨u, ?_, h1⟩
  have h2 : l j (h.act (cs.simple s) h.base) = l j h.base * (1 - l j u) := by
    rw [h1, map_sub, map_smul, smul_eq_mul]
    ring
  have h3 : l j h.base = l j h.base * ((1 - l j u) * (1 - l j u)) := by
    have h4 := congrArg (l j) (h1 (h.act (cs.simple s) h.base))
    rw [← h.act_mul_apply, cs.simple_mul_simple_self, h.act_one_apply, map_sub, map_smul,
      smul_eq_mul, h2] at h4
    linear_combination h4
  have h4 : (1 - l j u) * (1 - l j u) = 1 := mul_left_cancel₀ ha (by rw [← h3, mul_one])
  rcases mul_self_eq_one_iff.1 h4 with h5 | h5
  · exact absurd (by rw [h2, h5, mul_one]) hj
  · linarith

/-- **Every hyperplane of the arrangement has a reflection in the group.** -/
theorem exists_reflection (i : ι) :
    ∃ (r : W) (u : V), l i u = 2 ∧ ∀ v, h.act r v = v - l i v • u := by
  -- a simple step that crosses the hyperplane
  obtain ⟨g, s, hg⟩ : ∃ (g : W) (s : B), SignType.sign (l i (h.act g h.base)) ≠
      SignType.sign (l i (h.act (g * cs.simple s) h.base)) := by
    by_contra! h0
    obtain ⟨w, hw⟩ := h.exists_act_base (-h.base) fun i => by
      rw [map_neg]
      exact neg_ne_zero.2 (h.base_ne i)
    have h1 : SignType.sign (l i (h.act w h.base)) = SignType.sign (l i h.base) := by
      refine cs.simple_induction_right (p := fun w =>
        SignType.sign (l i (h.act w h.base)) = SignType.sign (l i h.base)) w ?_ fun g s hg => ?_
      · rw [h.act_one_apply]
      · rw [← h0, hg]
    rw [hw, map_neg, Left.sign_neg] at h1
    have h2 := sign_ne_zero.2 (h.base_ne i)
    revert h1 h2
    generalize SignType.sign (l i h.base) = a
    revert a
    decide
  obtain ⟨j, c, hc, h1⟩ := h.exists_form g i
  obtain ⟨u, hu, h2⟩ := h.exists_simple_reflection (s := s) (j := j) fun h0 => hg (by
    rw [h.act_mul_apply, h1, h1, sign_mul, sign_mul, h0])
  refine ⟨g * cs.simple s * g⁻¹, c⁻¹ • h.act g u, ?_, fun v => ?_⟩
  · rw [map_smul, h1, hu, smul_eq_mul, inv_mul_cancel_left₀ hc]
  · have h3 : l i v = c * l j (h.act g⁻¹ v) := by
      rw [← h1, ← h.act_mul_apply, mul_inv_cancel, h.act_one_apply]
    rw [h.act_mul_apply, h.act_mul_apply, h2, map_sub, map_smul, ← h.act_mul_apply g,
      mul_inv_cancel, h.act_one_apply, h3, smul_smul, mul_comm c, mul_inv_cancel_right₀ hc]

variable [Finite ι] [FiniteDimensional ℝ V]

/-- **The arrangement of a finite Coxeter group is simplicial.** -/
theorem isSimplicial : IsSimplicial l := by
  classical
  have := h.finite_group
  have := Fintype.ofFinite W
  let b := Module.finBasis ℝ V
  let E := EuclideanSpace ℝ (W × Fin (Module.finrank ℝ V))
  -- the embedding of the dual space with the invariant inner product
  let φ : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] E :=
    { toFun := fun f => WithLp.toLp 2 fun p => f (h.act p.1 (b p.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : ∀ f g, ⟪φ f, φ g⟫ =
      ∑ p : W × Fin (Module.finrank ℝ V), f (h.act p.1 (b p.2)) * g (h.act p.1 (b p.2)) := fun f g => by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hinv : ∀ (r : W) f g, ⟪φ (f ∘ₗ (h.act r).toLinearMap), φ (g ∘ₗ (h.act r).toLinearMap)⟫ =
      ⟪φ f, φ g⟫ := fun r f g => by
    rw [hφ, hφ]
    refine Fintype.sum_equiv ((Equiv.mulLeft r).prodCongr (Equiv.refl _)) _ _ fun p => ?_
    change f (h.act r (h.act p.1 (b p.2))) * g (h.act r (h.act p.1 (b p.2))) =
      f (h.act (r * p.1) (b p.2)) * g (h.act (r * p.1) (b p.2))
    rw [h.act_mul_apply]
  -- the values of the forms are inner products
  let X : V → E := fun x => WithLp.toLp 2 fun p => if p.1 = 1 then b.repr x p.2 else 0
  have hX : ∀ f x, ⟪φ f, X x⟫ = f x := fun f x => by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_eq_single 1]
    · conv_rhs => rw [← b.sum_repr x, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (if (1 : W) = 1 then b.repr x k else 0) * f (h.act 1 (b k)) = _
      rw [ite_eq_left rfl, h.act_one_apply, map_smul, smul_eq_mul]
    · intro w _ hw
      refine Finset.sum_eq_zero fun k _ => ?_
      change (if w = 1 then b.repr x k else 0) * f (h.act w (b k)) = 0
      rw [ite_eq_right hw, zero_mul]
    · exact fun h0 => absurd (Finset.mem_univ _) h0
  have key : IsSimplicial fun i => innerₛₗ ℝ (φ (l i)) := by
    refine isSimplicial_of_reflection_closed fun i j => ?_
    obtain ⟨r, u, hu, hr⟩ := h.exists_reflection i
    obtain ⟨k, c, -, hk⟩ := h.exists_form r j
    have h1 : l i ∘ₗ (h.act r).toLinearMap = -l i := LinearMap.ext fun v => by
      change l i (h.act r v) = -l i v
      rw [hr, map_sub, map_smul, hu, smul_eq_mul]
      ring
    have h2 : l j ∘ₗ (h.act r).toLinearMap = l j - l j u • l i := LinearMap.ext fun v => by
      change l j (h.act r v) = l j v - l j u * l i v
      rw [hr, map_sub, map_smul, smul_eq_mul, mul_comm]
    have h3 : l j - l j u • l i = c • l k := h2.symm.trans (LinearMap.ext hk)
    have h4 := hinv r (l i) (l j)
    rw [h1, h2, map_neg, map_sub, map_smul, inner_neg_left, inner_sub_right,
      real_inner_smul_right] at h4
    have h5 : ⟪φ (l i), φ (l i)⟫ ≠ 0 := fun h0 => h.base_ne i (by
      rw [← hX, inner_self_eq_zero.1 h0, inner_zero_left])
    refine ⟨k, c, ?_⟩
    rw [show 2 * ⟪φ (l i), φ (l j)⟫ / ⟪φ (l i), φ (l i)⟫ = l j u by
      rw [div_eq_iff h5]
      linarith, ← map_smul, ← map_sub, h3, map_smul]
  intro x hx
  obtain ⟨J, hJ, hJ'⟩ := key (X x) fun i => (hX (l i) x).trans_ne (hx i)
  let θ : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (E →ₗ[ℝ] ℝ) :=
    { toFun := fun f => innerₛₗ ℝ (φ f)
      map_add' := fun f g => by rw [map_add, map_add]
      map_smul' := fun c f => LinearMap.ext fun y => by
        change ⟪φ (c • f), y⟫ = c * ⟪φ f, y⟫
        rw [map_smul, real_inner_smul_left] }
  refine ⟨J, LinearIndependent.of_comp θ hJ, fun y hy i => ?_⟩
  have h1 := hJ' (X y) (fun j hj => by
    change SignType.sign ⟪φ (l j), X y⟫ = SignType.sign ⟪φ (l j), X x⟫
    rw [hX, hX, hy j hj]) i
  change SignType.sign ⟪φ (l i), X y⟫ = SignType.sign ⟪φ (l i), X x⟫ at h1
  rwa [hX, hX] at h1

end TopComb.ArtinGroups.CoxeterArrangement
