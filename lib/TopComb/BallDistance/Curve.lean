module

public import TopComb.BallDistance.Basic
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import Mathlib.Topology.TietzeExtension

/-! # An odd curve through the unit ball

For the upper bound in arXiv:2609.09652, a Cantor surjection and
Tietze extension give a curve whose values on the middle third of
the unit interval include all points of the target ball.
-/

@[expose] public section
noncomputable section
namespace TopComb.BallDistance

open Set

private theorem through_ball (m : ℕ) :
    ∃ g : ℝ → Space m, Continuous g ∧ ∀ y : Ball m, ∃ t ∈ Icc (0 : ℝ) 1, g t = y.val := by
  obtain ⟨f,hf,hs⟩ := exists_nat_bool_continuous_surjective_of_compact (Ball m)
  let p : C(cantorSet,Fin m → ℝ) :=
    ⟨fun x => (f (cantorSetHomeomorphNatToBool x)).val.ofLp,
      (PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp
        (hf.comp cantorSetHomeomorphNatToBool.continuous))⟩
  obtain ⟨q,hq⟩ := p.exists_restrict_eq isClosed_cantorSet
  refine ⟨fun x => WithLp.toLp 2 (q x),(PiLp.continuous_toLp 2 _).comp q.continuous,?_⟩
  intro y
  obtain ⟨b,rfl⟩ := hs y
  obtain ⟨t,rfl⟩ := cantorSetHomeomorphNatToBool.surjective b
  refine ⟨t.val,cantorSet_subset_unitInterval t.property,?_⟩
  have he : q t.val = p t := DFunLike.congr_fun hq t
  exact congrArg (WithLp.toLp 2) he

theorem odd_curve (m : ℕ) :
    ∃ g : ℝ → Space m, Continuous g ∧ (∀ t, g (-t) = -g t) ∧
      ∀ y : Ball m, ∃ t ∈ Icc (0 : ℝ) (2/3), g t = y.val := by
  obtain ⟨f,hf,hs⟩ := through_ball m
  let u (t : ℝ) := (min 1 (max 0 (3*t))) • f (3*t-1)
  have hu : Continuous u := by unfold u; fun_prop
  refine ⟨fun t => u t - u (-t),by fun_prop,fun t => by simp,?_⟩
  intro y
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := hs y
  set s := (t+1)/3 with hs'
  refine ⟨s,⟨by linarith,by linarith⟩,?_⟩
  have h₁ : min 1 (max 0 (3*s)) = 1 :=
    min_eq_left ((show 1 ≤ 3*s by linarith).trans (le_max_right _ _))
  have h₂ : min 1 (max 0 (3*(-s))) = 0 := by
    rw [max_eq_left (by linarith),min_eq_right zero_le_one]
  simp only [u,h₁,h₂,show 3*s-1 = t by linarith,he,one_smul,zero_smul,sub_zero]

end TopComb.BallDistance
