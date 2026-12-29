module

public import TopComb.CapCovering.Reduction
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A cap covering theorem, arXiv:2006.02192 -/

@[expose] public section
noncomputable section
namespace TopComb.CapCovering
open Finset Real InnerProductGeometry
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type} [Fintype ι] {s : Finset ι} {F : ι → Cap E}

private theorem larger (hne : s.Nonempty) (hn : Nonseparable s F)
    {a : ℝ} (ha : ∑ i ∈ s, (F i).radius < a) (hb : a < π/2) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ i ∈ s, (F i).points ⊆ ball v a := by
  let δ := (a - ∑ i ∈ s, (F i).radius) / (#s : ℝ)
  have hs : (0:ℝ) < #s := by exact_mod_cast card_pos.mpr hne
  have hd : 0 < δ := div_pos (sub_pos.mpr ha) hs
  let G (i) : Cap E := ⟨(F i).center, (F i).unit, (F i).radius + δ,
    add_nonneg (F i).nonneg hd.le⟩
  have hin (i) : (F i).points ⊆ (G i).points :=
    fun _ hy => ⟨hy.1, hy.2.trans (le_add_of_nonneg_right hd.le)⟩
  have hg : Nonseparable s G :=
    fun v b h => hn v b fun i hi y hy => h i hi y (hin i hy)
  have he : ∑ i ∈ s, (G i).radius = a := by
    simp only [G, sum_add_distrib, sum_const, nsmul_eq_mul, δ, mul_div_cancel₀ _ hs.ne']
    ring
  obtain ⟨v,hv,hc⟩ := positive hne (F := G)
    (fun i _ => add_pos_of_nonneg_of_pos (F i).nonneg hd) hg (he.trans_lt hb)
  rw [he] at hc
  exact ⟨v,hv,fun i hi => (hin i).trans (hc i hi)⟩

/-- **Theorem 2** of arXiv:2006.02192. A non-separable family of closed
spherical caps of total angular radius less than `π/2` fits inside a cap
whose angular radius equals that sum. Zero radii are allowed. -/
theorem cover [FiniteDimensional ℝ E] [Nontrivial E] (hn : Nonseparable s F)
    (hb : ∑ i ∈ s, (F i).radius < π/2) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ i ∈ s, (F i).points ⊆ ball v (∑ i ∈ s, (F i).radius) := by
  classical
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  have hx' : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul,hx]
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact ⟨_,hx',by simp⟩
  let A := ∑ i ∈ s, (F i).radius
  have ha : 0 ≤ A := sum_nonneg fun i _ => (F i).nonneg
  let I := Set.Ioo A (π/2)
  let K (a : I) := {v : E | ∀ i ∈ s, ∀ y ∈ (F i).points, cos a ≤ ⟪v,y⟫}
  have hK (a : I) : IsClosed (K a) := by
    simp only [K, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.inner continuous_const)
  have hf (u : Finset I) : (Metric.sphere (0 : E) 1 ∩ ⋂ a ∈ u, K a).Nonempty := by
    rcases u.eq_empty_or_nonempty with rfl|hu
    · exact ⟨_, by simpa using hx',by simp⟩
    obtain ⟨a,_,ha⟩ := exists_min_image u (fun a => a.val) hu
    obtain ⟨v,hv,hc⟩ := larger hne hn a.property.1 a.property.2
    refine ⟨v, by simpa using hv, Set.mem_iInter₂.mpr fun b hb i hi y hy => ?_⟩
    have ht := cos_le_cos_of_nonneg_of_le_pi (angle_nonneg v y)
      (show b.val ≤ π by linarith [b.property.2,pi_pos]) ((hc i hi hy).2.trans (ha b hb))
    rwa [cos_angle,hv,hy.1,one_mul,div_one] at ht
  obtain ⟨v,hv,h⟩ := (isCompact_sphere (0:E) 1).inter_iInter_nonempty K hK hf
  have hv' : ‖v‖ = 1 := by simpa using hv
  refine ⟨v,hv',fun i hi y hy => ⟨hy.1,?_⟩⟩
  by_contra! he
  obtain ⟨a,ha',ha''⟩ := exists_between (lt_min he hb)
  obtain ⟨ht,ht'⟩ := lt_min_iff.mp ha''
  have hle := Set.mem_iInter.mp h (⟨a,ha',ht'⟩ : I) i hi y hy
  exact ht.not_ge (angle_le_of_inner (by rw [hv']; norm_num) hy.1
    (ha.trans ha'.le) (by linarith [pi_pos]) (by rw [hv', one_mul]; exact hle))

end TopComb.CapCovering
