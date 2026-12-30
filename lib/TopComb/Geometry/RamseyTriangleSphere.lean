module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic

/-!
# Propagation by equal chords

In three dimensions two close points on a sphere have a common neighbour on the
sphere at a prescribed distance less than the radius. Preconnectedness therefore
propagates any property preserved by steps of that length, even for arbitrary colorings.
-/

@[expose] public section
noncomputable section
namespace TopComb.RamseyTriangle
open Real Set Filter Topology Module
open scoped RealInnerProductSpace

/-- Ambient Euclidean three-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem exists_perp (x y : Space) : ∃ v : Space, ‖v‖ = 1 ∧ ⟪x,v⟫ = 0 ∧ ⟪y,v⟫ = 0 := by
  classical
  let K := Submodule.span ℝ ({x,y} : Set Space)
  have hK : finrank ℝ K ≤ 2 := by
    apply (finrank_span_le_card ({x,y} : Set Space)).trans
    simp only [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hne : Kᗮ ≠ ⊥ := by
    intro he
    have e := K.finrank_add_finrank_orthogonal
    rw [he] at e
    simp only [finrank_bot, add_zero, Space, finrank_euclideanSpace, Fintype.card_fin] at e
    exact (by decide : ¬ (3:ℕ) ≤ 2) (e ▸ hK : 3 ≤ 2)
  obtain ⟨w, hw, hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hv := (K.mem_orthogonal _).mp (Kᗮ.smul_mem (‖w‖⁻¹ : ℝ) hw)
  refine ⟨_, ?_, hv _ (Submodule.subset_span (by simp : x ∈ ({x,y} : Set Space))),
    hv _ (Submodule.subset_span (by simp : y ∈ ({x,y} : Set Space)))⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw')]

private theorem chord_aux {x y : Space} {s h : ℝ} (hh : 0 < h) (hs : h < s)
    (hx : ‖x‖ = s) (hy : ‖y‖ = s) (hd : ‖x-y‖ < h) :
    ∃ w : Space, ‖w‖ = s ∧ ‖x-w‖ = h ∧ ‖y-w‖ = h := by
  let m := (1/2 : ℝ) • (x+y)
  let L := s^2 - ‖x-y‖^2/4
  let d := s^2 - h^2/2
  have dp : 0 < d := by unfold d; nlinarith
  have dl : d < L := by unfold L d; nlinarith [norm_nonneg (x-y)]
  have lp := dp.trans dl
  have xm : ⟪x,m⟫ = L := by
    simp only [m,L,real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,
      norm_sub_sq_real, hx, hy]
    ring
  have ym : ⟪y,m⟫ = L := by
    simp only [m,L,real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,
      norm_sub_sq_real,hx,hy,real_inner_comm x y]
    ring
  have mm : ⟪m,m⟫ = L := by
    conv_lhs => lhs; unfold m
    rw [real_inner_smul_left, inner_add_left, xm, ym]
    ring
  obtain ⟨v,hv,xv,yv⟩ := exists_perp x y
  have mv : ⟪m,v⟫ = 0 := by simp [m,real_inner_smul_left,inner_add_left,xv,yv]
  let r := d/L
  have rl : r*L = d := div_mul_cancel₀ _ lp.ne'
  have rr : r < 1 := (div_lt_one lp).mpr dl
  let b := √(s^2-r*d)
  have bb : b^2 = s^2-r*d := Real.sq_sqrt (by nlinarith [show d ≤ s^2 by unfold d; nlinarith])
  let w := r • m + b • v
  have ww : ‖w‖ = s := by
    apply (sq_eq_sq₀ (norm_nonneg _) (hh.trans hs).le).mp
    rw [← real_inner_self_eq_norm_sq]
    simp only [w,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      mm,mv,real_inner_comm m v,real_inner_self_eq_norm_sq v,hv]
    linear_combination r * rl + bb
  have aux (z : Space) (hz : ‖z‖ = s) (zm : ⟪z,m⟫ = L) (zv : ⟪z,v⟫ = 0) :
      ‖z-w‖ = h := by
    apply (sq_eq_sq₀ (norm_nonneg _) hh.le).mp
    rw [norm_sub_sq_real, ww, hz]
    simp only [w,inner_add_right, real_inner_smul_right, zm, zv, rl, d]
    ring
  exact ⟨w,ww,aux x hx xm xv,aux y hy ym yv⟩

private theorem propagate {S : Set Space} (hc : IsPreconnected S) {h : ℝ} (hh : 0 < h)
    (common : ∀ x ∈ S, ∀ y ∈ S, dist x y < h → ∃ w ∈ S, dist x w = h ∧ dist y w = h)
    (T : Space → Prop)
    (step : ∀ x ∈ S, ∀ y ∈ S, dist x y = h → T x → T y)
    {x y : Space} (hx : x ∈ S) (hy : y ∈ S) (ht : T x) : T y := by
  refine hc.induction₂' (fun u v => T u → T v) ?_ ?_ hx hy ht
  · intro u hu
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds u hh)]
      with v hv hd
    obtain ⟨w,hw,huw,hvw⟩ := common u hu v hv ((dist_comm u v).trans_lt (Metric.mem_ball.mp hd))
    exact ⟨fun h => step w hw v hv ((dist_comm _ _).trans hvw) (step u hu w hw huw h),
           fun h => step w hw u hu ((dist_comm _ _).trans huw) (step v hv w hw hvw h)⟩
  · exact fun _ _ _ _ _ _ f g => g ∘ f

/-- Chords of one prescribed length suffice to propagate a property on a sphere. -/
theorem propagate_sphere (P : Space) {s h : ℝ} (hh : 0 < h) (hs : h < s)
    (T : Space → Prop)
    (step : ∀ x, dist x P = s → ∀ y, dist y P = s → dist x y = h → T x → T y)
    {x y : Space} (hx : dist x P = s) (hy : dist y P = s) (ht : T x) : T y := by
  have hd : 1 < finrank ℝ Space := by simp [Space]
  refine propagate (isPreconnected_sphere (one_lt_rank_of_one_lt_finrank hd) P s)
    hh ?_ T step hx hy ht
  intro u hu v hv huv
  rw [Metric.mem_sphere, dist_eq_norm] at hu hv
  obtain ⟨w,hw,huw,hvw⟩ := chord_aux hh hs hu hv (by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact huv)
  refine ⟨w + P, ?_, ?_, ?_⟩
  · rwa [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_right]
  · rwa [dist_eq_norm, add_comm w, ← sub_sub]
  · rwa [dist_eq_norm, add_comm w, ← sub_sub]

/-- A prescribed positive step propagates a property through the whole space. -/
theorem propagate_space {h : ℝ} (hh : 0 < h) (T : Space → Prop)
    (step : ∀ x y, dist x y = h → T x → T y)
    {x : Space} (ht : T x) (y : Space) : T y := by
  refine propagate isPreconnected_univ hh ?_ T (fun u _ v _ => step u v)
    (mem_univ x) (mem_univ y) ht
  intro u _ v _ huv
  let z := (1/2 : ℝ) • (u-v)
  have hz : ‖z‖ < h := by
    rw [dist_eq_norm] at huv
    unfold z
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  obtain ⟨w,hw,hwz,_⟩ := exists_perp z z
  let b := √(h^2-‖z‖^2)
  have bb : b^2 = h^2-‖z‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
  have aux (t : Space) (ht : ‖t‖ = ‖z‖) (htw : ⟪t,w⟫ = 0) : ‖t-b • w‖ = h := by
    apply (sq_eq_sq₀ (norm_nonneg _) hh.le).mp
    rw [norm_sub_sq_real, ht, real_inner_smul_right, htw, norm_smul b w, hw, mul_one,
      Real.norm_eq_abs, sq_abs, bb]
    ring
  refine ⟨u-z+b • w, mem_univ _, ?_, ?_⟩
  · rw [dist_eq_norm, ← sub_sub, sub_sub_cancel]
    exact aux z rfl hwz
  · rw [dist_eq_norm, ← sub_sub, show v-(u-z) = -z by unfold z; module]
    exact aux (-z) (norm_neg _) (by rw [inner_neg_left,hwz,neg_zero])

end TopComb.RamseyTriangle
