module

public import TopologicalFLM.BorsukUlam
public import TopologicalFLM.Bounds
public import TopologicalFLM.Examples
public import Mathlib.Topology.TietzeExtension

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM

open Examples Metric
open scoped RealInnerProductSpace

private abbrev Cube (n : ℕ) := {x : Fin (n+1) → ℝ // ‖x‖ = 1}

private theorem coe_ne_zero {n : ℕ} (x : Cube n) : WithLp.toLp 2 x.val ≠ 0 := by
  intro h
  have hh : x.val = 0 := congrArg WithLp.ofLp h
  simpa [hh] using x.property

private def radial (n : ℕ) : C(Cube n, Sphere n) := by
  let f : Cube n → EuclideanSpace ℝ (Fin (n+1)) := fun x => WithLp.toLp 2 x.val
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨fun x => ⟨NormedSpace.normalize (f x), ?_⟩, ?_⟩
  · simpa [f] using NormedSpace.norm_normalize (coe_ne_zero x)
  · exact ((hf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (coe_ne_zero x))).smul hf).subtype_mk _

theorem sphere_obstruction {d k : ℕ} (h : IndexLE (antipode d) k) : d ≤ k := by
  by_contra! hk
  obtain ⟨u,hu,ho⟩ := h
  let F : C(Cube d, Fin d → ℝ) := ⟨fun x i =>
    if h : i.val < k+1 then u (radial d x) ⟨i.val,h⟩ else 0, by
      apply continuous_pi
      intro i
      split_ifs <;> fun_prop⟩
  obtain ⟨g,hg⟩ := F.exists_restrict_eq (isClosed_eq continuous_norm continuous_const)
  have eq (x : Fin (d+1) → ℝ) (hx : ‖x‖ = 1) : g x = F ⟨x,hx⟩ := DFunLike.congr_fun hg ⟨x,hx⟩
  obtain ⟨x,hx,hzero⟩ := PaperLib.Configuration.borsuk_ulam g.continuous (by
    intro x hx
    have hn : ‖-x‖ = 1 := by simpa using hx
    rw [eq _ hn, eq _ hx]
    have he : radial d ⟨-x,hn⟩ = antipode d (radial d ⟨x,hx⟩) :=
      Subtype.ext (NormedSpace.normalize_neg _)
    funext i
    simp only [F, ContinuousMap.coe_mk, Pi.neg_apply, he, ho]
    split_ifs <;> simp)
  rw [eq _ hx] at hzero
  have hu0 : u (radial d ⟨x,hx⟩) = 0 := by
    ext i
    have hh := congrFun hzero (⟨i.val, i.isLt.trans_le hk⟩ : Fin d)
    simpa [F, Nat.le_of_lt_succ i.isLt] using hh
  simpa [hu0] using hu (radial d ⟨x,hx⟩)

variable {X : Type*} [TopologicalSpace X]
/-- Coindex at least d, in its map-existence formulation. -/
def CoindexGE (τ : X → X) (d : ℕ) := ∃ f : C(Sphere d,X), ∀ x, f (-x) = τ (f x)

theorem CoindexGE.le_index {τ : X → X} {d : ℕ} (h : CoindexGE τ d) : ↑(d : ℝ) ≤ index τ := by
  classical
  obtain ⟨f,hf⟩ := h
  have hs : Nonempty (Sphere d) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  unfold index
  rw [ite_eq_left (hs.map f)]
  split_ifs with he
  · rw [WithTop.coe_le_coe, Nat.cast_le]
    exact sphere_obstruction ((Nat.find_spec he).pullback f hf)
  · exact le_top

theorem index_sphere (d : ℕ) : index (antipode d) = ↑(d : ℝ) :=
  le_antisymm ((sphere_via_quotient d).index_le le_rfl)
    (CoindexGE.le_index ⟨ContinuousMap.id _,fun _ => rfl⟩)

theorem exponential_bound {x n r : ℝ} (hn : 1 ≤ n) (hr : 0 < r) (hx : x ≤ 4*r*Real.log (2*n)^2) :
    Real.exp (Real.sqrt (x/r)/2) / 2 ≤ n := by
  have hlog : 0 ≤ Real.log (2*n) := Real.log_nonneg (by linarith)
  have h : Real.sqrt (x/r) ≤ 2*Real.log (2*n) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ hr).mpr (by nlinarith only [hx])⟩
  have he := Real.exp_le_exp.mpr (show Real.sqrt (x/r)/2 ≤ Real.log (2*n) by linarith)
  rw [Real.exp_log (by positivity)] at he
  linarith

end TopologicalFLM
