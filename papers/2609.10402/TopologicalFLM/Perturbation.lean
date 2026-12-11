module

public import TopologicalFLM.Directional
public import PaperLib.Geometry.Manifold.Transversality.MorseGenericity
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# An invariant convex family of perturbations

For a linear involution T put S = id + T and D = id - T. The family is
ℓ(Sx) + ∑ⱼ (P(Dx)ⱼ)². Every member has nonnegative Hessian. At a free
point and for P injective, changing a single row of P allows arbitrary
variation of the differential in the antisymmetric directions.
-/

noncomputable section
open Set Finset Function Filter Topology TauCeti
open MeasureTheory MeasureTheory.Measure
open scoped ContDiff
namespace TopologicalFLM
variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
abbrev Param (E J : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] ℝ) × (E →L[ℝ] (J → ℝ))

variable (S D : E →L[ℝ] E)

def perturb (p : Param E J) (x : E) := p.1 (S x) + ∑ j, p.2 (D x) j * p.2 (D x) j

theorem smooth_perturb : ContDiff ℝ ∞ (fun z : E × Param E J => perturb S D z.2 z.1) := by
  unfold perturb
  fun_prop

theorem smooth_perturb_fixed (p : Param E J) : ContDiff ℝ ∞ (perturb S D p) :=
  (smooth_perturb (J := J) S D).comp (contDiff_id.prodMk contDiff_const)

theorem perturb_jet (p : Param E J) (x v : E) :
    Jet x v (perturb S D p)
      (p.1 (S v) + ∑ j, 2 * (p.2 (D x) j * p.2 (D v) j))
      (∑ j, 2 * (p.2 (D v) j)^2) := by
  have hj (j : J) : Jet x v (fun y => p.2 (D y) j) (p.2 (D v) j) 0 :=
    Jet.linear ((ContinuousLinearMap.proj j).comp (p.2.comp D))
  have hs : Jet x v (fun y => p.1 (S y)) (p.1 (S v)) 0 := Jet.linear (p.1.comp S)
  have hh (j : J) : Jet x v (fun y => p.2 (D y) j * p.2 (D y) j)
      (2 * (p.2 (D x) j * p.2 (D v) j)) (2 * (p.2 (D v) j)^2) := by
    convert (hj j).mul (hj j) using 1 <;> ring
  unfold perturb
  simpa only [zero_add] using hs.add (Jet.sum hh univ)

theorem perturb_psd (p : Param E J) (x v : E) : 0 ≤ hessianQuadraticForm (perturb S D p) x v := by
  rw [hessianQuadraticForm_apply, (perturb_jet S D p x v).second]
  exact sum_nonneg fun _ _ => mul_nonneg zero_le_two (sq_nonneg _)

private def family (G : E → ℝ) (z : E × Param E J) := G z.1 + perturb S D z.2 z.1
private def differential (G : E → ℝ) (z : E × Param E J) :=
  fderiv ℝ (fun y => family S D G (y,z.2)) z.1

private theorem smooth_family {G : E → ℝ} {z : E × Param E J} (h : ContDiffAt ℝ 2 G z.1) :
    ContDiffAt ℝ 2 (family S D G) z :=
  (h.comp z contDiffAt_fst).add ((smooth_perturb (J := J) S D).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt

private theorem diff_differential {G : E → ℝ} {z : E × Param E J} (h : ContDiffAt ℝ 2 G z.1) :
    DifferentiableAt ℝ (differential S D G) z := by
  have hmap : ContDiff ℝ 2 (fun p : (E × Param E J) × E => (p.2, p.1.2)) := by fun_prop
  have hcomp := (smooth_family S D (z := z) h).comp (z,z.1) hmap.contDiffAt
  have hd : ContDiffAt ℝ 1 (differential S D G) z :=
    ContDiffAt.fderiv (f := fun z : E × Param E J => fun y : E => family S D G (y,z.2))
      (g := Prod.fst) hcomp contDiffAt_fst (by norm_num)
  exact hd.differentiableAt (by simp)

private theorem param_deriv {G : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 G x) (p k : Param E J) (v : E) :
    fderiv ℝ (differential S D G) (x,p) (0,k) v =
      k.1 (S v) + ∑ j, 2 * (p.2 (D x) j * k.2 (D v) j + p.2 (D v) j * k.2 (D x) j) := by
  have hd := diff_differential S D (z := (x,p)) hg
  let F := fun q : Param E J => differential S D G (x,q) v
  have he : fderiv ℝ F p k = fderiv ℝ (differential S D G) (x,p) (0,k) v := by
    let eval : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hprod := (hasFDerivAt_const (𝕜 := ℝ) x p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p)
    exact congrArg (fun l : Param E J →L[ℝ] ℝ => l k)
      ((eval.hasFDerivAt.comp p (hd.hasFDerivAt.comp p hprod)).fderiv)
  rw [← he]
  have hf : F = fun q : Param E J => fderiv ℝ G x v +
      (q.1 (S v) + ∑ j, 2 * (q.2 (D x) j * q.2 (D v) j)) := by
    funext q
    exact ((show Jet x v G _ _ from ⟨hg, rfl, rfl⟩).add (perturb_jet S D q x v)).first
  rw [hf]
  have h1 : Jet p k (fun q => q.1 (S v)) (k.1 (S v)) 0 :=
    Jet.linear ((ContinuousLinearMap.apply ℝ ℝ (S v)).comp (ContinuousLinearMap.fst ℝ (E →L[ℝ] ℝ) (E →L[ℝ] (J → ℝ))))
  have h2 (y : E) (j : J) : Jet p k (fun q => q.2 y j) (k.2 y j) 0 :=
    Jet.linear ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.apply ℝ (J → ℝ) y).comp
      (ContinuousLinearMap.snd ℝ (E →L[ℝ] ℝ) (E →L[ℝ] (J → ℝ)))))
  have hh := Jet.sum (fun j => ((h2 (D x) j).mul (h2 (D v) j)).scale 2) univ
  simpa only [zero_add] using ((Jet.const (fderiv ℝ G x v)).add (h1.add hh)).first

private theorem surj {G : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 G x) (p : Param E J)
    (hD : D x ≠ 0) (hp : Injective p.2) (hs : ∀ y, S y + D y = y + y) :
    Surjective (fderiv ℝ (differential S D G) (x,p)) := by
  classical
  have he : ∃ i, p.2 (D x) i ≠ 0 := by
    by_contra! he
    apply hD
    apply hp
    ext i
    simp [he]
  obtain ⟨i, hi⟩ := he
  intro w
  let a := p.2 (D x) i
  have ha : a ≠ 0 := hi
  let l : E →L[ℝ] ℝ := (1/(4*a)) • w - (w (D x)/(8*a^2)) • ((ContinuousLinearMap.proj i).comp p.2)
  let k : Param E J := ((1/2 : ℝ) • w, ContinuousLinearMap.pi (fun j => if j=i then l else 0))
  refine ⟨(0,k), ?_⟩
  ext v
  rw [param_deriv S D hg]
  rw [Finset.sum_eq_single i (by intro j _ hji; simp [k, hji]) (by simp)]
  have hw : w (S v) + w (D v) = w v + w v := by rw [← map_add, hs, map_add]
  have heval (y : E) : k.2 y i = 1/(4*a) * w y - w (D x)/(8*a^2) * p.2 y i := by simp [k, l]
  rw [heval, heval]
  change 1/2 * w (S v) + 2 * (a * _ + _ * (1/(4*a) * _ - _ * a)) = _
  field_simp
  linear_combination 32*a*hw

variable [FiniteDimensional ℝ E]

/-- Arbitrarily small parameters give a Morse perturbation on U. -/
theorem perturb_exists {G : E → ℝ} {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ 2 G U)
    (hD : ∀ x ∈ U, D x ≠ 0) (hs : ∀ y, S y + D y = y + y)
    (L : E →L[ℝ] (J → ℝ)) (hL : Injective L) {P : Param E J → Prop}
    (hP : ∀ᶠ p in 𝓝 0, P p) :
    ∃ p, P p ∧ HasNondegenerateCriticalPointsOn (fun x => G x + perturb S D p x) U := by
  let A := {p : Param E J | Injective p.2}
  have ho : IsOpen A := ContinuousLinearMap.isOpen_injective.preimage continuous_snd
  let W := U ×ˢ A
  borelize (Param E J)
  have hae := Manifold.ae_hasNondegenerateCriticalPointsOn_parametric
    (addHaar : Measure (Param E J)) (W := W) (U := family S D G) (hU.prod ho)
    (fun z hz => (smooth_family S D (hG.contDiffAt (hU.mem_nhds hz.1))).contDiffWithinAt)
    (fun x a hx _ => surj S D (hG.contDiffAt (hU.mem_nhds hx.1)) a (hD x hx.1) hx.2 hs)
  obtain ⟨V,hV,hoV,h0⟩ := mem_nhds_iff.mp hP
  have hnon : (V ∩ A).Nonempty := by
    let l := fun t : ℝ => ((0,t • L) : Param E J)
    have hl : Continuous l := by unfold l; fun_prop
    have hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), l t ∈ V :=
      (hl.continuousAt.eventually (hoV.mem_nhds (show l 0 ∈ V by simpa [l, Prod.mk_zero_zero] using h0))).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, hv⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and hv).exists
    refine ⟨l t, hv, fun x y h => hL ?_⟩
    exact smul_right_injective _ ht.ne' h
  obtain ⟨p, hp, hv, ha⟩ := (Measure.dense_of_ae hae).exists_mem_open (hoV.inter ho) hnon
  exact ⟨p, hV hv, HasNondegenerateCriticalPointsOn.mono hp (fun x hx => ⟨hx,ha⟩)⟩

end TopologicalFLM
