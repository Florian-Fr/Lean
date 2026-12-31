import RandomThresholds.EntropyChain
import RandomThresholds.WitnessCounting
import Mathlib.Analysis.Calculus.TangentCone.Real

open Finset Filter Topology
open scoped BigOperators
noncomputable section

namespace RandomThresholds.FusySupercritical
open Pruning

def derivSeries (a : ℕ → ℝ) (z : ℝ) := ∑' n, rootDerivTerm a z n

def parameterSlope (x : ℝ) : ℝ := (1+x)^6/(1+2*x)^3

theorem parameterSlope_derivative {x : ℝ} (hx : 0≤x) :
    HasDerivAt parameterSlope (6*x*(1+x)^5/((1+2*x)^4)) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1+t) 1 x := by
    simpa using HasDerivAt.fun_add (hasDerivAt_const x (1:ℝ)) (hasDerivAt_id x)
  have h2 : HasDerivAt (fun t : ℝ => 1+2*t) 2 x := by
    simpa using HasDerivAt.fun_add (hasDerivAt_const x (1:ℝ)) ((hasDerivAt_id x).const_mul 2)
  have h := (h1.fun_pow 6).div (h2.fun_pow 3) (by positivity : (1+2*x)^3 ≠ 0)
  unfold parameterSlope
  convert h using 1
  field_simp
  ring

theorem derivativeSeries_differentiable (a : ℕ → ℝ) (ha : ∀ n, 0≤a n)
    {z r : ℝ} (hz : 0<z) (hzr : z<r) (hr : Summable (fun n => a n*r^(n+1))) :
    DifferentiableAt ℝ (derivSeries a) z := by
  let b := (z+r)/2
  have hb : 0<b := by dsimp [b]; linarith
  have hzb : z<b := by dsimp [b]; linarith
  have hbr : b<r := by dsimp [b]; linarith
  let a' := fun n : ℕ => (n+2:ℝ)*a (n+1)
  have ha' (n) : 0≤a' n := mul_nonneg (by positivity) (ha _)
  have hsum := (rootSeries_derivative a ha hb hbr hr).1
  have hsum' := (summable_nat_add_iff (f:=rootDerivTerm a b) 1).2 hsum
  have hsum'' : Summable (fun n => a' n*b^(n+1)) := by
    convert hsum' using 1
    funext n
    simp only [a',rootDerivTerm,Nat.cast_add,Nat.cast_one]
    ring
  have hd := (rootSeries_derivative a' ha' hz hzb hsum'').2
  have he : derivSeries a =ᶠ[𝓝 z] fun x => a 0 + rootSeries a' x := by
    filter_upwards [eventually_gt_nhds hz,eventually_lt_nhds hzr] with x hx hxr
    have hs := (rootSeries_derivative a ha hx hxr hr).1
    unfold derivSeries rootSeries
    rw [hs.tsum_eq_zero_add]
    simp only [rootDerivTerm,Nat.cast_zero,zero_add,one_mul,pow_zero,mul_one]
    congr 1
    apply tsum_congr
    intro n
    simp only [a',Nat.cast_add,Nat.cast_one]
    ring
  exact ((hasDerivAt_const z (a 0)).add hd).differentiableAt.congr_of_eventuallyEq he

/-- The irreducible-triangulation series has a singularity at 4/27.
    The displayed Fusy parameter identity is the only enumerative input;
    all analytic reasoning here is kernel checked. -/
theorem irred_not_summable_supercritical (a : ℕ → ℝ) (ha : ∀ n, 0≤a n)
    (hformula : ∀ t : ℝ, 0<t → t<1/2 → rootSeries a (fuseZ t)=fuseC t)
    {r : ℝ} (hr : 4/27<r) :
    ¬ Summable (fun n => a n*r^(n+1)) := by
  intro hs
  let z₀ := (4/27:ℝ)
  let t₀ := (1/2:ℝ)
  let D := derivSeries a
  have hD := derivativeSeries_differentiable a ha (by norm_num : 0<z₀) hr hs
  let s := deriv D z₀
  have hDs : HasDerivAt D s z₀ := hD.hasDerivAt
  have hz := fuseZ_hasDerivAt t₀ (by norm_num)
  have hz' : HasDerivAt fuseZ 0 t₀ := by simpa [t₀] using hz
  have heq : fuseZ t₀ = z₀ := fuseZ_critical
  have hcomp : HasDerivAt (D ∘ fuseZ) 0 t₀ := by
    have hh := (show HasDerivAt D s (fuseZ t₀) by rwa [heq]).comp t₀ hz'
    simpa using hh
  have hformulaD (t : ℝ) (ht : 0<t) (ht' : t<t₀) :
      D (fuseZ t)=parameterSlope t := by
    have hfz : 0<fuseZ t := by unfold fuseZ; positivity
    have hgap := fuseZ_gap t ht.le
    have hgap' : 0≤(1-2*t)^2*(t+4)/(27*(1+t)^3) := by positivity
    have hfzr : fuseZ t<r := by linarith
    have hd := (rootSeries_derivative a ha hfz hfzr hs).2
    have h1 := (fuseZ_hasDerivAt t ht.le)
    have h2 := (fuseCSimple_hasDerivAt t ht.le).congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds ht] with x hx
      exact fuseC_simplify x hx.le)
    have hEq : fuseC =ᶠ[𝓝 t] rootSeries a ∘ fuseZ := by
      filter_upwards [eventually_gt_nhds ht,eventually_lt_nhds ht'] with x hx hxt
      exact (hformula x hx hxt).symm
    have h := ((hd.comp t h1).congr_of_eventuallyEq hEq).unique h2
    have h0 : (1-2*t)/(1+t)^4 ≠ 0 := div_ne_zero (by dsimp [t₀] at ht'; linarith) (by positivity)
    change D (fuseZ t) * ((1-2*t)/(1+t)^4) = _ at h
    apply (mul_right_cancel₀ h0)
    rw [h]
    unfold parameterSlope
    field_simp
  have he : parameterSlope =ᶠ[𝓝[Set.Iio t₀] t₀] D ∘ fuseZ := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by norm_num : 0<t₀)),
      self_mem_nhdsWithin (s:=Set.Iio t₀) (a:=t₀)] with t ht ht'
    exact (hformulaD t ht ht').symm
  have hsl := parameterSlope_derivative (x:=t₀) (by norm_num)
  have hval : parameterSlope t₀ = (D ∘ fuseZ) t₀ :=
    tendsto_nhds_unique_of_eventuallyEq hsl.continuousAt.continuousWithinAt
      hcomp.continuousAt.continuousWithinAt he
  have hzero := hcomp.hasDerivWithinAt.congr_of_eventuallyEq he hval
  have hnonzero : HasDerivWithinAt parameterSlope (6*t₀*(1+t₀)^5/(1+2*t₀)^4) (Set.Iio t₀) t₀ := hsl.hasDerivWithinAt
  have heq := (hzero.derivWithin (uniqueDiffWithinAt_Iio t₀)).symm.trans (hnonzero.derivWithin (uniqueDiffWithinAt_Iio t₀))
  norm_num [t₀] at heq

/-- In the supercritical regime a finite family excluding the bare
    tetrahedron already has total witness weight strictly above one. -/
theorem finite_primitive_mass_gt_one (a : ℕ → ℝ) (ha : ∀ n, 0≤a n)
    (hformula : ∀ t : ℝ, 0<t → t<1/2 → rootSeries a (fuseZ t)=fuseC t)
    {r : ℝ} (hr : 4/27<r) :
    ∃ N : ℕ, 1 < ∑ n ∈ range N, a (n+1)*r^(n+2) := by
  by_contra hn
  push Not at hn
  have hr0 : 0<r := by linarith
  have hsum : Summable (fun n => a (n+1)*r^(n+2)) :=
    summable_of_sum_range_le (fun n => mul_nonneg (ha _) (pow_nonneg hr0.le _)) hn
  have hs : Summable (fun n => a n*r^(n+1)) := (summable_nat_add_iff 1).1 hsum
  exact irred_not_summable_supercritical a ha hformula hr hs

open WitnessCounting

/-- Transfer the finite primitive mass to the typed witness alphabet of
    the actual path moment proof.  The finite types F carry the exact
    actual rooted isomorphism classes of the specified interior size. -/
theorem finite_typed_lambda_gt_one (F : ℕ → Type*) [∀ n,Fintype (F n)]
    (typ : ∀ n, F n → DiskType)
    (hsize : ∀ n (f : F n), (typ n f).interior = n)
    (hformula : ∀ t : ℝ, 0<t → t<1/2 →
      rootSeries (fun n => (Fintype.card (F n):ℝ)) (fuseZ t)=fuseC t)
    {r : ℝ} (hr : 4/27<r) :
    ∃ N : ℕ, 1 < lambda (fun f : Σ i : Fin N,F (i.val+1) => typ _ f.2) r := by
  obtain ⟨N,hN⟩ := finite_primitive_mass_gt_one (fun n => (Fintype.card (F n):ℝ))
    (fun _ => Nat.cast_nonneg _) hformula hr
  refine ⟨N,?_⟩
  unfold lambda
  rw [Fintype.sum_sigma' (fun (i : Fin N) (f : F (i.val+1)) => r^(1+(typ _ f).interior))]
  simp_rw [hsize]
  simp only [sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range] at hN
  convert hN using 2
  congr 2
  omega

end RandomThresholds.FusySupercritical
