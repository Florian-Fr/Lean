import RandomThresholds.LMRootAggregate
import Mathlib.Analysis.Real.Sqrt

open Finset Filter Topology Function MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators Classical
noncomputable section

namespace RandomThresholds.LMRootActiveLimit
open LMActualPaths LMWitnessCounting UpperPathMoments LMRootRelabel LMSplitMoment LMRootAggregate LMPairStats LMLeadingMomentBound LMLeadingPatternShape OverlapAsymptotics
variable {K : Type*} [Fintype K] (size : K → ℕ) (T : ∀ h, Template (size h))

variable (k : ℕ) (m A : ℕ → ℕ) (p : ℕ → unitInterval) (a y : ℝ)
    (hm : Tendsto m atTop atTop) (hA : Tendsto A atTop atTop)
    (hp : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0))
    (hmp : Tendsto (fun n => (m n : ℝ)*(p n : ℝ)^2) atTop (𝓝 a))
    (hAp : Tendsto (fun n => (A n : ℝ)*(p n : ℝ)^2) atTop (𝓝 y))

include hm hA hp hmp hAp in
theorem singleMean_limit :
    Tendsto (fun n => singleMean size T (k:=k) (m:=m n+1) (A:=A n) (p n))
      atTop (𝓝 (lambda size a y ^ k)) := by
  have hN : Tendsto (fun n => m n+2) atTop atTop := (tendsto_add_atTop_nat 2).comp hm
  have hNp : Tendsto (fun n => ((m n+2 : ℕ):ℝ)*(p n : ℝ)^2) atTop (𝓝 a) := by
    have hh := hmp.add ((hp.pow 2).const_mul (2:ℝ))
    convert hh using 1
    · funext n
      push_cast
      ring
    · ring
  exact actual_path_first_moment_tendsto size T k (fun n => m n+2) A p a y
    hN hA hp hNp hAp

include hm hA hp hmp hAp in
theorem singleSecond_limit :
    Tendsto (fun n => singleSecond size T (k:=k) (m:=m n+1) (A:=A n) (p n))
      atTop (𝓝 (leadingPairLimit size T k a y)) := by
  have hN : Tendsto (fun n => m n+2) atTop atTop := (tendsto_add_atTop_nat 2).comp hm
  have hNp : Tendsto (fun n => ((m n+2 : ℕ):ℝ)*(p n : ℝ)^2) atTop (𝓝 a) := by
    have hh := hmp.add ((hp.pow 2).const_mul (2:ℝ))
    convert hh using 1
    · funext n
      push_cast
      ring
    · ring
  exact actual_second_moment_tendsto_leading size T k (fun n => m n+2) A p a y
    hN hA hp hNp hAp

include hm hA hp hmp hAp in
theorem splitMoment_limit :
    Tendsto (fun n => splitMomentSum size T k (m n+1) (A n) (p n))
      atTop (𝓝 (splitLeadingLimit size T k a y)) := by
  have hN : Tendsto (fun n => m n+1) atTop atTop := (tendsto_add_atTop_nat 1).comp hm
  have hNp : Tendsto (fun n => ((m n+1 : ℕ):ℝ)*(p n : ℝ)^2) atTop (𝓝 a) := by
    have hh := hmp.add (hp.pow 2)
    convert hh using 1
    · funext n
      push_cast
      ring
    · ring
  exact splitMoment_tendsto size T k (fun n => m n+1) A (fun n => (p n : ℝ)) a y
    hN hA hp hNp hAp

include hm hA hp hmp hAp in
theorem avg_variance_vanish (hc : CanonicalTypes size T) (ha : 0≤a) (hy : 0≤y) :
    Tendsto (fun n => Var[avg size T (k:=k) (m:=m n+1) (A:=A n);
      setBernoulli Set.univ (p n)]) atTop (𝓝 0) := by
  let M := fun n => singleSecond size T (k:=k) (m:=m n+1) (A:=A n) (p n)
  let E := fun n => singleMean size T (k:=k) (m:=m n+1) (A:=A n) (p n)
  let C := fun n => splitMomentSum size T k (m n+1) (A n) (p n)
  let t := fun n => Real.sqrt (m n+1)
  have ht (n) : 0<t n := Real.sqrt_pos.2 (by positivity)
  have hM := singleSecond_limit size T k m A p a y hm hA hp hmp hAp
  have hE := singleMean_limit size T k m A p a y hm hA hp hmp hAp
  have hC := splitMoment_limit size T k m A p a y hm hA hp hmp hAp
  change Tendsto M atTop _ at hM
  change Tendsto E atTop _ at hE
  change Tendsto C atTop _ at hC
  have hm1 : Tendsto (fun n => (m n+1 : ℝ)) atTop atTop := by
    have hh := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ((tendsto_add_atTop_nat 1).comp hm)
    convert hh using 1; funext n; simp
  have hm2 : Tendsto (fun n => (m n+2 : ℝ)) atTop atTop := by
    have hh := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ((tendsto_add_atTop_nat 2).comp hm)
    convert hh using 1; funext n; simp
  have htend : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp hm1
  have hi := tendsto_inv_atTop_zero.comp htend
  have hterm : Tendsto (fun n => t n*k/(m n+1)+1/t n) atTop (𝓝 0) := by
    have h := (hi.const_mul (k:ℝ)).add hi
    convert h using 1
    · funext n
      simp only [Function.comp_apply]
      have hs : t n ^2 = (m n+1:ℝ) := Real.sq_sqrt (by positivity)
      rw [← hs]
      field_simp [ne_of_gt (ht n)]
    · ring
  have hsmall : Tendsto (fun n => M n/(m n+2)) atTop (𝓝 0) := by
    have h := hM.mul (tendsto_inv_atTop_zero.comp hm2)
    simpa only [Function.comp_apply,mul_zero,div_eq_mul_inv] using h
  have hfull : Tendsto (fun n => M n/(m n+2) + C n + (t n*k/(m n+1)+1/t n)*M n - E n^2)
      atTop (𝓝 (splitLeadingLimit size T k a y - (lambda size a y^k)^2)) := by
    have h := ((hsmall.add hC).add (hterm.mul hM)).sub (hE.pow 2)
    simpa only [zero_add,zero_mul,add_zero] using h
  have hc0 := splitLeadingLimit_le size T hc k a y ha hy
  have hx : splitLeadingLimit size T k a y - (lambda size a y^k)^2 ≤ 0 := by
    rw [← pow_mul]
    convert sub_nonpos.mpr hc0 using 1; ring
  let V := fun n => Var[avg size T (k:=k) (m:=m n+1) (A:=A n);
      setBernoulli Set.univ (p n)]
  have hV (n) : V n ≤ M n/(m n+2)+C n+(t n*k/(m n+1)+1/t n)*M n-E n^2 :=
    avg_variance_le size T (p n) (t n) (ht n)
  have hnn (n : ℕ) : 0 ≤ M n/(m n+2)+C n+(t n*k/(m n+1)+1/t n)*M n-E n^2 := by
    have hvn : 0 ≤ V n := variance_nonneg _ _
    exact hvn.trans (hV n)
  have hzero : 0 ≤ splitLeadingLimit size T k a y - (lambda size a y^k)^2 := ge_of_tendsto hfull (Filter.Eventually.of_forall hnn)
  have hle := le_antisymm hx hzero
  rw [hle] at hfull
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfull (fun _ => variance_nonneg _ _) hV

include hm hA hp hmp hAp in
/-- For every error tolerance δ and every fixed path length k, a
    fraction δ(1−Λ⁻¹)/16 of all roots supports k witnessed steps,
    with eventual failure probability at most δ.  The fraction is
    independent of k, permitting k to be chosen after δ. -/
theorem active_fraction_eventually (hc : CanonicalTypes size T) (ha : 0≤a) (hy : 0≤y)
    (hlam : 1<lambda size a y) (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n in atTop, (setBernoulli Set.univ (p n)).real
      {ω : Set (Finset (FullPool (m n+1) (A n))) |
        ((Finset.univ.filter fun r : Fin (m n+2) =>
          0<rootCount size T (k:=k) r ω).card : ℝ) <
          δ*(1-(lambda size a y)⁻¹)/16*(m n+2)} ≤ δ := by
  let L := lambda size a y ^ k
  let β := 1-(lambda size a y)⁻¹
  have hL : 0<L := pow_pos (by linarith) _
  have hβ : 0<β := sub_pos.mpr ((inv_lt_one₀ (by linarith : 0<lambda size a y)).mpr hlam)
  let b := 4*L^2/(δ*β)
  have hb : 0<b := by dsimp [b]; positivity
  have hl := singleMean_limit size T k m A p a y hm hA hp hmp hAp
  have hs := singleSecond_limit size T k m A p a y hm hA hp hmp hAp
  have hv := avg_variance_vanish size T k m A p a y hm hA hp hmp hAp hc ha hy
  have hlim : leadingPairLimit size T k a y ≤ L^2/β := by
    refine (leadingPairLimit_le size T hc k a y ha hy).trans ?_
    have hh := momentRatio_le (lambda size a y) k hlam
    simpa [L,β,pow_mul,Nat.mul_comm] using hh
  have hhigh : leadingPairLimit size T k a y < 2*L^2/β := by
    have hh : 0<L^2/β := div_pos (sq_pos_of_pos hL) hβ
    rw [mul_div_assoc]
    linarith
  have he : ∀ᶠ n in atTop, L/2+L/4 ≤ singleMean size T (k:=k) (m:=m n+1)
      (A:=A n) (p n) :=
    (hl.eventually_const_lt (by dsimp [L]; linarith)).mono fun _ h => h.le
  have hse : ∀ᶠ n in atTop, singleSecond size T (k:=k) (m:=m n+1)
      (A:=A n) (p n) < 2*L^2/β := hs.eventually_lt_const hhigh
  have hve : ∀ᶠ n in atTop, Var[avg size T (k:=k) (m:=m n+1) (A:=A n);
      setBernoulli Set.univ (p n)] < δ/2*(L/4)^2 :=
    hv.eventually_lt_const (by positivity)
  filter_upwards [he,hse,hve] with n he hse hve
  have htail := active_root_tail size T (k:=k) (m:=m n+1) (A:=A n)
    (p n) (L/2) b (L/4) (by positivity) hb (by positivity) he
  have hθ : (L/2)^2/b = δ*β/16 := by
    dsimp [b]
    field_simp
    ring
  rw [hθ] at htail
  have hv' : Var[avg size T (k:=k) (m:=m n+1) (A:=A n);
      setBernoulli Set.univ (p n)]/(L/4)^2 ≤ δ/2 :=
    (div_le_iff₀ (by positivity)).2 hve.le
  have hs' : singleSecond size T (k:=k) (m:=m n+1) (A:=A n) (p n) / b ≤ δ/2 := by
    apply (div_le_iff₀ hb).2
    have hh : δ/2*b = 2*L^2/β := by dsimp [b]; field_simp; ring
    rw [hh]
    exact hse.le
  have heq : ((m n+1 : ℕ):ℝ)+1 = (m n:ℝ)+2 := by push_cast; ring
  rw [heq] at htail
  exact htail.trans (by linarith only [hv',hs'])

end RandomThresholds.LMRootActiveLimit
