module

public import TopologicalFLM.SampleDimension

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Sampling
open TopComb
open TauCeti Topology
open scoped Classical
variable {V J : Type*} [Fintype V]

open Filter TopologicalSpace
open scoped ContDiff
variable [Fintype J]
structure Data (J : Type*) where
  n : ℕ
  b : Kernel J
  a : ℝ
  ε : ℝ
namespace Data
variable (A : Data J)

def G (η : ℝ) (p : J → ℝ) := potential A.n A.b A.a η p - A.ε/2
theorem G_barrier (η : ℝ) (p : J → ℝ) : A.G η p = A.G 0 p - η * ∑ j,Real.log (p j) := by
  unfold G potential;ring
theorem continuous_G_zero : Continuous (A.G 0) := by
  have h := (smooth A.n A.b).continuous
  unfold G potential; simp only [neg_zero,zero_mul,add_zero]
  exact (h.add (continuous_const.mul (continuous_finsetSum univ (fun i _ =>
    Real.continuous_mul_log.comp (continuous_apply i))))).sub continuous_const

def sublevel (η c : ℝ) := {p | p ∈ interiorSimplex J ∧ A.G η p ≤ c}
theorem compact_barrier (η c : ℝ) (hη : 0 < η)
    (R : (J → ℝ) → ℝ) (hR : Continuous R) :
    IsCompact {p | p ∈ interiorSimplex J ∧ A.G η p + R p ≤ c} := by
  classical
  let f := fun p => (A.G 0 p + R p - c) / η
  have he (p) (hp : ∀ j, 0 < p j) :
      A.G η p + R p ≤ c ↔ Real.exp (f p) ≤ ∏ j, p j := by
    have hpos : 0 < ∏ j, p j := prod_pos (fun j _ => hp j)
    rw [← Real.le_log_iff_exp_le hpos, Real.log_prod (fun j _ => (hp j).ne'), A.G_barrier]
    unfold f
    rw [div_le_iff₀ hη]
    constructor <;> intro h <;> linarith only [h]
  have hset : {p | p ∈ interiorSimplex J ∧ A.G η p + R p ≤ c} =
      simplex J ∩ {p | Real.exp (f p) ≤ ∏ j, p j} := by
    ext p
    constructor
    · rintro ⟨⟨hs, hp⟩, hv⟩
      exact ⟨hs, (he p hp).mp hv⟩
    · rintro ⟨hs, hv⟩
      have hpos : 0 < ∏ j, p j := (Real.exp_pos _).trans_le hv
      have hp (j : J) : 0 < p j := lt_of_le_of_ne' (hs.1 j)
        (fun hz => hpos.ne' (prod_eq_zero (mem_univ j) hz))
      exact ⟨⟨hs, hp⟩, (he p hp).mpr hv⟩
  rw [hset]
  have hcont : Continuous f := (((A.continuous_G_zero).add hR).sub continuous_const).div_const η
  exact (compact_simplex J).inter_right (isClosed_le (Real.continuous_exp.comp hcont) (by fun_prop))

theorem compact_sublevel (η c : ℝ) (hη : 0 < η) : IsCompact (A.sublevel η c) := by
  simpa only [sublevel, add_zero] using A.compact_barrier η c hη (fun _ => 0) continuous_const

private theorem choose_small {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    ∃ t, 0 < t ∧ t < 1 ∧ P t := by
  have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 ∧ P t :=
    ((gt_mem_nhds zero_lt_one).and h).filter_mono nhdsWithin_le_nhds
  exact ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and h').exists

theorem uniform_inward [Nonempty J] (S : Set (J → ℝ)) (hcS : IsCompact S) (hsS : S ⊆ simplex J) (sep : ∀ p ∈ S, A.G 0 p < 0) :
    ∃ t η c : ℝ, 0 < t ∧ t < 1 ∧ 0 < η ∧ c < 0 ∧ (∀ s ∈ Set.Icc 0 t, ∀ p ∈ S, A.G 0 (inward s p) < c) ∧
      ∀ p ∈ S, A.G η (inward t p) < c := by
  obtain ⟨c₀, hc₀, hs⟩ : ∃ c₀ : ℝ, c₀ < 0 ∧ ∀ p ∈ S, A.G 0 p ≤ c₀ :=
    hcS.exists_forall_le' (α := ℝᵒᵈ) (A.continuous_G_zero).continuousOn
      (fun p hp => sep p hp)
  obtain ⟨c, hc, hc'⟩ := exists_between hc₀
  have hh : Continuous (fun z : ℝ × (J → ℝ) => inward z.1 z.2) := by unfold inward; apply continuous_pi; intro j; fun_prop
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ S, A.G 0 (inward t p) < c := by
    refine hcS.eventually_forall_of_forall_eventually fun p hp => ?_
    apply ((A.continuous_G_zero).comp hh).continuousAt.eventually_lt continuousAt_const
    change A.G 0 (inward 0 p) < c
    rw [inward_zero]
    exact (hs p hp).trans_lt hc
  obtain ⟨t,ht,hts⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (((gt_mem_nhds zero_lt_one).and hnear).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ht',hs'⟩ := hts ⟨ht.le,le_rfl⟩
  have hbar : ∀ᶠ η : ℝ in 𝓝 0, ∀ p ∈ S, A.G η (inward t p) < c := by
    refine hcS.eventually_forall_of_forall_eventually fun p hp => ?_
    have hm : Continuous (fun z : ℝ × (J → ℝ) => inward t z.2) := by unfold inward; apply continuous_pi; intro j; fun_prop
    have hp' := (inward_mem (hsS hp) ht ht').2
    have hlog : ContinuousAt (fun z : ℝ × (J → ℝ) => ∑ j, Real.log (inward t z.2 j)) (0,p) := by
      exact tendsto_finsetSum _ (fun j _ => ((continuous_apply j).comp hm).continuousAt.log (hp' j).ne')
    have hcon : ContinuousAt (fun z : ℝ × (J → ℝ) => A.G z.1 (inward t z.2)) (0,p) := by
      have he : (fun z : ℝ × (J → ℝ) => A.G z.1 (inward t z.2)) =
          (fun z => A.G 0 (inward t z.2) - z.1 * ∑ j, Real.log (inward t z.2 j)) :=
        funext fun z => A.G_barrier _ _
      rw [he]
      exact ((A.continuous_G_zero).comp hm).continuousAt.sub (continuous_fst.continuousAt.mul hlog)
    exact hcon.eventually_lt continuousAt_const (hs' p hp)
  obtain ⟨η, hη, _, h⟩ := choose_small hbar
  exact ⟨t, η, c, ht, ht', hη, hc', fun s hs => (hts hs).2, h⟩


def domain (J : Type*) [Fintype J] : Opens (Z J) :=
  ⟨{x | ∀ j,0 < decode x j},by
    rw [Set.ofPred_forall];exact isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const ((continuous_apply j).comp smooth_decode.continuous))⟩
theorem domain_prob [Nonempty J] (x : domain J) : decode x.val ∈ simplex J := ⟨fun i => (x.2 i).le,decode_sum _⟩

theorem smooth_G (η : ℝ) : ContDiffOn ℝ ∞ (A.G η ∘ decode) (domain J) := by
  intro x hx
  have hd (j : J) : ContDiff ℝ ∞ (fun y : Z J => decode y j) :=
    (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).contDiff.comp smooth_decode
  have hlog (j : J) : ContDiffAt ℝ ∞ (fun y : Z J => Real.log (decode y j)) x :=
    (hd j).contDiffAt.log (hx j).ne'
  have h : ContDiff ℝ ∞ (fun y : Z J => avg (decode y) A.n A.b) := (smooth A.n A.b).comp smooth_decode
  apply ContDiffAt.contDiffWithinAt
  unfold G potential Function.comp
  exact ((h.contDiffAt.add (contDiffAt_const.mul (ContDiffAt.sum (fun j _ => (hd j).contDiffAt.mul (hlog j))))).add
    (contDiffAt_const.mul (ContDiffAt.sum (fun j _ => hlog j)))).sub contDiffAt_const

theorem compact_domain_sublevel [Nonempty J] (η c : ℝ) (hη : 0 < η) :
    IsCompact {x : domain J | A.G η (decode x.val) ≤ c} := by
  have hc := compact_decode_preimage (A.compact_sublevel η c hη) (fun _ h => h.1.1)
  rw [Subtype.isCompact_iff]
  convert hc using 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩; exact ⟨⟨domain_prob y,y.2⟩,hy⟩
  exact fun h => ⟨⟨x,h.1.2⟩,h.2,rfl⟩

theorem sep [Nonempty J] (ha : 0 ≤ A.a) (hε : 0 < A.ε) {p : J → ℝ}
    (hp : p ∈ simplex J) (he : avg p A.n A.b = 0) : A.G 0 p < 0 := by
  unfold G potential
  rw [he]
  linarith [mul_nonpos_of_nonneg_of_nonpos ha (entropy_bounds hp).2]

theorem stays [Nonempty J] (ha : 0 ≤ A.a) (hc : A.a * Real.log (Fintype.card J) ≤ A.ε/2)
    {p : J → ℝ} (hp : p ∈ simplex J) {η} (hη : 0 ≤ η) (h : A.G η p < 0) : avg p A.n A.b < A.ε := by
  have hl : ∑ j, Real.log (p j) ≤ 0 := sum_nonpos fun j _ => Real.log_nonpos (hp.1 j) (coord_le_one hp j)
  unfold G potential at h
  linarith [mul_nonpos_of_nonneg_of_nonpos hη hl,mul_le_mul_of_nonneg_left (entropy_bounds hp).1 ha]
end Data
end TopologicalFLM.Sampling
