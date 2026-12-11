module

public import TopologicalFLM.ChannelPotential

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Information
open TopComb

open scoped ContDiff
open Set Filter Topology
variable {I J : Type*} [Fintype I] [Fintype J]
private theorem choose_small {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    ∃ t, 0 < t ∧ t < 1 ∧ P t := by
  have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 ∧ P t :=
    ((gt_mem_nhds zero_lt_one).and h).filter_mono nhdsWithin_le_nhds
  exact ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and h').exists


structure Channel (I J : Type*) [Fintype I] [Fintype J] extends PairedMatrix I J where
  μ : I → ℝ
  ν : J → ℝ
  mu : μ ∈ interiorSimplex I
  nu : ν ∈ interiorSimplex J
  mu_inv : ∀ i, μ (r i) = μ i
  nu_inv : ∀ j, ν (s j) = ν j
  a : ℝ
  b : ℝ
  apos : 0 < a
  bpos : 0 < b

namespace Channel
variable (A : Channel I J)
def G (η : ℝ) := potential A.μ A.ν A.B A.a A.b η
theorem G_swap (η : ℝ) (p : J → ℝ) : A.G η (p ∘ A.s) = A.G η p := by
  have he : shift A.b A.μ (row A.B (p ∘ A.s)) = shift A.b A.μ (row A.B p) ∘ A.r := by
    funext i; simp only [Function.comp_apply,shift,A.mu_inv,A.toPairedMatrix.row_swap,A.toPairedMatrix.row_neg]
  have hpart : partitionSum A.b (shift A.b A.μ (row A.B (p ∘ A.s))) =
      partitionSum A.b (shift A.b A.μ (row A.B p)) := by
    rw [he]; exact Equiv.sum_comp A.r (weight A.b (shift A.b A.μ (row A.B p)))
  have hk : kl (p ∘ A.s) A.ν = kl p A.ν := by
    unfold kl
    simpa only [A.nu_inv,Function.comp_apply] using
      Equiv.sum_comp A.s (fun j => p j * Real.log (p j) + -Real.log (A.ν j)*p j)
  unfold G potential; rw [hpart,hk]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp A.s (fun j => Real.log (p j))]

theorem G_fixed {η : ℝ} (hη : 0 ≤ η) {p : J → ℝ} (hp : p ∈ simplex J)
    (he : p ∘ A.s = p) : 0 ≤ A.G η p := by
  have eq : row A.B p = 0 := funext (A.toPairedMatrix.row_fixed he)
  have hb : ∑ j, Real.log (p j) ≤ 0 := sum_nonpos fun j _ => Real.log_nonpos (hp.1 j) (coord_le_one hp j)
  unfold G potential; rw [eq,neg_mul,← soft,soft_zero A.bpos A.mu,neg_zero,zero_add]
  exact add_nonneg (mul_nonneg A.apos.le (kl_nonneg hp A.nu)) (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hη) hb)
theorem G_barrier (η : ℝ) (p : J → ℝ) :
    A.G η p = A.G 0 p - η * ∑ j, Real.log (p j) := by
  unfold G potential
  ring

theorem continuous_G_zero [Nonempty I] : Continuous (A.G 0) := by
  have ha (b : ℝ) : Continuous (fun p => Real.log (partitionSum b (shift b A.μ (row A.B p)))) := by
    apply Continuous.log _ (fun p => (partitionSum_pos b (shift b A.μ (row A.B p))).ne')
    unfold partitionSum weight shift row
    fun_prop
  change Continuous (fun p => potential _ _ _ _ _ _ p)
  simp only [potential, neg_zero, zero_mul, add_zero]
  exact (continuous_const.mul (ha _)).add (continuous_const.mul (continuous_kl _))

def sublevel (η c : ℝ) : Set (J → ℝ) :=
  {p | p ∈ interiorSimplex J ∧ A.G η p ≤ c}

theorem mem_sublevel_swap {η c : ℝ} {p : J → ℝ} (hp : p ∈ A.sublevel η c) :
    p ∘ A.s ∈ A.sublevel η c := by
  refine ⟨⟨⟨fun j => hp.1.1.1 _, (Equiv.sum_comp A.s p).trans hp.1.1.2⟩,
    fun j => hp.1.2 _⟩, ?_⟩
  exact (A.G_swap η p).le.trans hp.2

def sublevelSwap (η c : ℝ) : A.sublevel η c → A.sublevel η c :=
  fun p => ⟨p.val ∘ A.s, A.mem_sublevel_swap p.property⟩

/-- This version also works with a continuous perturbation on the closed simplex. -/
theorem compact_barrier [Nonempty I] (η c : ℝ) (hη : 0 < η)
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

theorem compact_sublevel [Nonempty I] (η c : ℝ) (hη : 0 < η) : IsCompact (A.sublevel η c) := by
  simpa only [sublevel, add_zero] using A.compact_barrier η c hη (fun _ => 0) continuous_const

theorem uniform_inward [Nonempty I] [Nonempty J] (S : Set (J → ℝ)) (hcS : IsCompact S) (hsS : S ⊆ simplex J) (sep : ∀ p ∈ S, A.G 0 p < 0) :
    ∃ t η c : ℝ, 0 < t ∧ t < 1 ∧ 0 < η ∧ c < 0 ∧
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
  obtain ⟨t, ht, ht', hs'⟩ := choose_small hnear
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
  exact ⟨t, η, c, ht, ht', hη, hc', h⟩

theorem smooth_G [Nonempty I] (η : ℝ) : ContDiffOn ℝ ∞ (A.G η ∘ decode) A.toPairedMatrix.domain := by
  intro x hx
  have hd (j : J) : ContDiff ℝ ∞ (fun y : Z J => decode y j) :=
    (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).contDiff.comp smooth_decode
  have hlog (j : J) : ContDiffAt ℝ ∞ (fun y : Z J => Real.log (decode y j)) x :=
    (hd j).contDiffAt.log (hx.1 j).ne'
  have hsum (b : ℝ) : ContDiff ℝ ∞ (fun y : Z J => partitionSum b (shift b A.μ (row A.B (decode y)))) := by
    unfold partitionSum weight shift row
    fun_prop
  have hpart (b : ℝ) := (hsum b).contDiffAt.log (partitionSum_pos b (shift b A.μ (row A.B (decode x)))).ne'
  apply ContDiffAt.contDiffWithinAt
  exact ((contDiffAt_const.mul (hpart _)).add (contDiffAt_const.mul
    (ContDiffAt.sum (fun j _ => ((hd j).contDiffAt.mul (hlog j)).add (contDiffAt_const.mul (hd j).contDiffAt))))).add
      (contDiffAt_const.mul (ContDiffAt.sum (fun j _ => hlog j)))

variable {η b : ℝ}
theorem mem_domain_of_sublevel (hη : 0 < η) (hb : b < 0) {x : Z J}
    (hx : decode x ∈ A.sublevel η b) : x ∈ A.toPairedMatrix.domain := by
  refine ⟨hx.1.2, fun he => ?_⟩
  have hs : decode x ∘ A.s = decode x := congrArg decode he
  exact hb.not_ge ((A.G_fixed hη.le hx.1.1 hs).trans hx.2)

variable [Nonempty I] [Nonempty J]
theorem compact_domain_sublevel (hη : 0 < η) (hb : b < 0) :
    IsCompact {x : A.toPairedMatrix.domain | A.G η (decode x.val) ≤ b} := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have he : Subtype.val '' {x : A.toPairedMatrix.domain | A.G η (decode x.val) ≤ b} = decode ⁻¹' A.sublevel η b := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨A.toPairedMatrix.decode_mem y.property, y.property.1⟩, hy⟩
    · intro hx
      exact ⟨⟨x, A.mem_domain_of_sublevel hη hb hx⟩, hx.2, rfl⟩
  rw [he]
  exact compact_decode_preimage (A.compact_sublevel _ _ hη) (fun _ hp => hp.1.1)

theorem indexLE_sublevel
    {η a : ℝ} (hη : 0 < η) (ha : a < 0) :
    IndexLE (A.sublevelSwap η a) ⌊1/(A.a*A.b)⌋₊ := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  let f : C(A.sublevel η a, Z J) := ⟨fun x => center x.val, continuous_center.comp continuous_subtype_val⟩
  have hf (x : A.sublevel η a) : decode (f x) = x.val := decode_center x.property.1.1.2
  refine indexLE_open_potential A.toPairedMatrix.domain A.toPairedMatrix.T A.toPairedMatrix.T_inv A.toPairedMatrix.T_mem (fun _ hx => hx.2)
    (decode ⁻¹' simplex J) (compact_decode_preimage (compact_simplex J) Subset.rfl)
    (fun _ hx => A.toPairedMatrix.decode_mem hx) (zeroSum J).subtypeL Subtype.val_injective
    (A.G η ∘ decode) (A.smooth_G η) (fun x _ => A.G_swap η (decode x))
    hab (A.compact_domain_sublevel hη hb) ?_ f ?_ ?_ ?_
  · intro R x hx hR hp
    have hh := morseIndex_potential A.μ A.ν A.B A.bound A.a A.b η A.bpos hη.le (uniform J)
      (zeroSum J).subtypeL Subtype.val_injective x hx.1 (decode_sum x) R hR hp
    apply Nat.le_floor
    exact (le_div_iff₀ (mul_pos A.apos A.bpos)).mpr (by rw [mul_comm]; exact hh)
  · intro x
    apply A.mem_domain_of_sublevel hη ha
    rw [hf]; exact x.property
  · intro x
    apply decode_inj
    rw [A.toPairedMatrix.decode_T, hf, hf]
    rfl
  · intro x
    simpa only [Function.comp_apply, hf] using x.property.2


theorem bound_map {X : Type*} [TopologicalSpace X] [CompactSpace X] (τ : X → X)
    (Q : C(X,J → ℝ)) (hq : ∀ x, Q x ∈ simplex J) (hs : ∀ x, Q (τ x) = Q x ∘ A.s)
    (he : ∀ x, A.G 0 (Q x) < 0) : index τ ≤ ↑(1/(A.a*A.b) : ℝ) := by
  obtain ⟨t,η,c,ht,ht',hη,hc,h⟩ := A.uniform_inward (range Q) (isCompact_range Q.continuous)
    (by rintro _ ⟨x,rfl⟩; exact hq x) (by rintro _ ⟨x,rfl⟩; exact he x)
  have hm (x : X) : inward t (Q x) ∈ A.sublevel η c :=
    ⟨inward_mem (hq x) ht ht',(h _ (mem_range_self x)).le⟩
  let f : C(X,A.sublevel η c) := ⟨fun x => ⟨_,hm x⟩,by unfold inward; fun_prop⟩
  have hf (x : X) : f (τ x) = A.sublevelSwap η c (f x) := by
    apply Subtype.ext; change inward t (Q (τ x)) = _; rw [hs]; rfl
  exact ((A.indexLE_sublevel hη hc).pullback f hf).index_le (Nat.floor_le (one_div_nonneg.mpr (mul_pos A.apos A.bpos).le))
end Channel
end TopologicalFLM.Information
