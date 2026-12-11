module

public import TopologicalFLM.Separation

@[expose] public section

/-!
# Inward motion and the compact barrier sublevel

The logarithmic barrier is used only for positive coordinates. Compactness
follows by exponentiating the sublevel inequality, giving a closed condition
on the closed simplex. The product of the coordinates must be positive.
-/

noncomputable section
open Set Finset Filter Topology
namespace TopologicalFLM
open TopComb
variable {I J : Type*} [Fintype I] [Fintype J]

def interiorSimplex (K : Type*) [Fintype K] : Set (K → ℝ) :=
  {p | p ∈ simplex K ∧ ∀ j, 0 < p j}

def inward (t : ℝ) (p : J → ℝ) (j : J) := (1-t) * p j + t / Fintype.card J

theorem inward_zero (p : J → ℝ) : inward 0 p = p := by ext; simp [inward]

theorem inward_mem [Nonempty J] {p : J → ℝ} (hp : p ∈ simplex J)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) : inward t p ∈ interiorSimplex J := by
  have hn : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  have hj (j : J) : 0 < inward t p j :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) (hp.1 j)) (div_pos ht hn)
  refine ⟨⟨fun j => (hj j).le, ?_⟩, hj⟩
  simp only [inward, sum_add_distrib, ← mul_sum, hp.2, mul_one, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

private theorem choose_small {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    ∃ t, 0 < t ∧ t < 1 ∧ P t := by
  have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 ∧ P t :=
    ((gt_mem_nhds zero_lt_one).and h).filter_mono nhdsWithin_le_nhds
  exact ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and h').exists

namespace PairedMatrix
variable (A : PairedMatrix I J)

def sublevel (ρ η c : ℝ) : Set (J → ℝ) :=
  {p | p ∈ interiorSimplex J ∧ A.G ρ η p ≤ c}

theorem mem_sublevel_swap {ρ η c : ℝ} {p : J → ℝ} (hp : p ∈ A.sublevel ρ η c) :
    p ∘ A.s ∈ A.sublevel ρ η c := by
  refine ⟨⟨⟨fun j => hp.1.1.1 _, (Equiv.sum_comp A.s p).trans hp.1.1.2⟩,
    fun j => hp.1.2 _⟩, ?_⟩
  exact (A.G_swap ρ η p).le.trans hp.2

def sublevelSwap (ρ η c : ℝ) : A.sublevel ρ η c → A.sublevel ρ η c :=
  fun p => ⟨p.val ∘ A.s, A.mem_sublevel_swap p.property⟩

/-- This version also works with a continuous perturbation on the closed simplex. -/
theorem compact_barrier [Nonempty I] (ρ η c : ℝ) (hη : 0 < η)
    (R : (J → ℝ) → ℝ) (hR : Continuous R) :
    IsCompact {p | p ∈ interiorSimplex J ∧ A.G ρ η p + R p ≤ c} := by
  classical
  let f := fun p => (A.G ρ 0 p + R p - c) / η
  have he (p) (hp : ∀ j, 0 < p j) :
      A.G ρ η p + R p ≤ c ↔ Real.exp (f p) ≤ ∏ j, p j := by
    have hpos : 0 < ∏ j, p j := prod_pos (fun j _ => hp j)
    rw [← Real.le_log_iff_exp_le hpos, Real.log_prod (fun j _ => (hp j).ne'), A.G_barrier]
    unfold f
    rw [div_le_iff₀ hη]
    constructor <;> intro h <;> linarith only [h]
  have hset : {p | p ∈ interiorSimplex J ∧ A.G ρ η p + R p ≤ c} =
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
  have hcont : Continuous f := (((A.continuous_G_zero ρ).add hR).sub continuous_const).div_const η
  exact (compact_simplex J).inter_right (isClosed_le (Real.continuous_exp.comp hcont) (by fun_prop))

theorem compact_sublevel [Nonempty I] (ρ η c : ℝ) (hη : 0 < η) : IsCompact (A.sublevel ρ η c) := by
  simpa only [sublevel, add_zero] using A.compact_barrier ρ η c hη (fun _ => 0) continuous_const

variable [Nontrivial I] [Nontrivial J] {ρ : ℝ}

theorem sublevel_free (hρ : 0 < ρ) {η c : ℝ} (hη : 0 ≤ η) (hc : c < -ρ)
    (x : A.sublevel ρ η c) : A.sublevelSwap ρ η c x ≠ x := by
  intro he
  exact hc.not_ge ((A.G_fixed hρ hη x.property.1.1 (congrArg Subtype.val he)).trans x.property.2)

/-- A single choice of the mixing and barrier parameters works for all p. -/
theorem uniform_inward (hρ : 0 < ρ) :
    ∃ t η c : ℝ, 0 < t ∧ t < 1 ∧ 0 < η ∧ c < -ρ ∧
      ∀ p ∈ A.region ρ, A.G ρ η (inward t p) < c := by
  obtain ⟨c₀, hc₀, hs⟩ : ∃ c₀ : ℝ, c₀ < -ρ ∧ ∀ p ∈ A.region ρ, A.G ρ 0 p ≤ c₀ :=
    (A.compact_region ρ).exists_forall_le' (α := ℝᵒᵈ) (A.continuous_G_zero ρ).continuousOn
      (fun p hp => A.G_region_lt hρ hp)
  obtain ⟨c, hc, hc'⟩ := exists_between hc₀
  have hh : Continuous (fun z : ℝ × (J → ℝ) => inward z.1 z.2) := by unfold inward; apply continuous_pi; intro j; fun_prop
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ A.region ρ, A.G ρ 0 (inward t p) < c := by
    refine (A.compact_region ρ).eventually_forall_of_forall_eventually fun p hp => ?_
    apply ((A.continuous_G_zero ρ).comp hh).continuousAt.eventually_lt continuousAt_const
    change A.G ρ 0 (inward 0 p) < c
    rw [inward_zero]
    exact (hs p hp).trans_lt hc
  obtain ⟨t, ht, ht', hs'⟩ := choose_small hnear
  have hbar : ∀ᶠ η : ℝ in 𝓝 0, ∀ p ∈ A.region ρ, A.G ρ η (inward t p) < c := by
    refine (A.compact_region ρ).eventually_forall_of_forall_eventually fun p hp => ?_
    have hm : Continuous (fun z : ℝ × (J → ℝ) => inward t z.2) := by unfold inward; apply continuous_pi; intro j; fun_prop
    have hp' := (inward_mem hp.1 ht ht').2
    have hlog : ContinuousAt (fun z : ℝ × (J → ℝ) => ∑ j, Real.log (inward t z.2 j)) (0,p) := by
      exact tendsto_finsetSum _ (fun j _ => ((continuous_apply j).comp hm).continuousAt.log (hp' j).ne')
    have hcon : ContinuousAt (fun z : ℝ × (J → ℝ) => A.G ρ z.1 (inward t z.2)) (0,p) := by
      have he : (fun z : ℝ × (J → ℝ) => A.G ρ z.1 (inward t z.2)) =
          (fun z => A.G ρ 0 (inward t z.2) - z.1 * ∑ j, Real.log (inward t z.2 j)) :=
        funext fun z => A.G_barrier _ _ _
      rw [he]
      exact ((A.continuous_G_zero ρ).comp hm).continuousAt.sub (continuous_fst.continuousAt.mul hlog)
    exact hcon.eventually_lt continuousAt_const (hs' p hp)
  obtain ⟨η, hη, _, h⟩ := choose_small hbar
  exact ⟨t, η, c, ht, ht', hη, hc', h⟩

/-- The map into the smooth, free part of the simplex constructed in §2.2. -/
theorem exists_sublevel_map (hρ : 0 < ρ) :
    ∃ η c : ℝ, 0 < η ∧ c < -ρ ∧
      ∃ u : C(A.region ρ, A.sublevel ρ η c), ∀ p, u (A.swap ρ p) = A.sublevelSwap ρ η c (u p) := by
  obtain ⟨t, η, c, ht, ht', hη, hc, h⟩ := A.uniform_inward hρ
  have hm (p : A.region ρ) : inward t p.val ∈ A.sublevel ρ η c :=
    ⟨inward_mem p.property.1 ht ht', (h p p.property).le⟩
  have hcont : Continuous (fun p : A.region ρ => inward t p.val) :=
    continuous_pi fun j => (continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)).add continuous_const
  exact ⟨η, c, hη, hc, ⟨fun p => ⟨_, hm p⟩, hcont.subtype_mk _⟩, fun _ => rfl⟩

end PairedMatrix
end TopologicalFLM
