module

public import TopologicalFLM.EquivariantSampling
public import TopologicalFLM.SampleBarrier

@[expose] public section
noncomputable section
namespace TopologicalFLM.GroupMatrix
open TopComb

open Set Topology Finset TauCeti ConnectedCover EquivariantMorse Permutations Filter
open scoped Classical Permutations Manifold ContDiff
variable {Γ I J : Type} [Group Γ] [Fintype I] [Fintype J] [MulAction Γ I] [MulAction Γ J]

structure Data (I J : Type) where
  B : I → J → ℝ
  bounded : ∀ i j,|B i j| ≤ 1
namespace Data
variable (A : Data I J)

def region (ρ : ℝ) : Set (J → ℝ) :=
  {p | p ∈ simplex J ∧ ∃ i, ρ ≤ row A.B p i}

theorem compact_region (ρ : ℝ) : IsCompact (A.region ρ) := by
  have hc (i : I) : Continuous (fun p => row A.B p i) := by unfold row; fun_prop
  have he : A.region ρ = simplex J ∩ ⋃ i, {p | ρ ≤ row A.B p i} := by
    ext p
    simp [region]
  rw [he]
  exact (compact_simplex J).inter_right (isClosed_iUnion_of_finite fun i =>
    isClosed_le continuous_const (hc i))

def G (ρ η : ℝ) := negPotential A.B (temperature (Fintype.card J) ρ)
  (temperature (Fintype.card I) ρ) η

theorem G_barrier (ρ η : ℝ) (p : J → ℝ) :
    A.G ρ η p = A.G ρ 0 p - η * ∑ j, Real.log (p j) := by
  unfold G negPotential
  ring

theorem continuous_G_zero [Nonempty I] (ρ : ℝ) : Continuous (A.G ρ 0) := by
  have ha (b : ℝ) : Continuous (fun p => Real.log (partitionSum b (row A.B p))) := by
    apply Continuous.log _ (fun p => (partitionSum_pos b (row A.B p)).ne')
    unfold partitionSum weight row
    fun_prop
  have he : Continuous (fun p : J → ℝ => ∑ j, p j * Real.log (p j)) :=
    continuous_finsetSum _ fun j _ => Real.continuous_mul_log.comp (continuous_apply j)
  change Continuous (fun p => negPotential _ _ _ _ p)
  simp only [negPotential, neg_zero, zero_mul, add_zero]
  exact (continuous_const.mul (ha _)).add (continuous_const.mul he)

theorem G_region_lt [Nontrivial I] [Nontrivial J] {ρ : ℝ} (hρ : 0 < ρ) {p : J → ℝ} (hp : p ∈ A.region ρ) : A.G ρ 0 p < -ρ := by
  obtain ⟨hs, i, hi⟩ := hp
  have h := hi.trans_lt (softmax_strict (row A.B p) i
    (temperature_pos (n := Fintype.card I) Fintype.one_lt_card hρ))
  have hj := mul_nonpos_of_nonneg_of_nonpos
    (temperature_pos (n := Fintype.card J) Fintype.one_lt_card hρ).le (entropy_bounds hs).2
  unfold G negPotential
  linarith

private theorem choose_small {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    ∃ t, 0 < t ∧ t < 1 ∧ P t := by
  have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 ∧ P t :=
    ((gt_mem_nhds zero_lt_one).and h).filter_mono nhdsWithin_le_nhds
  exact ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and h').exists

def sublevel (ρ η c : ℝ) : Set (J → ℝ) :=
  {p | p ∈ interiorSimplex J ∧ A.G ρ η p ≤ c}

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

theorem uniform_inward [Nontrivial I] [Nontrivial J] {ρ : ℝ} (hρ : 0 < ρ) :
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

theorem smooth_G [Nonempty I] (ρ η : ℝ) : ContDiffOn ℝ ∞ (A.G ρ η ∘ decode) (Sampling.Data.domain J) := by
  intro x hx
  have hd (j : J) : ContDiff ℝ ∞ (fun y : Z J => decode y j) :=
    (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).contDiff.comp smooth_decode
  have hlog (j : J) : ContDiffAt ℝ ∞ (fun y : Z J => Real.log (decode y j)) x :=
    (hd j).contDiffAt.log (hx j).ne'
  have hsum (b : ℝ) : ContDiff ℝ ∞ (fun y : Z J => partitionSum b (row A.B (decode y))) := by
    unfold partitionSum weight row
    fun_prop
  have hpart (b : ℝ) := (hsum b).contDiffAt.log (partitionSum_pos b (row A.B (decode x))).ne'
  apply ContDiffAt.contDiffWithinAt
  exact ((contDiffAt_const.mul (hpart _)).add (contDiffAt_const.mul
    (ContDiffAt.sum (fun j _ => (hd j).contDiffAt.mul (hlog j))))).add
      (contDiffAt_const.mul (ContDiffAt.sum (fun j _ => hlog j)))

def Invariant (Γ : Type) [Group Γ] [MulAction Γ I] [MulAction Γ J] :=
  ∀ (t : Γ) i j,A.B (t • i) (t • j) = A.B i j

/-- Every distribution fixed by a nonidentity element has nonpositive row scores. -/
def Separates (Γ : Type) [Group Γ] [MulAction Γ J] :=
  ∀ (t : Γ),t ≠ 1 → ∀ p ∈ simplex J,perm t p = p → ∀ i,row A.B p i ≤ 0

omit [Fintype I] in
theorem row_perm (h : A.Invariant Γ) (t : Γ) (p : J → ℝ) (i) : row A.B (perm t p) (t • i) = row A.B p i := by
  unfold row
  rw [←Equiv.sum_comp (MulAction.toPerm t) (fun j => A.B (t • i) j * perm t p j)]
  change (∑ j,A.B (t • i) (t • j)*perm t p (t • j)) = _
  simp only [perm,inv_smul_smul,show ∀ j,A.B (t • i) (t • j) = A.B i j from h t i]

theorem perm_G (h : A.Invariant Γ) (t : Γ) (p : J → ℝ) (ρ η) : A.G ρ η (perm t p) = A.G ρ η p := by
  have eq (b : ℝ) : partitionSum b (row A.B (perm t p)) = partitionSum b (row A.B p) := by
    unfold partitionSum
    rw [←Equiv.sum_comp (MulAction.toPerm t) (weight b (row A.B (perm t p)))]
    apply sum_congr rfl;intro i _;unfold weight;change Real.exp (b⁻¹ * row A.B (perm t p) (t • i)) = _;rw [row_perm A h]
  have h₁ := sum_perm t (fun j => p j * Real.log (p j))
  have h₂ := sum_perm t (fun j => Real.log (p j))
  change ∑ j,perm t p j * Real.log (perm t p j) = _ at h₁
  change ∑ j,Real.log (perm t p j) = _ at h₂
  unfold G negPotential;rw [eq,h₁,h₂]

variable [Nontrivial I] [Nontrivial J] {ρ η : ℝ}
theorem fixed (hρ : 0 < ρ) (hη : 0 ≤ η) {p : J → ℝ} (hp : p ∈ simplex J)
    (hs : ∀ i,row A.B p i ≤ 0) : -ρ ≤ A.G ρ η p := by
  let b := temperature (Fintype.card I) ρ
  have hb : 0 < b := temperature_pos Fintype.one_lt_card hρ
  have he : partitionSum b (row A.B p) ≤ Fintype.card I := calc
    _ ≤ ∑ _i : I,(1:ℝ) := sum_le_sum (fun i _ => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hb.le) (hs i)))
    _ = _ := by simp
  have hi := mul_le_mul_of_nonneg_left (Real.log_le_log (partitionSum_pos _ _) he) hb.le
  unfold b at hi
  rw [temperature_mul_log _ Fintype.one_lt_card] at hi
  have hj := mul_le_mul_of_nonneg_left (entropy_bounds hp).1
    (temperature_pos (n := Fintype.card J) Fintype.one_lt_card hρ).le
  rw [mul_neg, temperature_mul_log _ Fintype.one_lt_card] at hj
  have hh : 0 ≤ (-η) * ∑ j, Real.log (p j) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hη)
      (sum_nonpos fun j _ => Real.log_nonpos (hp.1 j) (coord_le_one hp j))
  unfold G negPotential
  linarith


end Data
end TopologicalFLM.GroupMatrix
