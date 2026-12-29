module

public import TopComb.RainbowFractional.Prices

/-! # A dimension bound from overloaded vertices

Aharoni, Holzman and Jiang, arXiv:1805.09732.
-/

@[expose] public section
noncomputable section
namespace TopComb.RainbowFractional

open Finset

open Filter Topology
variable {C E V : Type*} [Fintype C] [Fintype V] {n t : ℝ}
  {a : E → V → ℝ} {σ : C → E} {w : C → ℝ} {U : C → Finset E}

private theorem stable (hw : w ∈ weights C n) (hp : ∀ i, 0 < w i)
    {d : C → ℝ} (hd : ∀ v, t ≤ load a σ w v → load a σ d v = 0) (hs : ∑ i, d i = 0) :
    ∀ᶠ ε : ℝ in 𝓝 0, (fun i => w i + ε * d i) ∈ weights C n ∧
      cost t (load a σ (fun i => w i + ε * d i)) = cost t (load a σ w) := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, 0 < w i + ε * d i := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun ε : ℝ => w i + ε * d i) := by fun_prop
    exact continuousAt_const.eventually_lt hc.continuousAt (by simpa using hp i)
  have h2 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ v,
      excess t (load a σ (fun i => w i + ε * d i)) v = excess t (load a σ w) v := by
    apply eventually_all.mpr
    intro v
    have he (ε : ℝ) : load a σ (fun i => w i + ε * d i) v =
        load a σ w v + ε * load a σ d v := by
      unfold load
      simp [add_mul,mul_assoc,sum_add_distrib,mul_sum]
    simp only [excess,he]
    rcases lt_or_ge (load a σ w v) t with h|h
    · have hc : Continuous (fun ε : ℝ => load a σ w v + ε * load a σ d v) := by fun_prop
      have h' : ∀ᶠ ε : ℝ in 𝓝 0, load a σ w v + ε * load a σ d v < t :=
        hc.continuousAt.eventually_lt continuousAt_const (by simpa using h)
      exact h'.mono fun ε hε => by
        rw [max_eq_left (sub_nonpos.mpr hε.le),max_eq_left (sub_nonpos.mpr h.le)]
    · simp [hd v h]
  filter_upwards [h1,h2] with ε hε h'
  refine ⟨⟨fun i => (hε i).le,?_⟩,sum_congr rfl fun v _ => congrArg (· ^ 2) (h' v)⟩
  rw [sum_add_distrib,← mul_sum,hs,hw.2]
  ring

private theorem no_kernel (hw : w ∈ weights C n) (hp : ∀ i, 0 < w i)
    (hm : ∀ y ∈ weights C n, cost t (load a σ y) = cost t (load a σ w) →
      ∑ i, y i ^ 2 ≤ ∑ i, w i ^ 2)
    {d : C → ℝ} (hd : ∀ v, t ≤ load a σ w v → load a σ d v = 0) (hs : ∑ i, d i = 0)
    (j : C) (hj : d j ≠ 0) : False := by
  have he := stable hw hp hd hs
  have he' := stable (d := fun i => -d i) (t := t) (σ := σ) (a := a) hw hp
    (fun v hv => by simpa [load,neg_mul] using hd v hv) (by simp [hs])
  obtain ⟨ε,⟨⟨hε,h1⟩,⟨hε',h2⟩⟩,h0⟩ :=
    (((he.and he').filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and
      self_mem_nhdsWithin).exists
  have hle := add_le_add (hm _ hε h1) (hm _ hε' h2)
  rw [← sum_add_distrib,← sum_add_distrib] at hle
  apply hle.not_gt
  apply sum_lt_sum
  · intro i _
    nlinarith [sq_nonneg (ε * d i)]
  · refine ⟨j,mem_univ _,?_⟩
    have := sq_pos_of_ne_zero (mul_ne_zero (show 0 < ε from h0).ne' hj)
    nlinarith

/-- If every color has a cheap edge and fewer vertices reach each threshold above
one than there are colors, a choice of representatives meets all capacities. -/
theorem select [Nonempty C] (hn : 0 < n) (ha : Affordable U a n)
    (hcount : ∀ σ ∈ choices U, ∀ w ∈ weights C n, ∀ t : ℝ, 1 < t →
      #{v | t ≤ load a σ w v} < Fintype.card C) :
    ∃ σ ∈ choices U, ∃ w ∈ weights C n, ∀ v, load a σ w v ≤ 1 := by
  classical
  by_contra! h
  have hu (i) : (U i).Nonempty := by
    obtain ⟨e,he,_⟩ := ha i 0 (by simp)
    exact ⟨e,he⟩
  obtain ⟨t,ht,hh⟩ := threshold hu hn.le h
  obtain ⟨σ,hσ,w,hw,hmin,hmax⟩ := best hu hn.le a t
  have hex := hh σ hσ w hw
  have hp := all_used ha hw hσ hmin ht hex
  have eq := equal_prices hw hp (hmin σ hσ)
  let K := univ.filter fun v => t ≤ load a σ w v
  let col (i : C) (v : K) := a (σ i) v.val
  have hi : ¬ LinearIndependent ℝ col := by
    intro hi
    have hdim := hi.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_coe] at hdim
    exact (hcount _ hσ _ hw _ ht).not_ge hdim
  obtain ⟨d,hd,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hi
  have hz (v) (hv : t ≤ load a σ w v) : load a σ d v = 0 := by
    simpa [load,col,Finset.sum_apply] using
      congrFun hd (⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩ : K)
  exact no_kernel hw hp hmax hz (kernel_total eq ht hex d hz) j hj

end TopComb.RainbowFractional
