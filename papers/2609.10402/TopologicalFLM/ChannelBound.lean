module

public import TopologicalFLM.ChannelMorse

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Information
open TopComb

open Set Topology Filter
variable {I J : Type*} [Fintype I] [Fintype J]
def mix (p q : I → ℝ) := Sum.elim (fun i => p i/2) (fun i => q i/2)
theorem mix_mem {p q : I → ℝ} (hp : p ∈ simplex I) (hq : q ∈ simplex I) : mix p q ∈ simplex (I ⊕ I) := by
  refine ⟨?_,?_⟩
  · rintro (i|i)
    · exact div_nonneg (hp.1 i) (by norm_num)
    exact div_nonneg (hq.1 i) (by norm_num)
  rw [Fintype.sum_sum_type]; simp [mix,← sum_div,hp.2,hq.2]; norm_num
theorem mix_int {p : I → ℝ} (hp : p ∈ interiorSimplex I) : mix p p ∈ interiorSimplex (I ⊕ I) :=
  ⟨mix_mem hp.1 hp.1,by rintro (i|i) <;> exact div_pos (hp.2 i) (by norm_num)⟩
theorem mix_kl {u : I → ℝ} (hu : u ∈ interiorSimplex I) (p q : I → ℝ) :
    kl (mix p q) (mix u u) = (kl p u + kl q u)/2 := by
  rw [kl_eq _ _ (mix_int hu).2,kl_eq _ _ hu.2,kl_eq _ _ hu.2,Fintype.sum_sum_type]
  have eq (x y : ℝ) : (x/2)/(y/2) = x/y := by ring
  simp only [mix,Sum.elim_inl,Sum.elim_inr,eq,div_mul_eq_mul_div,← sum_div,add_div]

def form (B : I → J → ℝ) (p : I → ℝ) (q : J → ℝ) := ∑ i, p i * row B q i
theorem mix_form (B : I → J → ℝ) (hb : ∀ i j, |B i j| ≤ 1) (p p' : I → ℝ) (q q' : J → ℝ) :
    form (doubled B hb).B (mix p p') (mix q q') =
    (form B p q - form B p q' - form B p' q + form B p' q')/4 := by
  let D := doubled B hb
  have pos (i : I) : row D.B (mix q q') (.inl i) = (row B q i - row B q' i)/2 := by
    unfold row; rw [Fintype.sum_sum_type]
    simp [D,doubled,mix,← mul_div_assoc,← sum_div,sub_eq_add_neg,add_div,neg_div]
  have neg (i : I) : row D.B (mix q q') (.inr i) = -(row B q i - row B q' i)/2 := by
    rw [show Sum.inr i = D.r (.inl i) from rfl,D.row_neg,pos,neg_div]
  change form D.B _ _ = _
  unfold form; rw [Fintype.sum_sum_type]
  simp_rw [pos,neg]
  simp only [mix,Sum.elim_inl,Sum.elim_inr,← sum_add_distrib,← sum_sub_distrib,sum_div]
  exact sum_congr rfl (fun _ _ => by ring)

variable [Nonempty I] [Nonempty J]
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
variable (τ : C(X,X)) (P : C(X,I → ℝ)) (Q : C(X,J → ℝ)) (B : I → J → ℝ) {ρ : ℝ}

theorem radius_slack (hi : Function.Involutive τ)
    (hp : ∀ x, P x ∈ simplex I) (hq : ∀ x, Q x ∈ simplex J)
    (hb : ∀ i j, |B i j| ≤ 1) (hr : 0 < ρ)
    (h₁ : ∀ x, ρ ≤ form B (P x) (Q x)) (h₂ : ∀ x, form B (P x) (Q (τ x)) ≤ -ρ)
    {U V : ℝ} (hU : radius P < U) (hV : radius Q < V) :
    index τ ≤ ↑(4*U*V/ρ^2 : ℝ) := by
  obtain ⟨u,hu,hu'⟩ := reference P hU
  obtain ⟨v,hv,hv'⟩ := reference Q hV
  have u0 := (radius_bounds P hp).1.trans_lt hU
  have v0 := (radius_bounds Q hq).1.trans_lt hV
  let A : Channel (I ⊕ I) (J ⊕ J) :=
    { toPairedMatrix := doubled B hb
      μ := mix u u, ν := mix v v, mu := mix_int hu, nu := mix_int hv
      mu_inv := by rintro (i|i) <;> rfl
      nu_inv := by rintro (i|i) <;> rfl
      a := ρ/(2*V), b := ρ/(2*U), apos := by positivity, bpos := by positivity }
  have ha : A.a * V = ρ/2 := by dsimp [A]; field_simp
  have hbb : A.b * U = ρ/2 := by dsimp [A]; field_simp
  let p x := mix (P x) (P (τ x))
  let q : C(X,J ⊕ J → ℝ) := ⟨fun x => mix (Q x) (Q (τ x)),continuous_pi (by
    rintro (i|i) <;> simp only [mix,Sum.elim_inl,Sum.elim_inr] <;> fun_prop)⟩
  have hh := A.bound_map τ q (fun x => mix_mem (hq x) (hq (τ x))) (by
    intro x; change mix (Q (τ x)) (Q (τ (τ x))) = _
    rw [hi]; funext i; cases i <;> rfl) (by
    intro x
    have he : ρ ≤ form A.B (p x) (q x) := by
      change ρ ≤ form (doubled B hb).B (mix _ _) (mix _ _)
      rw [mix_form]
      have hn := h₂ (τ x); rw [hi] at hn
      linarith [h₁ x,h₂ x,h₁ (τ x)]
    have hl := soft_le_dual A.bpos (mix_mem (hp x) (hp (τ x))) A.μ (row A.B (q x))
    change form A.B (p x) (q x) ≤ soft A.b A.μ (row A.B (q x)) + A.b*kl (p x) A.μ at hl
    have he₁ : kl (p x) A.μ < U := by
      change kl (mix _ _) (mix u u) < U; rw [mix_kl hu]; linarith [hu' x,hu' (τ x)]
    have he₂ : kl (q x) A.ν < V := by
      change kl (mix (Q x) (Q (τ x))) (mix v v) < V; rw [mix_kl hv]; linarith [hv' x,hv' (τ x)]
    unfold Channel.G potential
    rw [neg_mul,← soft,neg_zero,zero_mul,add_zero]
    linarith [mul_lt_mul_of_pos_left he₁ A.bpos,mul_lt_mul_of_pos_left he₂ A.apos])
  rw [show 1/(A.a*A.b) = 4*U*V/ρ^2 by dsimp [A]; field_simp; ring] at hh
  exact hh

/-- Remark 14, in terms of the infimum of the worst relative entropy
over all strictly positive reference distributions. -/
theorem entropic_flm (hi : Function.Involutive τ)
    (hp : ∀ x, P x ∈ simplex I) (hq : ∀ x, Q x ∈ simplex J)
    (hb : ∀ i j, |B i j| ≤ 1) (hr : 0 < ρ)
    (h₁ : ∀ x, ρ ≤ form B (P x) (Q x)) (h₂ : ∀ x, form B (P x) (Q (τ x)) ≤ -ρ) :
    index τ ≤ ↑(4*radius P*radius Q/ρ^2 : ℝ) := by
  let f := fun t : ℝ => 4*(radius P+t)*(radius Q+t)/ρ^2
  have h (t : ℝ) (ht : 0 < t) : index τ ≤ ↑(f t) :=
    radius_slack τ P Q B hi hp hq hb hr h₁ h₂ (lt_add_of_pos_right _ ht) (lt_add_of_pos_right _ ht)
  have hn : index τ ≠ ⊤ := ((h 1 zero_lt_one).trans_lt (WithTop.coe_lt_top _)).ne
  obtain ⟨y,hy⟩ := WithTop.ne_top_iff_exists.mp hn
  rw [← hy,WithTop.coe_le_coe]
  have hcont : Continuous f := by unfold f; fun_prop
  have hl : y ≤ f 0 := ge_of_tendsto (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (Filter.Eventually.mono self_mem_nhdsWithin (fun t ht => WithTop.coe_le_coe.mp (hy.le.trans (h t ht))))
  simpa [f] using hl
end TopologicalFLM.Information
