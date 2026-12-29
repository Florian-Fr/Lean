module

public import TopComb.AntiVietorisRips.Triangles

@[expose] public section

/-!
# Removing the centres of the solid triangles at scale `2π/3`

A law of `AVR^m(Sⁿ; 2π/3)` with three atoms is a point in the interior of the triangle spanned by
the atoms, and the laws with at most two atoms contain the boundaries of these triangles. The laws
with three atoms of equal weights are the centres (`TopComb.AntiVietorisRips.centers`). Pushing away
from the centres deforms the complement of the centres to the laws with at most two atoms:

* `TopComb.AntiVietorisRips.complCentersHomotopyEquiv`: the complement of the centres in
  `AVR^m(Sⁿ; 2π/3)` is homotopy equivalent to `ℝPⁿ`.

This is the first step in the computation of the homology of `AVR^m(Sⁿ; 2π/3)` in high degrees,
Theorem 7.1 of H. Adams, A. Elchesen, S. Mallick, M. Moy, *Anti-Vietoris–Rips metric thickenings and
Borsuk graphs*, arXiv:2503.08862.
-/

noncomputable section

open Real Set Topology TopComb.Rips TopComb.Examples TopComb.FiniteProbability

namespace TopComb.AntiVietorisRips

/-- The unit interval. -/
local notation "I" => unitInterval

/-- **Gluing along two closed maps.** Let `f₁ : A → Y` and `f₂ : B → Y` be closed continuous maps
whose images cover `Y`. Continuous maps `g₁` and `g₂` on `A` and `B` that agree on points with the
same image in `Y` come from a continuous map on `Y`. -/
theorem exists_continuousMap_of_isClosedMap {A B Y Z : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Z] {f₁ : C(A, Y)} {f₂ : C(B, Y)}
    (h₁ : IsClosedMap f₁) (h₂ : IsClosedMap f₂) (hcov : ∀ y, (∃ a, f₁ a = y) ∨ ∃ b, f₂ b = y)
    (g₁ : C(A, Z)) (g₂ : C(B, Z)) (h₁₁ : ∀ a a', f₁ a = f₁ a' → g₁ a = g₁ a')
    (h₁₂ : ∀ a b, f₁ a = f₂ b → g₁ a = g₂ b) (h₂₂ : ∀ b b', f₂ b = f₂ b' → g₂ b = g₂ b') :
    ∃ H : C(Y, Z), (∀ a, H (f₁ a) = g₁ a) ∧ ∀ b, H (f₂ b) = g₂ b := by
  let f : C(A ⊕ B, Y) := ⟨Sum.elim f₁ f₂, f₁.continuous.sumElim f₂.continuous⟩
  let g : C(A ⊕ B, Z) := ⟨Sum.elim g₁ g₂, g₁.continuous.sumElim g₂.continuous⟩
  have hf : IsQuotientMap f := by
    refine (h₁.sumElim h₂).isQuotientMap f.continuous fun y => ?_
    rcases hcov y with ⟨a, rfl⟩ | ⟨b, rfl⟩
    exacts [⟨Sum.inl a, rfl⟩, ⟨Sum.inr b, rfl⟩]
  have hg : Function.FactorsThrough g f := by
    rintro (a | b) (a' | b') h
    exacts [h₁₁ a a' h, h₁₂ a b' h, (h₁₂ a' b h.symm).symm, h₂₂ b b' h]
  exact ⟨hf.lift g hg, fun a => DFunLike.congr_fun (hf.lift_comp g hg) (Sum.inl a),
    fun b => DFunLike.congr_fun (hf.lift_comp g hg) (Sum.inr b)⟩

variable {n : ℕ}

namespace Triangle

/-- The smallest weight. -/
def minWt (p : Triangle n) : ℝ := min (p.wt 0) (min (p.wt 1) (p.wt 2))

theorem minWt_le (p : Triangle n) (i : Fin 3) : p.minWt ≤ p.wt i := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem le_minWt {p : Triangle n} {c : ℝ} (h : ∀ i, c ≤ p.wt i) : c ≤ p.minWt :=
  le_min (h 0) (le_min (h 1) (h 2))

theorem exists_wt_eq_minWt (p : Triangle n) : ∃ i, p.wt i = p.minWt := by
  rcases min_choice (p.wt 0) (min (p.wt 1) (p.wt 2)) with h | h
  · exact ⟨0, h.symm⟩
  · rcases min_choice (p.wt 1) (p.wt 2) with h' | h'
    · exact ⟨1, (h.trans h').symm⟩
    · exact ⟨2, (h.trans h').symm⟩

theorem minWt_nonneg (p : Triangle n) : 0 ≤ p.minWt := le_minWt p.wt_nonneg

theorem continuous_minWt : Continuous (minWt : Triangle n → ℝ) := by
  have hw (i : Fin 3) : Continuous fun p : Triangle n => p.wt i :=
    (continuous_apply i).comp Params.continuous_wt
  exact (hw 0).min ((hw 1).min (hw 2))

theorem minWt_perm (σ : Equiv.Perm (Fin 3)) (p : Triangle n) :
    minWt (Params.perm σ p) = p.minWt := by
  refine le_antisymm (le_minWt fun i => ?_) (le_minWt fun i => p.minWt_le _)
  have h := minWt_le (Params.perm σ p) (σ.symm i)
  rwa [Params.wt_perm, σ.apply_symm_apply] at h

theorem minWt_eq_zero_of_notMem {p : Triangle n} (h : p ∉ positive n) : p.minWt = 0 := by
  obtain ⟨i, hi⟩ := not_forall.1 h
  exact le_antisymm ((p.minWt_le i).trans (not_lt.1 hi)) p.minWt_nonneg

theorem three_mul_minWt_le (p : Triangle n) : 3 * p.minWt ≤ 1 := by
  have h := p.sum_wt
  rw [Fin.sum_univ_three] at h
  linarith [p.minWt_le 0, p.minWt_le 1, p.minWt_le 2]

/-- The centre is the point of the triangle whose smallest weight is `1/3`. -/
theorem wt_eq_of_minWt {p : Triangle n} (h : 3 * p.minWt = 1) (i : Fin 3) : p.wt i = 1 / 3 := by
  have h1 := p.sum_wt
  rw [Fin.sum_univ_three] at h1
  have h2 := p.minWt_le 0
  have h3 := p.minWt_le 1
  have h4 := p.minWt_le 2
  fin_cases i
  · change p.wt 0 = _; linarith
  · change p.wt 1 = _; linarith
  · change p.wt 2 = _; linarith

variable (n) in
/-- The triangles with a weight different from `1/3`. -/
def offCenter : Set (Triangle n) := {p | ∃ i, p.wt i ≠ 1 / 3}

theorem denom_pos {p : Triangle n} (hp : p ∈ offCenter n) (t : I) : 0 < 1 - 3 * t * p.minWt := by
  have h1 : 3 * p.minWt < 1 := lt_of_le_of_ne p.three_mul_minWt_le fun h =>
    hp.elim fun i hi => hi (wt_eq_of_minWt h i)
  have h2 : (t : ℝ) * (3 * p.minWt) ≤ 1 * (3 * p.minWt) :=
    mul_le_mul_of_nonneg_right t.2.2 (by linarith [p.minWt_nonneg])
  linarith

/-- The point of the triangle on the ray from the centre through the given point, at the time `t`
of the deformation to the boundary: the weights are `(wᵢ - tm)/(1 - 3tm)` for the smallest weight
`m`. -/
def push (t : I) (p : offCenter n) : Triangle n := by
  refine ⟨(p.1.pt, fun i => (p.1.wt i - t * p.1.minWt) / (1 - 3 * t * p.1.minWt)),
    ⟨fun i => ?_, ?_⟩, fun _ _ hij => p.1.le_dist hij⟩
  · refine div_nonneg (sub_nonneg.2 ?_) (denom_pos p.2 t).le
    exact (mul_le_of_le_one_left p.1.minWt_nonneg t.2.2).trans (p.1.minWt_le i)
  · have h := p.1.sum_wt
    rw [Fin.sum_univ_three] at h
    rw [← Finset.sum_div, div_eq_one_iff_eq (denom_pos p.2 t).ne', Fin.sum_univ_three]
    linarith

theorem pt_push (t : I) (p : offCenter n) : (push t p).pt = p.1.pt := rfl

theorem wt_push (t : I) (p : offCenter n) (i : Fin 3) :
    (push t p).wt i = (p.1.wt i - t * p.1.minWt) / (1 - 3 * t * p.1.minWt) := rfl

theorem continuous_push : Continuous fun q : I × offCenter n => push q.1 q.2 := by
  have h1 : Continuous fun q : I × offCenter n => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun q : I × offCenter n => (q.2 : Triangle n) :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.subtype_mk ((Params.continuous_pt.comp h2).prodMk
    (continuous_pi fun i => Continuous.div ?_ ?_ fun q => (denom_pos q.2.2 q.1).ne')) _
  · exact ((continuous_apply i).comp (Params.continuous_wt.comp h2)).sub
      (h1.mul (continuous_minWt.comp h2))
  · exact continuous_const.sub ((continuous_const.mul h1).mul (continuous_minWt.comp h2))

theorem push_mem (t : I) (p : offCenter n) : push t p ∈ offCenter n := by
  obtain ⟨i, hi⟩ := p.2
  refine ⟨i, fun h => hi ?_⟩
  rw [wt_push, div_eq_iff (denom_pos p.2 t).ne'] at h
  linarith

theorem push_zero (p : offCenter n) : push 0 p = p.1 :=
  Params.ext rfl (funext fun i => by rw [wt_push]; simp)

theorem push_of_minWt (t : I) {p : offCenter n} (h : p.1.minWt = 0) : push t p = p.1 :=
  Params.ext rfl (funext fun i => by rw [wt_push, h]; simp)

theorem push_one_notMem (p : offCenter n) : push 1 p ∉ positive n := by
  obtain ⟨i, hi⟩ := p.1.exists_wt_eq_minWt
  intro h
  have h1 := h i
  rw [wt_push, hi] at h1
  simp at h1

theorem perm_mem {p : Triangle n} (hp : p ∈ offCenter n) (σ : Equiv.Perm (Fin 3)) :
    Params.perm σ p ∈ offCenter n := by
  obtain ⟨i, hi⟩ := hp
  exact ⟨σ.symm i, by rwa [Params.wt_perm, σ.apply_symm_apply]⟩

theorem push_perm (t : I) (p : offCenter n) (σ : Equiv.Perm (Fin 3)) :
    push t ⟨Params.perm σ p.1, perm_mem p.2 σ⟩ = Params.perm σ (push t p) :=
  Params.ext rfl (funext fun i => by
    rw [wt_push, Params.wt_perm, Params.wt_perm, wt_push, minWt_perm])

/-- The deformation is well defined on laws. -/
theorem law_push_eq (t : I) {p q : offCenter n} (h : p.1.law = q.1.law) :
    (push t p).law = (push t q).law := by
  have key {p q : offCenter n} (hp : p.1 ∈ positive n) (h : p.1.law = q.1.law) :
      (push t p).law = (push t q).law := by
    obtain ⟨σ, h1, h2⟩ := Params.exists_perm_of_law_eq two_pi_div_three_pos hp h
    have h3 : p = ⟨Params.perm σ q.1, perm_mem q.2 σ⟩ :=
      Subtype.ext (Params.ext (funext h1) (funext h2))
    rw [h3, push_perm, Params.law_perm two_pi_div_three_pos]
  by_cases hp : p.1 ∈ positive n
  · exact key hp h
  · by_cases hq : q.1 ∈ positive n
    · exact (key hq h.symm).symm
    · rw [push_of_minWt t (minWt_eq_zero_of_notMem hp),
        push_of_minWt t (minWt_eq_zero_of_notMem hq), h]

theorem card_support_law_of_notMem {p : Triangle n} (hp : p ∉ positive n) :
    p.law.1.weights.support.card ≤ 2 := by
  classical
  obtain ⟨i, hi⟩ := not_forall.1 hp
  have h : p.law.1.weights.support ⊆ (Finset.univ.erase i).image p.pt := fun x hx => by
    obtain ⟨j, rfl, hj⟩ := (p.mem_support_law two_pi_div_three_pos).1 hx
    refine Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨?_, Finset.mem_univ j⟩)
    rintro rfl
    exact hj (le_antisymm (not_lt.1 hi) (p.wt_nonneg j))
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp

end Triangle

variable (n) in
/-- The centres of the solid triangles: the laws with three atoms of weight `1/3` in
`AVR^m(Sⁿ; 2π/3)`. -/
def centers : Set (Thickening (GeoSphere n) (2 * π / 3)) :=
  Params.law '' (Triangle.offCenter n)ᶜ

theorem mem_compl_offCenter {p : Triangle n} :
    p ∈ (Triangle.offCenter n)ᶜ ↔ ∀ i, p.wt i = 1 / 3 := by
  simp [Triangle.offCenter]

theorem compl_offCenter_subset : (Triangle.offCenter n)ᶜ ⊆ Triangle.positive n := fun p hp i => by
  rw [mem_compl_offCenter.1 hp i]
  norm_num

theorem isCompact_centers : IsCompact (centers n) := by
  refine IsCompact.image (IsClosed.isCompact ?_) Params.continuous_law
  have h : (Triangle.offCenter n)ᶜ = ⋂ i, {p : Triangle n | p.wt i = 1 / 3} := by
    ext p
    rw [mem_compl_offCenter]
    simp
  rw [h]
  exact isClosed_iInter fun i =>
    isClosed_eq ((continuous_apply i).comp Params.continuous_wt) continuous_const

theorem centers_subset : centers n ⊆ {μ | 2 < μ.1.weights.support.card} := by
  rintro _ ⟨p, hp, rfl⟩
  rw [Set.mem_ofPred_eq, card_support_law_of_positive (compl_offCenter_subset hp)]
  norm_num

theorem law_mem_centers {p : Triangle n} : p.law ∈ centers n ↔ p ∉ Triangle.offCenter n := by
  refine ⟨fun ⟨q, hq, h⟩ hp => ?_, fun hp => ⟨p, hp, rfl⟩⟩
  obtain ⟨σ, -, h2⟩ := Params.exists_perm_of_law_eq two_pi_div_three_pos
    (compl_offCenter_subset hq) h
  obtain ⟨i, hi⟩ := hp
  refine hi ?_
  have h3 := h2 (σ.symm i)
  rw [σ.apply_symm_apply, mem_compl_offCenter.1 hq] at h3
  exact h3.symm

/-- **The deformation**: a homotopy from the identity of the complement of the centres to a map into
the laws with at most two atoms, constant on these laws. -/
theorem exists_deformation (n : ℕ) : ∃ H : C(I × ↥(centers n)ᶜ, ↥(centers n)ᶜ),
    (∀ μ, H (0, μ) = μ) ∧ (∀ μ, (H (1, μ)).1.1.weights.support.card ≤ 2) ∧
      ∀ t (μ : ↥(centers n)ᶜ), μ.1.1.weights.support.card ≤ 2 → H (t, μ) = μ := by
  have hr : 2 * π / 3 ≤ π := by linarith [pi_pos]
  let Q : Set (Triangle n) := Params.law ⁻¹' (centers n)ᶜ
  have hQ {p : Triangle n} : p ∈ Q ↔ p ∈ Triangle.offCenter n :=
    law_mem_centers.not.trans not_not
  have hT (μ : TwoAtoms n (2 * π / 3)) : μ.1 ∈ (centers n)ᶜ := fun h =>
    (centers_subset h).not_ge μ.2
  have := TwoAtoms.compactSpace (n := n) two_pi_div_three_pos hr
  -- the two closed maps
  let l : C(Q, ↥(centers n)ᶜ) := ⟨(centers n)ᶜ.restrictPreimage Params.law,
    Params.continuous_law.restrictPreimage⟩
  let j : C(TwoAtoms n (2 * π / 3), ↥(centers n)ᶜ) := ⟨fun μ => ⟨μ.1, hT μ⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hl : IsProperMap l := Params.continuous_law.isProperMap.restrictPreimage _
  have hj : IsProperMap j := j.continuous.isProperMap
  let f₁ : C(I × Q, I × ↥(centers n)ᶜ) := (ContinuousMap.id I).prodMap l
  let f₂ : C(I × TwoAtoms n (2 * π / 3), I × ↥(centers n)ᶜ) := (ContinuousMap.id I).prodMap j
  let e : Q → Triangle.offCenter n := fun p => ⟨p.1, hQ.1 p.2⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  have hc : Continuous fun q : I × Q => (Triangle.push q.1 (e q.2)).law :=
    Params.continuous_law.comp (Triangle.continuous_push.comp
      (continuous_fst.prodMk (he.comp continuous_snd)))
  let g₁ : C(I × Q, ↥(centers n)ᶜ) := ⟨fun q => ⟨(Triangle.push q.1 (e q.2)).law,
    hQ.2 (Triangle.push_mem _ _)⟩, hc.subtype_mk _⟩
  let g₂ : C(I × TwoAtoms n (2 * π / 3), ↥(centers n)ᶜ) := j.comp ContinuousMap.snd
  have hcov (μ : ↥(centers n)ᶜ) : (∃ q, l q = μ) ∨ ∃ ν, j ν = μ := by
    by_cases h : μ.1.1.weights.support.card ≤ 2
    · exact Or.inr ⟨⟨μ.1, h⟩, rfl⟩
    · obtain ⟨p, -, hp⟩ := exists_triangle (not_le.1 h)
      exact Or.inl ⟨⟨p, by change p.law ∈ (centers n)ᶜ; rw [hp]; exact μ.2⟩, Subtype.ext hp⟩
  -- a triangle whose law has at most two atoms does not move
  have hfix (t : I) (q : Q) (h : (q.1.law).1.weights.support.card ≤ 2) :
      Triangle.push t (e q) = q.1 := by
    refine Triangle.push_of_minWt t (Triangle.minWt_eq_zero_of_notMem fun hpos => ?_)
    have h3 := card_support_law_of_positive hpos
    change (q.1.law).1.weights.support.card = 3 at h3
    omega
  obtain ⟨H, H₁, H₂⟩ := exists_continuousMap_of_isClosedMap (f₁ := f₁) (f₂ := f₂)
    (isProperMap_id.prodMap hl).isClosedMap (isProperMap_id.prodMap hj).isClosedMap
    (fun ⟨t, μ⟩ => (hcov μ).imp (fun ⟨q, hq⟩ => ⟨(t, q), Prod.ext rfl hq⟩)
      fun ⟨ν, hν⟩ => ⟨(t, ν), Prod.ext rfl hν⟩) g₁ g₂
    (fun ⟨t, p⟩ ⟨u, q⟩ h => by
      obtain rfl : t = u := congrArg Prod.fst h
      exact Subtype.ext (Triangle.law_push_eq t
        (congrArg Subtype.val (congrArg Prod.snd h : l p = l q))))
    (fun ⟨t, p⟩ ⟨u, ν⟩ h => by
      have h1 : p.1.law = ν.1 := congrArg Subtype.val (congrArg Prod.snd h : l p = j ν)
      refine Subtype.ext ?_
      change (Triangle.push t (e p)).law = ν.1
      rw [hfix t p (by rw [h1]; exact ν.2), h1])
    (fun ⟨t, μ⟩ ⟨u, ν⟩ h => (congrArg Prod.snd h : j μ = j ν))
  refine ⟨H, fun μ => ?_, fun μ => ?_, fun t μ hμ => H₂ (t, ⟨μ.1, hμ⟩)⟩
  · rcases hcov μ with ⟨q, rfl⟩ | ⟨ν, rfl⟩
    · refine (H₁ (0, q)).trans (Subtype.ext ?_)
      change (Triangle.push 0 (e q)).law = q.1.law
      rw [Triangle.push_zero]
    · exact H₂ (0, ν)
  · rcases hcov μ with ⟨q, rfl⟩ | ⟨ν, rfl⟩
    · have h : H (1, l q) = g₁ (1, q) := H₁ (1, q)
      rw [h]
      exact Triangle.card_support_law_of_notMem (Triangle.push_one_notMem (e q))
    · have h : H (1, j ν) = g₂ (1, ν) := H₂ (1, ν)
      rw [h]
      exact ν.2

/-- The complement of the centres is homotopy equivalent to the space of laws with at most two
atoms. -/
theorem nonempty_complCenters_twoAtoms (n : ℕ) : Nonempty (ContinuousMap.HomotopyEquiv
    ↥(centers n)ᶜ (TwoAtoms n (2 * π / 3))) := by
  obtain ⟨H, H0, H1, Hc⟩ := exists_deformation n
  have hT (μ : TwoAtoms n (2 * π / 3)) : μ.1 ∈ (centers n)ᶜ := fun h =>
    (centers_subset h).not_ge μ.2
  let j : C(TwoAtoms n (2 * π / 3), ↥(centers n)ᶜ) := ⟨fun μ => ⟨μ.1, hT μ⟩,
    continuous_subtype_val.subtype_mk _⟩
  have h1 : Continuous fun μ : ↥(centers n)ᶜ => H (1, μ) :=
    H.continuous.comp (continuous_const.prodMk continuous_id)
  let ρ : C(↥(centers n)ᶜ, TwoAtoms n (2 * π / 3)) := ⟨fun μ => ⟨(H (1, μ)).1, H1 μ⟩,
    (continuous_subtype_val.comp h1).subtype_mk _⟩
  refine ⟨⟨ρ, j, ContinuousMap.Homotopic.symm ⟨{
    toContinuousMap := H
    map_zero_left := H0
    map_one_left := fun μ => rfl }⟩, ?_⟩⟩
  have h2 : ρ.comp j = ContinuousMap.id _ := by
    ext μ : 1
    exact Subtype.ext (congrArg (fun ν : ↥(centers n)ᶜ => ν.1) (Hc 1 (j μ) μ.2))
  rw [h2]

/-- **The complement of the centres** in `AVR^m(Sⁿ; 2π/3)` is homotopy equivalent to `ℝPⁿ`. -/
def complCentersHomotopyEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv ↥(centers n)ᶜ (RP n) :=
  (nonempty_complCenters_twoAtoms n).some.trans
    (TwoAtoms.homotopyEquiv (by linarith [pi_pos]) (by linarith [pi_pos]))

end TopComb.AntiVietorisRips
