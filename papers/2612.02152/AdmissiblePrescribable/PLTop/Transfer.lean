module

public import AdmissiblePrescribable.PLTop.Star

@[expose] public section

/-!
# Localized modifications of general-position maps

Both constructions of [paper, §§5–6] change a general-position map `f` only on the preimage of an
open set `U ⊆ ℝ^d`. Lemma 5.1 uses a neighbourhood of a point of `f(μ₁)` together with pipes;
Thm 6.1 uses a regular neighbourhood `U(D)` of a 2-disk. They then argue: the coincidences
outside `U` are unchanged, with their signs, and there are none inside `U`.

* `localSign_congr`, `isAffineNear_congr`: the local sign and local affineness at a coincidence
  depend only on the map near the coincidence, inside the faces.
* `isGP_of_localized`: the bookkeeping. Suppose `g = f` wherever `f` does not hit `U`, `g` and
  `f` have the same preimage of `U`, `f` has no coincidence over the frontier of `U`, and `g`
  has none over `U`. Then `g` is in general position, and its coincidences, with their signs, are
  those of `f` that do not lie over `U`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N d : ℕ}

/-- `f` and `g` agree near `x` inside the closed face `σ`. -/
def AgreeNear (f g : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Finset (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) : Prop :=
  ∃ ε > 0, ∀ z ∈ face σ, dist z x < ε → f z = g z

/-- Moving from a point of the open face `σ` along an edge direction `e_v - e_u` of `σ` stays in
the closed face `σ`, and close to the point, for small times. -/
private theorem eventually_mem_face {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ openFace σ) {ε : ℝ} (hε : 0 < ε) {u v : Fin (N + 1)} (hu : u ∈ σ) (hv : v ∈ σ) :
    ∀ᶠ t in nhds (0 : ℝ), x + t • (vertVec (v : ℕ) - vertVec (u : ℕ)) ∈ face σ ∧
      dist (x + t • (vertVec (v : ℕ) - vertVec (u : ℕ))) x < ε := by
  obtain ⟨⟨hx0, hx1⟩, hxs⟩ := hx
  have hpos : ∀ u ∈ σ, 0 < x u := by
    intro u hu
    have : u ∈ supp x := hxs ▸ hu
    simp only [supp, mem_filter, mem_univ, true_and] at this
    exact lt_of_le_of_ne (hx0 u) (Ne.symm this)
  have hzero : ∀ n ∉ σ, x n = 0 := by
    intro n hn
    by_contra h
    exact hn (hxs ▸ (by simp [supp, h] : n ∈ supp x))
  set w : Fin (N + 1) → ℝ := vertVec (v : ℕ) - vertVec (u : ℕ) with hw
  have hwn : ∀ n, w n = (if n = v then 1 else 0) - (if n = u then 1 else 0) := by
    intro n; simp [hw, vertVec, Fin.val_inj]
  set δ := min (min (x u) (x v)) ε with hδ
  have hδpos : 0 < δ := lt_min (lt_min (hpos u hu) (hpos v hv)) hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have htu : |t| < x u := lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _))
  have htv : |t| < x v := lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_right _ _))
  have htε : |t| < ε := lt_of_lt_of_le ht (min_le_right _ _)
  refine ⟨⟨⟨fun n => ?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwn]
    have := hx0 n
    have h1 := neg_abs_le t
    have h2 := le_abs_self t
    split_ifs with h3 h4 h4
    · linarith
    · subst h3; linarith
    · subst h4; linarith
    · linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hwn, Finset.sum_sub_distrib, hx1, Finset.sum_ite_eq', mem_univ,
      ite_true]
    ring
  · intro n hn
    by_contra hnσ
    have hnu : n ≠ u := fun h => hnσ (h ▸ hu)
    have hnv : n ≠ v := fun h => hnσ (h ▸ hv)
    simp only [supp, mem_filter, mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hn
    apply hn
    simp [hwn, hnu, hnv, hzero n hnσ]
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hw1 : ‖w‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun n => ?_
      rw [hwn, Real.norm_eq_abs]
      split_ifs <;> norm_num
    calc |t| * ‖w‖ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hw1 (abs_nonneg t)
      _ < ε := by rw [mul_one]; exact htε

/-- At a point of the open face `σ`, the derivatives along the edge directions of `σ` only depend
on the map near the point inside `face σ`. -/
private theorem lineDeriv_congr_of_agreeNear {f g : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ} (hx : x ∈ openFace σ)
    (h : AgreeNear f g σ x) {u v : Fin (N + 1)} (hu : u ∈ σ) (hv : v ∈ σ) :
    lineDeriv ℝ f x (vertVec (v : ℕ) - vertVec (u : ℕ)) =
      lineDeriv ℝ g x (vertVec (v : ℕ) - vertVec (u : ℕ)) := by
  obtain ⟨ε, hε, hfg⟩ := h
  unfold lineDeriv
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [eventually_mem_face hx hε hu hv] with t ht
  exact hfg _ ht.1 ht.2

/-- The local sign at a coincidence in the open faces depends only on the map near the
coincidence, inside the faces. -/
theorem localSign_congr {f g : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Fin r → Finset (Fin (N + 1))} {x : Fin r → Fin (N + 1) → ℝ}
    (hx : ∀ i, x i ∈ openFace (σ i)) (h : ∀ i, AgreeNear f g (σ i) (x i)) :
    localSign f σ x = localSign g σ x := by
  unfold localSign
  split_ifs with hc
  · have hM : interMatrix f σ x hc = interMatrix g σ x hc := by
      ext ⟨i, l⟩ b
      simp only [interMatrix, Matrix.of_apply]
      have hmem := (colSet d σ).orderEmbOfFin_mem hc (finProdFinEquiv b)
      generalize (colSet d σ).orderEmbOfFin hc (finProdFinEquiv b) = c at hmem ⊢
      rcases mem_colSet.1 hmem with ⟨j, v, hv, rfl⟩ | ⟨k, rfl⟩
      · by_cases hja : j = i
        · subst hja
          have hv' : v ∈ σ j := mem_of_mem_erase hv
          have hne : (σ j).Nonempty := ⟨v, hv'⟩
          have hmin : minV (σ j) ∈ σ j := by
            simp only [minV, hne, dite_true]
            exact min'_mem _ hne
          simp only [colVec, ofLex_toLex, WithTop.coe_ne_top, ite_false, ite_true]
          rw [lineDeriv_congr_of_agreeNear (hx j) (h j) hmin hv']
        · simp [colVec, hja]
      · simp [colVec]
    rw [hM]
  · rfl

theorem isAffineNear_congr {f g : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ} (h : AgreeNear f g σ x)
    (hf : IsAffineNear f σ x) : IsAffineNear g σ x := by
  obtain ⟨ε₁, hε₁, h₁⟩ := h
  obtain ⟨ε₂, hε₂, g₀, h₂⟩ := hf
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, g₀, fun z hz hd => ?_⟩
  rw [← h₁ z hz (lt_of_lt_of_le hd (min_le_left _ _))]
  exact h₂ z hz (lt_of_lt_of_le hd (min_le_right _ _))

/-- If `f` is continuous on `|K|`, `f x ∉ closure U`, and `g = f` wherever `f` misses `U`, then
`f` and `g` agree near `x` inside every face of `K` containing `x`. -/
theorem agreeNear_of_not_mem_closure {K : Cx N} {f g : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {U : Set (Fin d → ℝ)} (hfc : ContinuousOn f K.space)
    (hagree : ∀ p ∈ K.space, f p ∉ U → g p = f p) {σ : Finset (Fin (N + 1))}
    (hσ : σ ∈ K.faces) {x : Fin (N + 1) → ℝ} (hx : x ∈ face σ) (hxU : f x ∉ closure U) :
    AgreeNear f g σ x := by
  have hxK : x ∈ K.space := face_subset_space hσ hx
  have hopen : (closure U)ᶜ ∈ nhds (f x) := isClosed_closure.isOpen_compl.mem_nhds hxU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hfc x hxK) hopen)
  refine ⟨ε, hε, fun z hz hd => ?_⟩
  have hzK : z ∈ K.space := face_subset_space hσ hz
  have hzU : f z ∉ closure U := hball ⟨Metric.mem_ball.2 hd, hzK⟩
  exact (hagree z hzK fun h => hzU (subset_closure h)).symm

/-- **Localized modifications.** Let `f` be in general position for `Π_r^{d₁,…,d_r}(K)`, and
let `U ⊆ ℝ^d` be open. Let `g` be PL and continuous on `|K|`. Assume:
* `g = f` at every point of `|K|` that `f` does not send into `U`;
* `g` and `f` have the same preimage of `U` in `|K|`;
* no coincidence of `f` on a cell lies over the frontier of `U`;
* `g` has no coincidence over `U` on any cell.

Then `g` is in general position. On every cell its coincidences are those of `f` that do not lie
over `U`, with the same signs. -/
theorem isGP_of_localized {K : Cx N} {dd : Fin r → ℕ}
    {f g : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsGP K dd f) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hgPL : IsPLOn K g) (hgc : ContinuousOn g K.space)
    (hagree : ∀ p ∈ K.space, f p ∉ U → g p = f p)
    (hpre : ∀ p ∈ K.space, g p ∈ U ↔ f p ∈ U)
    (hfr : ∀ ν, IsPiCell K dd ν → ∀ x ∈ interPts f ν, ∀ k, f (x k) ∉ frontier U)
    (hgU : ∀ ν, IsPiCell K dd ν → ∀ x ∈ interPts g ν, ∀ k, g (x k) ∉ U) :
    IsGP K dd g ∧
      (∀ ν, IsPiCell K dd ν → interPts g ν = {x | x ∈ interPts f ν ∧ ∀ k, f (x k) ∉ U}) ∧
      ∀ ν, IsCell K dd ((r - 1) * d) ν → ∀ x ∈ interPts g ν, localSign g ν x = localSign f ν x := by
  obtain ⟨_, hfc, hlow, htop⟩ := hf
  have hmid : ∀ ν, IsPiCell K dd ν →
      interPts g ν = {x | x ∈ interPts f ν ∧ ∀ k, f (x k) ∉ U} := by
    intro ν hν
    ext x
    constructor
    · intro hx
      have hxK : ∀ k, x k ∈ K.space := fun k => face_subset_space (hν.1 k) (hx.1 k)
      have hfU : ∀ k, f (x k) ∉ U := fun k hk => hgU ν hν x hx k ((hpre _ (hxK k)).2 hk)
      refine ⟨⟨hx.1, fun i j => ?_⟩, hfU⟩
      rw [← hagree _ (hxK i) (hfU i), ← hagree _ (hxK j) (hfU j)]
      exact hx.2 i j
    · rintro ⟨hx, hfU⟩
      have hxK : ∀ k, x k ∈ K.space := fun k => face_subset_space (hν.1 k) (hx.1 k)
      refine ⟨hx.1, fun i j => ?_⟩
      rw [hagree _ (hxK i) (hfU i), hagree _ (hxK j) (hfU j)]
      exact hx.2 i j
  have hkey : ∀ ν, IsCell K dd ((r - 1) * d) ν → ∀ x ∈ interPts g ν,
      x ∈ interPts f ν ∧ ∀ k, AgreeNear f g (ν k) (x k) := by
    intro ν hν x hx
    rw [hmid ν hν.1] at hx
    obtain ⟨hxf, hfU⟩ := hx
    refine ⟨hxf, fun k => agreeNear_of_not_mem_closure hfc hagree (hν.1.1 k) (hxf.1 k) ?_⟩
    intro hcl
    have hk := hfr ν hν.1 x hxf k
    rw [hU.frontier_eq] at hk
    exact hk ⟨hcl, hfU k⟩
  refine ⟨⟨hgPL, hgc, fun ν hν hlt => ?_, fun ν hν => ?_⟩, hmid, fun ν hν x hx => ?_⟩
  · refine Set.eq_empty_of_subset_empty fun x hx => ?_
    rw [hmid ν hν] at hx
    rw [← hlow ν hν hlt]
    exact hx.1
  · obtain ⟨hfin, hall⟩ := htop ν hν
    refine ⟨hfin.subset fun x hx => (hkey ν hν x hx).1, fun x hx => ?_⟩
    obtain ⟨hxf, hag⟩ := hkey ν hν x hx
    obtain ⟨hloc, hsign⟩ := hall x hxf
    refine ⟨fun i => ⟨(hloc i).1, isAffineNear_congr (hag i) (hloc i).2⟩, ?_⟩
    rw [← localSign_congr (fun i => (hloc i).1) hag]
    exact hsign
  · obtain ⟨hxf, hag⟩ := hkey ν hν x hx
    exact (localSign_congr (fun i => (((htop ν hν).2 x hxf).1 i).1) hag).symm

end AdmissiblePrescribable

end
