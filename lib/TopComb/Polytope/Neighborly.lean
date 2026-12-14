module

public import TopComb.Polytope.BoundaryCx
public import TopComb.Kneser.Complex
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-!
# Missing faces of neighborly polytopes

Shemer's theorem (Lemma 5.2 of arXiv:1607.01003; Shemer, *Neighborly polytopes*, Israel J. Math.
43 (1982), Theorem 2.4): the missing faces of a `d`-neighborly polytope of dimension `2d` with at
least `2d + 2` vertices have exactly `d + 1` vertices.

Shemer's proof uses Gale diagrams. The proof here works with the space `A` of affine dependences
`w` of the points (`∑ w = 0`, `∑ w v • p v = 0`), which is what a Gale diagram encodes.

* `eq_zero_of_nonneg_off_face`: for a simplicial polytope, an affine dependence that is
  nonnegative outside a face vanishes;
* `exists_affDep_of_not_mem_faces`: if a nonempty vertex set `σ` is not a face and `j ∉ σ`,
  some affine dependence is nonnegative outside `σ` and positive at `j` (the barycenter of `σ` is
  an interior point);
* `exists_affDep_ne_zero`: more points than linear conditions give a nonzero affine dependence
  vanishing at prescribed points;
* `card_eq_of_mem_minNonfaces`: Shemer's theorem. For a missing face `σ`, take an affine
  dependence `μ ≥ 0` outside `σ`, nonzero there, with as few positive entries as possible. Then
  `μ` vanishes at no fewer than `n - 2d - 2` of the `n - |σ|` points outside `σ` (otherwise a
  second dependence could cancel one more entry), it is negative on `σ` (the facets of `σ`
  are faces), and by neighborliness it has at least `d + 1` positive entries. Hence
  `|σ| ≤ d + 1`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- `w` is an affine dependence of the points `p`. -/
def IsAffDep (p : Fin (N + 1) → E) (w : Fin (N + 1) → ℝ) : Prop :=
  ∑ v, w v = 0 ∧ ∑ v, w v • p v = 0

theorem IsAffDep.neg {p : Fin (N + 1) → E} {w : Fin (N + 1) → ℝ} (h : IsAffDep p w) :
    IsAffDep p (-w) := by
  refine ⟨?_, ?_⟩
  · simp [Finset.sum_neg_distrib, h.1]
  · simp [neg_smul, Finset.sum_neg_distrib, h.2]

theorem IsAffDep.add_smul {p : Fin (N + 1) → E} {w w' : Fin (N + 1) → ℝ} (h : IsAffDep p w)
    (h' : IsAffDep p w') (t : ℝ) : IsAffDep p (w + t • w') := by
  refine ⟨?_, ?_⟩
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, h.1, h'.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, _root_.add_smul, Finset.sum_add_distrib,
      mul_smul, ← Finset.smul_sum, h.2, h'.2, smul_zero, add_zero]

/-- A nonzero real vector with sum zero has a negative entry. -/
theorem exists_neg_of_sum_eq_zero {w : Fin (N + 1) → ℝ} (hsum : ∑ v, w v = 0) {i : Fin (N + 1)}
    (hi : 0 < w i) : ∃ v, w v < 0 := by
  by_contra h
  push Not at h
  have := Finset.sum_pos' (fun v _ => h v) ⟨i, mem_univ i, hi⟩
  linarith

/-- A nonzero real vector with sum zero has a positive entry. -/
theorem exists_pos_of_sum_eq_zero {w : Fin (N + 1) → ℝ} (hsum : ∑ v, w v = 0) (hw : w ≠ 0) :
    ∃ v, 0 < w v := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  rcases lt_or_gt_of_ne hi with h | h
  · obtain ⟨v, hv⟩ := exists_neg_of_sum_eq_zero (w := -w) (by simp [hsum]) (i := i)
      (by simp [h])
    exact ⟨v, by simpa using hv⟩
  · exact ⟨i, h⟩

/-- **Face criterion.** For a simplicial polytope, an affine dependence of the points that is
nonnegative outside a face `τ` is zero. -/
theorem eq_zero_of_nonneg_off_face {p : Fin (N + 1) → E} (hsimp : IsSimplicialConfig p)
    {τ : Finset (Fin (N + 1))} (hτ : τ ∈ (boundaryCx p).faces) {w : Fin (N + 1) → ℝ}
    (hw : IsAffDep p w) (hnn : ∀ v ∉ τ, 0 ≤ w v) : w = 0 := by
  classical
  obtain ⟨ℓ, hℓ, c, hle, heq⟩ := exists_level hτ
  have h0 : ∑ v, w v * (c - ℓ (p v)) = 0 := by
    have : ∑ v, w v * ℓ (p v) = 0 := by
      have := congrArg ℓ hw.2
      simpa [map_sum, smul_eq_mul] using this
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.1, zero_mul, this,
      sub_zero]
  have hnn' : ∀ v ∈ (univ : Finset (Fin (N + 1))), 0 ≤ w v * (c - ℓ (p v)) := by
    intro v _
    by_cases hv : v ∈ τ
    · simp [heq v hv]
    · exact mul_nonneg (hnn v hv) (sub_nonneg.mpr (hle v))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn').mp h0
  set τ' := univ.filter fun v => ℓ (p v) = c with hτ'
  have hτ'f : τ' ∈ (boundaryCx p).faces := by
    obtain ⟨w₀, hw₀⟩ := (boundaryCx p).nonempty_of_mem τ hτ
    refine ⟨⟨w₀, by simp [hτ', heq w₀ hw₀]⟩, ℓ, hℓ, fun v u hu => ?_⟩
    rw [(mem_filter.mp hu).2]
    exact hle v
  refine hsimp τ' hτ'f w (fun v hv => ?_) hw.1 hw.2
  have hne : c - ℓ (p v) ≠ 0 := fun h => hv (by simp [hτ']; linarith)
  exact (mul_eq_zero.mp (hz v (mem_univ v))).resolve_right hne

/-- A supporting functional at a frontier point of a polytope with interior points. -/
theorem exists_support_of_mem_frontier {p : Fin (N + 1) → E}
    (hint : (interior (hull p)).Nonempty) {y : E} (hy : y ∈ frontier (hull p)) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ z ∈ hull p, ℓ z ≤ ℓ y := by
  rw [frontier, (isClosed_hull p).closure_eq] at hy
  have hconv : Convex ℝ (hull p) := convex_convexHull ℝ _
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hy.2
  refine ⟨ℓ, ?_, fun z hz => ?_⟩
  · rintro rfl
    obtain ⟨z, hz⟩ := hint
    simpa using hℓ z hz
  · have hcl : hull p ⊆ closure (interior (hull p)) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure
    exact closure_minimal (fun w hw => (hℓ w hw).le)
      (isClosed_le ℓ.continuous continuous_const) (hcl hz)

/-- **Non-faces give affine dependences.** If a nonempty vertex set `σ` of a polytope with
interior points is not a face and `j ∉ σ`, then some affine dependence is nonnegative outside
`σ` and positive at `j`. -/
theorem exists_affDep_of_not_mem_faces {p : Fin (N + 1) → E}
    (hint : (interior (hull p)).Nonempty) {σ : Finset (Fin (N + 1))} (hne : σ.Nonempty)
    (hσ : σ ∉ (boundaryCx p).faces) {j : Fin (N + 1)} (hj : j ∉ σ) :
    ∃ w, IsAffDep p w ∧ (∀ v ∉ σ, 0 ≤ w v) ∧ 0 < w j := by
  classical
  -- the barycenter of `σ`
  set x : Fin (N + 1) → ℝ := fun v => if v ∈ σ then (σ.card : ℝ)⁻¹ else 0 with hx
  have hcard : (0 : ℝ) < σ.card := by exact_mod_cast card_pos.mpr hne
  have hxS : x ∈ Simplex N := by
    refine ⟨fun v => ?_, ?_⟩
    · simp only [hx]
      split_ifs
      · exact inv_nonneg.mpr hcard.le
      · exact le_rfl
    · simp only [hx]
      rw [Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  have hsupp : supp x = σ := by
    ext v
    simp only [mem_supp, hx]
    split_ifs with h
    · simp [h, hcard.ne']
    · simp [h]
  set b := bary p x with hb
  -- it is an interior point
  have hbint : b ∈ interior (hull p) := by
    have hbP : b ∈ hull p := bary_mem_hull p hxS
    by_contra hbi
    have hfr : b ∈ frontier (hull p) := by
      rw [frontier, (isClosed_hull p).closure_eq]
      exact ⟨hbP, hbi⟩
    obtain ⟨ℓ, hℓ, hle⟩ := exists_support_of_mem_frontier hint hfr
    have hpv : ∀ v, ℓ (p v) ≤ ℓ b := fun v => hle _ (subset_convexHull ℝ _ ⟨v, rfl⟩)
    apply hσ
    refine ⟨hne, ℓ, hℓ, fun v w hw => ?_⟩
    rw [eq_of_mem_supp_of_map_bary_eq (v := w) hpv hxS rfl (hsupp ▸ hw)]
    exact hpv v
  -- move away from `p j`
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior b hbint
  set ε : ℝ := r / (2 * (‖b - p j‖ + 1)) with hε
  have hε0 : 0 < ε := div_pos hr (by positivity)
  have hy : b + ε • (b - p j) ∈ hull p := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε0.le,
      hε]
    have h1 : 0 ≤ ‖b - p j‖ := norm_nonneg _
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨α, hαS, hα⟩ := exists_bary_eq p hy
  refine ⟨fun v => α v + (if v = j then ε else 0) - (1 + ε) * x v, ⟨?_, ?_⟩, fun v hv => ?_, ?_⟩
  · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hαS.2, hxS.2,
      Finset.sum_ite_eq', mem_univ, ite_true]
    ring
  · simp only [sub_smul, _root_.add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mul_smul, ← Finset.smul_sum, ite_smul, zero_smul, Finset.sum_ite_eq', mem_univ, ite_true]
    have h1 : ∑ v, α v • p v = b + ε • (b - p j) := hα
    have h2 : ∑ v, x v • p v = b := rfl
    rw [h1, h2]
    module
  · have : x v = 0 := by simp [hx, hv]
    simp only [this, mul_zero, sub_zero]
    exact add_nonneg (hαS.1 v) (by split_ifs <;> linarith)
  · have : x j = 0 := by simp [hx, hj]
    simp only [this, mul_zero, sub_zero, ite_true]
    linarith [hαS.1 j]

/-- More points than linear conditions: a nonzero affine dependence vanishing on `Z`. -/
theorem exists_affDep_ne_zero [FiniteDimensional ℝ E] (p : Fin (N + 1) → E)
    (Z : Finset (Fin (N + 1))) (h : Z.card + Module.finrank ℝ E + 1 < N + 1) :
    ∃ w ≠ 0, IsAffDep p w ∧ ∀ z ∈ Z, w z = 0 := by
  classical
  let f : (Fin (N + 1) → ℝ) →ₗ[ℝ] ((Z → ℝ) × ℝ × E) :=
    { toFun := fun w => (fun z => w z, ∑ v, w v, ∑ v, w v • p v)
      map_add' := fun a b => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · simp [Finset.sum_add_distrib]
        · simp [_root_.add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · simp [Finset.mul_sum]
        · simp [mul_smul, Finset.smul_sum] }
  have hrank : Module.finrank ℝ ((Z → ℝ) × ℝ × E) < Module.finrank ℝ (Fin (N + 1) → ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Module.finrank_self, Fintype.card_fin]
    omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt hrank)
  have hfw : f w = 0 := hw
  refine ⟨w, hw0, ⟨congrArg (fun q => q.2.1) hfw, congrArg (fun q => q.2.2) hfw⟩,
    fun z hz => ?_⟩
  exact congrFun (congrArg (fun q => q.1) hfw) ⟨z, hz⟩

/-- **Shemer's theorem** (Lemma 5.2 of arXiv:1607.01003; Shemer 1982, Theorem 2.4): every missing
face of a `d`-neighborly polytope of dimension `2d` with at least `2d + 2` vertices has exactly
`d + 1` vertices. -/
theorem card_eq_of_mem_minNonfaces [FiniteDimensional ℝ E] {p : Fin (N + 1) → E} {d : ℕ}
    (hdim : Module.finrank ℝ E = 2 * d) (hn : IsNeighborly p d)
    (hint : (interior (hull p)).Nonempty) (hN : 2 * d + 2 ≤ N + 1)
    {σ : Finset (Fin (N + 1))} (hσ : σ ∈ (boundaryCx p).minNonfaces (Cx.full N)) :
    σ.card = d + 1 := by
  classical
  have hsimp := isSimplicialConfig_of_isNeighborly hdim hn
  have hne : σ.Nonempty := hσ.1
  have hnot : σ ∉ (boundaryCx p).faces := hσ.2.1
  -- at least `d + 1` vertices, by neighborliness
  have hge : d + 1 ≤ σ.card := by
    by_contra h
    exact hnot ((hn σ hne (by omega)).mem_boundaryCx hne)
  refine le_antisymm ?_ hge
  by_contra hlt
  push Not at hlt
  -- the facets of `σ` are faces
  have hfacet : ∀ v ∈ σ, σ.erase v ∈ (boundaryCx p).faces := fun v hv =>
    hσ.2.2 _ (erase_ssubset hv) (by rw [← card_pos, card_erase_of_mem hv]; omega)
  -- an affine dependence nonnegative outside `σ` and at one point of `σ` vanishes
  have hK2 : ∀ w, IsAffDep p w → (∀ v ∉ σ, 0 ≤ w v) → ∀ v ∈ σ, 0 ≤ w v → w = 0 := by
    intro w hw hoff v hv hwv
    refine eq_zero_of_nonneg_off_face hsimp (hfacet v hv) hw fun u hu => ?_
    by_cases huv : u = v
    · rw [huv]
      exact hwv
    · exact hoff u fun h => hu (mem_erase.mpr ⟨huv, h⟩)
  -- by neighborliness, a nonzero affine dependence has at least `d + 1` positive entries
  have hK3 : ∀ w, IsAffDep p w → ∀ i, 0 < w i →
      d + 1 ≤ (univ.filter fun v => 0 < w v).card := by
    intro w hw i hi
    by_contra h
    exact false_of_dependence hw.1 hw.2 (hn _ ⟨i, by simp [hi]⟩ (by omega))
      (exists_neg_of_sum_eq_zero hw.1 hi)
  -- `σ` is not the whole vertex set
  obtain ⟨j, hj⟩ : ∃ j, j ∉ σ := by
    by_contra h
    push Not at h
    obtain ⟨w, hw0, hw, -⟩ := exists_affDep_ne_zero p ∅ (by simp [hdim]; omega)
    obtain ⟨v, hv⟩ := exists_pos_of_sum_eq_zero hw.1 hw0
    exact hw0 (hK2 w hw (fun u hu => absurd (h u) hu) v (h v) hv.le)
  -- affine dependences nonnegative outside `σ` and positive somewhere outside `σ`
  set M : Set (Fin (N + 1) → ℝ) :=
    {w | IsAffDep p w ∧ (∀ v ∉ σ, 0 ≤ w v) ∧ ∃ v ∉ σ, 0 < w v} with hM
  set pos : (Fin (N + 1) → ℝ) → Finset (Fin (N + 1)) :=
    fun w => univ.filter fun v => v ∉ σ ∧ 0 < w v with hpos
  have hex : ∃ k, ∃ w ∈ M, (pos w).card = k := by
    obtain ⟨w, hw, hoff, hwj⟩ := exists_affDep_of_not_mem_faces hint hne hnot hj
    exact ⟨_, w, ⟨hw, hoff, j, hj, hwj⟩, rfl⟩
  obtain ⟨μ, ⟨hμ, hμoff, i₀, hi₀σ, hi₀⟩, hμk⟩ := Nat.find_spec hex
  have hmin : ∀ w ∈ M, Nat.find hex ≤ (pos w).card := fun w hw =>
    Nat.find_min' hex ⟨w, hw, rfl⟩
  set Z := univ.filter fun v => v ∉ σ ∧ μ v = 0 with hZ
  -- `μ` vanishes at no fewer than `N + 1 - 2d - 2` points outside `σ`
  have hZcard : N + 1 ≤ Z.card + 2 * d + 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ν, hν0, hν, hνZ⟩ := exists_affDep_ne_zero p (insert i₀ Z)
      (by rw [hdim]; have := card_insert_le i₀ Z; omega)
    -- `ν` is nonzero somewhere on the positive part of `μ`
    have hνP : ∃ i ∉ σ, 0 < μ i ∧ ν i ≠ 0 := by
      by_contra hcon'
      push Not at hcon'
      have hoff : ∀ v ∉ σ, ν v = 0 := by
        intro v hv
        rcases (hμoff v hv).lt_or_eq with h | h
        · exact hcon' v hv h
        · exact hνZ v (mem_insert_of_mem (by simp [hZ, hv, h.symm]))
      obtain ⟨v, hv⟩ := exists_pos_of_sum_eq_zero hν.1 hν0
      have hvσ : v ∈ σ := by
        by_contra h
        rw [hoff v h] at hv
        exact lt_irrefl 0 hv
      exact hν0 (hK2 ν hν (fun u hu => (hoff u hu).ge) v hvσ hv.le)
    -- choose its sign so that it is negative there
    obtain ⟨ν', hν', hν'Z, i, hiσ, hμi, hν'i⟩ : ∃ ν' : Fin (N + 1) → ℝ, IsAffDep p ν' ∧
        (∀ z ∈ insert i₀ Z, ν' z = 0) ∧ ∃ i ∉ σ, 0 < μ i ∧ ν' i < 0 := by
      obtain ⟨i, hiσ, hμi, hνi⟩ := hνP
      rcases lt_or_gt_of_ne hνi with h | h
      · exact ⟨ν, hν, hνZ, i, hiσ, hμi, h⟩
      · exact ⟨-ν, hν.neg, fun z hz => by simp [hνZ z hz], i, hiσ, hμi, by simpa using h⟩
    -- the first positive entry of `μ` to vanish along `μ + t ν'`
    set Q := univ.filter fun v => v ∉ σ ∧ 0 < μ v ∧ ν' v < 0 with hQ
    have hQne : Q.Nonempty := ⟨i, by simp [hQ, hiσ, hμi, hν'i]⟩
    obtain ⟨i₁, hi₁Q, hi₁min⟩ := Q.exists_min_image (fun v => μ v / (-ν' v)) hQne
    have hi₁ : i₁ ∉ σ ∧ 0 < μ i₁ ∧ ν' i₁ < 0 := by simpa [hQ] using hi₁Q
    set t := μ i₁ / (-ν' i₁) with ht
    have ht0 : 0 < t := div_pos hi₁.2.1 (by linarith [hi₁.2.2])
    have htν : t * (-ν' i₁) = μ i₁ := div_mul_cancel₀ _ (by linarith [hi₁.2.2])
    set μ' := μ + t • ν' with hμ'
    have hμ'v : ∀ v, μ' v = μ v + t * ν' v := fun v => rfl
    have hμ'off : ∀ v ∉ σ, 0 ≤ μ' v := by
      intro v hv
      rw [hμ'v]
      rcases (hμoff v hv).lt_or_eq with hμv | hμv
      · by_cases hνv : ν' v < 0
        · have hvQ : v ∈ Q := by simp [hQ, hv, hμv, hνv]
          have h1 : t ≤ μ v / (-ν' v) := hi₁min v hvQ
          rw [le_div_iff₀ (by linarith)] at h1
          linarith
        · push Not at hνv
          have := mul_nonneg ht0.le hνv
          linarith
      · have hvZ : v ∈ insert i₀ Z := mem_insert_of_mem (by simp [hZ, hv, hμv.symm])
        rw [← hμv, hν'Z v hvZ]
        simp
    have hμ'i₀ : μ' i₀ = μ i₀ := by
      rw [hμ'v, hν'Z i₀ (mem_insert_self _ _), mul_zero, add_zero]
    have hμ'M : μ' ∈ M := ⟨hμ.add_smul hν' t, hμ'off, i₀, hi₀σ, hμ'i₀ ▸ hi₀⟩
    have hsub : pos μ' ⊂ pos μ := by
      rw [ssubset_iff_of_subset]
      · refine ⟨i₁, ?_, ?_⟩
        · simp [hpos, hi₁.1, hi₁.2.1]
        · simp only [hpos, mem_filter, mem_univ, true_and, not_and, not_lt]
          intro _
          rw [hμ'v]
          linarith
      · intro v hv
        simp only [hpos, mem_filter, mem_univ, true_and] at hv ⊢
        refine ⟨hv.1, ?_⟩
        by_contra hμv
        have hμv0 : μ v = 0 := le_antisymm (not_lt.mp hμv) (hμoff v hv.1)
        have hvZ : v ∈ insert i₀ Z := mem_insert_of_mem (by simp [hZ, hv.1, hμv0])
        have h2 := hv.2
        rw [hμ'v, hμv0, hν'Z v hvZ, mul_zero, add_zero] at h2
        exact lt_irrefl 0 h2
    have h1 := hmin μ' hμ'M
    have h2 := card_lt_card hsub
    omega
  -- the positive entries of `μ` lie outside `σ`
  have hposσ : (univ.filter fun v => 0 < μ v) ⊆ pos μ := by
    intro v hv
    simp only [hpos, mem_filter, mem_univ, true_and] at hv ⊢
    refine ⟨fun hvσ => ?_, hv⟩
    have h0 := hK2 μ hμ hμoff v hvσ hv.le
    rw [h0] at hi₀
    exact lt_irrefl 0 hi₀
  have hP := (hK3 μ hμ i₀ hi₀).trans (card_le_card hposσ)
  -- count the vertices
  have hdisj : Disjoint (pos μ) Z := by
    rw [disjoint_left]
    intro v hv hvZ
    have h1 := (mem_filter.mp hv).2
    have h2 := (mem_filter.mp hvZ).2
    linarith [h1.2, h2.2]
  have hunion : pos μ ∪ Z = σᶜ := by
    ext v
    simp only [hpos, hZ, mem_union, mem_filter, mem_univ, true_and, mem_compl]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hv
      rcases (hμoff v hv).lt_or_eq with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, h.symm⟩
  have hcount : (pos μ).card + Z.card + σ.card = N + 1 := by
    rw [← card_union_of_disjoint hdisj, hunion, card_compl, Fintype.card_fin]
    have := card_le_univ σ
    rw [Fintype.card_fin] at this
    omega
  omega

end TopComb.Polytope
