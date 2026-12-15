module

public import TopComb.Covering.JoinSphere

@[expose] public section

/-!
# Equivariant maps onto the join sphere

Let `J = (∂Δ_{p−1})^{*d}` (`joinSphereCx`), a sphere of dimension `n = d(p − 1) − 1` with a free
`ℤ/p`-action. `exists_support_eq_facet`: an equivariant map `f : X → |J|` from an
`(n − 1)`-connected `ℤ/p`-space hits the open facet `{⟨j, u⟩ | u ≠ t j}` for every
`t : [d] → ℤ/p`.

The proof is the equivariant spine. Measure a facet `σ` by its Hamming distance `level t σ` to
the orbit `{t + g}` of `t`. A facet `σ` with `level t σ ≥ 1` has a ridge `ridge t σ` shared with
a facet of smaller level (`partner t σ`), chosen equivariantly. Removing the open facets of the
orbit of `t` and then pushing the facets of level `1, 2, …, d` across these ridges (`step`, a
continuous map of barycentric coordinates; on one facet it moves the mass of the ridge's
minimum coordinate to the opposite vertex) gives an equivariant map into the `(n − 1)`-skeleton
of `J` (`iter`). The simplicial Dold theorem excludes such a map.
-/

noncomputable section

open Finset

namespace TopComb.JoinSphere

variable {p d : ℕ} [Fact p.Prime] [NeZero d]

/-! ### Levels of facets -/

/-- The number of coordinates of `ν` different from `g`. -/
def cnt (ν : Fin d → ZMod p) (g : ZMod p) : ℕ := (univ.filter fun j => ν j ≠ g).card

/-- A value `g` minimizing `cnt ν g`. -/
def gmin (ν : Fin d → ZMod p) : ZMod p :=
  Classical.choose (exists_min_image univ (cnt ν) univ_nonempty)

omit [NeZero d] in
theorem cnt_gmin_le (ν : Fin d → ZMod p) (g : ZMod p) : cnt ν (gmin ν) ≤ cnt ν g :=
  (Classical.choose_spec (exists_min_image univ (cnt ν) univ_nonempty)).2 g (mem_univ g)

/-- A coordinate where `ν` differs from `gmin ν`, if there is one. -/
def jsel (ν : Fin d → ZMod p) : Fin d :=
  if h : ∃ j, ν j ≠ gmin ν then Classical.choose h else 0

theorem jsel_spec {ν : Fin d → ZMod p} (h : ∃ j, ν j ≠ gmin ν) : ν (jsel ν) ≠ gmin ν := by
  unfold jsel
  split_ifs
  exact Classical.choose_spec h

/-- `σ − t`, normalized to vanish at the coordinate `0`. -/
def nrm (t σ : Fin d → ZMod p) : Fin d → ZMod p := fun j => (σ j - t j) - (σ 0 - t 0)

/-- The translate `t + g` of `t` used to measure `σ`. -/
def gstar (t σ : Fin d → ZMod p) : ZMod p := gmin (nrm t σ) + (σ 0 - t 0)

/-- The Hamming distance of `σ` to `t + g`. -/
def hdist (t σ : Fin d → ZMod p) (g : ZMod p) : ℕ := (univ.filter fun j => σ j - t j ≠ g).card

/-- The Hamming distance of `σ` to the orbit of `t`. -/
def level (t σ : Fin d → ZMod p) : ℕ := hdist t σ (gstar t σ)

/-- The coordinate changed by the partner of `σ`. -/
def jstar (t σ : Fin d → ZMod p) : Fin d := jsel (nrm t σ)

theorem hdist_eq (t σ : Fin d → ZMod p) (g : ZMod p) :
    hdist t σ g = cnt (nrm t σ) (g - (σ 0 - t 0)) := by
  unfold hdist cnt nrm
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, ne_eq, sub_left_inj]

theorem level_le_hdist (t σ : Fin d → ZMod p) (g : ZMod p) : level t σ ≤ hdist t σ g := by
  rw [level, hdist_eq, hdist_eq, gstar, add_sub_cancel_right]
  exact cnt_gmin_le _ _

theorem level_le_pred (t σ : Fin d → ZMod p) : level t σ ≤ d - 1 := by
  refine (level_le_hdist t σ (σ 0 - t 0)).trans ?_
  calc hdist t σ (σ 0 - t 0) ≤ (univ.erase (0 : Fin d)).card := by
        apply card_le_card
        intro j hj
        rw [mem_erase]
        refine ⟨fun h => ?_, mem_univ _⟩
        subst h
        simp at hj
    _ = d - 1 := by simp

theorem level_le (t σ : Fin d → ZMod p) : level t σ ≤ d :=
  (level_le_pred t σ).trans (Nat.sub_le d 1)

theorem jstar_spec {t σ : Fin d → ZMod p} (h : level t σ ≠ 0) :
    σ (jstar t σ) - t (jstar t σ) ≠ gstar t σ := by
  have hex : ∃ j, nrm t σ j ≠ gmin (nrm t σ) := by
    rw [level, hdist_eq, gstar, add_sub_cancel_right, cnt, Ne, card_eq_zero,
      filter_eq_empty_iff] at h
    push Not at h
    obtain ⟨j, _, hj⟩ := h
    exact ⟨j, hj⟩
  have h2 := jsel_spec hex
  rw [← jstar] at h2
  intro h3
  apply h2
  rw [nrm, h3, gstar, add_sub_cancel_right]

theorem level_eq_zero {t σ : Fin d → ZMod p} (h : level t σ = 0) :
    σ = fun j => gstar t σ + t j := by
  rw [level, hdist, card_eq_zero, filter_eq_empty_iff] at h
  funext j
  have := h (mem_univ j)
  rw [not_not] at this
  rw [← this, sub_add_cancel]

theorem level_add_eq_zero (t : Fin d → ZMod p) (c : ZMod p) :
    level t (fun j => c + t j) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (level_le_hdist t _ c).trans_eq ?_
  rw [hdist, card_eq_zero, filter_eq_empty_iff]
  intro j _
  simp

/-! ### The partner facet and the shared ridge -/

/-- The vertex of `facet σ` opposite to the ridge shared with the partner. -/
def vstar (t σ : Fin d → ZMod p) : Vert p d := ⟨jstar t σ, t (jstar t σ) + gstar t σ⟩

/-- The facet sharing `ridge t σ` with `facet σ`; it has smaller level. -/
def partner (t σ : Fin d → ZMod p) : Fin d → ZMod p :=
  Function.update σ (jstar t σ) (t (jstar t σ) + gstar t σ)

/-- The ridge of `facet σ` shared with `facet (partner t σ)`. -/
def ridge (t σ : Fin d → ZMod p) : Finset (Vert p d) := (facet σ).erase (vstar t σ)

theorem vstar_mem_facet {t σ : Fin d → ZMod p} (h : level t σ ≠ 0) : vstar t σ ∈ facet σ := by
  rw [mem_facet, vstar]
  intro h2
  apply jstar_spec h
  dsimp only at h2
  rw [← h2, add_sub_cancel_left]

theorem ridge_subset_facet (t σ : Fin d → ZMod p) : ridge t σ ⊆ facet σ := erase_subset _ _

theorem card_ridge {t σ : Fin d → ZMod p} (h : level t σ ≠ 0) :
    (ridge t σ).card = d * (p - 1) - 1 := by
  rw [ridge, card_erase_of_mem (vstar_mem_facet h), card_facet]

theorem level_partner_lt {t σ : Fin d → ZMod p} (h : level t σ ≠ 0) :
    level t (partner t σ) < level t σ := by
  have hfil : (univ.filter fun j => partner t σ j - t j ≠ gstar t σ) =
      (univ.filter fun j => σ j - t j ≠ gstar t σ).erase (jstar t σ) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases hj : j = jstar t σ
    · subst hj
      simp [partner]
    · simp [partner, hj]
  have hmem : jstar t σ ∈ univ.filter fun j => σ j - t j ≠ gstar t σ := by
    simpa using jstar_spec h
  calc level t (partner t σ) ≤ hdist t (partner t σ) (gstar t σ) := level_le_hdist _ _ _
    _ = level t σ - 1 := by rw [hdist, hfil, card_erase_of_mem hmem]; rfl
    _ < level t σ := by omega

/-- A vertex of `facet (partner t σ)` is the vertex `⟨jstar, σ jstar⟩` or lies on the ridge. -/
theorem mem_facet_partner {t σ : Fin d → ZMod p} {v : Vert p d}
    (hv : v ∈ facet (partner t σ)) :
    v = ⟨jstar t σ, σ (jstar t σ)⟩ ∨ v ∈ ridge t σ := by
  obtain ⟨j, u⟩ := v
  rw [mem_facet] at hv
  dsimp only at hv
  by_cases hj : j = jstar t σ
  · subst hj
    rw [partner, Function.update_self] at hv
    by_cases hu : u = σ (jstar t σ)
    · left
      rw [hu]
    · right
      rw [ridge, mem_erase, mem_facet, vstar]
      refine ⟨fun h => hv ?_, hu⟩
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  · right
    rw [partner, Function.update_of_ne hj] at hv
    rw [ridge, mem_erase, mem_facet, vstar]
    exact ⟨fun h => hj (Sigma.mk.inj_iff.mp h).1, hv⟩

/-- The only facets containing `ridge t σ` are `facet σ` and `facet (partner t σ)`. -/
theorem eq_or_eq_partner {t σ ρ : Fin d → ZMod p}
    (hR : ridge t σ ⊆ facet ρ) : ρ = σ ∨ ρ = partner t σ := by
  have hoff : ∀ j, j ≠ jstar t σ → ρ j = σ j := by
    intro j hj
    by_contra hne
    have hmem : (⟨j, ρ j⟩ : Vert p d) ∈ ridge t σ := by
      rw [ridge, mem_erase, mem_facet, vstar]
      exact ⟨fun h2 => hj (Sigma.mk.inj_iff.mp h2).1, hne⟩
    have := mem_facet.mp (hR hmem)
    exact this rfl
  have hon : ρ (jstar t σ) = σ (jstar t σ) ∨
      ρ (jstar t σ) = t (jstar t σ) + gstar t σ := by
    by_contra hne
    push Not at hne
    have hmem : (⟨jstar t σ, ρ (jstar t σ)⟩ : Vert p d) ∈ ridge t σ := by
      rw [ridge, mem_erase, mem_facet, vstar]
      exact ⟨fun h2 => hne.2 (eq_of_heq (Sigma.mk.inj_iff.mp h2).2), hne.1⟩
    have := mem_facet.mp (hR hmem)
    exact this rfl
  rcases hon with hon | hon
  · left
    funext j
    by_cases hj : j = jstar t σ
    · subst hj
      exact hon
    · exact hoff j hj
  · right
    funext j
    by_cases hj : j = jstar t σ
    · subst hj
      rw [partner, Function.update_self, hon]
    · rw [partner, Function.update_of_ne hj, hoff j hj]

/-! ### Translation -/

/-- `σ` translated by `c`. -/
def addC (c : ZMod p) (σ : Fin d → ZMod p) : Fin d → ZMod p := fun j => c + σ j

/-- Translation of vertices by `c`, as an embedding. -/
def trE (c : ZMod p) : Vert p d ↪ Vert p d :=
  ⟨(Multiplicative.ofAdd c • ·), MulAction.injective _⟩

omit [NeZero d] in
theorem trE_apply (c : ZMod p) (v : Vert p d) : trE c v = ⟨v.1, c + v.2⟩ := rfl

omit [NeZero d] in
theorem mem_map_trE {c : ZMod p} {s : Finset (Vert p d)} {v : Vert p d} :
    v ∈ s.map (trE c) ↔ (⟨v.1, -c + v.2⟩ : Vert p d) ∈ s := by
  rw [mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [trE_apply] using hu
  · intro h
    exact ⟨_, h, by simp [trE_apply]⟩

theorem nrm_addC (t σ : Fin d → ZMod p) (c : ZMod p) : nrm t (addC c σ) = nrm t σ := by
  funext j
  simp only [nrm, addC]
  ring

theorem gstar_addC (t σ : Fin d → ZMod p) (c : ZMod p) :
    gstar t (addC c σ) = c + gstar t σ := by
  rw [gstar, gstar, nrm_addC]
  simp only [addC]
  ring

theorem jstar_addC (t σ : Fin d → ZMod p) (c : ZMod p) : jstar t (addC c σ) = jstar t σ := by
  rw [jstar, jstar, nrm_addC]

theorem level_addC (t σ : Fin d → ZMod p) (c : ZMod p) : level t (addC c σ) = level t σ := by
  rw [level, level, gstar_addC, hdist, hdist]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  simp only [addC, ne_eq]
  constructor <;> intro h h2 <;> apply h <;> linear_combination h2

omit [NeZero d] in
theorem facet_addC (σ : Fin d → ZMod p) (c : ZMod p) :
    facet (addC c σ) = (facet σ).map (trE c) := by
  rw [trE, smul_facet]
  rfl

theorem vstar_addC (t σ : Fin d → ZMod p) (c : ZMod p) :
    vstar t (addC c σ) = trE c (vstar t σ) := by
  rw [vstar, vstar, trE_apply, jstar_addC, gstar_addC]
  congr 1
  dsimp only
  ring

theorem ridge_addC (t σ : Fin d → ZMod p) (c : ZMod p) :
    ridge t (addC c σ) = (ridge t σ).map (trE c) := by
  rw [ridge, ridge, facet_addC, vstar_addC, map_erase]

omit [NeZero d] in
theorem addC_addC (c : ZMod p) (σ : Fin d → ZMod p) : addC c (addC (-c) σ) = σ := by
  funext j
  simp [addC]

/-! ### The push maps on barycentric coordinates -/

/-- The minimum of `w` on `R` (`0` if `R` is empty). -/
def minOn (R : Finset (Vert p d)) (w : Vert p d → ℝ) : ℝ :=
  if h : R.Nonempty then R.inf' h w else 0

/-- Push the mass of the minimum coordinate on `ridge t σ` to `vstar t σ`. -/
def push (t σ : Fin d → ZMod p) (w : Vert p d → ℝ) : Vert p d → ℝ := fun v =>
  (if v = vstar t σ then ((ridge t σ).card : ℝ) * minOn (ridge t σ) w else 0) -
    (if v ∈ ridge t σ then minOn (ridge t σ) w else 0)

/-- Push all facets of level `k` across their ridges. -/
def step (t : Fin d → ZMod p) (k : ℕ) (w : Vert p d → ℝ) : Vert p d → ℝ :=
  w + ∑ σ ∈ univ.filter (fun σ => level t σ = k), push t σ w

/-- Push the facets of levels `1, …, k`. -/
def iter (t : Fin d → ZMod p) : ℕ → (Vert p d → ℝ) → Vert p d → ℝ
  | 0, w => w
  | k + 1, w => step t (k + 1) (iter t k w)

/-- Translation of barycentric coordinates by `c`. -/
def shift (c : ZMod p) (w : Vert p d → ℝ) : Vert p d → ℝ := fun v => w ⟨v.1, -c + v.2⟩

omit [Fact p.Prime] [NeZero d] in
theorem continuous_minOn (R : Finset (Vert p d)) : Continuous (minOn R) := by
  unfold minOn
  split_ifs with h
  · exact Continuous.finset_inf'_apply h fun v _ => continuous_apply v
  · exact continuous_const

theorem continuous_push (t σ : Fin d → ZMod p) : Continuous (push t σ) := by
  refine continuous_pi fun v => ?_
  unfold push
  refine Continuous.sub ?_ ?_
  · split_ifs
    · exact continuous_const.mul (continuous_minOn _)
    · exact continuous_const
  · split_ifs
    · exact continuous_minOn _
    · exact continuous_const

theorem continuous_step (t : Fin d → ZMod p) (k : ℕ) : Continuous (step t k) :=
  continuous_id.add (continuous_finsetSum _ fun σ _ => continuous_push t σ)

theorem continuous_iter (t : Fin d → ZMod p) (k : ℕ) : Continuous (iter t k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact (continuous_step t (k + 1)).comp ih

omit [NeZero d] in
theorem minOn_map_shift (R : Finset (Vert p d)) (c : ZMod p) (w : Vert p d → ℝ) :
    minOn (R.map (trE c)) (shift c w) = minOn R w := by
  unfold minOn
  by_cases h : R.Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true h.map), dite_eq_left_of_eq_true (eq_true h), inf'_map]
    congr 1
    funext v
    simp [shift, trE_apply]
  · rw [dite_eq_right_of_eq_false (eq_false (by simpa using h)),
      dite_eq_right_of_eq_false (eq_false h)]

theorem push_shift (t σ : Fin d → ZMod p) (c : ZMod p) (w : Vert p d → ℝ) :
    push t (addC c σ) (shift c w) = shift c (push t σ w) := by
  funext v
  have key : (v = trE c (vstar t σ)) = ((⟨v.1, -c + v.2⟩ : Vert p d) = vstar t σ) := by
    apply propext
    constructor
    · rintro rfl
      simp [trE_apply]
    · intro h
      rw [← h, trE_apply]
      simp
  simp only [push, shift, vstar_addC, ridge_addC, card_map, minOn_map_shift, mem_map_trE, key]

theorem step_shift (t : Fin d → ZMod p) (k : ℕ) (c : ZMod p) (w : Vert p d → ℝ) :
    step t k (shift c w) = shift c (step t k w) := by
  funext v
  simp only [step, Pi.add_apply, Finset.sum_apply, shift]
  congr 1
  refine Finset.sum_equiv (Equiv.mk (addC (-c)) (addC c) (fun σ => by
    funext j; simp [addC]) (fun σ => by funext j; simp [addC])) (fun σ => ?_) (fun σ _ => ?_)
  · simp only [mem_filter, mem_univ, true_and, Equiv.coe_fn_mk, level_addC]
  · simp only [Equiv.coe_fn_mk]
    conv_lhs => rw [← addC_addC c σ, push_shift]
    rfl

theorem iter_shift (t : Fin d → ZMod p) (k : ℕ) (c : ZMod p) (w : Vert p d → ℝ) :
    iter t k (shift c w) = shift c (iter t k w) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, iter, ih, step_shift]

/-! ### The invariant -/

/-- The support of barycentric coordinates. -/
def supp (w : Vert p d → ℝ) : Finset (Vert p d) := univ.filter fun v => w v ≠ 0

/-- The face removed at level `level t σ`: the facet for level `0`, the ridge otherwise. -/
def bad (t σ : Fin d → ZMod p) : Finset (Vert p d) :=
  if level t σ = 0 then facet σ else ridge t σ

theorem bad_subset_facet (t σ : Fin d → ZMod p) : bad t σ ⊆ facet σ := by
  unfold bad
  split_ifs
  · exact subset_rfl
  · exact ridge_subset_facet t σ

/-- No removed face of level at most `k` lies in `S`. -/
def Good (t : Fin d → ZMod p) (k : ℕ) (S : Finset (Vert p d)) : Prop :=
  ∀ σ, level t σ ≤ k → ¬ bad t σ ⊆ S

/-- Barycentric coordinates of a point of `J` avoiding the removed faces of level at most `k`. -/
def Inv (t : Fin d → ZMod p) (k : ℕ) (w : Vert p d → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1 ∧ (∀ j, ∃ u, w ⟨j, u⟩ = 0) ∧ Good t k (supp w)

omit [NeZero d] in
theorem mem_supp {w : Vert p d → ℝ} {v : Vert p d} : v ∈ supp w ↔ w v ≠ 0 := by
  simp [supp]

omit [Fact p.Prime] [NeZero d] in
theorem minOn_nonneg {R : Finset (Vert p d)} {w : Vert p d → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ minOn R w := by
  unfold minOn
  split_ifs with h
  · exact (le_inf'_iff h w).mpr fun v _ => hw v
  · exact le_rfl

omit [NeZero d] in
theorem minOn_eq_zero {R : Finset (Vert p d)} {w : Vert p d → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hR : ¬ R ⊆ supp w) : minOn R w = 0 := by
  rw [not_subset] at hR
  obtain ⟨v, hv, hvs⟩ := hR
  have hwv : w v = 0 := by simpa [mem_supp] using hvs
  refine le_antisymm ?_ (minOn_nonneg hw)
  unfold minOn
  rw [dite_eq_left_of_eq_true (eq_true ⟨v, hv⟩)]
  exact (inf'_le w hv).trans_eq hwv

theorem push_eq_zero {t σ : Fin d → ZMod p} {w : Vert p d → ℝ}
    (h : minOn (ridge t σ) w = 0) : push t σ w = 0 := by
  funext v
  simp [push, h]

/-- If a face of `J` contains `ridge t σ` but not the removed face of the partner, it lies in
`facet σ`. -/
theorem subset_facet_of_ridge_subset {t σ : Fin d → ZMod p} {S : Finset (Vert p d)}
    (hblk : ∀ j, ∃ u, (⟨j, u⟩ : Vert p d) ∉ S)
    (hR : ridge t σ ⊆ S) (hgood : ¬ bad t (partner t σ) ⊆ S) : S ⊆ facet σ := by
  intro v hv
  rw [mem_facet]
  intro heq
  obtain ⟨j, u⟩ := v
  dsimp only at heq
  subst heq
  by_cases hj : j = jstar t σ
  · subst hj
    apply hgood
    refine (bad_subset_facet _ _).trans fun x hx => ?_
    rcases mem_facet_partner hx with rfl | hx
    · exact hv
    · exact hR hx
  · obtain ⟨u', hu'⟩ := hblk j
    apply hu'
    by_cases hu : u' = σ j
    · rw [hu]
      exact hv
    · apply hR
      rw [ridge, mem_erase, mem_facet, vstar]
      exact ⟨fun h2 => hj (Sigma.mk.inj_iff.mp h2).1, hu⟩

/-- **One step of the spine.** -/
theorem inv_step {t : Fin d → ZMod p} {k : ℕ} {w : Vert p d → ℝ} (hw : Inv t k w) :
    Inv t (k + 1) (step t (k + 1) w) := by
  obtain ⟨hnn, hsum, hblk, hgood⟩ := hw
  have hblkS : ∀ j, ∃ u, (⟨j, u⟩ : Vert p d) ∉ supp w := fun j => by
    obtain ⟨u, hu⟩ := hblk j
    exact ⟨u, by simpa [mem_supp] using hu⟩
  have hpartner : ∀ σ, level t σ = k + 1 → ¬ bad t (partner t σ) ⊆ supp w := fun σ hσ =>
    hgood _ (by have := level_partner_lt (t := t) (σ := σ) (by omega); omega)
  by_cases hA : ∃ σ, level t σ = k + 1 ∧ ridge t σ ⊆ supp w
  · obtain ⟨σ, hσk, hσR⟩ := hA
    have hσ0 : level t σ ≠ 0 := by omega
    have hSσ := subset_facet_of_ridge_subset hblkS hσR (hpartner σ hσk)
    have huniq : ∀ τ, level t τ = k + 1 → τ ≠ σ → minOn (ridge t τ) w = 0 := by
      intro τ hτk hτσ
      apply minOn_eq_zero hnn
      intro hτR
      have hτ0 : level t τ ≠ 0 := by omega
      rcases eq_or_eq_partner (hτR.trans hSσ) with h1 | h1
      · exact hτσ h1.symm
      · have := level_partner_lt hτ0
        rw [← h1] at this
        omega
    have hstep : step t (k + 1) w = w + push t σ w := by
      rw [step, sum_eq_single σ]
      · intro τ hτ hτσ
        exact push_eq_zero (huniq τ (by simpa using hτ) hτσ)
      · intro h
        simp [hσk] at h
    rw [hstep]
    have hRne : (ridge t σ).Nonempty := by
      rw [← card_pos, card_ridge hσ0]
      have h1 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have h2 : 2 ≤ d := by have := level_le_pred t σ; omega
      have h3 : 2 ≤ d * (p - 1) := le_trans h2 (Nat.le_mul_of_pos_right d (by omega))
      omega
    obtain ⟨v₀, hv₀R, hv₀⟩ := exists_mem_eq_inf' hRne w
    have hm : minOn (ridge t σ) w = w v₀ := by
      rw [minOn, dite_eq_left_of_eq_true (eq_true hRne), hv₀]
    have hvs : vstar t σ ∉ ridge t σ := notMem_erase _ _
    have hval : ∀ v, (w + push t σ w) v = w v +
        ((if v = vstar t σ then ((ridge t σ).card : ℝ) * w v₀ else 0) -
          (if v ∈ ridge t σ then w v₀ else 0)) := by
      intro v
      simp [push, hm]
    have hzero : ∀ v, v ∉ facet σ → (w + push t σ w) v = 0 := by
      intro v hv
      rw [hval]
      have h1 : w v = 0 := by
        by_contra h1
        exact hv (hSσ (mem_supp.mpr h1))
      have h2 : v ≠ vstar t σ := fun h2 => hv (h2 ▸ vstar_mem_facet hσ0)
      have h3 : v ∉ ridge t σ := fun h3 => hv (ridge_subset_facet t σ h3)
      simp [h1, h2, h3]
    have hsupp : supp (w + push t σ w) ⊆ facet σ := by
      intro v hv
      by_contra hv'
      exact mem_supp.mp hv (hzero v hv')
    have hv₀z : (w + push t σ w) v₀ = 0 := by
      rw [hval]
      have : v₀ ≠ vstar t σ := fun h => hvs (h ▸ hv₀R)
      simp [this, hv₀R]
    refine ⟨fun v => ?_, ?_, fun j => ⟨σ j, hzero _ (by simp)⟩, fun τ hτ hbad => ?_⟩
    · rw [hval]
      by_cases h1 : v = vstar t σ
      · subst h1
        simp only [ite_eq_right hvs, sub_zero]
        exact add_nonneg (hnn _) (mul_nonneg (Nat.cast_nonneg _) (hnn _))
      · simp only [ite_eq_right h1, zero_sub]
        split_ifs with h2
        · rw [← hv₀] at *
          have := inf'_le w h2
          rw [hv₀] at this
          linarith
        · simpa using hnn v
    · simp only [hval, sum_add_distrib, sum_sub_distrib, hsum, sum_ite_eq', mem_univ, ite_true]
      rw [Finset.sum_ite_mem univ (ridge t σ), univ_inter, sum_const, nsmul_eq_mul]
      ring
    · have hRS : ¬ ridge t σ ⊆ supp (w + push t σ w) := fun h =>
        mem_supp.mp (h hv₀R) hv₀z
      by_cases hτ0 : level t τ = 0
      · rw [bad, ite_eq_left hτ0] at hbad
        have := eq_of_subset_of_card_le (hbad.trans hsupp) (by rw [card_facet, card_facet])
        have hτσ := facet_injective this
        subst hτσ
        omega
      · rw [bad, ite_eq_right hτ0] at hbad
        rcases eq_or_eq_partner (hbad.trans hsupp) with h1 | h1
        · subst h1
          exact hRS hbad
        · have := level_partner_lt hτ0
          rw [← h1] at this
          omega
  · push Not at hA
    have hstep : step t (k + 1) w = w := by
      rw [step]
      convert add_zero w
      apply sum_eq_zero
      intro σ hσ
      exact push_eq_zero (minOn_eq_zero hnn (hA σ (by simpa using hσ)))
    rw [hstep]
    refine ⟨hnn, hsum, hblk, fun σ hσ => ?_⟩
    rcases Nat.lt_or_ge (level t σ) (k + 1) with h | h
    · exact hgood σ (by omega)
    · have hσk : level t σ = k + 1 := by omega
      rw [bad, ite_eq_right (by omega)]
      exact hA σ hσk

theorem inv_iter {t : Fin d → ZMod p} {w : Vert p d → ℝ} (hw : Inv t 0 w) (k : ℕ) :
    Inv t k (iter t k w) := by
  induction k with
  | zero => exact hw
  | succ k ih => exact inv_step ih

/-- After all levels, the support is a face of `J` with at most `n = d(p − 1) − 1` vertices. -/
theorem card_supp_iter_le {t : Fin d → ZMod p} {w : Vert p d → ℝ} (hw : Inv t 0 w) :
    (supp (iter t d w)).card ≤ d * (p - 1) - 1 := by
  obtain ⟨-, -, hblk, hgood⟩ := inv_iter hw d
  have hblkS : ∀ j, ∃ u, (⟨j, u⟩ : Vert p d) ∉ supp (iter t d w) := fun j => by
    obtain ⟨u, hu⟩ := hblk j
    exact ⟨u, by simpa [mem_supp] using hu⟩
  by_contra hc
  obtain ⟨σ, hσ⟩ := eq_facet_of_card hblkS (by omega)
  exact hgood σ (level_le t σ) (hσ ▸ bad_subset_facet t σ)

/-! ### Surjectivity -/

omit [NeZero d] in
theorem supp_eq_support (w : Vert p d → ℝ) :
    supp w = (Finsupp.equivFunOnFinite.symm w).support := by
  ext v
  simp [supp]

/-- The barycentric coordinates of a point of `|joinSphereCx p d m|` satisfy `Inv t 0` unless the
point lies in the open facet of a translate of `t`. -/
theorem inv_zero_of_mem {m : ℕ} (t : Fin d → ZMod p) (x : (joinSphereCx p d m).Realization)
    (hx : ∀ c : ZMod p, ¬ ∀ v, x.1 v ≠ 0 ↔ v.2 ≠ c + t v.1) : Inv t 0 (fun v => x.1 v) := by
  classical
  have hblk : ∀ j, ∃ u, x.1 ⟨j, u⟩ = 0 := by
    intro j
    obtain ⟨u, hu⟩ := (mem_joinSphereCx.mp (AbstractSimplicialComplex.support_mem _ x)).2.1 j
    exact ⟨u, Finsupp.notMem_support_iff.mp hu⟩
  refine ⟨fun v => AbstractSimplicialComplex.Realization.nonneg _ x v, ?_, hblk, ?_⟩
  · have h := AbstractSimplicialComplex.Realization.sum_eq_one _ x
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  · intro σ hσ hbad
    have hσ0 : level t σ = 0 := by omega
    rw [bad, ite_eq_left hσ0] at hbad
    have hblkS : ∀ j, ∃ u, (⟨j, u⟩ : Vert p d) ∉ supp fun v => x.1 v := fun j => by
      obtain ⟨u, hu⟩ := hblk j
      exact ⟨u, by simpa [mem_supp] using hu⟩
    obtain ⟨ρ, hρ⟩ := exists_subset_facet hblkS
    have h1 := eq_of_subset_of_card_le (hbad.trans hρ) (by rw [card_facet, card_facet])
    have h2 : supp (fun v => x.1 v) = facet σ :=
      le_antisymm (h1 ▸ hρ) hbad
    apply hx (gstar t σ)
    intro v
    have h3 := congrArg (v ∈ ·) h2
    simp only [mem_supp, mem_facet, eq_iff_iff] at h3
    rw [h3]
    conv_lhs => rw [level_eq_zero hσ0]

/-- **Equivariant maps onto the join sphere are onto.** Let `X` be an `(n − 1)`-connected
`ℤ/p`-space, `n = d(p − 1) − 1`, and `f : X → |J|` continuous and equivariant. Then for every
`t : [d] → ℤ/p` some point of `X` maps into the open facet `{⟨j, u⟩ | u ≠ t j}`. -/
theorem exists_support_eq_facet {m : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Cyc p) X] [ContinuousConstSMul (Cyc p) X]
    (hX : TopologicalSpace.IsConnBelow (d * (p - 1) - 1) X)
    (f : X → (joinSphereCx p d m).Realization) (hfc : Continuous f)
    (hfe : ∀ (c : ZMod p) (x : X) (v : Vert p d),
      (f (Multiplicative.ofAdd c • x)).1 v = (f x).1 ⟨v.1, -c + v.2⟩)
    (t : Fin d → ZMod p) : ∃ x, ∀ v, (f x).1 v ≠ 0 ↔ v.2 ≠ t v.1 := by
  classical
  by_contra hno
  have hinv : ∀ x, Inv t 0 (fun v => (f x).1 v) := by
    intro x
    refine inv_zero_of_mem t (f x) fun c hc => hno ⟨Multiplicative.ofAdd (-c) • x, fun v => ?_⟩
    rw [hfe, neg_neg, hc]
    simp
  let w : X → Vert p d → ℝ := fun x => iter t d (fun v => (f x).1 v)
  have hw : ∀ x, Inv t d (w x) := fun x => inv_iter (hinv x) d
  have hcard : ∀ x, (supp (w x)).card ≤ d * (p - 1) - 1 := fun x => card_supp_iter_le (hinv x)
  have hne : ∀ x, (supp (w x)).Nonempty := by
    intro x
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hsum := (hw x).2.1
    have hz : ∀ v, w x v = 0 := fun v => by
      by_contra hv
      have : v ∈ supp (w x) := mem_supp.mpr hv
      rw [h] at this
      exact notMem_empty v this
    simp [hz] at hsum
  obtain ⟨x₀⟩ := hX.1
  obtain ⟨n', hn'⟩ : ∃ n', d * (p - 1) - 1 = n' + 1 := by
    have := (hne x₀).card_pos
    have := hcard x₀
    exact ⟨d * (p - 1) - 1 - 1, by omega⟩
  let K := joinSphereCx p d n'
  have hmem : ∀ x, Finsupp.equivFunOnFinite.symm (w x) ∈ K.standardGeometricComplex.space := by
    intro x
    rw [TauCeti.mem_standardGeometricComplex_space_iff]
    refine ⟨fun v => (hw x).1 v, ?_, ?_⟩
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact (hw x).2.1
    · rw [← supp_eq_support, mem_joinSphereCx]
      refine ⟨hne x, fun j => ?_, by have := hcard x; omega⟩
      obtain ⟨u, hu⟩ := (hw x).2.2.1 j
      exact ⟨u, by simpa [mem_supp] using hu⟩
  let F : X → K.Realization := fun x => ⟨Finsupp.equivFunOnFinite.symm (w x), hmem x⟩
  have hF : Continuous F := by
    rw [(K.isClosedEmbedding_realization_coe (Set.toFinite _)).isInducing.continuous_iff]
    have h1 : Continuous fun x => fun v => (f x).1 v :=
      (AbstractSimplicialComplex.continuous_realization_coe _).comp hfc
    exact (continuous_iter t d).comp h1
  let _ := K.realizationMulAction (Cyc p)
  have hFeq : ∀ (g : Cyc p) (x : X), F (g • x) = g • F x := by
    intro g x
    apply Subtype.ext
    rw [AbstractSimplicialComplex.realizationMulAction_smul_val K g]
    ext v
    have hv : v = g • (g⁻¹ • v) := (smul_inv_smul g v).symm
    conv_rhs => rw [hv, Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
    simp only [F, Finsupp.coe_equivFunOnFinite_symm, w]
    have hshift : (fun v => (f (g • x)).1 v) = shift (Multiplicative.toAdd g)
        (fun v => (f x).1 v) := by
      funext u
      rw [shift, ← hfe, ofAdd_toAdd]
    rw [hshift, iter_shift]
    rfl
  have hconn : TopologicalSpace.IsConnBelow (n' + 1) X := hn' ▸ hX
  exact (AbstractSimplicialComplex.isEmpty_equivariantMap_realization K hconn
    joinSphereCx_isFreeAction dimension_joinSphereCx_le).false ⟨⟨F, hF⟩, hFeq⟩

section Weights

variable {X : Type*} [TopologicalSpace X] [MulAction (Cyc p) X]

omit [NeZero d] in
/-- Continuous equivariant nonnegative weights on the vertices of `J`, positive somewhere and
vanishing somewhere in every block, normalize to an equivariant map into `J`. -/
theorem exists_map_of_weights (w : X → Vert p d → ℝ) (hwc : ∀ v, Continuous fun x => w x v)
    (hnn : ∀ x v, 0 ≤ w x v) (hpos : ∀ x, ∃ v, 0 < w x v) (hblk : ∀ x j, ∃ u, w x ⟨j, u⟩ = 0)
    (hwe : ∀ (c : ZMod p) (x : X) (v : Vert p d),
      w (Multiplicative.ofAdd c • x) v = w x ⟨v.1, -c + v.2⟩) :
    ∃ F : X → (joinSphereCx p d (d * (p - 1) - 1)).Realization, Continuous F ∧
      (∀ (c : ZMod p) (x : X) (v : Vert p d),
        (F (Multiplicative.ofAdd c • x)).1 v = (F x).1 ⟨v.1, -c + v.2⟩) ∧
      ∀ x v, (F x).1 v ≠ 0 ↔ w x v ≠ 0 := by
  classical
  let S : X → ℝ := fun x => ∑ v, w x v
  have hS : ∀ x, 0 < S x := fun x => by
    obtain ⟨v, hv⟩ := hpos x
    exact hv.trans_le (Finset.single_le_sum (fun u _ => hnn x u) (Finset.mem_univ v))
  let u : X → Vert p d → ℝ := fun x v => w x v / S x
  have hu0 : ∀ x v, u x v ≠ 0 ↔ w x v ≠ 0 := fun x v => by
    simp [u, div_eq_zero_iff, (hS x).ne']
  let K := joinSphereCx p d (d * (p - 1) - 1)
  have hmem : ∀ x, Finsupp.equivFunOnFinite.symm (u x) ∈ K.standardGeometricComplex.space := by
    intro x
    rw [TauCeti.mem_standardGeometricComplex_space_iff]
    have hblkS : ∀ j, ∃ a, (⟨j, a⟩ : Vert p d) ∉ supp (u x) := fun j => by
      obtain ⟨a, ha⟩ := hblk x j
      exact ⟨a, by simp [mem_supp, u, ha]⟩
    refine ⟨fun v => div_nonneg (hnn x v) (hS x).le, ?_, ?_⟩
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp only [Finsupp.coe_equivFunOnFinite_symm, u, ← Finset.sum_div]
      exact div_self (hS x).ne'
    · rw [← supp_eq_support, mem_joinSphereCx]
      obtain ⟨v, hv⟩ := hpos x
      refine ⟨⟨v, mem_supp.mpr ((hu0 x v).mpr hv.ne')⟩, hblkS,
        (card_le_of_forall_exists_not_mem hblkS).trans (by omega)⟩
  refine ⟨fun x => ⟨Finsupp.equivFunOnFinite.symm (u x), hmem x⟩, ?_, ?_, fun x v => hu0 x v⟩
  · rw [(K.isClosedEmbedding_realization_coe (Set.toFinite _)).isInducing.continuous_iff]
    refine continuous_pi fun v => ?_
    exact (hwc v).div (continuous_finsetSum _ fun v _ => hwc v) fun x => (hS x).ne'
  · have hSe : ∀ (c : ZMod p) x, S (Multiplicative.ofAdd c • x) = S x := fun c x => by
      simp only [S, hwe]
      exact Fintype.sum_equiv (Equiv.sigmaCongrRight fun _ => Equiv.addLeft (-c)) _ _
        (fun v => rfl)
    intro c x v
    simp only [Finsupp.coe_equivFunOnFinite_symm, u, hwe, hSe]

variable [ContinuousConstSMul (Cyc p) X]

/-- `exists_support_eq_facet` for weights: continuous equivariant nonnegative weights on the
vertices of `J`, positive somewhere and vanishing somewhere in every block, have a point whose
positive weights form the open facet `{⟨j, u⟩ | u ≠ t j}`. -/
theorem exists_weights_eq_facet (hX : TopologicalSpace.IsConnBelow (d * (p - 1) - 1) X)
    (w : X → Vert p d → ℝ) (hwc : ∀ v, Continuous fun x => w x v) (hnn : ∀ x v, 0 ≤ w x v)
    (hpos : ∀ x, ∃ v, 0 < w x v) (hblk : ∀ x j, ∃ u, w x ⟨j, u⟩ = 0)
    (hwe : ∀ (c : ZMod p) (x : X) (v : Vert p d),
      w (Multiplicative.ofAdd c • x) v = w x ⟨v.1, -c + v.2⟩)
    (t : Fin d → ZMod p) : ∃ x, ∀ v, w x v ≠ 0 ↔ v.2 ≠ t v.1 := by
  obtain ⟨F, hF, hFe, hF0⟩ := exists_map_of_weights w hwc hnn hpos hblk hwe
  obtain ⟨x, hx⟩ := exists_support_eq_facet hX F hF hFe t
  exact ⟨x, fun v => (hF0 x v).symm.trans (hx v)⟩

/-- On a `d(p − 1)`-connected `ℤ/p`-space there are no weights as in `exists_weights_eq_facet`:
they would give an equivariant map to the `(d(p − 1) − 1)`-sphere `J`. -/
theorem not_exists_weights (hX : TopologicalSpace.IsConnBelow (d * (p - 1)) X)
    (w : X → Vert p d → ℝ) (hwc : ∀ v, Continuous fun x => w x v) (hnn : ∀ x v, 0 ≤ w x v)
    (hpos : ∀ x, ∃ v, 0 < w x v) (hblk : ∀ x j, ∃ u, w x ⟨j, u⟩ = 0)
    (hwe : ∀ (c : ZMod p) (x : X) (v : Vert p d),
      w (Multiplicative.ofAdd c • x) v = w x ⟨v.1, -c + v.2⟩) : False := by
  classical
  obtain ⟨F, hF, hFe, -⟩ := exists_map_of_weights w hwc hnn hpos hblk hwe
  let K := joinSphereCx p d (d * (p - 1) - 1)
  let _ := K.realizationMulAction (Cyc p)
  have hFeq : ∀ (g : Cyc p) (x : X), F (g • x) = g • F x := by
    intro g x
    apply Subtype.ext
    rw [AbstractSimplicialComplex.realizationMulAction_smul_val K g]
    ext v
    have hv : v = g • (g⁻¹ • v) := (smul_inv_smul g v).symm
    conv_rhs => rw [hv, Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
    have := hFe (Multiplicative.toAdd g) x v
    rw [ofAdd_toAdd] at this
    rw [this]
    rfl
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hpos' : 0 < d * (p - 1) := Nat.mul_pos hd (by omega)
  have hconn : TopologicalSpace.IsConnBelow (d * (p - 1) - 1 + 1) X := by
    rwa [Nat.sub_add_cancel hpos']
  exact (AbstractSimplicialComplex.isEmpty_equivariantMap_realization K hconn
    joinSphereCx_isFreeAction dimension_joinSphereCx_le).false ⟨⟨F, hF⟩, hFeq⟩

end Weights

end TopComb.JoinSphere
