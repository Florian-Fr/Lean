import SphericalRips.RipsCircLawTri
import SphericalRips.RipsRightLevel
import SphericalRips.RipsS2TypesAttach

/-!
# The circle scales `u_p` and the conditions `C^{(p)}`

Manuscript, Section `subsec:circlelaws`. On the circle the no-small-circuit band is `(u₃, π)`
and the stationary diameters in it are the `u_p = π(1 - 1/p)` for odd `p ≥ 5` (Lemma
`lem:circle`). For odd `p` the space `C^{(p)}_N(t)` consists of the laws whose support contains
no pair-covering set of `p` points (the condition `NoPairCov p`). This module collects the
configuration facts used for Proposition `prop:circle`:

* `uP p = π - π/p` and its elementary properties; `uP 3 = ζ₁`;
* `not_stationaryDiam_gap`: no stationary diameter lies strictly between `u_q` and `u_{q+2}`;
* `noPairCov_of_lt`: below `u_p` every configuration satisfies `NoPairCov p`
  (Lemma `lem:firstoccur` on the circle);
* `not_stationaryC_right`, `not_stationaryC_left`: no stationary configuration with property
  `NoPairCov q` has diameter in `[u_q, u_{q+2})`, and none with property `NoPairCov p` has
  diameter in `(u_{p-2}, u_p]`;
* `rigidModel_poly`: at the bound `u_q` the configurations failing `NoPairCov q` are exactly the
  copies of the regular `q`-gon, which is rigid (the hypothesis of Proposition `prop:right` at a
  rigid critical bound);
* `attData_polyM`, `attCond_polyM`: the hypotheses of Lemma `lem:attach` for the regular `p`-gon
  (its reflections have determinant `-1`, so its copies form one `SO(2)`-orbit).
-/

noncomputable section

open Finset Topology Real
open scoped RealInnerProductSpace

namespace SphericalRips.CircLaw

open SphericalRips.Law SphericalRips.Attach

/-! ## The scales `u_p` -/

section Scales

/-- The circle scale `u_p = π(1 - 1/p)`, the diameter of the regular `p`-gon for odd `p`. -/
def uP (p : ℕ) : ℝ := π - π / p

theorem uP_eq_mul (p : ℕ) : π * (1 - 1 / (p : ℝ)) = uP p := by rw [uP]; ring

theorem uP_three : uP 3 = zeta 1 := by
  rw [zeta_one, uP]; push_cast; ring

theorem uP_lt_pi {p : ℕ} (hp : 0 < p) : uP p < π := by
  have : 0 < π / p := div_pos pi_pos (by exact_mod_cast hp)
  rw [uP]; linarith

theorem pi_div_two_le_uP {p : ℕ} (hp : 2 ≤ p) : π / 2 ≤ uP p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have : π / p ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hp'
  rw [uP]; linarith

theorem uP_pos {p : ℕ} (hp : 2 ≤ p) : 0 < uP p := by
  have := pi_div_two_le_uP hp; linarith [pi_pos]

theorem uP_lt_uP {p q : ℕ} (hp : 0 < p) (hpq : p < q) : uP p < uP q := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have : π / q < π / p := div_lt_div_of_pos_left pi_pos hp' hpq'
  rw [uP, uP]; linarith

theorem uP_le_uP {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : uP p ≤ uP q := by
  rcases hpq.lt_or_eq with h | rfl
  · exact (uP_lt_uP hp h).le
  · exact le_rfl

theorem uP_injective {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (h : uP p = uP q) : p = q := by
  rcases lt_trichotomy p q with hpq | hpq | hpq
  · exact absurd h (uP_lt_uP hp hpq).ne
  · exact hpq
  · exact absurd h (uP_lt_uP hq hpq).ne'

theorem neg_cos_uP (p : ℕ) : -cos (uP p) = cos (π / p) := by
  rw [uP, cos_pi_sub, neg_neg]

theorem bandParam_le {b : ℝ} (hb1 : π / 2 ≤ b) (hbπ : b < π) : BandParam 2 (-cos b) :=
  bandParam_s1 hb1 hbπ

theorem bandParam_uP {p : ℕ} (hp : 2 ≤ p) : BandParam 2 (-cos (uP p)) :=
  bandParam_s1 (pi_div_two_le_uP hp) (uP_lt_pi (by omega))

theorem zeta_zero : zeta 0 = π := by
  rw [zeta]; norm_num

end Scales

/-! ## Stationary diameters on the circle -/

section Stationary

/-- **No stationary diameter of the circle lies strictly between `u_q` and `u_{q+2}`** for odd
`q` (Lemma `lem:circle`). -/
theorem not_stationaryDiam_gap {q : ℕ} (hq : Odd q) {D : ℝ} (h1 : uP q < D)
    (h2 : D < uP (q + 2)) : ¬ StationaryDiam 1 D := by
  rw [stationaryDiam_one_iff]
  rintro ⟨p, hp, hp3, rfl⟩
  rw [uP_eq_mul] at h1 h2
  have hq0 : 0 < q := hq.pos
  have hpq : q < p := by
    by_contra h; push Not at h
    exact absurd (uP_le_uP (by omega) h) (not_le.2 h1)
  have hpq2 : p < q + 2 := by
    by_contra h; push Not at h
    exact absurd (uP_le_uP (by omega) h) (not_le.2 h2)
  have : p = q + 1 := by omega
  subst this
  exact (Nat.not_odd_iff_even.2 (hq.add_one)) hp

/-- **Below `u_p` every configuration has property `NoPairCov p`** (Lemma `lem:firstoccur` on
the circle): a pair-covering set of `p` points has diameter at least `u_p`. -/
theorem noPairCov_of_lt {N p : ℕ} (hp3 : 3 ≤ p) {b : ℝ} (hb0 : 0 ≤ b) (hbp : b < uP p)
    {x : Fin N → Eu 2} (hx : x ∈ bandTup 2 (Fin N) (-cos b)) : NoPairCov p (univ.image x) := by
  intro T hT hcard hpc
  have hbπ : b ≤ π := (hbp.trans (uP_lt_pi (by omega))).le
  have hunit : ∀ v ∈ T, ‖v‖ = 1 := fun v hv => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hT hv); exact hx.1 i
  have hb : ∀ v ∈ T, ∀ u ∈ T, v ≠ u → cos b ≤ ⟪v, u⟫ := fun v hv u hu hvu => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hT hv)
    obtain ⟨j, -, rfl⟩ := mem_image.1 (hT hu)
    have := hx.2 i j fun e => hvu (by rw [e])
    linarith
  have := (firstoccur_circle hp3 hcard hunit hpc hb0 hbπ hb).1
  rw [uP] at hbp; linarith

/-- The points of a regular `p`-gon rotated by `g` form a pair-covering set of `p` points. -/
theorem pairCovering_rot_poly {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) (g : OrthEu 2) :
    PairCovering (univ.image fun i => g (poly p i)) ∧
      (univ.image fun i => g (poly p i)).card = p := by
  have himg : (univ.image fun i => g (poly p i)) = (univ.image (poly p)).image g := by
    rw [image_image]; rfl
  refine ⟨himg ▸ pairCovering_image g (pairCovering_poly hp hp3), ?_⟩
  have hinj : Function.Injective fun i => g (poly p i) :=
    g.injective.comp (poly_injective (by omega))
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- **The regular `p`-gon is the only stressed support at `u_p`**, so no stationary configuration
with property `NoPairCov p` has diameter `u_p`. -/
theorem not_stationaryC_at {p N : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) :
    ¬ StationaryC 1 N (NoPairCov p) (uP p) := by
  rintro ⟨hD0, hDπ, x, ⟨-, hC⟩, hx, hb, w, hw, hw0⟩
  obtain ⟨p', -, hp3', hD, g, -, hrange⟩ := stressedSupport_circle x hx hD0 hDπ hb hw hw0
  rw [uP_eq_mul] at hD
  have hpp : p' = p := (uP_injective (by omega) (by omega) hD).symm
  subst hpp
  have hS : stressedSupport x w = univ.image fun i => g (poly p' i) := by
    apply coe_injective
    rw [hrange, coe_image, coe_univ, Set.image_univ]
  obtain ⟨hpc, hcard⟩ := pairCovering_rot_poly hp hp3 g
  exact hC _ (stressedSupport_subset_image x w) (hS ▸ hcard) (hS ▸ hpc)

/-- **Right of `u_q`**: no stationary configuration with property `NoPairCov q` has diameter in
`[u_q, u_{q+2})`. -/
theorem not_stationaryC_right {q N : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {D : ℝ} (h1 : uP q ≤ D)
    (h2 : D < uP (q + 2)) : ¬ StationaryC 1 N (NoPairCov q) D := by
  rcases h1.lt_or_eq with h1 | rfl
  · exact fun h => not_stationaryDiam_gap hq h1 h2 h.stationaryDiam
  · exact not_stationaryC_at hq hq3

/-- **Left of `u_p`**: no stationary configuration with property `NoPairCov p` has diameter in
`(u_{p-2}, u_p]`. -/
theorem not_stationaryC_left {p N : ℕ} (hp : Odd p) (hp5 : 5 ≤ p) {D : ℝ} (h1 : uP (p - 2) < D)
    (h2 : D ≤ uP p) : ¬ StationaryC 1 N (NoPairCov p) D := by
  rcases h2.lt_or_eq with h2 | rfl
  · have hq : Odd (p - 2) := by
      obtain ⟨k, rfl⟩ := hp; exact ⟨k - 1, by omega⟩
    have h2' : D < uP (p - 2 + 2) := by rwa [Nat.sub_add_cancel (by omega)]
    exact fun h => not_stationaryDiam_gap hq h1 h2' h.stationaryDiam
  · exact not_stationaryC_at hp (by omega)

end Stationary

/-! ## The regular polygon as a rigid model -/

section Model

theorem spans_poly {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) : Spans (poly q) := by
  have : NeZero q := ⟨by omega⟩
  intro u hu
  have hspan : Submodule.span ℝ (Set.range (poly q)) = ⊤ := by
    rw [← range_polyM]; exact span_polyM hq hq3
  have hle : (⊤ : Submodule ℝ (Eu 2)) ≤ LinearMap.ker (innerₛₗ ℝ u) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change ⟪u, poly q k⟫ = 0
    rw [real_inner_comm]; exact hu k
  have := hle (Submodule.mem_top (x := u))
  simpa using this

/-- Inner products of distinct points of a band tuple, as points. -/
theorem inner_ge_of_mem_bandTup {N : ℕ} {α : ℝ} {x : Fin N → Eu 2}
    (hx : x ∈ bandTup 2 (Fin N) α) (hα : -α ≤ 1) (i j : Fin N) : -α ≤ ⟪x i, x j⟫ := by
  by_cases hij : i = j
  · subst hij
    rw [real_inner_self_eq_norm_sq, hx.1 i]; linarith
  · exact hx.2 i j hij

/-- The copy of a regular polygon found in a configuration contains all its points. -/
theorem exists_copy_of_not_noPairCov {N q : ℕ} (hq3 : 3 ≤ q) {x : Fin N → Eu 2}
    (hx : x ∈ bandTup 2 (Fin N) (-cos (uP q))) (hC : ¬ NoPairCov q (univ.image x)) :
    Odd q ∧ ∃ g : OrthEu 2, (∀ k, g (poly q k) ∈ Set.range x) ∧
      ∀ i, ∃ k, x i = g (poly q k) := by
  simp only [NoPairCov, not_forall, not_not] at hC
  obtain ⟨T, hT, hcard, hpc⟩ := hC
  have hq0 : 0 < q := by omega
  have hunit : ∀ v ∈ T, ‖v‖ = 1 := fun v hv => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hT hv); exact hx.1 i
  have hb : ∀ v ∈ T, ∀ u ∈ T, v ≠ u → cos (uP q) ≤ ⟪v, u⟫ := fun v hv u hu hvu => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hT hv)
    obtain ⟨j, -, rfl⟩ := mem_image.1 (hT hu)
    have := hx.2 i j fun e => hvu (by rw [e])
    linarith
  obtain ⟨hodd, g, hg⟩ := (firstoccur_circle hq3 hcard hunit hpc (uP_pos (by omega)).le
    (uP_lt_pi hq0).le hb).2 rfl
  have hmem : ∀ k, g (poly q k) ∈ T := fun k => by
    have : g (poly q k) ∈ (T : Set (Eu 2)) := by rw [hg]; exact ⟨k, rfl⟩
    exact this
  refine ⟨hodd, g, fun k => ?_, fun i => ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_image.1 (hT (hmem k)); exact ⟨i, hi⟩
  · obtain ⟨k, hk⟩ := poly_rigid hodd (by omega) (g.symm (x i))
      (by rw [LinearIsometryEquiv.norm_map]; exact hx.1 i) fun k => by
        rw [← LinearIsometryEquiv.inner_map_map g, LinearIsometryEquiv.apply_symm_apply]
        obtain ⟨j, -, hj⟩ := mem_image.1 (hT (hmem k))
        rw [← hj, ← neg_cos_uP]
        exact inner_ge_of_mem_bandTup hx (by linarith [cos_le_one (uP q)]) i j
    exact ⟨k, by rw [← hk, LinearIsometryEquiv.apply_symm_apply]⟩

/-- **The regular `q`-gon is a rigid model at `u_q`** (hypothesis of Proposition `prop:right`):
its copies fail `NoPairCov q`, and every configuration at the bound `u_q` failing `NoPairCov q`
is a copy of it (Lemma `lem:firstoccur` and the rigidity of Lemma `lem:circle`). -/
theorem rigidModel_poly {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    RigidModel 2 q (-cos (uP q)) (NoPairCov q) (poly q) where
  spans := spans_poly hq hq3
  unit a := norm_polyZ q _
  bound a b := by
    rw [neg_neg, ← neg_neg (cos (uP q)), neg_cos_uP]
    by_cases hab : a = b
    · subst hab
      rw [real_inner_self_eq_norm_sq, show ‖poly q a‖ = 1 from norm_polyZ q _]
      linarith [neg_one_le_cos (π / q), cos_le_one (π / q)]
    · exact poly_pairBound hq a b hab
  model := by
    intro N y ⟨L, c, hc, hy⟩ hC
    have himg : univ.image y = univ.image fun i => L (poly q i) := by
      ext v; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨c i, (hy i).symm⟩
      · rintro ⟨k, rfl⟩; obtain ⟨i, rfl⟩ := hc k; exact ⟨i, hy i⟩
    obtain ⟨hpc, hcard⟩ := pairCovering_rot_poly hq hq3 L
    exact hC _ subset_rfl (himg ▸ hcard) (himg ▸ hpc)
  classify := by
    intro N y hy _ hC
    obtain ⟨-, g, hmem, hk⟩ := exists_copy_of_not_noPairCov hq3 hy hC
    choose c hc using hk
    refine ⟨g, c, fun k => ?_, hc⟩
    obtain ⟨i, hi⟩ := hmem k
    exact ⟨i, poly_injective (by omega) (g.injective (by rw [← hc i, hi]))⟩

end Model

/-! ## The hypotheses of the attaching lemma for the regular polygon -/

section Attach

variable {p : ℕ} [NeZero p]

theorem hasIntPt_polyM (hp : Odd p) (hp3 : 3 ≤ p) : HasIntPt (polyM p) := by
  obtain ⟨-, -, q, hq, -⟩ := isPosBasis_polyM_triple hp hp3 (0 : ZMod p) (k := 1) le_rfl
    (by omega)
  obtain ⟨w, hw, hpos⟩ := exists_isBal_pos (noSmall_polyM hp hp3) (isBal_mono hq (subset_univ _))
  exact ⟨w, hw, fun e => hpos e (mem_univ e)⟩

/-- **The regular `p`-gon as attaching data** at the bound `u_p` (Lemma `lem:attach`). -/
theorem attData_polyM (hp : Odd p) (hp3 : 3 ≤ p) : AttData 2 (-cos (uP p)) (polyM p) where
  inj := polyM_injective
  unit := polyM_unit
  pair := by rw [neg_cos_uP]; exact polyM_pairBound hp
  nonneg := by
    rw [neg_cos_uP]
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    have : π / p ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hp'
    have h0 : 0 ≤ π / p := by positivity
    exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) this
  intPt := hasIntPt_polyM hp hp3

/-- **The condition `NoPairCov p` fails exactly on the copies of the regular `p`-gon** at the
bound `u_p`, and these form one `SO(2)`-orbit since the polygon has a reflection symmetry
(Lemma `lem:attach`; Lemma `lem:firstoccur` on the circle). -/
theorem attCond_polyM (hp : Odd p) (hp3 : 3 ≤ p) :
    AttCond (NoPairCov p) (polyM p) (-cos (uP p)) where
  rigid := by
    intro y hy hc
    obtain ⟨k, hk⟩ := poly_rigid hp (by omega) y hy fun k => by
      obtain ⟨a, ha⟩ : poly p k ∈ Set.range (polyM p) := by rw [range_polyM]; exact ⟨k, rfl⟩
      have := hc a
      rw [neg_neg, ← neg_neg (cos (uP p)), neg_cos_uP, ha] at this
      exact this
    obtain ⟨a, ha⟩ : poly p k ∈ Set.range (polyM p) := by rw [range_polyM]; exact ⟨k, rfl⟩
    exact ⟨a, by rw [hk, ha]⟩
  fail := by
    intro N x hx _
    constructor
    · intro hC
      obtain ⟨-, g, hmem, -⟩ := exists_copy_of_not_noPairCov hp3 hx hC
      obtain ⟨s, hs, hdet⟩ := exists_polySymm_det_neg hp hp3
      rw [symmGroup_poly_eq] at hs
      obtain ⟨g', hg'⟩ := exists_rot_copy hs hdet g
      refine ⟨g', fun e => ?_⟩
      have h1 : rot 2 g' (polyM p e) ∈ Set.range fun i => g (polyM p i) := by
        rw [← hg']; exact ⟨e, rfl⟩
      obtain ⟨a, ha⟩ := h1
      obtain ⟨k, hk⟩ : polyM p a ∈ Set.range (poly p) := by rw [← range_polyM]; exact ⟨a, rfl⟩
      rw [← ha]; simp only at hk ⊢; rw [← hk]; exact hmem k
    · rintro ⟨g, hg⟩ hC
      have himg : (univ.image fun e => rot 2 g (polyM p e)) =
          (univ.image fun i => rot 2 g (poly p i)) := by
        have e1 : (univ.image fun e => rot 2 g (polyM p e)) =
            (univ.image (polyM p)).image (rot 2 g) := by rw [image_image]; rfl
        have e2 : (univ.image fun i => rot 2 g (poly p i)) =
            (univ.image (poly p)).image (rot 2 g) := by rw [image_image]; rfl
        rw [e1, e2, image_polyM_eq]
      obtain ⟨hpc, hcard⟩ := pairCovering_rot_poly hp hp3 (rot 2 g)
      refine hC _ (fun v hv => ?_) (himg ▸ hcard) (himg ▸ hpc)
      obtain ⟨e, -, rfl⟩ := mem_image.1 hv
      obtain ⟨i, hi⟩ := hg e
      exact mem_image.2 ⟨i, mem_univ _, hi⟩

end Attach

end SphericalRips.CircLaw
