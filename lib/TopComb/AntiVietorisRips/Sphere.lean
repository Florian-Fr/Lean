module

public import TopComb.AntiVietorisRips.TwoAtoms

@[expose] public section

/-!
# Anti-Vietoris–Rips metric thickenings of round spheres at large scales

Let `Sⁿ` be the round sphere with the angular metric, of diameter `π`.

* For `r > π` the thickening `AVR^m(Sⁿ; r)` is isometric to `Sⁿ`
  (`TopComb.AntiVietorisRips.sphereIsometryEquiv`).
* For `2π/3 < r ≤ π` it is homotopy equivalent to `ℝPⁿ`
  (`TopComb.AntiVietorisRips.sphereHomotopyEquiv`), because all its laws have at most two atoms.
  The inclusions `AVR^m(Sⁿ; r) ⊆ AVR^m(Sⁿ; s)` for scales in this range are homotopy equivalences
  (`TopComb.AntiVietorisRips.sphere_inclusion_homotopyEquiv`).
* For `r = 2π/3` the laws whose support does not have three points form a space homotopy equivalent
  to `ℝPⁿ` (`TopComb.AntiVietorisRips.nonempty_homotopyEquiv_two_pi_div_three`).
* For `r ≤ 0` it is contractible (`TopComb.AntiVietorisRips.contractibleSpace_sphere`).

These are the results on spheres in the abstract of H. Adams, A. Elchesen, S. Mallick, M. Moy,
*Anti-Vietoris–Rips metric thickenings and Borsuk graphs*, arXiv:2503.08862; the second one is
Theorem 5.1, the third one is Lemma 5.5.
-/

noncomputable section

open Real TopComb.Rips TopComb.Examples

namespace TopComb.AntiVietorisRips

variable {n : ℕ} {r : ℝ}

/-- **Scales above `π`**: `AVR^m(Sⁿ; r)` is isometric to `Sⁿ` through the Dirac embedding. -/
def sphereIsometryEquiv (n : ℕ) (hr : π < r) : GeoSphere n ≃ᵢ Thickening (GeoSphere n) r :=
  Thickening.isometryEquivOfForallDistLt fun x y => (GeoSphere.dist_le_pi x y).trans_lt hr

/-- **Scale zero**: `AVR^m(Sⁿ; r)` is contractible for `r ≤ 0`. -/
theorem contractibleSpace_sphere (n : ℕ) (hr : r ≤ 0) :
    ContractibleSpace (Thickening (GeoSphere n) r) :=
  Thickening.contractibleSpace_of_nonpos hr

theorem cos_two_pi_div_three : cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]

/-- The sum of the pairwise scalar products of three unit vectors is at least `-3/2`. -/
theorem neg_three_div_two_le_sum_inner (x y z : GeoSphere n) : -(3 / 2) ≤
    inner ℝ (vec x) (vec y) + inner ℝ (vec x) (vec z) + inner ℝ (vec y) (vec z) := by
  have h : 0 ≤ ‖vec x + vec y + vec z‖ ^ 2 := by positivity
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, norm_vec, norm_vec, norm_vec] at h
  linarith

/-- Three different points of `Sⁿ` do not have pairwise distances more than `2π/3`. -/
theorem card_support_le_two (hr : 2 * π / 3 < r) (μ : Thickening (GeoSphere n) r) :
    μ.1.weights.support.card ≤ 2 := by
  by_contra! h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 h
  have key {a b : GeoSphere n} (ha : a ∈ μ.1.weights.support) (hb : b ∈ μ.1.weights.support)
      (hab : a ≠ b) : inner ℝ (vec a) (vec b) < -(1 / 2) := by
    have h1 := Thickening.dist_le_of_mem ha hb hab
    rw [← cos_two_pi_div_three]
    change inner ℝ a.toSphere.val b.toSphere.val < _
    rw [inner_eq_cos_dist]
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (GeoSphere.dist_le_pi a b)
      (hr.trans_le h1)
  linarith [neg_three_div_two_le_sum_inner x y z, key hx hy hxy, key hx hz hxz, key hy hz hyz]

/-- For `r > 2π/3` all laws of `AVR^m(Sⁿ; r)` have at most two atoms. -/
def twoAtomsHomeomorph (n : ℕ) (hr : 2 * π / 3 < r) :
    Thickening (GeoSphere n) r ≃ₜ TwoAtoms n r where
  toFun μ := ⟨μ, card_support_le_two hr μ⟩
  invFun μ := μ.1
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

theorem pos_of_two_pi_div_three_lt (hr : 2 * π / 3 < r) : 0 < r := by linarith [pi_pos]

theorem pi_div_two_le_of_lt (hr : 2 * π / 3 < r) : π / 2 ≤ r := by linarith [pi_pos]

/-- **Theorem 5.1 of arXiv:2503.08862**: `AVR^m(Sⁿ; r) ≃ ℝPⁿ` for `2π/3 < r ≤ π`. The equivalence
sends the law `(1 - s)δ_x + sδ_y` to the line of `(1 - s)x - sy`, and its inverse sends the class of
`x` to `(δ_x + δ_{-x})/2`. For `r = π` this is Lemma 5.3 there. -/
def sphereHomotopyEquiv (n : ℕ) (hr : 2 * π / 3 < r) (hr' : r ≤ π) :
    ContinuousMap.HomotopyEquiv (Thickening (GeoSphere n) r) (RP n) :=
  (twoAtomsHomeomorph n hr).toHomotopyEquiv.trans
    (TwoAtoms.homotopyEquiv (pi_div_two_le_of_lt hr) hr')

/-- The inverse homotopy equivalence sends the class of `x` to `(δ_x + δ_{-x})/2`. -/
theorem weights_sphereHomotopyEquiv_symm (hr : 2 * π / 3 < r) (hr' : r ≤ π) (x : GeoSphere n) :
    ((sphereHomotopyEquiv n hr hr').symm (TwoAtoms.proj n x)).1.weights =
      Finsupp.single x (1 / 2) + Finsupp.single (-x) (1 / 2) := by
  change (TwoAtoms.core hr' (TwoAtoms.proj n x)).1.1.weights = _
  rw [TwoAtoms.core_proj]
  change (FiniteProbability.mix TwoAtoms.half (.dirac x) (.dirac (-x))).weights = _
  rw [FiniteProbability.weights_mix, FiniteProbability.weights_dirac,
    FiniteProbability.weights_dirac, Finsupp.smul_single, Finsupp.smul_single]
  norm_num [TwoAtoms.half]

/-- The inclusion as a continuous map. -/
def inclusionMap {X : Type*} [MetricSpace X] {r s : ℝ} (h : s ≤ r) :
    C(Thickening X r, Thickening X s) :=
  ⟨Thickening.inclusion h, (Thickening.isometry_inclusion h).continuous⟩

/-- For `2π/3 < s ≤ r ≤ π` the inclusion `AVR^m(Sⁿ; r) ⊆ AVR^m(Sⁿ; s)` is a homotopy equivalence.
For `r = π` this is the first step in the proof of Theorem 5.1 of arXiv:2503.08862. -/
theorem sphere_inclusion_homotopyEquiv {s : ℝ} (hs : 2 * π / 3 < s) (hsr : s ≤ r) (hr' : r ≤ π) :
    ∃ e : ContinuousMap.HomotopyEquiv (Thickening (GeoSphere n) r) (Thickening (GeoSphere n) s),
      e.toFun = inclusionMap hsr := by
  have hr := hs.trans_le hsr
  let e := sphereHomotopyEquiv n hr hr'
  let e' := sphereHomotopyEquiv n hs (hsr.trans hr')
  -- the maps to and from projective space commute with the inclusion
  have h1 : (inclusionMap hsr).comp e.invFun = e'.invFun := by
    ext z : 1
    obtain ⟨x, rfl⟩ := TwoAtoms.isQuotientMap_proj.surjective z
    refine Subtype.ext (FiniteProbability.ext ?_)
    exact (weights_sphereHomotopyEquiv_symm hr hr' x).trans
      (weights_sphereHomotopyEquiv_symm hs (hsr.trans hr') x).symm
  have h2 : e'.toFun.comp (inclusionMap hsr) = e.toFun := by
    ext μ : 1
    obtain ⟨p, hp⟩ := TwoAtoms.surjective_ofPairs (pos_of_two_pi_div_three_lt hr) hr'
      (twoAtomsHomeomorph n hr μ)
    let p' : Pairs n s := Pairs.mk p.fst p.snd p.wt (hsr.trans p.le_dist)
    have hp' : twoAtomsHomeomorph n hs (inclusionMap hsr μ) = TwoAtoms.ofPairs p' :=
      Subtype.ext (Subtype.ext (congrArg (fun ν => ν.1.1) hp).symm)
    change TwoAtoms.line (pi_div_two_le_of_lt hs) (hsr.trans hr')
        (twoAtomsHomeomorph n hs (inclusionMap hsr μ)) =
      TwoAtoms.line (pi_div_two_le_of_lt hr) hr' (twoAtomsHomeomorph n hr μ)
    rw [hp', ← hp, TwoAtoms.line_ofPairs, TwoAtoms.line_ofPairs]
    rfl
  refine ⟨⟨inclusionMap hsr, e.invFun.comp e'.toFun, ?_, ?_⟩, rfl⟩
  · rw [ContinuousMap.comp_assoc, h2]
    exact e.left_inv
  · rw [← ContinuousMap.comp_assoc, h1]
    exact e'.left_inv

/-- For `r = 2π/3` a law of `AVR^m(Sⁿ; r)` has at most three atoms. -/
theorem card_support_le_three (hr : 2 * π / 3 ≤ r) (μ : Thickening (GeoSphere n) r) :
    μ.1.weights.support.card ≤ 3 := by
  classical
  by_contra! h
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (n := 4) h
  have key {a b : GeoSphere n} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
      inner ℝ (vec a) (vec b) ≤ -(1 / 2) := by
    rw [← cos_two_pi_div_three]
    exact (inner_le_cos_iff (by positivity) (by linarith [pi_pos])).2
      (hr.trans (Thickening.dist_le_of_mem (hT ha) (hT hb) hab))
  have h0 : 0 ≤ inner ℝ (∑ a ∈ T, vec a) (∑ b ∈ T, vec b) := real_inner_self_nonneg
  rw [sum_inner] at h0
  have h1 (a) (ha : a ∈ T) : inner ℝ (vec a) (∑ b ∈ T, vec b) ≤ -(1 / 2) := by
    rw [inner_sum, ← Finset.add_sum_erase _ _ ha, real_inner_self_eq_norm_sq, norm_vec]
    have h2 : ∑ b ∈ T.erase a, inner ℝ (vec a) (vec b) ≤ ∑ _b ∈ T.erase a, (-(1 / 2) : ℝ) :=
      Finset.sum_le_sum fun b hb =>
        key ha (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem ha, hTc] at h2
    norm_num at h2 ⊢
    linarith
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, hTc] at h2
  norm_num at h2
  linarith

/-- **Lemma 5.5 of arXiv:2503.08862**: the laws of `AVR^m(Sⁿ; 2π/3)` whose support does not have
three points form a space homotopy equivalent to `ℝPⁿ`. -/
theorem nonempty_homotopyEquiv_two_pi_div_three (n : ℕ) : Nonempty (ContinuousMap.HomotopyEquiv
    {μ : Thickening (GeoSphere n) (2 * π / 3) // μ.1.weights.support.card ≠ 3} (RP n)) := by
  have h (μ : Thickening (GeoSphere n) (2 * π / 3)) :
      μ.1.weights.support.card ≠ 3 ↔ μ.1.weights.support.card ≤ 2 := by
    have := card_support_le_three le_rfl μ
    omega
  let e : {μ : Thickening (GeoSphere n) (2 * π / 3) // μ.1.weights.support.card ≠ 3} ≃ₜ
      TwoAtoms n (2 * π / 3) := Homeomorph.subtype (Homeomorph.refl _) h
  exact ⟨e.toHomotopyEquiv.trans
    (TwoAtoms.homotopyEquiv (by linarith [pi_pos]) (by linarith [pi_pos]))⟩

end TopComb.AntiVietorisRips
