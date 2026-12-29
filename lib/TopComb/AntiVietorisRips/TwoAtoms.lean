module

public import TopComb.AntiVietorisRips.BorsukGraph
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

/-!
# Laws with at most two atoms on the round sphere

Let `π/2 ≤ r ≤ π`. The space `TwoAtoms n r` of the laws in `AVR^m(Sⁿ; r)` with at most two atoms is
homotopy equivalent to the real projective space `ℝPⁿ`
(`TopComb.AntiVietorisRips.TwoAtoms.homotopyEquiv`).

A law with at most two atoms is `(1 - s)δ_x + sδ_y` with `d(x, y) ≥ r`. The vector
`w = (1 - s)x - sy` is not zero, and up to the sign it depends only on the law. This gives the
continuous map `TwoAtoms.line` to `ℝPⁿ`. The map `TwoAtoms.core` sends the class of `x` to
`(δ_x + δ_{-x})/2`. A homotopy from the identity to `core ∘ line` has two parts: first `x` and `y`
move on the great circle through them to `w/‖w‖` and `-w/‖w‖`, and `s` is constant; then the weights
`1 - s` and `s` move to `1/2`. On the first part the angle between the two atoms does not decrease.
The first part is a form of the homotopy in the proof of Theorem 5.1 of arXiv:2503.08862, the second
part is the homotopy in the proof of Lemma 5.3 there.

All maps are defined on the compact space `Pairs n r` of the triples `(x, y, s)`, of which
`TwoAtoms n r` is a quotient space.

## References

* H. Adams, A. Elchesen, S. Mallick, M. Moy, *Anti-Vietoris–Rips metric thickenings and Borsuk
  graphs*, arXiv:2503.08862, Section 5.1.
-/

noncomputable section

open Real Finsupp TopComb.Rips TopComb.Examples
open scoped unitInterval

namespace TopComb.AntiVietorisRips

variable {n : ℕ} {r : ℝ}

/-! ### Vectors on a great circle -/

/-- The unit vector of a point of the round sphere. -/
def vec (x : GeoSphere n) : EuclideanSpace ℝ (Fin (n + 1)) := x.toSphere.val

@[simp] theorem norm_vec (x : GeoSphere n) : ‖vec x‖ = 1 := Rips.unit _

theorem vec_injective : Function.Injective (vec (n := n)) := Subtype.val_injective

@[simp] theorem vec_neg (x : GeoSphere n) : vec (-x) = -vec x := rfl

theorem continuous_vec : Continuous (vec (n := n)) :=
  continuous_subtype_val.comp (GeoSphere.homeomorph n).continuous

/-- Radial projection to the round sphere. -/
def radial (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : v ≠ 0) : GeoSphere n :=
  GeoSphere.ofSphere ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

@[simp] theorem vec_radial (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : v ≠ 0) :
    vec (radial v hv) = ‖v‖⁻¹ • v := rfl

theorem radial_vec (x : GeoSphere n) (h : vec x ≠ 0) : radial (vec x) h = x :=
  vec_injective (by simp)

theorem radial_neg (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : -v ≠ 0) (hv' : v ≠ 0) :
    radial (-v) hv = -radial v hv' := vec_injective (by simp)

theorem radial_congr {v w : EuclideanSpace ℝ (Fin (n + 1))} (h : v = w) (hv : v ≠ 0) :
    radial v hv = radial w (h ▸ hv) := by subst h; rfl

theorem continuous_radial {Z : Type*} [TopologicalSpace Z] {f : Z → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : Continuous f) (h : ∀ z, f z ≠ 0) : Continuous fun z => radial (f z) (h z) := by
  refine (GeoSphere.homeomorph n).symm.continuous.comp (Continuous.subtype_mk ?_ _)
  exact (hf.norm.inv₀ fun z => norm_ne_zero_iff.mpr (h z)).smul hf

theorem inner_vec_nonpos {x y : GeoSphere n} (h : π / 2 ≤ dist x y) :
    inner ℝ (vec x) (vec y) ≤ 0 := by
  have := (inner_le_cos_iff (by positivity) (by linarith [pi_pos])).2 h
  rwa [cos_pi_div_two] at this

theorem inner_comb (x y : GeoSphere n) (a b c e : ℝ) :
    inner ℝ (a • vec x - b • vec y) (c • vec x - e • vec y) =
      a * c + b * e - (a * e + b * c) * inner ℝ (vec x) (vec y) := by
  have hx : inner ℝ (vec x) (vec x) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq]; simp
  have hy : inner ℝ (vec y) (vec y) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq]; simp
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hx, hy,
    real_inner_comm (vec x) (vec y)]
  ring

/-- A combination `ax - by` with `a, b ≥ 0`, `a + b = 1` of unit vectors with `⟨x, y⟩ ≤ 0` is not
zero. -/
theorem comb_ne_zero {x y : GeoSphere n} (h : π / 2 ≤ dist x y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a • vec x - b • vec y ≠ 0 := by
  intro h0
  have h1 : inner ℝ (a • vec x - b • vec y) (a • vec x - b • vec y) = 0 := by
    rw [h0, inner_zero_left]
  rw [inner_comb] at h1
  have h2 := mul_nonneg (mul_nonneg ha hb) (neg_nonneg.2 (inner_vec_nonpos h))
  have h3 : a * a + b * b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  nlinarith [mul_self_nonneg (a - b), congrArg (fun t => t * t) hab]

/-- **The angle estimate.** If `d(x, y) ≥ π/2`, then the radial projections of `ax - by` and
`-(cx - ey)` with nonnegative coefficients are at distance at least `d(x, y)`. -/
theorem dist_le_dist_radial {x y : GeoSphere n} (h : π / 2 ≤ dist x y) {a b c e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hab : a + b = 1) (hce : c + e = 1)
    (h1 : a • vec x - b • vec y ≠ 0) (h2 : -(c • vec x - e • vec y) ≠ 0) :
    dist x y ≤ dist (radial _ h1) (radial _ h2) := by
  rw [← inner_le_cos_iff dist_nonneg (GeoSphere.dist_le_pi x y), ← inner_eq_cos_dist]
  change inner ℝ (vec (radial _ h1)) (vec (radial _ h2)) ≤ inner ℝ (vec x) (vec y)
  set d : ℝ := inner ℝ (vec x) (vec y) with hd
  have hd0 : d ≤ 0 := inner_vec_nonpos h
  have hd1 : -1 ≤ d := by
    have := abs_real_inner_le_norm (vec x) (vec y)
    rw [norm_vec, norm_vec, mul_one] at this
    exact (abs_le.1 this).1
  have hn1 : ‖a • vec x - b • vec y‖ ≤ 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_vec, norm_vec, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    linarith
  have hn2 : ‖-(c • vec x - e • vec y)‖ ≤ 1 := by
    rw [norm_neg]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_vec, norm_vec, Real.norm_of_nonneg hc, Real.norm_of_nonneg he]
    linarith
  have hin : inner ℝ (a • vec x - b • vec y) (-(c • vec x - e • vec y)) ≤ d := by
    rw [inner_neg_right, inner_comb, ← hd]
    have h3 : 0 ≤ (a * c + b * e) * (1 + d) :=
      mul_nonneg (add_nonneg (mul_nonneg ha hc) (mul_nonneg hb he)) (by linarith)
    have h4 : d * ((a + b) * (c + e)) = d := by rw [hab, hce]; ring
    nlinarith
  have hp1 := norm_pos_iff.2 h1
  have hp2 := norm_pos_iff.2 h2
  rw [vec_radial, vec_radial, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← mul_inv, inv_mul_le_iff₀ (mul_pos hp1 hp2)]
  refine hin.trans ?_
  have : ‖a • vec x - b • vec y‖ * ‖-(c • vec x - e • vec y)‖ ≤ 1 :=
    by
    nlinarith
  nlinarith

/-! ### The space of pairs with weights -/

/-- The triples `(x, y, s)` of two points of `Sⁿ` at distance at least `r` and `s ∈ [0, 1]`. -/
def Pairs (n : ℕ) (r : ℝ) : Type := {p : GeoSphere n × GeoSphere n × I // r ≤ dist p.1 p.2.1}

namespace Pairs

instance : TopologicalSpace (Pairs n r) := inferInstanceAs (TopologicalSpace (Subtype _))

instance : CompactSpace (Pairs n r) := by
  have h : Continuous fun p : GeoSphere n × GeoSphere n × I => dist p.1 p.2.1 := by fun_prop
  exact isCompact_iff_compactSpace.mp (isClosed_le continuous_const h).isCompact

/-- The first point. -/
def fst (p : Pairs n r) : GeoSphere n := p.1.1
/-- The second point. -/
def snd (p : Pairs n r) : GeoSphere n := p.1.2.1
/-- The weight of the second point. -/
def wt (p : Pairs n r) : I := p.1.2.2

@[ext] theorem ext {p q : Pairs n r} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd)
    (h3 : p.wt = q.wt) : p = q :=
  Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))

theorem le_dist (p : Pairs n r) : r ≤ dist p.fst p.snd := p.2

theorem continuous_fst : Continuous (fst : Pairs n r → _) :=
  _root_.continuous_fst.comp continuous_subtype_val
theorem continuous_snd : Continuous (snd : Pairs n r → _) :=
  (_root_.continuous_fst.comp _root_.continuous_snd).comp continuous_subtype_val
theorem continuous_wt : Continuous (wt : Pairs n r → _) :=
  (_root_.continuous_snd.comp _root_.continuous_snd).comp continuous_subtype_val

/-- A triple from its entries. -/
def mk (x y : GeoSphere n) (s : I) (h : r ≤ dist x y) : Pairs n r := ⟨(x, y, s), h⟩

@[simp] theorem fst_mk (x y : GeoSphere n) (s : I) (h : r ≤ dist x y) : (mk x y s h).fst = x := rfl
@[simp] theorem snd_mk (x y : GeoSphere n) (s : I) (h : r ≤ dist x y) : (mk x y s h).snd = y := rfl
@[simp] theorem wt_mk (x y : GeoSphere n) (s : I) (h : r ≤ dist x y) : (mk x y s h).wt = s := rfl

theorem continuous_mk {Z : Type*} [TopologicalSpace Z] {f g : Z → GeoSphere n} {s : Z → I}
    (hf : Continuous f) (hg : Continuous g) (hs : Continuous s) (h : ∀ z, r ≤ dist (f z) (g z)) :
    Continuous fun z => mk (f z) (g z) (s z) (h z) :=
  (hf.prodMk (hg.prodMk hs)).subtype_mk _

/-- The exchange of the two points. -/
def swap (p : Pairs n r) : Pairs n r :=
  mk p.snd p.fst (σ p.wt) (by rw [dist_comm]; exact p.le_dist)

@[simp] theorem fst_swap (p : Pairs n r) : p.swap.fst = p.snd := rfl
@[simp] theorem snd_swap (p : Pairs n r) : p.swap.snd = p.fst := rfl
@[simp] theorem wt_swap (p : Pairs n r) : p.swap.wt = σ p.wt := rfl

/-- The law `(1 - s)δ_x + sδ_y`. -/
def law (p : Pairs n r) : FiniteProbability (GeoSphere n) :=
  .mix p.wt (.dirac p.fst) (.dirac p.snd)

open scoped Classical in
theorem weights_law (p : Pairs n r) (z : GeoSphere n) : p.law.weights z =
    (1 - (p.wt : ℝ)) * (if p.fst = z then 1 else 0) + p.wt * (if p.snd = z then 1 else 0) := by
  by_cases h1 : p.fst = z <;> by_cases h2 : p.snd = z <;> simp [law, h1, h2]

@[simp] theorem law_swap (p : Pairs n r) : p.swap.law = p.law := by
  apply FiniteProbability.ext
  ext z
  rw [weights_law, weights_law, wt_swap, unitInterval.coe_symm_eq]
  by_cases h1 : p.fst = z <;> by_cases h2 : p.snd = z <;> simp [h1, h2]

theorem law_of_wt_eq_zero {p : Pairs n r} (h : p.wt = 0) : p.law = .dirac p.fst := by
  rw [law, h, FiniteProbability.mix_zero]

theorem support_law_subset [DecidableEq (GeoSphere n)] (p : Pairs n r) :
    p.law.weights.support ⊆ {p.fst, p.snd} := by
  intro z hz
  rw [Finsupp.mem_support_iff, weights_law] at hz
  by_contra h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  rw [ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)] at hz
  simp at hz

theorem fst_ne_snd (hr : 0 < r) (p : Pairs n r) : p.fst ≠ p.snd := fun h => by
  have := p.le_dist
  rw [h, dist_self] at this
  exact this.not_gt hr

theorem weights_law_fst (hr : 0 < r) (p : Pairs n r) : p.law.weights p.fst = 1 - p.wt := by
  classical
  rw [weights_law, ite_eq_left rfl, ite_eq_right (p.fst_ne_snd hr).symm]
  ring

theorem weights_law_snd (hr : 0 < r) (p : Pairs n r) : p.law.weights p.snd = p.wt := by
  classical
  rw [weights_law, ite_eq_left rfl, ite_eq_right (p.fst_ne_snd hr)]
  ring

theorem weights_law_of_ne (p : Pairs n r) {z : GeoSphere n} (h1 : p.fst ≠ z) (h2 : p.snd ≠ z) :
    p.law.weights z = 0 := by
  classical
  rw [weights_law, ite_eq_right h1, ite_eq_right h2]
  ring

/-- **The identifications in the space of laws**: a function on the triples that is invariant under
the exchange of the points, and does not depend on `y` for `s = 0`, depends only on the law. -/
theorem eq_of_law_eq (hr : 0 < r) {T : Type*} {F : Pairs n r → T} (hs : ∀ p, F p.swap = F p)
    (h0 : ∀ p q : Pairs n r, p.wt = 0 → q.wt = 0 → p.fst = q.fst → F p = F q) {p q : Pairs n r}
    (h : p.law = q.law) : F p = F q := by
  have hw (z) : p.law.weights z = q.law.weights z := by rw [h]
  -- laws with one atom
  have key0 (p q : Pairs n r) (h : p.law = q.law) (hp : p.wt = 0) : F p = F q := by
    have h1 : q.law.weights p.fst = 1 := by rw [← h, law_of_wt_eq_zero hp]; simp
    rw [weights_law] at h1
    have hq0 := q.wt.2.1
    have hq1 := q.wt.2.2
    have hne := q.fst_ne_snd hr
    by_cases hx : q.fst = p.fst
    · rw [ite_eq_left hx, ite_eq_right (fun hy => hne (hx.trans hy.symm))] at h1
      exact h0 p q hp (Subtype.ext (by simpa using h1)) hx.symm
    · rw [ite_eq_right hx] at h1
      by_cases hy : q.snd = p.fst
      · rw [ite_eq_left hy] at h1
        rw [← hs q]
        refine h0 p q.swap hp (Subtype.ext ?_) hy.symm
        rw [wt_swap, unitInterval.coe_symm_eq]
        simp only [mul_zero, mul_one, zero_add] at h1
        rw [h1]; simp
      · rw [ite_eq_right hy] at h1
        simp at h1
  by_cases hp0 : p.wt = 0
  · exact key0 p q h hp0
  by_cases hp1 : p.wt = 1
  · rw [← hs p]
    exact key0 p.swap q (by rw [law_swap, h]) (by rw [wt_swap, hp1, unitInterval.symm_one])
  have hne := p.fst_ne_snd hr
  have hs0 : 0 < (p.wt : ℝ) := lt_of_le_of_ne p.wt.2.1 fun h => hp0 (Subtype.ext h.symm)
  have hs1 : (p.wt : ℝ) < 1 := lt_of_le_of_ne p.wt.2.2 fun h => hp1 (Subtype.ext h)
  -- laws with two atoms and the same first point
  have key1 (q : Pairs n r) (h : p.law = q.law) (hx : q.fst = p.fst) : p = q := by
    have hqne := q.fst_ne_snd hr
    have h1 : p.law.weights p.fst = q.law.weights p.fst := by rw [h]
    have h2 : p.law.weights p.snd = q.law.weights p.snd := by rw [h]
    rw [weights_law, weights_law, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left hx,
      ite_eq_right (fun hy => hqne (hx.trans hy.symm))] at h1
    rw [weights_law, weights_law, ite_eq_right hne, ite_eq_left rfl, ite_eq_right (hx ▸ hne)] at h2
    have hy : q.snd = p.snd := by
      by_contra hy
      rw [ite_eq_right hy] at h2
      simp at h2
      exact hp0 h2
    exact ext hx.symm hy.symm (Subtype.ext (by linarith))
  by_cases hx : q.fst = p.fst
  · rw [key1 q h hx]
  · by_cases hy : q.snd = p.fst
    · rw [key1 q.swap (by rw [law_swap, h]) hy, hs]
    · have h1 := hw p.fst
      rw [weights_law, weights_law, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_right hx,
        ite_eq_right hy] at h1
      linarith

end Pairs

/-! ### The space of laws with at most two atoms -/

/-- The laws of `AVR^m(Sⁿ; r)` with at most two atoms. -/
abbrev TwoAtoms (n : ℕ) (r : ℝ) : Type :=
  {μ : Thickening (GeoSphere n) r // μ.1.weights.support.card ≤ 2}

namespace TwoAtoms

theorem law_mem_complex (p : Pairs n r) : p.law.weights.support ∈ complex (GeoSphere n) r := by
  classical
  refine ⟨p.law.support_nonempty, fun x hx y hy hxy => ?_⟩
  have hx := p.support_law_subset hx
  have hy := p.support_law_subset hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact p.le_dist
  · rw [dist_comm]; exact p.le_dist
  · exact (hxy rfl).elim

/-- The law `(1 - s)δ_x + sδ_y` as a point of the thickening. -/
def ofPairs (p : Pairs n r) : TwoAtoms n r :=
  ⟨⟨p.law, law_mem_complex p⟩, by
    classical exact (Finset.card_le_card p.support_law_subset).trans Finset.card_le_two⟩

theorem ofPairs_eq_iff {p q : Pairs n r} : ofPairs p = ofPairs q ↔ p.law = q.law := by
  simp [ofPairs, Subtype.ext_iff]

theorem continuous_ofPairs : Continuous (ofPairs : Pairs n r → TwoAtoms n r) := by
  have h1 : Continuous fun p : Pairs n r => FiniteProbability.dirac p.fst :=
    FiniteProbability.isometry_dirac.continuous.comp Pairs.continuous_fst
  have h2 : Continuous fun p : Pairs n r => FiniteProbability.dirac p.snd :=
    FiniteProbability.isometry_dirac.continuous.comp Pairs.continuous_snd
  have h3 : Continuous fun p : Pairs n r => (p.wt, FiniteProbability.dirac p.fst,
      FiniteProbability.dirac p.snd) := Pairs.continuous_wt.prodMk (h1.prodMk h2)
  have h : Continuous (Pairs.law : Pairs n r → FiniteProbability (GeoSphere n)) :=
    (FiniteProbability.continuous_mix.comp h3).congr fun p => rfl
  exact (h.subtype_mk law_mem_complex).subtype_mk _

theorem surjective_ofPairs (hr0 : 0 < r) (hr : r ≤ π) :
    Function.Surjective (ofPairs : Pairs n r → TwoAtoms n r) := by
  classical
  intro μ
  obtain ⟨x, hx⟩ := μ.1.1.support_nonempty
  have htot : ∑ z ∈ μ.1.1.weights.support, μ.1.1.weights z = 1 := μ.1.1.total
  by_cases hy : ∃ y ∈ μ.1.1.weights.support, x ≠ y
  · obtain ⟨y, hy, hxy⟩ := hy
    have hsupp : μ.1.1.weights.support = {x, y} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · simp [Finset.insert_subset_iff, hx, hy]
      · rw [Finset.card_pair hxy]; exact μ.2
    rw [hsupp, Finset.sum_pair hxy] at htot
    set p : Pairs n r := Pairs.mk x y ⟨μ.1.1.weights y, μ.1.1.nonneg y, μ.1.1.weights_le_one y⟩
      (Thickening.dist_le_of_mem hx hy hxy) with hp
    refine ⟨p, Subtype.ext (Subtype.ext (FiniteProbability.ext (Finsupp.ext fun z => ?_)))⟩
    change p.law.weights z = _
    by_cases hzx : x = z
    · subst hzx
      refine (p.weights_law_fst hr0).trans ?_
      change 1 - μ.1.1.weights y = _
      linarith
    · by_cases hzy : y = z
      · subst hzy
        exact p.weights_law_snd hr0
      · rw [p.weights_law_of_ne hzx hzy, eq_comm, ← Finsupp.notMem_support_iff, hsupp]
        simp [Ne.symm hzx, Ne.symm hzy]
  · push Not at hy
    have hsupp : μ.1.1.weights.support = {x} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y h => (hy y h).symm⟩
    rw [hsupp, Finset.sum_singleton] at htot
    refine ⟨Pairs.mk x (-x) 0 (by rw [GeoSphere.dist_self_neg]; exact hr),
      Subtype.ext (Subtype.ext (FiniteProbability.ext (Finsupp.ext fun z => ?_)))⟩
    change (Pairs.law _).weights z = _
    rw [Pairs.law_of_wt_eq_zero rfl, FiniteProbability.weights_dirac, Pairs.fst_mk,
      Finsupp.single_apply]
    split_ifs with h
    · rw [← h, htot]
    · rw [eq_comm, ← Finsupp.notMem_support_iff, hsupp]
      simp [Ne.symm h]

theorem compactSpace (hr0 : 0 < r) (hr : r ≤ π) : CompactSpace (TwoAtoms n r) :=
  (surjective_ofPairs hr0 hr).compactSpace continuous_ofPairs

/-- The space of laws with at most two atoms is a quotient space of the space of triples. -/
theorem isQuotientMap_ofPairs (hr0 : 0 < r) (hr : r ≤ π) :
    Topology.IsQuotientMap (⟨ofPairs, continuous_ofPairs⟩ : C(Pairs n r, TwoAtoms n r)) :=
  .of_surjective_continuous (surjective_ofPairs hr0 hr) continuous_ofPairs

theorem isQuotientMap_prod (hr0 : 0 < r) (hr : r ≤ π) : Topology.IsQuotientMap
    (⟨fun p => (p.1, ofPairs p.2), by have := continuous_ofPairs (n := n) (r := r); fun_prop⟩ :
      C(I × Pairs n r, I × TwoAtoms n r)) :=
  .of_surjective_continuous
    (fun q => (surjective_ofPairs hr0 hr q.2).imp' (fun p => (q.1, p)) fun p hp => by
      ext1 <;> simp [← hp])
    (by have := continuous_ofPairs (n := n) (r := r); fun_prop)

/-! ### The map to projective space -/

/-- The vector `(1 - s)x - sy`. -/
def lineVec (p : Pairs n r) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (1 - (p.wt : ℝ)) • vec p.fst - (p.wt : ℝ) • vec p.snd

theorem continuous_lineVec : Continuous (lineVec : Pairs n r → _) := by
  have h1 := continuous_vec.comp (Pairs.continuous_fst (n := n) (r := r))
  have h2 := continuous_vec.comp (Pairs.continuous_snd (n := n) (r := r))
  have h3 := continuous_subtype_val.comp (Pairs.continuous_wt (n := n) (r := r))
  exact ((continuous_const.sub h3).smul h1).sub (h3.smul h2)

theorem lineVec_ne_zero (hr : π / 2 ≤ r) (p : Pairs n r) : lineVec p ≠ 0 :=
  comb_ne_zero (hr.trans p.le_dist) (sub_nonneg.2 p.wt.2.2) p.wt.2.1 (by ring)

theorem lineVec_swap (p : Pairs n r) : lineVec p.swap = -lineVec p := by
  simp [lineVec, unitInterval.coe_symm_eq]

theorem lineVec_of_wt_eq_zero {p : Pairs n r} (h : p.wt = 0) : lineVec p = vec p.fst := by
  simp [lineVec, h]

/-- The point `w/‖w‖` of `Sⁿ` for `w = (1 - s)x - sy`. -/
def dir (hr : π / 2 ≤ r) (p : Pairs n r) : GeoSphere n := radial (lineVec p) (lineVec_ne_zero hr p)

theorem continuous_dir (hr : π / 2 ≤ r) : Continuous (dir hr : Pairs n r → _) :=
  continuous_radial continuous_lineVec _

theorem dir_swap (hr : π / 2 ≤ r) (p : Pairs n r) : dir hr p.swap = -dir hr p := by
  rw [dir, radial_congr (lineVec_swap p), radial_neg]
  rfl

theorem dir_of_wt_eq_zero (hr : π / 2 ≤ r) {p : Pairs n r} (h : p.wt = 0) :
    dir hr p = p.fst := by
  rw [dir, radial_congr (lineVec_of_wt_eq_zero h), radial_vec]

/-- The projection of the round sphere to projective space. -/
def proj (n : ℕ) : C(GeoSphere n, RP n) :=
  (projection n).comp ⟨_, (GeoSphere.homeomorph n).continuous⟩

@[simp] theorem proj_neg (x : GeoSphere n) : proj n (-x) = proj n x :=
  (projectiveDoubleCover n).deck _

theorem isQuotientMap_proj : Topology.IsQuotientMap (proj n) :=
  (TauCeti.RealProjectiveSpace.isCoveringMap_mk n |>.isQuotientMap
    (TauCeti.RealProjectiveSpace.mk_surjective n)).comp (GeoSphere.homeomorph n).isQuotientMap

theorem eq_or_eq_neg_of_proj_eq {x y : GeoSphere n} (h : proj n x = proj n y) : x = y ∨ x = -y :=
  (projectiveDoubleCover n).fiber _ _ h

theorem pos_of_pi_div_two_le (hr : π / 2 ≤ r) : 0 < r := (by positivity : 0 < π / 2).trans_le hr

theorem factorsThrough_dir (hr : π / 2 ≤ r) : Function.FactorsThrough
    ((proj n).comp ⟨dir hr, continuous_dir hr⟩) (ofPairs : Pairs n r → TwoAtoms n r) :=
  fun p q h =>
    Pairs.eq_of_law_eq (pos_of_pi_div_two_le hr) (F := fun p => proj n (dir hr p))
      (fun p => by rw [dir_swap, proj_neg])
      (fun p q hp hq hpq => by rw [dir_of_wt_eq_zero hr hp, dir_of_wt_eq_zero hr hq, hpq])
      (ofPairs_eq_iff.1 h)

/-- The map `TwoAtoms n r → ℝPⁿ` that sends `(1 - s)δ_x + sδ_y` to the line of `(1 - s)x - sy`. -/
def line (hr : π / 2 ≤ r) (hr' : r ≤ π) : C(TwoAtoms n r, RP n) :=
  (isQuotientMap_ofPairs (pos_of_pi_div_two_le hr) hr').lift
    ((proj n).comp ⟨dir hr, continuous_dir hr⟩) (factorsThrough_dir hr)

@[simp] theorem line_ofPairs (hr : π / 2 ≤ r) (hr' : r ≤ π) (p : Pairs n r) :
    line hr hr' (ofPairs p) = proj n (dir hr p) :=
  DFunLike.congr_fun ((isQuotientMap_ofPairs (pos_of_pi_div_two_le hr) hr').lift_comp
    ((proj n).comp ⟨dir hr, continuous_dir hr⟩) (factorsThrough_dir hr)) p

/-- The triple `(x, -x, s)`. -/
def antipodal (hr' : r ≤ π) (x : GeoSphere n) (s : I) : Pairs n r :=
  Pairs.mk x (-x) s (by rw [GeoSphere.dist_self_neg]; exact hr')

theorem fst_antipodal (hr' : r ≤ π) (x : GeoSphere n) (s : I) :
    (antipodal hr' x s : Pairs n r).fst = x := rfl

theorem snd_antipodal (hr' : r ≤ π) (x : GeoSphere n) (s : I) :
    (antipodal hr' x s : Pairs n r).snd = -x := rfl

theorem wt_antipodal (hr' : r ≤ π) (x : GeoSphere n) (s : I) :
    (antipodal hr' x s : Pairs n r).wt = s := rfl

theorem swap_antipodal (hr' : r ≤ π) (x : GeoSphere n) (s : I) :
    (antipodal hr' x s).swap = antipodal hr' (-x) (σ s) :=
  Pairs.ext (by rw [Pairs.fst_swap, snd_antipodal, fst_antipodal])
    (by rw [Pairs.snd_swap, fst_antipodal, snd_antipodal, neg_neg])
    (by rw [Pairs.wt_swap, wt_antipodal, wt_antipodal])

/-- The point `1/2` of the unit interval. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp] theorem symm_half : σ half = half :=
  Subtype.ext (by rw [unitInterval.coe_symm_eq]; norm_num [half])

theorem continuous_coreLift (hr' : r ≤ π) :
    Continuous fun x : GeoSphere n => (ofPairs (antipodal hr' x half) : TwoAtoms n r) :=
  continuous_ofPairs.comp
    (Pairs.continuous_mk continuous_id GeoSphere.isometry_neg.continuous continuous_const _)

theorem factorsThrough_coreLift (hr' : r ≤ π) : Function.FactorsThrough
    (fun x : GeoSphere n => (ofPairs (antipodal hr' x half) : TwoAtoms n r)) (proj n) := by
  intro x y h
  rcases eq_or_eq_neg_of_proj_eq h with rfl | rfl
  · rfl
  · change ofPairs _ = ofPairs _
    rw [ofPairs_eq_iff, ← Pairs.law_swap (antipodal hr' (-y) half), swap_antipodal, symm_half,
      neg_neg]

/-- The central core `ℝPⁿ → TwoAtoms n r`, `[x] ↦ (δ_x + δ_{-x})/2` (Proposition 5.2 of
arXiv:2503.08862). -/
def core (hr' : r ≤ π) : C(RP n, TwoAtoms n r) :=
  isQuotientMap_proj.lift ⟨_, continuous_coreLift hr'⟩ (factorsThrough_coreLift hr')

@[simp] theorem core_proj (hr' : r ≤ π) (x : GeoSphere n) :
    core hr' (proj n x) = ofPairs (antipodal hr' x half) :=
  DFunLike.congr_fun (isQuotientMap_proj.lift_comp ⟨_, continuous_coreLift hr'⟩
    (factorsThrough_coreLift hr')) x

theorem dir_antipodal (hr : π / 2 ≤ r) (hr' : r ≤ π) (x : GeoSphere n) (s : I) :
    dir hr (antipodal hr' x s) = x := by
  have h : lineVec (antipodal hr' x s) = vec x := by
    simp only [lineVec, antipodal, Pairs.fst_mk, Pairs.snd_mk, Pairs.wt_mk, vec_neg]
    module
  rw [dir, radial_congr h, radial_vec]

theorem line_comp_core (hr : π / 2 ≤ r) (hr' : r ≤ π) :
    (line hr hr').comp (core hr') = ContinuousMap.id (RP n) := by
  ext z
  obtain ⟨x, rfl⟩ := isQuotientMap_proj.surjective z
  rw [ContinuousMap.comp_apply, core_proj, line_ofPairs, dir_antipodal]
  rfl

/-- The projective space is embedded in the thickening as the central core (Proposition 5.2 of
arXiv:2503.08862). -/
theorem isEmbedding_core (hr : π / 2 ≤ r) (hr' : r ≤ π) :
    Topology.IsEmbedding (core hr' : RP n → TwoAtoms n r) :=
  Topology.IsEmbedding.of_leftInverse (f := line hr hr')
    (fun z => DFunLike.congr_fun (line_comp_core hr hr') z) (line hr hr').continuous
    (core hr').continuous

/-! ### The homotopy -/

/-- The first part of the homotopy: `x` and `y` move to `w/‖w‖` and `-w/‖w‖` on the great circle
through `x` and `y`, where `w = (1 - s)x - sy`, and `s` is constant. -/
def rotate (hr : π / 2 ≤ r) (t : I) (p : Pairs n r) : Pairs n r :=
  have h := hr.trans p.le_dist
  have ht0 := t.2.1
  have ht1 := sub_nonneg.2 t.2.2
  have hs0 := p.wt.2.1
  have hs1 := sub_nonneg.2 p.wt.2.2
  have e1 : (1 - (t : ℝ)) • vec p.fst + (t : ℝ) • lineVec p =
      ((1 - (t : ℝ)) + t * (1 - p.wt)) • vec p.fst - ((t : ℝ) * p.wt) • vec p.snd := by
    rw [lineVec]; module
  have e2 : (1 - (t : ℝ)) • vec p.snd - (t : ℝ) • lineVec p =
      -(((t : ℝ) * (1 - p.wt)) • vec p.fst - ((1 - (t : ℝ)) + t * p.wt) • vec p.snd) := by
    rw [lineVec]; module
  have n1 : (1 - (t : ℝ)) • vec p.fst + (t : ℝ) • lineVec p ≠ 0 := by
    rw [e1]
    exact comb_ne_zero h (by positivity) (by positivity) (by ring)
  have n2 : (1 - (t : ℝ)) • vec p.snd - (t : ℝ) • lineVec p ≠ 0 := by
    rw [e2]
    exact neg_ne_zero.2 (comb_ne_zero h (by positivity) (by positivity) (by ring))
  Pairs.mk (radial _ n1) (radial _ n2) p.wt (by
    rw [radial_congr e1, radial_congr e2]
    exact p.le_dist.trans (dist_le_dist_radial h (by positivity) (by positivity) (by positivity)
      (by positivity) (by ring) (by ring) _ _))

theorem continuous_rotate (hr : π / 2 ≤ r) :
    Continuous fun q : I × Pairs n r => rotate hr q.1 q.2 := by
  have h1 : Continuous fun q : I × Pairs n r => vec q.2.fst :=
    continuous_vec.comp (Pairs.continuous_fst.comp continuous_snd)
  have h2 : Continuous fun q : I × Pairs n r => vec q.2.snd :=
    continuous_vec.comp (Pairs.continuous_snd.comp continuous_snd)
  have h3 : Continuous fun q : I × Pairs n r => lineVec q.2 :=
    continuous_lineVec.comp continuous_snd
  have h4 : Continuous fun q : I × Pairs n r => q.2.wt :=
    Pairs.continuous_wt.comp continuous_snd
  exact Pairs.continuous_mk (continuous_radial (by fun_prop) _) (continuous_radial (by fun_prop) _)
    (by fun_prop) _

theorem vec_fst_rotate (hr : π / 2 ≤ r) (t : I) (p : Pairs n r) : vec (rotate hr t p).fst =
    ‖(1 - (t : ℝ)) • vec p.fst + (t : ℝ) • lineVec p‖⁻¹ •
      ((1 - (t : ℝ)) • vec p.fst + (t : ℝ) • lineVec p) := rfl

theorem vec_snd_rotate (hr : π / 2 ≤ r) (t : I) (p : Pairs n r) : vec (rotate hr t p).snd =
    ‖(1 - (t : ℝ)) • vec p.snd - (t : ℝ) • lineVec p‖⁻¹ •
      ((1 - (t : ℝ)) • vec p.snd - (t : ℝ) • lineVec p) := rfl

theorem vec_dir (hr : π / 2 ≤ r) (p : Pairs n r) :
    vec (dir hr p) = ‖lineVec p‖⁻¹ • lineVec p := rfl

theorem wt_rotate (hr : π / 2 ≤ r) (t : I) (p : Pairs n r) : (rotate hr t p).wt = p.wt := rfl

theorem rotate_zero (hr : π / 2 ≤ r) (p : Pairs n r) : rotate hr 0 p = p := by
  refine Pairs.ext (vec_injective ?_) (vec_injective ?_) (wt_rotate hr 0 p)
  · rw [vec_fst_rotate]; simp
  · rw [vec_snd_rotate]; simp

theorem rotate_one (hr : π / 2 ≤ r) (hr' : r ≤ π) (p : Pairs n r) :
    rotate hr 1 p = antipodal hr' (dir hr p) p.wt := by
  refine Pairs.ext (vec_injective ?_) (vec_injective ?_)
    (by rw [wt_rotate, wt_antipodal])
  · rw [vec_fst_rotate, fst_antipodal, vec_dir]; simp
  · rw [vec_snd_rotate, snd_antipodal, vec_neg, vec_dir]; simp

theorem rotate_swap (hr : π / 2 ≤ r) (t : I) (p : Pairs n r) :
    rotate hr t p.swap = (rotate hr t p).swap := by
  refine Pairs.ext (vec_injective ?_) (vec_injective ?_)
    (by rw [wt_rotate, Pairs.wt_swap, Pairs.wt_swap, wt_rotate])
  · rw [vec_fst_rotate, Pairs.fst_swap, Pairs.fst_swap, vec_snd_rotate, lineVec_swap, smul_neg,
      ← sub_eq_add_neg]
  · rw [vec_snd_rotate, Pairs.snd_swap, Pairs.snd_swap, vec_fst_rotate, lineVec_swap, smul_neg,
      sub_neg_eq_add]

theorem fst_rotate_of_wt_eq_zero (hr : π / 2 ≤ r) (t : I) {p : Pairs n r} (h : p.wt = 0) :
    (rotate hr t p).fst = p.fst := by
  refine vec_injective ?_
  rw [vec_fst_rotate, lineVec_of_wt_eq_zero h, ← add_smul]
  simp

theorem ofPairs_eq_of_wt_eq_zero {p q : Pairs n r} (hp : p.wt = 0) (hq : q.wt = 0)
    (h : p.fst = q.fst) : ofPairs p = ofPairs q := by
  rw [ofPairs_eq_iff, Pairs.law_of_wt_eq_zero hp, Pairs.law_of_wt_eq_zero hq, h]

/-- The weight `(1 - t)s + t/2`. -/
def toHalf (t s : I) : I :=
  ⟨(1 - (t : ℝ)) * s + t * (1 / 2), by
    have := sub_nonneg.2 t.2.2; have := s.2.1; have := t.2.1; positivity, by
    have := t.2.2; have := s.2.2; have := t.2.1; nlinarith⟩

theorem symm_toHalf (t s : I) : σ (toHalf t s) = toHalf t (σ s) :=
  Subtype.ext (by simp only [unitInterval.coe_symm_eq, toHalf]; ring)

theorem continuous_toHalf : Continuous fun q : I × I => toHalf q.1 q.2 :=
  Continuous.subtype_mk (by fun_prop) _

/-- A homotopy on the space of triples that respects the identifications gives a homotopy of
self-maps of `TwoAtoms n r`. -/
theorem homotopic_of_pairs (hr : 0 < r) (hr' : r ≤ π) (A : C(I × Pairs n r, Pairs n r))
    (hs : ∀ t p, ofPairs (A (t, p.swap)) = ofPairs (A (t, p)))
    (h0 : ∀ t (p q : Pairs n r), p.wt = 0 → q.wt = 0 → p.fst = q.fst →
      ofPairs (A (t, p)) = ofPairs (A (t, q)))
    (f g : C(TwoAtoms n r, TwoAtoms n r)) (hf : ∀ p, ofPairs (A (0, p)) = f (ofPairs p))
    (hg : ∀ p, ofPairs (A (1, p)) = g (ofPairs p)) : f.Homotopic g := by
  have hF : Function.FactorsThrough (fun q => ofPairs (A q) : I × Pairs n r → TwoAtoms n r)
      (fun p => (p.1, ofPairs p.2) : I × Pairs n r → I × TwoAtoms n r) := by
    rintro ⟨t, p⟩ ⟨u, q⟩ h
    have h1 : t = u := congrArg Prod.fst h
    have h2 : ofPairs p = ofPairs q := congrArg Prod.snd h
    subst h1
    exact Pairs.eq_of_law_eq hr (F := fun p => ofPairs (A (t, p))) (hs t) (h0 t)
      (ofPairs_eq_iff.1 h2)
  let H : C(I × TwoAtoms n r, TwoAtoms n r) := (isQuotientMap_prod hr hr').lift
    ⟨fun q => ofPairs (A q), continuous_ofPairs.comp A.continuous⟩ hF
  have hH (t p) : H (t, ofPairs p) = ofPairs (A (t, p)) :=
    DFunLike.congr_fun ((isQuotientMap_prod hr hr').lift_comp
      ⟨fun q => ofPairs (A q), continuous_ofPairs.comp A.continuous⟩ hF) (t, p)
  exact ⟨{
    toContinuousMap := H
    map_zero_left μ := by
      obtain ⟨p, rfl⟩ := surjective_ofPairs hr hr' μ
      exact (hH 0 p).trans (hf p)
    map_one_left μ := by
      obtain ⟨p, rfl⟩ := surjective_ofPairs hr hr' μ
      exact (hH 1 p).trans (hg p) }⟩

theorem continuous_rotateOne (hr : π / 2 ≤ r) :
    Continuous fun p : Pairs n r => ofPairs (rotate hr 1 p) := by
  have h1 : Continuous fun p : Pairs n r => ((1 : I), p) := continuous_const.prodMk continuous_id
  have h2 : Continuous fun p : Pairs n r => rotate hr 1 p :=
    ((continuous_rotate hr).comp h1).congr fun p => rfl
  exact continuous_ofPairs.comp h2

theorem factorsThrough_rotateOne (hr : π / 2 ≤ r) : Function.FactorsThrough
    (fun p : Pairs n r => ofPairs (rotate hr 1 p)) (ofPairs : Pairs n r → TwoAtoms n r) :=
  fun p q h =>
    Pairs.eq_of_law_eq (pos_of_pi_div_two_le hr) (F := fun p => ofPairs (rotate hr 1 p))
      (fun p => by rw [rotate_swap, ofPairs_eq_iff, Pairs.law_swap])
      (fun p q hp hq hpq => ofPairs_eq_of_wt_eq_zero hp hq
        (by rw [fst_rotate_of_wt_eq_zero hr 1 hp, fst_rotate_of_wt_eq_zero hr 1 hq, hpq]))
      (ofPairs_eq_iff.1 h)

/-- The retraction to the laws with antipodal atoms: `(1 - s)δ_x + sδ_y` is sent to
`(1 - s)δ_v + sδ_{-v}` for `v = w/‖w‖`, `w = (1 - s)x - sy`. -/
def straighten (hr : π / 2 ≤ r) (hr' : r ≤ π) : C(TwoAtoms n r, TwoAtoms n r) :=
  (isQuotientMap_ofPairs (pos_of_pi_div_two_le hr) hr').lift
    ⟨_, continuous_rotateOne hr⟩ (factorsThrough_rotateOne hr)

theorem straighten_ofPairs (hr : π / 2 ≤ r) (hr' : r ≤ π) (p : Pairs n r) :
    straighten hr hr' (ofPairs p) = ofPairs (antipodal hr' (dir hr p) p.wt) := by
  rw [← rotate_one hr hr']
  exact DFunLike.congr_fun ((isQuotientMap_ofPairs (pos_of_pi_div_two_le hr) hr').lift_comp
    ⟨_, continuous_rotateOne hr⟩ (factorsThrough_rotateOne hr)) p

theorem homotopic_id_straighten (hr : π / 2 ≤ r) (hr' : r ≤ π) :
    (ContinuousMap.id (TwoAtoms n r)).Homotopic (straighten hr hr') :=
  homotopic_of_pairs (pos_of_pi_div_two_le hr) hr' ⟨_, continuous_rotate hr⟩
    (fun t p => by
      change ofPairs (rotate hr t p.swap) = ofPairs (rotate hr t p)
      rw [rotate_swap, ofPairs_eq_iff, Pairs.law_swap])
    (fun t p q hp hq hpq => ofPairs_eq_of_wt_eq_zero hp hq
      (by
        change (rotate hr t p).fst = (rotate hr t q).fst
        rw [fst_rotate_of_wt_eq_zero hr t hp, fst_rotate_of_wt_eq_zero hr t hq, hpq]))
    _ _ (fun p => congrArg ofPairs (rotate_zero hr p))
    (fun p => by rw [straighten_ofPairs, ← rotate_one hr hr']; rfl)

theorem homotopic_straighten_core_line (hr : π / 2 ≤ r) (hr' : r ≤ π) :
    (straighten hr hr').Homotopic ((core hr').comp (line (n := n) hr hr')) := by
  have hc : Continuous fun q : I × Pairs n r =>
      antipodal hr' (dir hr q.2) (toHalf q.1 q.2.wt) := by
    have h1 := (continuous_dir (n := n) hr).comp (_root_.continuous_snd (X := I))
    exact Pairs.continuous_mk h1 (GeoSphere.isometry_neg.continuous.comp h1)
      (continuous_toHalf.comp (_root_.continuous_fst.prodMk
        (Pairs.continuous_wt.comp _root_.continuous_snd))) _
  have key (t : I) (p : Pairs n r) : ofPairs (antipodal hr' (dir hr p.swap) (toHalf t p.swap.wt)) =
      ofPairs (antipodal hr' (dir hr p) (toHalf t p.wt)) := by
    rw [dir_swap, Pairs.wt_swap, ← symm_toHalf, ← swap_antipodal, ofPairs_eq_iff, Pairs.law_swap]
  refine homotopic_of_pairs (pos_of_pi_div_two_le hr) hr' ⟨_, hc⟩ key (fun t p q hp hq hpq => ?_)
    _ _ (fun p => ?_) (fun p => ?_)
  · change ofPairs (antipodal hr' (dir hr p) (toHalf t p.wt)) =
      ofPairs (antipodal hr' (dir hr q) (toHalf t q.wt))
    rw [dir_of_wt_eq_zero hr hp, dir_of_wt_eq_zero hr hq, hpq, hp, hq]
  · rw [straighten_ofPairs]
    change ofPairs (antipodal hr' (dir hr p) (toHalf 0 p.wt)) = _
    rw [show toHalf 0 p.wt = p.wt from Subtype.ext (by simp [toHalf])]
  · rw [ContinuousMap.comp_apply, line_ofPairs, core_proj]
    change ofPairs (antipodal hr' (dir hr p) (toHalf 1 p.wt)) = _
    rw [show toHalf 1 p.wt = half from Subtype.ext (by simp [toHalf, half])]

/-- **Laws with at most two atoms.** For `π/2 ≤ r ≤ π` the space of the laws in `AVR^m(Sⁿ; r)` with
at most two atoms is homotopy equivalent to `ℝPⁿ`. The equivalence sends `(1 - s)δ_x + sδ_y` to the
line of `(1 - s)x - sy`; its inverse sends `[x]` to `(δ_x + δ_{-x})/2`. For `r = 2π/3` this is
Lemma 5.5 of arXiv:2503.08862. -/
def homotopyEquiv (hr : π / 2 ≤ r) (hr' : r ≤ π) :
    ContinuousMap.HomotopyEquiv (TwoAtoms n r) (RP n) where
  toFun := line hr hr'
  invFun := core hr'
  left_inv := ((homotopic_id_straighten hr hr').trans (homotopic_straighten_core_line hr hr')).symm
  right_inv := by rw [line_comp_core]

end TwoAtoms

end TopComb.AntiVietorisRips
