module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Chebyshev radii, Jung constants and the intersection property

Section 2 and the opening of Section 4 of arXiv:2607.18447.

* `NormedGH.relChebyshevRadius Y X` is the relative Chebyshev radius
  `R_Y(X) = inf_{y ∈ Y} sup_{x ∈ X} |xy|`, with values in `[0, ∞]`, and
  `NormedGH.chebyshevRadius X = R_Z(X)` is the Chebyshev radius `R(X)`.
* `NormedGH.jungConst Z` is the Jung constant `J(Z) = sup R(X) / diam X` over the bounded
  subsets `X ⊆ Z` with at least two points, and `NormedGH.relJungConst V` is the relative Jung
  constant `J_s(V) = sup R_{conv X}(X)` over the subsets `X` of a normed space with `diam X = 1`.
  Both are real numbers; the supremum of the empty set is `0` (this only happens for a space with
  at most one point, which Section 2 of the paper excludes).
* The facts of Section 2: `1/2 ≤ J(Z) ≤ 1` (`half_le_jungConst`, `jungConst_le_one`),
  `R(X) ≤ J(Z) diam X` (`chebyshevRadius_le_jungConst_mul_diam`), the normed-space form
  `J(V) = sup_{diam X = 1} R(X)` (`jungConst_eq_sSup_diam_eq_one`), `J(V) ≤ J_s(V) ≤ 1`
  (`jungConst_le_relJungConst`, `relJungConst_le_one`),
  `R_{conv X}(X) ≤ J_s(V) diam X` (`relChebyshevRadius_convexHull_le`),
  `R_Y(X) = R_Y(conv X)` (`relChebyshevRadius_convexHull`), the formula
  `J_s(V) = sup R_C(C)` over the convex `C` with `diam C = 1` (`relJungConst_eq_sSup_convex`),
  `J(ℓ_∞ⁿ) = 1/2`
  (`jungConst_pi`), `J(Z) = 1` for one-distance spaces (`jungConst_eq_one_of_forall_dist_eq`),
  and Remark 2.7 (`remark_2_7`).
* `NormedGH.IntersectionProperty V` is the intersection property of Section 4, for nonempty
  finite families of open balls.
-/

@[expose] public section

open Metric Set Bornology
open scoped ENNReal NNReal Pointwise

namespace NormedGH

/-! ### Chebyshev radii -/

section Radius

variable {E : Type*} [PseudoEMetricSpace E]

/-- The relative Chebyshev radius `R_Y(X) = inf_{y ∈ Y} sup_{x ∈ X} |xy|` (Section 2 of
arXiv:2607.18447), with values in `[0, ∞]`. -/
noncomputable def relChebyshevRadius (Y X : Set E) : ℝ≥0∞ :=
  ⨅ y ∈ Y, ⨆ x ∈ X, edist x y

/-- The Chebyshev radius (circumradius) `R(X) = inf_{z ∈ Z} sup_{x ∈ X} |zx|` (Section 2 of
arXiv:2607.18447), with values in `[0, ∞]`. For bounded nonempty `X` this is
`ENNReal.ofReal (TopComb.circumradius X)`, the real-valued circumradius of the library
(`TopComb/Riemannian/Jung/Circumradius.lean`); the package defines its own radius since it needs
the relative radius `R_Y(X)` with values in `[0, ∞]`. -/
noncomputable def chebyshevRadius (X : Set E) : ℝ≥0∞ :=
  relChebyshevRadius univ X

theorem relChebyshevRadius_le {Y X : Set E} {y : E} (hy : y ∈ Y) {c : ℝ≥0∞}
    (h : ∀ x ∈ X, edist x y ≤ c) : relChebyshevRadius Y X ≤ c :=
  (iInf₂_le y hy).trans (iSup₂_le h)

theorem relChebyshevRadius_lt_iff {Y X : Set E} {c : ℝ≥0∞} :
    relChebyshevRadius Y X < c ↔ ∃ y ∈ Y, ⨆ x ∈ X, edist x y < c := by
  simp only [relChebyshevRadius, iInf_lt_iff, exists_prop]

theorem le_relChebyshevRadius_iff {Y X : Set E} {c : ℝ≥0∞} :
    c ≤ relChebyshevRadius Y X ↔ ∀ y ∈ Y, c ≤ ⨆ x ∈ X, edist x y :=
  le_iInf₂_iff

theorem le_relChebyshevRadius {Y X : Set E} {c : ℝ≥0∞}
    (h : ∀ y ∈ Y, ∃ x ∈ X, c ≤ edist x y) : c ≤ relChebyshevRadius Y X :=
  le_relChebyshevRadius_iff.2 fun y hy ↦ by
    obtain ⟨x, hx, hc⟩ := h y hy
    exact le_iSup₂_of_le x hx hc

/-- Shrinking the set of centers can only increase the radius. -/
theorem relChebyshevRadius_anti {Y Y' X : Set E} (h : Y ⊆ Y') :
    relChebyshevRadius Y' X ≤ relChebyshevRadius Y X :=
  biInf_mono h

theorem chebyshevRadius_le_relChebyshevRadius (Y X : Set E) :
    chebyshevRadius X ≤ relChebyshevRadius Y X :=
  relChebyshevRadius_anti (subset_univ Y)

theorem relChebyshevRadius_singleton {Y : Set E} {x : E} (hx : x ∈ Y) :
    relChebyshevRadius Y {x} = 0 :=
  le_antisymm (relChebyshevRadius_le hx fun x' hx' ↦ by simp [mem_singleton_iff.1 hx'])
    bot_le

end Radius

section MetricRadius

variable {Z : Type*} [PseudoMetricSpace Z]

/-- If `R_Y(X) < c`, there is a center `y ∈ Y` with `|xy| < c` for all `x ∈ X`. -/
theorem exists_forall_dist_lt_of_relChebyshevRadius_lt {Y X : Set Z} {c : ℝ}
    (h : relChebyshevRadius Y X < ENNReal.ofReal c) : ∃ y ∈ Y, ∀ x ∈ X, dist x y < c := by
  obtain ⟨y, hy, hlt⟩ := relChebyshevRadius_lt_iff.1 h
  exact ⟨y, hy, fun x hx ↦ edist_lt_ofReal.1 ((le_iSup₂_of_le x hx le_rfl).trans_lt hlt)⟩

/-- A center in `Y ∩ X` bounds the radius by the diameter. -/
theorem relChebyshevRadius_le_diam {Y X : Set Z} (hX : IsBounded X) {y : Z} (hy : y ∈ Y)
    (hyX : y ∈ X) : relChebyshevRadius Y X ≤ ENNReal.ofReal (diam X) :=
  relChebyshevRadius_le hy fun x hx ↦ by
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (dist_le_diam_of_mem hX hx hyX)

theorem relChebyshevRadius_ne_top {Y X : Set Z} (hX : IsBounded X) (hY : Y.Nonempty) :
    relChebyshevRadius Y X ≠ ⊤ := by
  obtain ⟨y, hy⟩ := hY
  obtain ⟨r, hr⟩ := hX.subset_closedBall y
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := r))
    (relChebyshevRadius_le hy fun x hx ↦ ?_)
  rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (mem_closedBall.1 (hr hx))

end MetricRadius

/-! ### The Jung constant -/

section Jung

variable {Z : Type*} [MetricSpace Z]

/-- The ratios `R(X) / diam X` over the bounded subsets `X ⊆ Z` with at least two points. -/
noncomputable def jungRatios (Z : Type*) [MetricSpace Z] : Set ℝ :=
  (fun X : Set Z ↦ (chebyshevRadius X).toReal / diam X) '' {X | IsBounded X ∧ X.Nontrivial}

/-- The Jung constant `J(Z) = sup_{X ∈ 𝓑_{>0}(Z)} R(X) / diam X` of a metric space (Section 2 of
arXiv:2607.18447). -/
noncomputable def jungConst (Z : Type*) [MetricSpace Z] : ℝ :=
  sSup (jungRatios Z)

theorem chebyshevRadius_le_diam {X : Set Z} (hX : IsBounded X) (hne : X.Nonempty) :
    chebyshevRadius X ≤ ENNReal.ofReal (diam X) :=
  relChebyshevRadius_le_diam hX (mem_univ hne.some) hne.some_mem

theorem toReal_chebyshevRadius_le_diam {X : Set Z} (hX : IsBounded X) (hne : X.Nonempty) :
    (chebyshevRadius X).toReal ≤ diam X :=
  ENNReal.toReal_le_of_le_ofReal diam_nonneg (chebyshevRadius_le_diam hX hne)

theorem bddAbove_jungRatios : BddAbove (jungRatios Z) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨X, ⟨hX, hXn⟩, rfl⟩
  exact div_le_one_of_le₀ (toReal_chebyshevRadius_le_diam hX hXn.nonempty) diam_nonneg

theorem jungConst_nonneg : 0 ≤ jungConst Z :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ div_nonneg ENNReal.toReal_nonneg diam_nonneg

/-- `J(Z) ≤ 1` (Section 2 of arXiv:2607.18447). -/
theorem jungConst_le_one : jungConst Z ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, ⟨hX, hXn⟩, h⟩ ↦ h ▸
    div_le_one_of_le₀ (toReal_chebyshevRadius_le_diam hX hXn.nonempty) diam_nonneg) zero_le_one

theorem le_jungConst {X : Set Z} (hX : IsBounded X) (hXn : X.Nontrivial) :
    (chebyshevRadius X).toReal / diam X ≤ jungConst Z :=
  le_csSup bddAbove_jungRatios ⟨X, ⟨hX, hXn⟩, rfl⟩

/-- `R(X) ≤ J(Z) diam X` for every nonempty bounded `X ⊆ Z` (Section 2 of arXiv:2607.18447). -/
theorem chebyshevRadius_le_jungConst_mul_diam {X : Set Z} (hX : IsBounded X)
    (hne : X.Nonempty) : chebyshevRadius X ≤ ENNReal.ofReal (jungConst Z * diam X) := by
  rcases hne.exists_eq_singleton_or_nontrivial with ⟨x, rfl⟩ | hXn
  · simp [chebyshevRadius, relChebyshevRadius_singleton (mem_univ x)]
  have hd := diam_pos hXn hX
  unfold chebyshevRadius
  rw [← ENNReal.ofReal_toReal (relChebyshevRadius_ne_top hX ⟨hne.some, mem_univ _⟩)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := le_jungConst hX hXn
  rwa [div_le_iff₀ hd] at this

/-- The radius of a two-point set `{a, b}` is at least `|ab| / 2`. -/
theorem half_dist_le_chebyshevRadius_pair (a b : Z) :
    ENNReal.ofReal (dist a b / 2) ≤ chebyshevRadius {a, b} := by
  refine le_relChebyshevRadius_iff.2 fun z _ ↦ ?_
  have ha : edist a z ≤ ⨆ x ∈ ({a, b} : Set Z), edist x z := le_iSup₂_of_le a (by simp) le_rfl
  have hb : edist b z ≤ ⨆ x ∈ ({a, b} : Set Z), edist x z := le_iSup₂_of_le b (by simp) le_rfl
  rw [edist_dist] at ha hb
  have htri := dist_triangle_right a b z
  rcases le_total (dist a z) (dist b z) with h | h
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hb
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ha

/-- `1/2 ≤ J(Z)` for a metric space with at least two points (Section 2 of arXiv:2607.18447). -/
theorem half_le_jungConst [Nontrivial Z] : 1 / 2 ≤ jungConst Z := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Z
  have hd : 0 < dist a b := dist_pos.2 hab
  have hX : IsBounded ({a, b} : Set Z) := (Set.toFinite _).isBounded
  have hXn : ({a, b} : Set Z).Nontrivial := ⟨a, by simp, b, by simp, hab⟩
  refine le_trans ?_ (le_jungConst hX hXn)
  rw [diam_pair, le_div_iff₀ hd]
  have h := ENNReal.toReal_mono (relChebyshevRadius_ne_top hX univ_nonempty)
    (half_dist_le_chebyshevRadius_pair a b)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  unfold chebyshevRadius; linarith

theorem jungConst_pos [Nontrivial Z] : 0 < jungConst Z :=
  lt_of_lt_of_le (by norm_num) half_le_jungConst

/-- A one-distance space `Z` with at least two points has `J(Z) = 1` (Section 2 of
arXiv:2607.18447). -/
theorem jungConst_eq_one_of_forall_dist_eq [Nontrivial Z] {d : ℝ}
    (h : ∀ x y : Z, x ≠ y → dist x y = d) : jungConst Z = 1 := by
  refine le_antisymm jungConst_le_one ?_
  obtain ⟨a, b, hab⟩ := exists_pair_ne Z
  have hd : 0 < d := h a b hab ▸ dist_pos.2 hab
  have hX : IsBounded ({a, b} : Set Z) := (Set.toFinite _).isBounded
  have hXn : ({a, b} : Set Z).Nontrivial := ⟨a, by simp, b, by simp, hab⟩
  refine le_trans ?_ (le_jungConst hX hXn)
  rw [diam_pair, h a b hab, le_div_iff₀ hd, one_mul]
  have hR : ENNReal.ofReal d ≤ chebyshevRadius {a, b} := by
    refine le_relChebyshevRadius fun z _ ↦ ?_
    by_cases hza : a = z
    · subst hza; exact ⟨b, by simp, by rw [edist_dist, h b a (Ne.symm hab)]⟩
    · exact ⟨a, by simp, by rw [edist_dist, h a z hza]⟩
  have := ENNReal.toReal_mono (relChebyshevRadius_ne_top hX univ_nonempty) hR
  rwa [ENNReal.toReal_ofReal hd.le] at this

end Jung

/-! ### Normed spaces: homogeneity and the relative Jung constant -/

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Homogeneity of the relative Chebyshev radius. -/
theorem relChebyshevRadius_smul {c : ℝ} (hc : c ≠ 0) (Y X : Set V) :
    relChebyshevRadius (c • Y) (c • X) = ‖c‖₊ * relChebyshevRadius Y X := by
  have h0 : (‖c‖₊ : ℝ≥0∞) ≠ 0 := by simpa using hc
  simp only [relChebyshevRadius, ← image_smul, iInf_image, iSup_image, edist_smul₀,
    ENNReal.smul_def, smul_eq_mul, ENNReal.mul_iSup,
    ENNReal.mul_iInf_of_ne h0 ENNReal.coe_ne_top]

theorem chebyshevRadius_smul {c : ℝ} (hc : c ≠ 0) (X : Set V) :
    chebyshevRadius (c • X) = ‖c‖₊ * chebyshevRadius X := by
  rw [chebyshevRadius, ← smul_set_univ₀ hc, relChebyshevRadius_smul hc, chebyshevRadius]

omit [NormedSpace ℝ V] in
theorem isBounded_of_diam_eq_one {X : Set V} (h : diam X = 1) : IsBounded X := by
  by_contra hX
  rw [diam_eq_zero_of_unbounded hX] at h
  exact zero_ne_one h

omit [NormedSpace ℝ V] in
theorem nontrivial_of_diam_eq_one {X : Set V} (h : diam X = 1) : X.Nontrivial := by
  by_contra hX
  rw [diam_subsingleton (not_nontrivial_iff.1 hX)] at h
  exact zero_ne_one h

/-- Rescaling a bounded set with at least two points to diameter `1`. -/
theorem diam_inv_diam_smul {X : Set V} (hX : IsBounded X) (hXn : X.Nontrivial) :
    diam ((diam X)⁻¹ • X) = 1 := by
  have hd := diam_pos hXn hX
  rw [diam_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd), inv_mul_cancel₀ hd.ne']

/-- For a normed space, `J(V) = sup_{X ∈ 𝓟₁(V)} R(X)` (Section 2 of arXiv:2607.18447). -/
theorem jungConst_eq_sSup_diam_eq_one :
    jungConst V = sSup ((fun X : Set V ↦ (chebyshevRadius X).toReal) '' {X | diam X = 1}) := by
  unfold jungConst jungRatios
  congr 1
  ext r
  simp only [mem_image]
  constructor
  · rintro ⟨X, ⟨hX, hXn⟩, rfl⟩
    have hd := diam_pos hXn hX
    refine ⟨(diam X)⁻¹ • X, diam_inv_diam_smul hX hXn, ?_⟩
    rw [chebyshevRadius_smul (inv_ne_zero hd.ne'), ENNReal.toReal_mul, ENNReal.coe_toReal,
      coe_nnNorm, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd), inv_mul_eq_div]
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X, ⟨isBounded_of_diam_eq_one hX, nontrivial_of_diam_eq_one hX⟩, by rw [hX, div_one]⟩

/-- The relative Jung constant `J_s(V) = sup_{X ∈ 𝓟₁(V)} R_{conv X}(X)` of a normed space
(Section 2 of arXiv:2607.18447). -/
noncomputable def relJungConst (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : ℝ :=
  sSup ((fun X : Set V ↦ (relChebyshevRadius (convexHull ℝ X) X).toReal) '' {X | diam X = 1})

theorem toReal_relChebyshevRadius_convexHull_le_one {X : Set V} (h : diam X = 1) :
    (relChebyshevRadius (convexHull ℝ X) X).toReal ≤ 1 := by
  obtain ⟨x, hx⟩ := (nontrivial_of_diam_eq_one h).nonempty
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [← h]
  exact relChebyshevRadius_le_diam (isBounded_of_diam_eq_one h) (subset_convexHull ℝ X hx) hx

theorem bddAbove_relJung :
    BddAbove ((fun X : Set V ↦ (relChebyshevRadius (convexHull ℝ X) X).toReal) ''
      {X | diam X = 1}) :=
  ⟨1, by rintro _ ⟨X, hX, rfl⟩; exact toReal_relChebyshevRadius_convexHull_le_one hX⟩

theorem le_relJungConst {X : Set V} (h : diam X = 1) :
    (relChebyshevRadius (convexHull ℝ X) X).toReal ≤ relJungConst V :=
  le_csSup bddAbove_relJung ⟨X, h, rfl⟩

theorem relJungConst_nonneg : 0 ≤ relJungConst V :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ ENNReal.toReal_nonneg

/-- `J_s(V) ≤ 1`. -/
theorem relJungConst_le_one : relJungConst V ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, hX, h⟩ ↦ h ▸ toReal_relChebyshevRadius_convexHull_le_one hX)
    zero_le_one

/-- `J(V) ≤ J_s(V)` (Section 2 of arXiv:2607.18447). -/
theorem jungConst_le_relJungConst : jungConst V ≤ relJungConst V := by
  rw [jungConst_eq_sSup_diam_eq_one]
  refine Real.sSup_le (fun _ ⟨X, hX, h⟩ ↦ h ▸ ?_) relJungConst_nonneg
  refine le_trans ?_ (le_relJungConst hX)
  exact ENNReal.toReal_mono
    (relChebyshevRadius_ne_top (isBounded_of_diam_eq_one hX)
      ((nontrivial_of_diam_eq_one hX).nonempty.mono (subset_convexHull ℝ X)))
    (chebyshevRadius_le_relChebyshevRadius _ _)

theorem half_le_relJungConst [Nontrivial V] : 1 / 2 ≤ relJungConst V :=
  half_le_jungConst.trans jungConst_le_relJungConst

/-- `R_{conv X}(X) ≤ J_s(V) diam X` for every nonempty bounded `X` (Section 2 of
arXiv:2607.18447). -/
theorem relChebyshevRadius_convexHull_le {X : Set V} (hX : IsBounded X) (hne : X.Nonempty) :
    relChebyshevRadius (convexHull ℝ X) X ≤ ENNReal.ofReal (relJungConst V * diam X) := by
  rcases hne.exists_eq_singleton_or_nontrivial with ⟨x, rfl⟩ | hXn
  · simp [convexHull_singleton, relChebyshevRadius_singleton (mem_singleton x)]
  have hd := diam_pos hXn hX
  have hc : (diam X)⁻¹ ≠ 0 := inv_ne_zero hd.ne'
  have h1 := le_relJungConst (diam_inv_diam_smul hX hXn)
  rw [convexHull_smul, relChebyshevRadius_smul hc, ENNReal.toReal_mul, ENNReal.coe_toReal,
    coe_nnNorm, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd), inv_mul_le_iff₀ hd] at h1
  rw [← ENNReal.ofReal_toReal (relChebyshevRadius_ne_top hX
    (hne.mono (subset_convexHull ℝ X)))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- `R_Y(X) = R_Y(conv X)` for all `Y, X ⊆ V`: a ball contains `X` if and only if it contains
`conv X`, since balls are convex (Section 2 of arXiv:2607.18447). -/
theorem relChebyshevRadius_convexHull (Y X : Set V) :
    relChebyshevRadius Y (convexHull ℝ X) = relChebyshevRadius Y X := by
  unfold relChebyshevRadius
  refine iInf_congr fun y ↦ iInf_congr fun _ ↦ le_antisymm (iSup₂_le fun x hx ↦ ?_)
    (biSup_mono (subset_convexHull ℝ X))
  obtain ⟨x', hx', h⟩ := convexHull_exists_dist_ge hx y
  exact le_iSup₂_of_le x' hx' (by rw [edist_dist, edist_dist]; exact ENNReal.ofReal_le_ofReal h)

/-- `J_s(V) = sup {R_C(C) : C ∈ 𝓟₁(V) convex}` (Section 2 of arXiv:2607.18447). -/
theorem relJungConst_eq_sSup_convex :
    relJungConst V = sSup ((fun C : Set V ↦ (relChebyshevRadius C C).toReal) ''
      {C | diam C = 1 ∧ Convex ℝ C}) := by
  unfold relJungConst
  congr 1
  ext r
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨convexHull ℝ X, ⟨by rw [convexHull_diam, hX], convex_convexHull ℝ X⟩,
      by rw [relChebyshevRadius_convexHull]⟩
  · rintro ⟨C, ⟨hC, hconv⟩, rfl⟩
    exact ⟨C, hC, by rw [hconv.convexHull_eq]⟩

end Normed

/-! ### The sup-norm -/

section Pi

/-- In `ℝⁿ` with the sup-norm, `R(X) ≤ diam X / 2`: the center is the midpoint of the
coordinatewise infimum and supremum. -/
theorem chebyshevRadius_pi_le {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsBounded X)
    (hne : X.Nonempty) : chebyshevRadius X ≤ ENNReal.ofReal (diam X / 2) := by
  set m : Fin n → ℝ := fun i ↦ sInf ((fun x : Fin n → ℝ ↦ x i) '' X)
  set M : Fin n → ℝ := fun i ↦ sSup ((fun x : Fin n → ℝ ↦ x i) '' X)
  have hcoord : ∀ x ∈ X, ∀ y ∈ X, ∀ i, x i - y i ≤ diam X := fun x hx y hy i ↦
    (le_abs_self _).trans ((dist_le_pi_dist x y i).trans (dist_le_diam_of_mem hX hx hy))
  have hbdd : ∀ i, BddBelow ((fun x : Fin n → ℝ ↦ x i) '' X) ∧
      BddAbove ((fun x : Fin n → ℝ ↦ x i) '' X) := by
    intro i
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨⟨x₀ i - diam X, ?_⟩, ⟨x₀ i + diam X, ?_⟩⟩ <;> rintro _ ⟨y, hy, rfl⟩
    · linarith [hcoord x₀ hx₀ y hy i]
    · linarith [hcoord y hy x₀ hx₀ i]
  have hm : ∀ x ∈ X, ∀ i, m i ≤ x i := fun x hx i ↦ csInf_le (hbdd i).1 ⟨x, hx, rfl⟩
  have hM : ∀ x ∈ X, ∀ i, x i ≤ M i := fun x hx i ↦ le_csSup (hbdd i).2 ⟨x, hx, rfl⟩
  have hMm : ∀ i, M i ≤ m i + diam X := by
    intro i
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have : y i - diam X ≤ m i :=
      le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; linarith [hcoord y hy x hx i])
    linarith
  refine relChebyshevRadius_le (mem_univ ((1 / 2 : ℝ) • (m + M))) fun x hx ↦ ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ((dist_pi_le_iff (by linarith [diam_nonneg (s := X)])).2
    fun i ↦ ?_)
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Real.dist_eq, abs_le]
  constructor <;> linarith [hm x hx i, hM x hx i, hMm i]

/-- `J(ℓ_∞ⁿ) = 1/2` for `n ≥ 1` (Section 2 of arXiv:2607.18447). -/
theorem jungConst_pi {n : ℕ} (hn : 1 ≤ n) : jungConst (Fin n → ℝ) = 1 / 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm (Real.sSup_le (fun _ ⟨X, ⟨hX, hXn⟩, h⟩ ↦ h ▸ ?_) (by norm_num))
    half_le_jungConst
  have hd := diam_pos hXn hX
  rw [div_le_iff₀ hd]
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) (chebyshevRadius_pi_le hX hXn.nonempty)
  linarith

/-- The standard basis vectors of `ℝ³` are at sup-distance `1` from each other. -/
theorem dist_single_single {i j : Fin 3} (hij : i ≠ j) :
    dist (Pi.single i 1 : Fin 3 → ℝ) (Pi.single j 1) = 1 := by
  refine le_antisymm ((dist_pi_le_iff zero_le_one).2 fun k ↦ ?_) ?_
  · rw [Real.dist_eq]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij, Ne.symm hij]
  · have := dist_le_pi_dist (Pi.single i 1 : Fin 3 → ℝ) (Pi.single j 1) i
    simpa [Real.dist_eq, Pi.single_apply, Ne.symm hij] using this

/-- **Remark 2.7 of arXiv:2607.18447.** For `ℝ³` with the sup-norm, `J_s ≥ 2/3`, while
`J = 1/2`; in particular `J ≠ J_s`. -/
theorem remark_2_7 :
    2 / 3 ≤ relJungConst (Fin 3 → ℝ) ∧ jungConst (Fin 3 → ℝ) < relJungConst (Fin 3 → ℝ) := by
  set X : Set (Fin 3 → ℝ) := range fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ℝ)
  have hdiam : diam X = 1 := by
    refine le_antisymm (diam_le_of_forall_dist_le zero_le_one ?_) ?_
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rcases eq_or_ne i j with rfl | hij
      · simp
      · exact (dist_single_single hij).le
    · rw [← dist_single_single (show (0 : Fin 3) ≠ 1 by decide)]
      exact dist_le_diam_of_mem (Set.finite_range _).isBounded ⟨0, rfl⟩ ⟨1, rfl⟩
  have hconv : convexHull ℝ X ⊆ {P | ∑ k, P k = 1} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      simp [Finset.sum_pi_single']
    · intro P hP Q hQ a b _ _ hab
      simp only [mem_ofPred_eq] at hP hQ ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hP, hQ, mul_one, hab]
  have hR : ENNReal.ofReal (2 / 3) ≤ relChebyshevRadius (convexHull ℝ X) X := by
    refine le_relChebyshevRadius fun P hP ↦ ?_
    have hsum : P 0 + P 1 + P 2 = 1 := by
      simpa [Fin.sum_univ_three] using hconv hP
    have hk : ∃ k : Fin 3, P k ≤ 1 / 3 := by
      by_contra! h
      linarith [h 0, h 1, h 2]
    obtain ⟨k, hk⟩ := hk
    refine ⟨Pi.single k 1, ⟨k, rfl⟩, ?_⟩
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have := dist_le_pi_dist (Pi.single k 1 : Fin 3 → ℝ) P k
    rw [Real.dist_eq] at this
    simp only [Pi.single_eq_same] at this
    linarith [le_abs_self (1 - P k)]
  have h23 : 2 / 3 ≤ relJungConst (Fin 3 → ℝ) := by
    refine le_trans ?_ (le_relJungConst hdiam)
    have := ENNReal.toReal_mono (relChebyshevRadius_ne_top (isBounded_of_diam_eq_one hdiam)
      ((nontrivial_of_diam_eq_one hdiam).nonempty.mono (subset_convexHull ℝ X))) hR
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  refine ⟨h23, ?_⟩
  rw [jungConst_pi (by norm_num)]
  linarith

end Pi

/-! ### The intersection property -/

/-- The intersection property of Section 4 of arXiv:2607.18447: for every `ρ > 0` there is
`t > 0` such that for every `t' > t` and every nonempty finite family of open balls
`B(x_i; r_i)` with `r_i ≤ ρ`, the set `(⋂ B(x_i; r_i)) \ B̄(0; t')` is empty or contractible.
The family is a nonempty finite set of pairs `(x_i, r_i)`. -/
def IntersectionProperty (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ ρ > 0, ∃ t > 0, ∀ t' > t, ∀ B : Finset (V × ℝ), B.Nonempty → (∀ p ∈ B, p.2 ≤ ρ) →
    ((⋂ p ∈ B, ball p.1 p.2) \ closedBall (0 : V) t' : Set V) = ∅ ∨
      ContractibleSpace ↥((⋂ p ∈ B, ball p.1 p.2) \ closedBall (0 : V) t' : Set V)

/-- The intersection property for a family of balls indexed by a nonempty finset `s` of an
arbitrary index type. -/
theorem IntersectionProperty.iInter {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hV : IntersectionProperty V) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ t > 0, ∀ t' > t, ∀ {ι : Type*} (s : Finset ι) (x : ι → V) (r : ι → ℝ), s.Nonempty →
      (∀ i ∈ s, r i ≤ ρ) →
      ((⋂ i ∈ s, ball (x i) (r i)) \ closedBall (0 : V) t' : Set V) = ∅ ∨
        ContractibleSpace ↥((⋂ i ∈ s, ball (x i) (r i)) \ closedBall (0 : V) t' : Set V) := by
  classical
  obtain ⟨t, ht, h⟩ := hV ρ hρ
  refine ⟨t, ht, fun t' ht' ι s x r hs hr ↦ ?_⟩
  have heq : (⋂ i ∈ s, ball (x i) (r i)) =
      ⋂ p ∈ s.image (fun i ↦ (x i, r i)), ball p.1 p.2 := by
    ext v; simp
  rw [heq]
  exact h t' ht' _ (hs.image _) (by simpa using hr)

end NormedGH
