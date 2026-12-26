module

public import TopComb.LengthStructures.Overview

/-!
# Chapter 2, Section 2: nonsymmetric length structures

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Remark 2.2.6, p. 33.

The length in a length structure (`TopComb.LengthStructures.LengthStructure`) does not depend on the
direction of a path. Remark 2.2.6 says that one could drop this condition. Here
`NonsymmetricLengthStructure X` is a class of paths with a length that satisfies all conditions of a
length structure except for the two on the reversal of paths. The infimum of the lengths of the
paths from `x` to `y` satisfies `d(x, x) = 0` and the triangle inequality, and `d(x, y) = 0` only
for `x = y` if the lengths are compatible with the topology; it need not be symmetric.

As an example, `NonsymmetricLengthStructure.slope` makes the paths of a length structure longer or
shorter in proportion to the difference of the heights of the ends, for a height function on the
space: climbing is harder than walking downhill.
-/

@[expose] public section

noncomputable section

open Set Filter TauCeti TopComb.LengthStructures
open scoped Topology ENNReal NNReal

namespace MetricGeometry

variable {X : Type*} [TopologicalSpace X]

/-- A **nonsymmetric length structure**: a class of admissible paths with a length, with the
conditions of a length structure except for the invariance under the reversal of paths. -/
structure NonsymmetricLengthStructure (X : Type*) [TopologicalSpace X] where
  /-- `Adm γ a b` says that `γ`, read on `[a, b]`, is an admissible path. -/
  Adm : (ℝ → X) → ℝ → ℝ → Prop
  /-- The length of `γ`, read on `[a, b]`. -/
  len : (ℝ → X) → ℝ → ℝ → ℝ≥0∞
  le_of_adm {γ : ℝ → X} {a b : ℝ} : Adm γ a b → a ≤ b
  continuousOn_of_adm {γ : ℝ → X} {a b : ℝ} : Adm γ a b → ContinuousOn γ (Icc a b)
  adm_congr {γ δ : ℝ → X} {a b : ℝ} : Adm γ a b → EqOn γ δ (Icc a b) → Adm δ a b
  len_congr {γ δ : ℝ → X} {a b : ℝ} : Adm γ a b → EqOn γ δ (Icc a b) → len γ a b = len δ a b
  adm_const (x : X) {a b : ℝ} : a ≤ b → Adm (fun _ => x) a b
  len_const (x : X) {a b : ℝ} : a ≤ b → len (fun _ => x) a b = 0
  adm_mono {γ : ℝ → X} {a b c d : ℝ} : Adm γ a b → a ≤ c → c ≤ d → d ≤ b → Adm γ c d
  adm_trans {γ : ℝ → X} {a b c : ℝ} : Adm γ a b → Adm γ b c → Adm γ a c
  adm_comp_affine {γ : ℝ → X} {α β c d : ℝ} : 0 < α → Adm γ (α * c + β) (α * d + β) →
    Adm (fun t => γ (α * t + β)) c d
  len_add_len {γ : ℝ → X} {a b c : ℝ} : Adm γ a c → a ≤ b → b ≤ c →
    len γ a b + len γ b c = len γ a c
  continuousOn_len {γ : ℝ → X} {a b : ℝ} : Adm γ a b → len γ a b ≠ ∞ →
    ContinuousOn (fun t => len γ a t) (Icc a b)
  len_comp_affine {γ : ℝ → X} {α β c d : ℝ} : 0 < α → Adm γ (α * c + β) (α * d + β) →
    len (fun t => γ (α * t + β)) c d = len γ (α * c + β) (α * d + β)

namespace NonsymmetricLengthStructure

variable (L : NonsymmetricLengthStructure X) {x y z : X}

/-- The invariance under the reversal of paths. -/
structure IsReversible : Prop where
  adm_comp_neg {γ : ℝ → X} {c d : ℝ} : L.Adm γ (-d) (-c) → L.Adm (fun t => γ (-t)) c d
  len_comp_neg {γ : ℝ → X} {c d : ℝ} : L.Adm γ (-d) (-c) →
    L.len (fun t => γ (-t)) c d = L.len γ (-d) (-c)

/-- A length structure, without the condition on the reversal of paths. -/
def ofLengthStructure (L : LengthStructure X) : NonsymmetricLengthStructure X := { L with }

/-- A nonsymmetric length structure that is invariant under the reversal of paths is a length
structure. -/
def IsReversible.toLengthStructure {L : NonsymmetricLengthStructure X} (h : L.IsReversible) :
    LengthStructure X :=
  { L with
    adm_comp_neg := h.adm_comp_neg
    len_comp_neg := h.len_comp_neg }

/-- The **distance** from `x` to `y`: the infimum of the lengths of the admissible paths from `x` to
`y`. -/
def pathDist (x y : X) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → X) (a : ℝ) (b : ℝ) (_ : L.Adm γ a b) (_ : γ a = x) (_ : γ b = y), L.len γ a b

theorem pathDist_ofLengthStructure (L : LengthStructure X) (x y : X) :
    (ofLengthStructure L).pathDist x y = L.pathEDist x y := rfl

theorem IsReversible.pathDist_eq {L : NonsymmetricLengthStructure X} (h : L.IsReversible)
    (x y : X) : L.pathDist x y = h.toLengthStructure.pathEDist x y := rfl

variable {L}

theorem pathDist_le_len {γ : ℝ → X} {a b : ℝ} (h : L.Adm γ a b) :
    L.pathDist (γ a) (γ b) ≤ L.len γ a b :=
  iInf₂_le_of_le γ a <| iInf₂_le_of_le b h <| iInf₂_le_of_le rfl rfl le_rfl

theorem pathDist_lt_iff {r : ℝ≥0∞} : L.pathDist x y < r ↔
    ∃ γ a b, L.Adm γ a b ∧ γ a = x ∧ γ b = y ∧ L.len γ a b < r := by
  simp only [pathDist, iInf_lt_iff, exists_prop]

theorem le_pathDist_iff {r : ℝ≥0∞} : r ≤ L.pathDist x y ↔
    ∀ γ a b, L.Adm γ a b → γ a = x → γ b = y → r ≤ L.len γ a b := by
  simp only [pathDist, le_iInf_iff]

variable (L)

theorem pathDist_self (x : X) : L.pathDist x x = 0 :=
  nonpos_iff_eq_zero.1 <| (pathDist_le_len (L.adm_const x (le_refl (0 : ℝ)))).trans_eq
    (L.len_const x le_rfl)

/-- The triangle inequality for the distance of a nonsymmetric length structure. -/
theorem pathDist_triangle (x y z : X) :
    L.pathDist x z ≤ L.pathDist x y + L.pathDist y z := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hε2 : ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  obtain ⟨γ, a, b, hγ, rfl, hγb, hγl⟩ := pathDist_lt_iff.1
    (ENNReal.lt_add_right (ENNReal.add_lt_top.1 hfin).1.ne hε2)
  obtain ⟨δ, c, d, hδ, hδc, rfl, hδl⟩ := pathDist_lt_iff.1
    (ENNReal.lt_add_right (ENNReal.add_lt_top.1 hfin).2.ne hε2)
  -- the second path, read after the first one
  have hab := L.le_of_adm hγ
  have hcd := L.le_of_adm hδ
  have e1 : 1 * b + (c - b) = c := by ring
  have e2 : 1 * (b + (d - c)) + (c - b) = d := by ring
  have hδ' : L.Adm δ (1 * b + (c - b)) (1 * (b + (d - c)) + (c - b)) := by rwa [e1, e2]
  have h1 := L.adm_comp_affine one_pos hδ'
  have h2 := L.len_comp_affine one_pos hδ'
  rw [e1, e2] at h2
  let σ : ℝ → X := fun t => if t ≤ b then γ t else δ (1 * t + (c - b))
  have h3 : EqOn γ σ (Icc a b) := fun t ht => (ite_eq_left ht.2).symm
  have h4 : EqOn (fun t => δ (1 * t + (c - b))) σ (Icc b (b + (d - c))) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | hlt
    · refine Eq.trans ?_ (ite_eq_left le_rfl).symm
      change δ (1 * b + (c - b)) = γ b
      rw [e1, hγb, hδc]
    · exact (ite_eq_right (not_le.2 hlt)).symm
  have hbd : b ≤ b + (d - c) := by linarith
  have h5 := L.adm_trans (L.adm_congr hγ h3) (L.adm_congr h1 h4)
  have h6 := pathDist_le_len h5
  rw [← h3 (left_mem_Icc.2 hab), ← h4 (right_mem_Icc.2 hbd), ← L.len_add_len h5 hab hbd,
    ← L.len_congr hγ h3, ← L.len_congr h1 h4, h2] at h6
  replace h6 : L.pathDist (γ a) (δ (1 * (b + (d - c)) + (c - b))) ≤ _ := h6
  rw [e2] at h6
  refine (h6.trans (add_le_add hγl.le hδl.le)).trans_eq ?_
  rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

/-- The compatibility with the topology: for a neighbourhood `U` of `x` the lengths of the
admissible paths from `x` to points outside `U` are bounded from below by a positive number. -/
def IsCompatible : Prop :=
  ∀ x : X, ∀ U ∈ 𝓝 x, ∃ ε > 0, ∀ γ a b, L.Adm γ a b → γ a = x → γ b ∉ U → ε ≤ L.len γ a b

variable {L}

theorem IsCompatible.eq_of_pathDist_eq_zero [T1Space X] (hL : L.IsCompatible)
    (h : L.pathDist x y = 0) : x = y := by
  by_contra hxy
  obtain ⟨ε, hε, h'⟩ := hL x {y}ᶜ (isOpen_compl_singleton.mem_nhds hxy)
  obtain ⟨γ, a, b, hγ, hx, hy, hlen⟩ := pathDist_lt_iff.1 (h.trans_lt hε)
  exact (h' γ a b hγ hx (by simp [hy])).not_gt hlen

/-! ### Climbing is harder than walking downhill -/

variable (L : LengthStructure X) {h : X → ℝ} {c : ℝ}

private theorem abs_sub_le (hh : ∀ x y, ENNReal.ofReal |h x - h y| ≤ L.pathEDist x y)
    {γ : ℝ → X} {a b : ℝ} (hγ : L.Adm γ a b) (hfin : L.len γ a b ≠ ∞) :
    |h (γ b) - h (γ a)| ≤ (L.len γ a b).toReal := by
  rw [abs_sub_comm]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1
    ((hh _ _).trans (LengthStructure.pathEDist_le_len hγ))

private theorem slope_nonneg {l u : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (h : |u| ≤ l) : 0 ≤ l + c * u := by
  have h1 := neg_abs_le u
  have h2 := abs_nonneg u
  nlinarith [hc.1, hc.2]

/-- Let `L` be a length structure and let `h` be a height function on `X` such that the heights of
two points differ at most by their distance, and let `0 ≤ c ≤ 1`. The effort for a path of finite
length is its length plus `c` times the increase of the height. -/
def slope (hh : ∀ x y, ENNReal.ofReal |h x - h y| ≤ L.pathEDist x y) (hc : c ∈ Icc (0 : ℝ) 1) :
    NonsymmetricLengthStructure X where
  Adm γ a b := L.Adm γ a b ∧ L.len γ a b ≠ ∞
  len γ a b := ENNReal.ofReal ((L.len γ a b).toReal + c * (h (γ b) - h (γ a)))
  le_of_adm hγ := L.le_of_adm hγ.1
  continuousOn_of_adm hγ := L.continuousOn_of_adm hγ.1
  adm_congr hγ e := ⟨L.adm_congr hγ.1 e, L.len_congr hγ.1 e ▸ hγ.2⟩
  len_congr hγ e := by
    have hab := L.le_of_adm hγ.1
    rw [L.len_congr hγ.1 e, e (left_mem_Icc.2 hab), e (right_mem_Icc.2 hab)]
  adm_const x _ _ hab := ⟨L.adm_const x hab, by simp [L.len_const x hab]⟩
  len_const x _ _ hab := by simp [L.len_const x hab]
  adm_mono hγ h1 h2 h3 := ⟨L.adm_mono hγ.1 h1 h2 h3,
    ne_top_of_le_ne_top hγ.2 (LengthStructure.len_mono hγ.1 h1 h2 h3)⟩
  adm_trans hγ hγ' := ⟨L.adm_trans hγ.1 hγ'.1, by
    rw [← L.len_add_len (L.adm_trans hγ.1 hγ'.1) (L.le_of_adm hγ.1) (L.le_of_adm hγ'.1)]
    exact ENNReal.add_ne_top.2 ⟨hγ.2, hγ'.2⟩⟩
  adm_comp_affine hα hγ := ⟨L.adm_comp_affine hα hγ.1, by
    rw [L.len_comp_affine hα hγ.1]; exact hγ.2⟩
  len_add_len {γ a b c'} hγ h1 h2 := by
    have hab := L.adm_mono hγ.1 le_rfl h1 h2
    have hbc := L.adm_mono hγ.1 h1 h2 le_rfl
    have fab := ne_top_of_le_ne_top hγ.2 (LengthStructure.len_mono hγ.1 le_rfl h1 h2)
    have fbc := ne_top_of_le_ne_top hγ.2 (LengthStructure.len_mono hγ.1 h1 h2 le_rfl)
    rw [← ENNReal.ofReal_add (slope_nonneg hc (abs_sub_le L hh hab fab))
      (slope_nonneg hc (abs_sub_le L hh hbc fbc)), ← L.len_add_len hγ.1 h1 h2,
      ENNReal.toReal_add fab fbc]
    congr 1; ring
  continuousOn_len {γ a b} hγ _ := by
    refine ENNReal.continuous_ofReal.comp_continuousOn (ContinuousOn.add ?_ ?_)
    · refine ENNReal.continuousOn_toReal.comp (L.continuousOn_len hγ.1 hγ.2) fun t ht =>
        ne_top_of_le_ne_top hγ.2 (LengthStructure.len_mono hγ.1 le_rfl ht.1 ht.2)
    · have h1 : LipschitzWith 1 (h ∘ L.toSpace.symm) := fun x y => by
        rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
        exact hh _ _
      have h2 := h1.continuous.comp_continuousOn (LengthStructure.continuousOn_toSpace hγ.1 hγ.2)
      exact continuousOn_const.mul (h2.sub continuousOn_const)
  len_comp_affine hα hγ := by rw [L.len_comp_affine hα hγ.1]

/-- The effort for the way from `x` to `y` is the distance plus `c` times the difference of the
heights. -/
theorem pathDist_slope (hh : ∀ x y, ENNReal.ofReal |h x - h y| ≤ L.pathEDist x y)
    (hc : c ∈ Icc (0 : ℝ) 1) (hxy : L.pathEDist x y ≠ ∞) :
    (slope L hh hc).pathDist x y =
      ENNReal.ofReal ((L.pathEDist x y).toReal + c * (h y - h x)) := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) ?_
  · have hε' : (ε : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
    obtain ⟨γ, a, b, hγ, rfl, rfl, hlen⟩ := LengthStructure.pathEDist_lt_iff.1
      (ENNReal.lt_add_right hxy hε')
    have htop : L.pathEDist (γ a) (γ b) + ε ≠ ∞ := ENNReal.add_ne_top.2 ⟨hxy, ENNReal.coe_ne_top⟩
    refine (pathDist_le_len (L := slope L hh hc) ⟨hγ, (hlen.trans_le le_top).ne⟩).trans ?_
    have h1 := ENNReal.toReal_mono htop hlen.le
    rw [ENNReal.toReal_add hxy ENNReal.coe_ne_top, ENNReal.coe_toReal] at h1
    change ENNReal.ofReal _ ≤ _
    rw [← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    linarith
  · refine le_pathDist_iff.2 fun γ a b hγ hx hy => ?_
    subst hx hy
    refine ENNReal.ofReal_le_ofReal (by
      gcongr
      · exact hγ.2
      · exact LengthStructure.pathEDist_le_len hγ.1)

end NonsymmetricLengthStructure

open NonsymmetricLengthStructure

/-- **Remark 2.2.6** (p. 33), the generalized setting: without the invariance of the length under
the reversal of paths, the infimum of the lengths of the admissible paths from `x` to `y` still
satisfies `d(x, x) = 0` and the triangle inequality, and for a length that is compatible with the
topology of a Hausdorff space the distance of different points is positive. If the length is
invariant under the reversal, then the distance is symmetric. -/
theorem remark_2_2_6 (L : NonsymmetricLengthStructure X) : (∀ x, L.pathDist x x = 0) ∧
    (∀ x y z, L.pathDist x z ≤ L.pathDist x y + L.pathDist y z) ∧
    (∀ [T2Space X], L.IsCompatible → ∀ x y, L.pathDist x y = 0 → x = y) ∧
    (L.IsReversible → ∀ x y, L.pathDist x y = L.pathDist y x) :=
  ⟨L.pathDist_self, L.pathDist_triangle, fun hL _ _ => hL.eq_of_pathDist_eq_zero,
    fun h x y => by rw [h.pathDist_eq, h.pathDist_eq, LengthStructure.pathEDist_comm]⟩

/-- **Remark 2.2.6** (p. 33), walking downhill may be easier than climbing uphill: for `0 ≤ c ≤ 1`
there is a nonsymmetric length structure on the line whose distance from `x` to `y` is
`(1 + c) (y - x)` if `x ≤ y` and `(1 - c) (x - y)` if `y ≤ x`. For `0 < c` this distance is not
symmetric. -/
theorem remark_2_2_6_uphill {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ L : NonsymmetricLengthStructure ℝ,
      (∀ x y, x ≤ y → L.pathDist x y = ENNReal.ofReal ((1 + c) * (y - x)) ∧
        L.pathDist y x = ENNReal.ofReal ((1 - c) * (y - x))) ∧
      (0 < c → ∀ x y, x < y → L.pathDist y x < L.pathDist x y) := by
  have hd (x y : ℝ) : (ofMetric ℝ).pathEDist x y = ENNReal.ofReal |x - y| := by
    rw [pathEDist_ofMetric, intrinsicEDist_eq_iInf_isCurveJoining, ← IsLengthSpace.edist_eq_iInf,
      edist_dist, Real.dist_eq]
  have key {x y : ℝ} (hxy : x ≤ y) :
      (slope (ofMetric ℝ) (h := id) (fun x y => (hd x y).ge) hc).pathDist x y =
        ENNReal.ofReal ((1 + c) * (y - x)) ∧
      (slope (ofMetric ℝ) (h := id) (fun x y => (hd x y).ge) hc).pathDist y x =
        ENNReal.ofReal ((1 - c) * (y - x)) := by
    constructor <;> rw [pathDist_slope _ _ _ (by rw [hd]; exact ENNReal.ofReal_ne_top), hd,
      ENNReal.toReal_ofReal (abs_nonneg _)] <;> congr 1
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]; simp only [id]; ring
    · rw [abs_of_nonneg (sub_nonneg.2 hxy)]; simp only [id]; ring
  refine ⟨_, fun x y => key, fun h0 x y hxy => ?_⟩
  rw [(key hxy.le).1, (key hxy.le).2]
  have := sub_pos.2 hxy
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)

end MetricGeometry
