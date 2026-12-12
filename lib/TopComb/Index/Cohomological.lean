module

public import TopComb.Index.Height
public import TopComb.Cohomology.Projective.Detection
public import TopComb.Index.OddSphereMap

@[expose] public section

/-!
# Cohomological index of a free involution

`cohomIndex τ hi` is the Stiefel–Whitney height `Z2.ht` of the action associated to the
involution `τ`. Its characteristic class is that of the canonical orbit double cover.
The values lie in `WithBot ℕ∞`: the empty space has value `⊥`, representing `-1`, and
unbounded height has value `⊤`. `coindex τ hi` is the numerical coindex of the same action.

The inequalities `coindex ≤ cohomIndex` and the bounds supplied by odd maps to and from
spheres express the cohomological index conventions of Section 2.2 of arXiv:2106.14677.
`Height.power w n` denotes `w^(n+1)`, so `cohomIndex_le_iff_power` characterizes the
cohomological index by the first vanishing positive power of the orbit cover's class.
An odd map to the unit sphere of `ℝⁿ` bounds the cohomological index strictly below `n`
(`OddSphereMap.cohomIndex_lt`), including the empty sphere at `n = 0`.
-/

noncomputable section

namespace TopComb

variable {X : Type} [TopologicalSpace X] {τ : X → X}

/-- The cohomological index of an involution, using its associated action of the integer units.
For free continuous involutions this is the Stiefel–Whitney height of the orbit double cover
(Section 2.2 of arXiv:2106.14677). -/
def cohomIndex (τ : X → X) (hi : Function.Involutive τ) : WithBot ℕ∞ :=
  letI := Z2.ofInvolution τ hi
  Z2.ht X

/-- The coindex of an involution: the largest dimension of an antipodal sphere admitting an
equivariant map to the space, with values `-1` for the empty space and `⊤` for unbounded coindex
(Section 2.2 of arXiv:2106.14677). -/
def coindex (τ : X → X) (hi : Function.Involutive τ) : WithBot ℕ∞ :=
  letI := Z2.ofInvolution τ hi
  Z2.coind X

theorem cohomIndex_eq_bot_iff (hi : Function.Involutive τ) :
    cohomIndex τ hi = ⊥ ↔ IsEmpty X := by
  let := Z2.ofInvolution τ hi
  exact Z2.ht_eq_bot_iff

theorem coindex_eq_bot_iff (hi : Function.Involutive τ) :
    coindex τ hi = ⊥ ↔ IsEmpty X := by
  let := Z2.ofInvolution τ hi
  exact Z2.coind_eq_bot_iff

@[simp] theorem cohomIndex_of_isEmpty [IsEmpty X] (hi : Function.Involutive τ) :
    cohomIndex τ hi = ⊥ := (cohomIndex_eq_bot_iff hi).mpr inferInstance

@[simp] theorem coindex_of_isEmpty [IsEmpty X] (hi : Function.Involutive τ) :
    coindex τ hi = ⊥ := (coindex_eq_bot_iff hi).mpr inferInstance

/-- A sphere map bounds the numerical coindex from below. -/
theorem CoindexGE.le_coindex {n : ℕ} (h : CoindexGE τ n) (hi : Function.Involutive τ) :
    (n : WithBot ℕ∞) ≤ coindex τ hi := by
  let := Z2.ofInvolution τ hi
  exact ((Z2.coindexGE_ofInvolution_iff hi).mpr h).le_coind

theorem le_coindex_iff (hi : Function.Involutive τ) (hc : Continuous τ) {n : ℕ} :
    (n : WithBot ℕ∞) ≤ coindex τ hi ↔ CoindexGE τ n := by
  let := Z2.ofInvolution τ hi
  let := Z2.continuousConstSMul_ofInvolution hi hc
  exact Z2.le_coind_iff.trans (Z2.coindexGE_ofInvolution_iff hi)

variable [T2Space X]

/-- The orbit map of a free continuous involution is a principal double cover. No compactness
or local compactness of the space is required (Section 2.2 of arXiv:2106.14677). -/
theorem cohomIndex_orbitCover (hi : Function.Involutive τ) (hc : Continuous τ)
    (hf : ∀ x, τ x ≠ x) :
    letI := Z2.ofInvolution τ hi
    IsQuotientCoveringMap (Z2.orbitMap X) ℤˣ := by
  let := Z2.ofInvolution τ hi
  let := Z2.continuousConstSMul_ofInvolution hi hc
  let := Z2.isCancelSMul_ofInvolution hi hf
  exact Z2.isQuotientCoveringMap_orbitMap

/-- The first Stiefel–Whitney class of the canonical orbit double cover of a free continuous
involution (Section 2.2 of arXiv:2106.14677). -/
def involutionClass (τ : C(X, X)) (hi : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) :
    Height.H (OrbitCover.Base τ) 1 :=
  letI := Z2.ofInvolution τ hi
  Height.DoubleCover.w₁ (OrbitCover.principal τ hi hf)

/-- The cohomological index is at most `n` precisely when the `(n+1)`-st power of the
characteristic class of the orbit cover vanishes (Section 2.2 of arXiv:2106.14677). -/
theorem cohomIndex_le_iff_power (hi : Function.Involutive τ) (hc : Continuous τ)
    (hf : ∀ x, τ x ≠ x) {n : ℕ} :
    cohomIndex τ hi ≤ n ↔
      Height.power (involutionClass ⟨τ, hc⟩ hi hf) n = 0 := by
  let := Z2.ofInvolution τ hi
  let := Z2.continuousConstSMul_ofInvolution hi hc
  let := Z2.isCancelSMul_ofInvolution hi hf
  exact Z2.ht_le_iff.trans (Z2.heightLE_ofInvolution_iff ⟨τ, hc⟩ hi hf)

/-- A lower cohomological index bound means nonemptiness and nonvanishing of every positive
power through that dimension (Section 2.2 of arXiv:2106.14677). -/
theorem le_cohomIndex_iff_power (hi : Function.Involutive τ) (hc : Continuous τ)
    (hf : ∀ x, τ x ≠ x) {n : ℕ} :
    (n : WithBot ℕ∞) ≤ cohomIndex τ hi ↔ Nonempty X ∧
      ∀ j < n, Height.power (involutionClass ⟨τ, hc⟩ hi hf) j ≠ 0 := by
  let := Z2.ofInvolution τ hi
  let := Z2.continuousConstSMul_ofInvolution hi hc
  let := Z2.isCancelSMul_ofInvolution hi hf
  exact Z2.le_ht_iff.trans (Z2.heightGE_ofInvolution_iff ⟨τ, hc⟩ hi hf)

/-- An odd map from `S^n` bounds the cohomological index from below
(Section 2.2 and Theorem 2 of arXiv:2106.14677). -/
theorem CoindexGE.le_cohomIndex {n : ℕ} (h : CoindexGE τ n) (hi : Function.Involutive τ)
    (hc : Continuous τ) (hf : ∀ x, τ x ≠ x) :
    (n : WithBot ℕ∞) ≤ cohomIndex τ hi := by
  let := Z2.ofInvolution τ hi
  let := Z2.continuousConstSMul_ofInvolution hi hc
  let := Z2.isCancelSMul_ofInvolution hi hf
  have hs : Z2.CoindexGE X n := (Z2.coindexGE_ofInvolution_iff hi).mpr h
  have hp := Z2.isQuotientCoveringMap_orbitMap (X := X)
  exact Z2.HeightGE.le_ht ((Z2.heightGE_iff_of_cover hp).mpr
    ⟨h.nonempty, fun j hj => Geometry.cover_power_of_coindex hp hs hj⟩)

/-- An odd map to `S^n` bounds the cohomological index from above
(Section 2.2 and Theorems 3–4 of arXiv:2106.14677). -/
theorem IndexLE.cohomIndex_le {n : ℕ} (h : IndexLE τ n) (hi : Function.Involutive τ)
    (hc : Continuous τ) (hf : ∀ x, τ x ≠ x) :
    cohomIndex τ hi ≤ n := by
  let := Z2.ofInvolution τ hi
  let := Z2.continuousConstSMul_ofInvolution hi hc
  let := Z2.isCancelSMul_ofInvolution hi hf
  exact Z2.ht_le_iff.mpr ((Z2.indexLE_ofInvolution_iff hi).mpr h).heightLE

/-- The coindex is bounded above by the cohomological index of a free continuous involution
(Section 2.2 and Theorem 2 of arXiv:2106.14677). -/
theorem coindex_le_cohomIndex (hi : Function.Involutive τ) (hc : Continuous τ)
    (hf : ∀ x, τ x ≠ x) : coindex τ hi ≤ cohomIndex τ hi := by
  exact Z2.le_of_forall_natCast_le fun n hn =>
    ((le_coindex_iff hi hc).mp hn).le_cohomIndex hi hc hf

/-- An odd map to the unit sphere of `ℝⁿ` bounds the cohomological index strictly below `n`;
for `n = 0` the space is empty and its index is `-1` (Section 2.2 and Remark 3.1 of
arXiv:2106.14677). Freeness of the involution follows from the odd map. -/
theorem OddSphereMap.cohomIndex_lt {n : ℕ} (h : OddSphereMap τ n) (hi : Function.Involutive τ)
    (hc : Continuous τ) : cohomIndex τ hi < n := by
  cases n with
  | zero =>
    let := h.isEmpty
    rw [cohomIndex_of_isEmpty]
    exact WithBot.bot_lt_coe _
  | succ n =>
    refine ((oddSphereMap_succ_iff.mp h).cohomIndex_le hi hc h.ne_fixed).trans_lt ?_
    exact_mod_cast Nat.lt_succ_self n

end TopComb
