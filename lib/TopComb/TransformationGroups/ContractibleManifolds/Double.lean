module

public import TopComb.TransformationGroups.ComplementaryDimensionSectionVanKampen
public import TopComb.TransformationGroups.HomogeneousRetract

/-!
# The double of a compact contractible manifold

Let `X` be a compact `(m + 1)`-manifold with boundary and `φ : X → [0, ∞)` a continuous function
with `φ⁻¹(0) = ∂X`. The space `{(w, x) ∈ ℝ × X | |w| = φ(x)}` consists of two copies of `X` with the
same boundary: it is the double of `X`. It is the model `TopComb.ComplementaryModel` for the
representation of `O(1)` on `ℝ`.

* `TopComb.IsManifoldWithBoundaryOfDim.exists_collarFunction`: a function `φ` that is the collar
  coordinate near the boundary.
* `TopComb.DoubleModel`: the double, with the height function `TopComb.DoubleModel.height`.
* `TopComb.DoubleModel.isLocallyEuclidean`, `TopComb.DoubleModel.isIntCohomologySphere`,
  `TopComb.DoubleModel.simplyConnectedSpace`: for a compact contractible `X` with path connected
  boundary the double is a simply connected closed manifold that is a cohomology sphere.
* `TopComb.IsManifoldWithBoundaryOfDim.isIntCohomologySphere_manifoldBoundary`: the boundary of a
  compact acyclic `(m + 1)`-manifold is an integral cohomology `m`-sphere, for `m ≥ 1`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace MulAction TauCeti Metric

namespace TopComb

section CollarFunction

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] {m : ℕ}

/-- **The collar coordinate as a function.** On a compact manifold with boundary there are a collar
`c` of the boundary and a continuous function `φ ≥ 0` with `φ⁻¹(0) = ∂X` such that `φ(c(b, t)) = t`
for `t ≤ 1/2`, and all points with `φ < 1/2` lie in the collar. -/
theorem IsManifoldWithBoundaryOfDim.exists_collarFunction (h : IsManifoldWithBoundaryOfDim X m) :
    ∃ (c : manifoldBoundary X m × Ico (0 : ℝ) 1 → X) (φ : X → ℝ),
      IsCollar (Subtype.val : manifoldBoundary X m → X) c ∧ Continuous φ ∧ (∀ x, 0 ≤ φ x) ∧
      (∀ x, φ x = 0 ↔ x ∈ manifoldBoundary X m) ∧ (∀ p, φ (c p) = min (p.2 : ℝ) (1 / 2)) ∧
      ∀ x, φ x < 1 / 2 → x ∈ range c := by
  classical
  obtain ⟨c, hc⟩ := h.exists_isCollar
  have : CompactSpace (manifoldBoundary X m) :=
    isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary h).isCompact
  let e := hc.isOpenEmbedding.isEmbedding.toHomeomorph
  let φ : X → ℝ := fun x => if hx : x ∈ range c then min ((e.symm ⟨x, hx⟩).2 : ℝ) (1 / 2) else 1 / 2
  have h₁ : ∀ p, φ (c p) = min (p.2 : ℝ) (1 / 2) := fun p => by
    have h₂ : e.symm ⟨c p, mem_range_self p⟩ = p := e.symm_apply_apply p
    simp only [φ, mem_range_self, dite_true]
    rw [h₂]
  have h₂ : ∀ x, x ∉ range c → φ x = 1 / 2 := fun x hx => dite_eq_right hx
  have h₀ : ∀ x, x ∈ manifoldBoundary X m → φ x = 0 := fun x hx => by
    have h₃ : c (⟨x, hx⟩, ⟨0, by norm_num⟩) = x := hc.apply_zero ⟨x, hx⟩
    rw [← h₃, h₁]
    norm_num
  refine ⟨c, φ, hc, continuous_iff_continuousAt.2 fun x => ?_, fun x => ?_, fun x => ⟨?_, h₀ x⟩,
    h₁, fun x hx => by_contra fun hn => by rw [h₂ x hn] at hx; exact lt_irrefl _ hx⟩
  · by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [← hc.isOpenEmbedding.continuousAt_iff]
      have h₃ : φ ∘ c = fun p => min (p.2 : ℝ) (1 / 2) := funext h₁
      rw [h₃]
      fun_prop
    · let K : Set X := c '' {p | (p.2 : ℝ) ≤ 1 / 2}
      have hK : IsClosed K := by
        have h₃ : K = range fun p : manifoldBoundary X m × Icc (0 : ℝ) (1 / 2) =>
            c (p.1, ⟨p.2, p.2.2.1, p.2.2.2.trans_lt (by norm_num)⟩) := by
          ext y
          constructor
          · rintro ⟨p, hp, rfl⟩
            exact ⟨(p.1, ⟨p.2, p.2.2.1, hp⟩), rfl⟩
          · rintro ⟨p, rfl⟩
            exact ⟨_, p.2.2.2, rfl⟩
        rw [h₃]
        refine (isCompact_range (hc.isOpenEmbedding.continuous.comp ?_)).isClosed
        fun_prop
      have hxK : Kᶜ ∈ 𝓝 x := hK.isOpen_compl.mem_nhds fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩
      refine (continuousAt_const (y := (1 / 2 : ℝ))).congr ?_
      filter_upwards [hxK] with y hy
      by_cases hy' : y ∈ range c
      · obtain ⟨p, rfl⟩ := hy'
        rw [h₁, min_eq_right]
        exact (not_le.1 fun hp => hy ⟨p, hp, rfl⟩).le
      · exact (h₂ y hy').symm
  · by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [h₁]
      exact le_min p.2.2.1 (by norm_num)
    · rw [h₂ x hx]
      norm_num
  · intro hx
    by_cases hx' : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx'
      rw [h₁] at hx
      have h₃ : (p.2 : ℝ) = 0 := by
        rcases min_choice (p.2 : ℝ) (1 / 2) with h₄ | h₄
        · rw [← h₄, hx]
        · rw [h₄] at hx
          norm_num at hx
      have h₄ : p = (p.1, ⟨0, by norm_num⟩) := Prod.ext rfl (Subtype.ext h₃)
      rw [h₄, hc.apply_zero]
      exact p.1.2
    · rw [h₂ x hx'] at hx
      norm_num at hx

end CollarFunction

/-- The representation of `O(1)` on `ℝ`. -/
abbrev signRep : Matrix.orthogonalGroup (Fin 1) ℝ →* Matrix.orthogonalGroup (Fin 1) ℝ :=
  MonoidHom.id _

/-- The representation of `O(1)` is transitive on the unit vectors `±1`. -/
theorem exists_orthogonalOp_signRep_eq (u v : EuclideanSpace ℝ (Fin 1)) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) : ∃ g, orthogonalOp signRep g u = v := by
  have h : ∀ w : EuclideanSpace ℝ (Fin 1), ‖w‖ = 1 → w 0 = 1 ∨ w 0 = -1 := fun w hw => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
      Real.norm_eq_abs] at hw
    exact (abs_eq zero_le_one).1 hw
  have h₁ : u = v ∨ -u = v := by
    rcases h u hu with h₁ | h₁ <;> rcases h v hv with h₂ | h₂
    · exact .inl (PiLp.ext fun i => by rw [Subsingleton.elim i 0, h₁, h₂])
    · exact .inr (PiLp.ext fun i => by rw [Subsingleton.elim i 0, PiLp.neg_apply, h₁, h₂])
    · exact .inr (PiLp.ext fun i => by rw [Subsingleton.elim i 0, PiLp.neg_apply, h₁, h₂, neg_neg])
    · exact .inl (PiLp.ext fun i => by rw [Subsingleton.elim i 0, h₁, h₂])
  rcases h₁ with rfl | rfl
  · exact ⟨1, by rw [orthogonalOp_one]; rfl⟩
  · refine ⟨-1, ?_⟩
    change Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
      ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) u = -u
    rw [show ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = -1 from rfl,
      map_neg, map_one]
    rfl

/-- **The double of `X`**: the space of the `(w, x) ∈ ℝ × X` with `|w| = φ(x)`, for a function
`φ ≥ 0` that vanishes exactly on the boundary of `X`. -/
abbrev DoubleModel {X : Type*} (φ : X → ℝ) : Type _ := ComplementaryModel signRep φ

namespace DoubleModel

variable {X : Type} {φ : X → ℝ}

/-- The coordinate `w` of the point `(w, x)` of the double. -/
def height (p : DoubleModel φ) : ℝ := p.vec 0

theorem abs_height (p : DoubleModel φ) : |height p| = φ p.base := by
  rw [← p.norm_vec, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem ext_height {p q : DoubleModel φ} (h₁ : height p = height q) (h₂ : p.base = q.base) :
    p = q :=
  ComplementaryModel.ext (PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact h₁) h₂

/-- The point `(w, x)` of the double. -/
def ofHeight (w : ℝ) (x : X) (h : |w| = φ x) : DoubleModel φ :=
  ComplementaryModel.mk (EuclideanSpace.single 0 w) x (by rw [PiLp.norm_single]; exact h)

@[simp] theorem height_ofHeight (w : ℝ) (x : X) (h : |w| = φ x) :
    height (ofHeight w x h) = w := by
  simp [height, ofHeight]

@[simp] theorem base_ofHeight (w : ℝ) (x : X) (h : |w| = φ x) : (ofHeight w x h).base = x := rfl

variable [TopologicalSpace X]

@[fun_prop] theorem continuous_height : Continuous (height : DoubleModel φ → ℝ) :=
  (PiLp.continuous_apply 2 _ 0).comp ComplementaryModel.continuous_vec

theorem continuous_ofHeight {P : Type*} [TopologicalSpace P] {w : P → ℝ} {x : P → X}
    (hw : Continuous w) (hx : Continuous x) (h : ∀ p, |w p| = φ (x p)) :
    Continuous fun p => ofHeight (w p) (x p) (h p) :=
  ComplementaryModel.continuous_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    rw [Subsingleton.elim i 0]
    simpa using hw)) hx _

/-- **The upper half of the double** is a copy of `X`. -/
def upperHomeomorph (hφ : Continuous φ) (hφ₀ : ∀ x, 0 ≤ φ x) :
    X ≃ₜ {p : DoubleModel φ | 0 ≤ height p} where
  toFun x := ⟨ofHeight (φ x) x (abs_of_nonneg (hφ₀ x)),
    (hφ₀ x).trans_eq (height_ofHeight _ x (abs_of_nonneg (hφ₀ x))).symm⟩
  invFun p := p.1.base
  left_inv _ := rfl
  right_inv p := Subtype.ext (ext_height ((height_ofHeight _ p.1.base (abs_of_nonneg (hφ₀ _))).trans
    ((abs_height p.1).symm.trans (abs_of_nonneg p.2))) rfl)
  continuous_toFun := (continuous_ofHeight hφ continuous_id
    fun x => abs_of_nonneg (hφ₀ x)).subtype_mk _
  continuous_invFun := ComplementaryModel.continuous_base.comp continuous_subtype_val

variable [T2Space X] [CompactSpace X] {m : ℕ} (hφ : Continuous φ) (hφ₀ : ∀ x, 0 ≤ φ x)
  (hX : IsManifoldWithBoundaryOfDim X m) (hB : ∀ x, φ x = 0 ↔ x ∈ manifoldBoundary X m)
include hφ hφ₀ hX hB

omit [T2Space X] [CompactSpace X] in
/-- **The double is a manifold without boundary.** -/
theorem isLocallyEuclidean : Cech.IsLocallyEuclidean (m + 1) (DoubleModel φ) :=
  Cech.isLocallyEuclidean_iff.2 fun p => Nat.add_comm 1 m ▸
    ComplementaryModel.isLocallyEuclideanAt hφ hφ₀
      (ComplementaryModel.hasBoundaryCharts_of_isManifoldWithBoundaryOfDim hX hB) p

/-- **The double of an acyclic manifold is a cohomology sphere.** -/
theorem isIntCohomologySphere (hXa : Cech.IsAcyclic X) :
    Cech.IsIntCohomologySphere (DoubleModel φ) (m + 1) :=
  Nat.add_comm 1 m ▸ ComplementaryModel.isIntCohomologySphere hφ hφ₀ hX hB hXa

/-- **The double of a simply connected manifold with path connected boundary is simply
connected.** -/
theorem simplyConnectedSpace [SimplyConnectedSpace X] [PathConnectedSpace (manifoldBoundary X m)] :
    SimplyConnectedSpace (DoubleModel φ) := by
  have : CompactSpace (manifoldBoundary X m) :=
    isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
  obtain ⟨c, hc⟩ := hX.exists_isCollar
  exact ComplementaryModel.simplyConnectedSpace hφ hφ₀ hB hc

end DoubleModel

/-- **The boundary of an acyclic manifold is a cohomology sphere**: the boundary of a compact
acyclic `(m + 1)`-manifold, `m ≥ 1`, is an integral Čech cohomology `m`-sphere. It is the fixed
point set of the involution of the double. -/
theorem IsManifoldWithBoundaryOfDim.isIntCohomologySphere_manifoldBoundary {X : Type}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] {m : ℕ}
    (hX : IsManifoldWithBoundaryOfDim X m) (hXa : Cech.IsAcyclic X) (hm : m ≠ 0) :
    Cech.IsIntCohomologySphere (manifoldBoundary X m) m := by
  obtain ⟨φ, hφ, hφ₀, hB⟩ := hX.exists_boundaryFunction hXa
  have hG := isFiniteDimRealLieGroup_orthogonalGroup 1
  have := hX.secondCountableTopology
  have : CompactSpace (DoubleModel φ) := ComplementaryModel.compactSpace hφ
  have : ContinuousSMul _ (DoubleModel φ) := ComplementaryModel.continuousSMul continuous_id
  have h := ComplementaryModel.isComplementaryAction hG continuous_id
    exists_orthogonalOp_signRep_eq hX hXa hφ hφ₀ hB
  exact (h.isIntCohomologySphere_fixedPoints hG hm).of_homeomorph
    ((Homeomorph.setCongr (t := {x | φ x = 0}) (Set.ext fun x => (hB x).symm)).trans
      (show {x // φ x = 0} ≃ₜ _ from
        ComplementaryModel.fixedPointsHomeomorph exists_orthogonalOp_signRep_eq)).symm

end TopComb
