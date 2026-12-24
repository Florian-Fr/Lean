module

public import TopComb.TransformationGroups.OverHigherDisksFrameMaps
public import TopComb.TransformationGroups.OverHigherDisksPairs
public import TopComb.TransformationGroups.OverHigherDisksFrames
public import TopComb.TransformationGroups.SelfEquivalenceTrivial
public import TopComb.CompactLie.LieBridge

/-!
# Corollary V.7.3 for the groups of the diagonal action of `U(n)`

For Exercise V.9 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 295. For `n ≥ 2` let `G = U(n)`, `H = U(n-2)` the subgroup fixing `e₀` and `e₁`
(`TopComb.pairStabilizer`) and `K = U(n-1)` the subgroup fixing `e₀` (`TopComb.lineStabilizer`).
Then `N(H)/H ≅ U(2)` (`TopComb.normalizerUnitaryEquiv`), and
`S = (N(H) ∩ N(K))/H` corresponds to the subgroup `U(1) × U(1)` of diagonal matrices
(`TopComb.normalizerUnitaryEquiv_mem_diagonalTorus_iff`).

The diagonal action has orbit type `U(n)/U(n-2)` over the interior of `D³` and `U(n)/U(n-1)` over
`S²` (`TopComb.diagonalStructure_of_norm_lt`, `TopComb.diagonalStructure_of_norm_eq_one`).

For `X = D³` with its collar of `S²` and the constant map `τ = S`, Corollary V.7.3 identifies the
self-equivalences over `D³` up to homotopy with
`[D³, S²; U(2), U(1) × U(1)] ≅ π₃(U(2)) ≅ ℤ`
(`TopComb.nonempty_homotopyGroup_equiv_selfEquivalenceClasses`).
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix Module Topology
open scoped Manifold ContDiff TopComb.SecondClassification

namespace TopComb

open DiagonalSphere

variable {n : ℕ}

/-! ### `U(n)` is a Lie group -/

variable (n) in
/-- `U(n)` in the group of units of the real endomorphisms of `ℂⁿ`. -/
def unitaryFinToUnits :
    unitaryGroup (Fin n) ℂ →* (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n))ˣ :=
  (Units.map
    { toFun := fun A => (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).restrictScalars ℝ
      map_one' := by ext1 v; simp
      map_mul' := fun A B => by ext1 v; simp }).comp Unitary.toUnits

variable (n) in
/-- **`U(n)` is a Lie group**, as a closed subgroup of the general linear group of `ℂⁿ` over
`ℝ`. -/
theorem isFiniteDimRealLieGroup_unitaryGroup_fin :
    TopologicalGroup.IsFiniteDimRealLieGroup (unitaryGroup (Fin n) ℂ) := by
  let ψ := unitaryFinToUnits n
  have hL : Continuous fun A : Matrix (Fin n) (Fin n) ℂ =>
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).restrictScalars ℝ :=
    LinearMap.continuous_of_finiteDimensional
      ((ContinuousLinearMap.restrictScalarsₗ ℂ (EuclideanSpace ℂ (Fin n))
        (EuclideanSpace ℂ (Fin n)) ℝ ℂ).restrictScalars ℝ ∘ₗ
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.restrictScalars ℝ)
  have hψ : Continuous ψ :=
    Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr (hL.comp continuous_subtype_val)
  have hinj : Injective ψ := fun a b h => by
    have h' : (ψ a).1 = (ψ b).1 := by rw [h]
    refine Subtype.ext ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective ?_)
    ext1 v
    exact congrArg (fun f : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) => f v) h'
  have hcl : IsClosed (SetLike.coe ψ.range) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range hψ).isClosed
  let J := 𝓘(ℝ, EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n))
  obtain ⟨d⟩ :=
    TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := J) hcl
  let _ := d.chartedSpace
  have _ := d.lieGroup
  exact (isFiniteDimRealLieGroup_of_lieGroup
    𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := J) ψ.range).toSubmodule)
      ψ.range).of_continuousMulEquiv
    (ContinuousMonoidHom.equivRangeOfIsEmbedding ⟨ψ, hψ⟩ (hψ.isClosedEmbedding hinj).isEmbedding)

open unitInterval

/-! ### The subgroups `U(n-2) ⊆ U(n-1)` of `U(n)` -/

/-- The projection `diag(1, 0)`. -/
def firstProjection : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, 0]

theorem firstProjection_mul_self : firstProjection * firstProjection = firstProjection := by
  rw [firstProjection, diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

theorem conjTranspose_firstProjection : firstProjectionᴴ = firstProjection := by
  rw [firstProjection, diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp

variable (n) in
/-- **The subgroup `{g ∈ U(n) | g E Q = E Q}`**, `E = (e₀, e₁)`: the matrices fixing the columns of
`E Q`. -/
def frameStabilizer (Q : Matrix (Fin 2) (Fin 2) ℂ) : Subgroup (unitaryGroup (Fin n) ℂ) where
  carrier := {g | g.1 * (twoFrame n * Q) = twoFrame n * Q}
  one_mem' := Matrix.one_mul _
  mul_mem' {g h} hg hh := by
    have hg' : g.1 * (twoFrame n * Q) = twoFrame n * Q := hg
    have hh' : h.1 * (twoFrame n * Q) = twoFrame n * Q := hh
    change g.1 * h.1 * (twoFrame n * Q) = twoFrame n * Q
    rw [Matrix.mul_assoc, hh', hg']
  inv_mem' {g} hg := by
    have hg' : g.1 * (twoFrame n * Q) = twoFrame n * Q := hg
    change g.1ᴴ * (twoFrame n * Q) = twoFrame n * Q
    conv_lhs => rw [← hg', ← Matrix.mul_assoc, unitaryGroup_conjTranspose_mul, Matrix.one_mul]

theorem mem_frameStabilizer {Q : Matrix (Fin 2) (Fin 2) ℂ} {g : unitaryGroup (Fin n) ℂ} :
    g ∈ frameStabilizer n Q ↔ g.1 * (twoFrame n * Q) = twoFrame n * Q :=
  Iff.rfl

theorem isClosed_frameStabilizer (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    IsClosed (frameStabilizer n Q : Set (unitaryGroup (Fin n) ℂ)) :=
  isClosed_eq (continuous_subtype_val.matrix_mul continuous_const) continuous_const

/-- For a hermitian projection `Q` the matrices fixed by the stabilizer of `E Q` are the
`E Q M`. -/
theorem eq_of_fixed_frameStabilizer (hn : 2 ≤ n) {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Qᴴ = Q)
    (hQ2 : Q * Q = Q) {A : Matrix (Fin n) (Fin 2) ℂ}
    (hA : ∀ g ∈ frameStabilizer n Q, g.1 * A = A) :
    A = twoFrame n * (Q * ((twoFrame n)ᴴ * A)) := by
  obtain ⟨g, hg⟩ := exists_unitary_reflection hn hQ hQ2
  have hg' : (-g).1 = (2 : ℂ) • (twoFrame n * Q * (twoFrame n)ᴴ) - 1 := by
    change -g.1 = _
    rw [hg, neg_sub]
  have h1 := hA (-g) (by
    rw [mem_frameStabilizer, hg', Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (twoFrame n)ᴴ, conjTranspose_twoFrame_mul hn,
      Matrix.one_mul, Matrix.mul_assoc, hQ2]
    module)
  rw [hg', Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_assoc] at h1
  have h2 : (2 : ℂ) • (twoFrame n * (Q * ((twoFrame n)ᴴ * A))) = (2 : ℂ) • A := by
    rw [two_smul ℂ A]
    exact sub_eq_iff_eq_add.1 h1
  exact (smul_right_injective _ two_ne_zero h2).symm

theorem inv_mul_mul_cancel (g : unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin 2) ℂ) :
    (g⁻¹).1 * (g.1 * A) = A := by
  change g.1ᴴ * (g.1 * A) = A
  rw [← Matrix.mul_assoc, unitaryGroup_conjTranspose_mul, Matrix.one_mul]

/-- If `c = Q c = c Q` and `cᴴ c = Q` for a hermitian projection `Q`, then `c cᴴ = Q`. -/
theorem mul_conjTranspose_eq_of_corner {Q c : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Qᴴ = Q)
    (hQ2 : Q * Q = Q) (h1 : Q * c = c) (h2 : c * Q = c) (h3 : cᴴ * c = Q) : c * cᴴ = Q := by
  have h1' : cᴴ * Q = cᴴ := by
    conv_rhs => rw [← h1, conjTranspose_mul, hQ]
  have h2' : Q * cᴴ = cᴴ := by
    conv_rhs => rw [← h2, conjTranspose_mul, hQ]
  have hq : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hQ2, Matrix.one_mul, sub_self, sub_zero]
  have h4 : (cᴴ + (1 - Q)) * (c + (1 - Q)) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h3, hq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, h1, h1']
    simp
  have h5 := mul_eq_one_comm.1 h4
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hq, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, h2, h2', sub_self, sub_self, add_zero, zero_add] at h5
  have h6 : c * cᴴ + (1 - Q) = Q + (1 - Q) := by rw [h5, add_sub_cancel]
  exact add_right_cancel h6

/-- **The normalizer of the stabilizer of `E Q`**, `Q` a hermitian projection:
`g ∈ N ↔ g E Q = E (Q a)` for some matrix `a`. -/
theorem mem_normalizer_frameStabilizer_iff (hn : 2 ≤ n) {Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : Qᴴ = Q) (hQ2 : Q * Q = Q) (g : unitaryGroup (Fin n) ℂ) :
    g ∈ Subgroup.normalizer (frameStabilizer n Q : Set (unitaryGroup (Fin n) ℂ)) ↔
      ∃ a, g.1 * (twoFrame n * Q) = twoFrame n * (Q * a) := by
  have hsub : ∀ (g : unitaryGroup (Fin n) ℂ) a,
      g.1 * (twoFrame n * Q) = twoFrame n * (Q * a) →
        ∀ h ∈ frameStabilizer n Q, g⁻¹ * h * g ∈ frameStabilizer n Q := fun g a ha h hh => by
    have h1 : h.1 * (g.1 * (twoFrame n * Q)) = g.1 * (twoFrame n * Q) := by
      rw [ha, ← Matrix.mul_assoc (twoFrame n), ← Matrix.mul_assoc h.1,
        mem_frameStabilizer.1 hh]
    rw [mem_frameStabilizer]
    change (g⁻¹).1 * h.1 * g.1 * (twoFrame n * Q) = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, inv_mul_mul_cancel]
  constructor
  · intro hg
    refine ⟨_, eq_of_fixed_frameStabilizer hn hQ hQ2 fun h hh => ?_⟩
    have h1 : g⁻¹ * h * g ∈ frameStabilizer n Q := by
      have h2 := (Subgroup.mem_normalizer_iff.1 (inv_mem hg) h).1 hh
      rwa [inv_inv] at h2
    have h3 : h * g = g * (g⁻¹ * h * g) := by group
    have h4 : h.1 * g.1 = g.1 * (g⁻¹ * h * g).1 := congrArg Subtype.val h3
    rw [← Matrix.mul_assoc, h4, Matrix.mul_assoc, mem_frameStabilizer.1 h1]
  · rintro ⟨a, ha⟩
    have hEE := conjTranspose_twoFrame_mul hn
    have hcQ : Q * a * Q = Q * a := by
      have h1 : g.1 * (twoFrame n * Q) * Q = twoFrame n * (Q * a) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ2, ha]
      rw [ha, Matrix.mul_assoc] at h1
      have h2 := congrArg ((twoFrame n)ᴴ * ·) h1
      simpa only [← Matrix.mul_assoc, hEE, Matrix.one_mul] using h2
    have hcc : (Q * a)ᴴ * (Q * a) = Q := by
      rw [← conjTranspose_twoFrame_mul_mul hn, ← ha, conjTranspose_mul_self_smul,
        conjTranspose_twoFrame_mul_mul hn, hQ, hQ2]
    have hcc' := mul_conjTranspose_eq_of_corner hQ hQ2
      (by rw [← Matrix.mul_assoc, hQ2]) hcQ hcc
    have hQc : Q * (Q * a)ᴴ = (Q * a)ᴴ := by
      conv_rhs => rw [← hcQ, conjTranspose_mul, hQ]
    have ha' : (g⁻¹).1 * (twoFrame n * Q) = twoFrame n * (Q * (Q * a)ᴴ) := by
      have h1 : g.1 * (twoFrame n * (Q * (Q * a)ᴴ)) = twoFrame n * Q := by
        rw [← Matrix.mul_assoc (twoFrame n), ← Matrix.mul_assoc g.1, ha, Matrix.mul_assoc, hcc']
      rw [← h1, inv_mul_mul_cancel]
    refine Subgroup.mem_normalizer_iff.2 fun h => ⟨fun hh => ?_, fun hh => ?_⟩
    · have h1 := hsub g⁻¹ _ ha' h hh
      rwa [inv_inv] at h1
    · have h1 := hsub g a ha _ hh
      have h2 : g⁻¹ * (g * h * g⁻¹) * g = h := by group
      rwa [h2] at h1

/-! ### `N(U(n-2))/U(n-2) ≅ U(2)` -/

variable (n) in
/-- **`U(n-2)`**: the elements of `U(n)` fixing `e₀` and `e₁`. -/
def pairStabilizer : Subgroup (unitaryGroup (Fin n) ℂ) :=
  frameStabilizer n 1

variable (n) in
/-- **`U(n-1)`**: the elements of `U(n)` fixing `e₀`. -/
def lineStabilizer : Subgroup (unitaryGroup (Fin n) ℂ) :=
  frameStabilizer n firstProjection

theorem mem_pairStabilizer {g : unitaryGroup (Fin n) ℂ} :
    g ∈ pairStabilizer n ↔ g.1 * twoFrame n = twoFrame n := by
  rw [pairStabilizer, mem_frameStabilizer, Matrix.mul_one]

theorem pairStabilizer_le : pairStabilizer n ≤ lineStabilizer n := fun g hg => by
  rw [lineStabilizer, mem_frameStabilizer, ← Matrix.mul_assoc, mem_pairStabilizer.1 hg]

theorem isClosed_pairStabilizer :
    IsClosed (pairStabilizer n : Set (unitaryGroup (Fin n) ℂ)) :=
  isClosed_frameStabilizer 1

theorem isClosed_lineStabilizer :
    IsClosed (lineStabilizer n : Set (unitaryGroup (Fin n) ℂ)) :=
  isClosed_frameStabilizer _

/-- `N(U(n-2))`. -/
local notation "Nor(" n ")" =>
  Subgroup.normalizer (SetLike.coe (pairStabilizer n) : Set (unitaryGroup (Fin n) ℂ))

theorem mul_twoFrame_of_mem_normalizer (hn : 2 ≤ n) (g : Nor(n)) :
    g.1.1 * twoFrame n = twoFrame n * ((twoFrame n)ᴴ * (g.1.1 * twoFrame n)) := by
  obtain ⟨a, ha⟩ := (mem_normalizer_frameStabilizer_iff hn conjTranspose_one
    (Matrix.one_mul 1) g.1).1 g.2
  rw [Matrix.mul_one, Matrix.one_mul] at ha
  rw [ha, ← Matrix.mul_assoc (twoFrame n)ᴴ, conjTranspose_twoFrame_mul hn, Matrix.one_mul]

/-- **The homomorphism `N(U(n-2)) → U(2)`**, `g ↦ a` with `g E = E a`, `E = (e₀, e₁)`. -/
def normalizerToUnitary (hn : 2 ≤ n) : Nor(n) →* unitaryGroup (Fin 2) ℂ where
  toFun g := ⟨(twoFrame n)ᴴ * (g.1.1 * twoFrame n), by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← conjTranspose_twoFrame_mul_mul hn,
      ← mul_twoFrame_of_mem_normalizer hn, conjTranspose_mul_self_smul,
      conjTranspose_twoFrame_mul hn]⟩
  map_one' := Subtype.ext (by
    change (twoFrame n)ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) * twoFrame n) = 1
    rw [Matrix.one_mul, conjTranspose_twoFrame_mul hn])
  map_mul' g h := Subtype.ext (by
    change (twoFrame n)ᴴ * (g.1.1 * h.1.1 * twoFrame n) =
      (twoFrame n)ᴴ * (g.1.1 * twoFrame n) * ((twoFrame n)ᴴ * (h.1.1 * twoFrame n))
    rw [Matrix.mul_assoc g.1.1, mul_twoFrame_of_mem_normalizer hn h, ← Matrix.mul_assoc g.1.1,
      Matrix.mul_assoc (twoFrame n)ᴴ, ← mul_twoFrame_of_mem_normalizer hn h])

theorem coe_normalizerToUnitary (hn : 2 ≤ n) (g : Nor(n)) :
    (normalizerToUnitary hn g).1 = (twoFrame n)ᴴ * (g.1.1 * twoFrame n) :=
  rfl

theorem twoFrame_mul_normalizerToUnitary (hn : 2 ≤ n) (g : Nor(n)) :
    twoFrame n * (normalizerToUnitary hn g).1 = g.1.1 * twoFrame n :=
  (mul_twoFrame_of_mem_normalizer hn g).symm

theorem continuous_normalizerToUnitary (hn : 2 ≤ n) : Continuous (normalizerToUnitary hn) :=
  (continuous_const.matrix_mul ((continuous_subtype_val.comp continuous_subtype_val).matrix_mul
    continuous_const)).subtype_mk _

theorem normalizerToUnitary_eq_one_iff (hn : 2 ≤ n) (g : Nor(n)) :
    normalizerToUnitary hn g = 1 ↔ g.1 ∈ pairStabilizer n := by
  rw [mem_pairStabilizer, ← twoFrame_mul_normalizerToUnitary hn]
  constructor
  · intro h
    rw [h]
    exact Matrix.mul_one _
  · intro h
    apply Subtype.ext
    have h1 := congrArg ((twoFrame n)ᴴ * ·) h
    simp only [← Matrix.mul_assoc, conjTranspose_twoFrame_mul hn, Matrix.one_mul] at h1
    exact h1

/-- Every `a ∈ U(2)` comes from the block matrix `E a Eᴴ + (1 - E Eᴴ)`. -/
theorem surjective_normalizerToUnitary (hn : 2 ≤ n) : Surjective (normalizerToUnitary hn) := by
  intro a
  set E := twoFrame n with hE
  have hEE : Eᴴ * E = 1 := conjTranspose_twoFrame_mul hn
  have hg : (E * a.1 * Eᴴ + (1 - E * Eᴴ)) ∈ unitaryGroup (Fin n) ℂ := by
    have h1 : (E * a.1 * Eᴴ)ᴴ * (E * a.1 * Eᴴ) = E * Eᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc _ _ Eᴴ,
        conjTranspose_twoFrame_mul_mul hn, unitaryGroup_conjTranspose_mul, Matrix.one_mul]
    have h2 : (1 - E * Eᴴ) * E = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hEE, Matrix.mul_one, sub_self]
    have h3 : (1 - E * Eᴴ)ᴴ = 1 - E * Eᴴ := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    have h4 : (1 - E * Eᴴ) * (E * a.1 * Eᴴ) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.zero_mul, Matrix.zero_mul]
    have h5 : (E * a.1 * Eᴴ)ᴴ * (1 - E * Eᴴ) = 0 := by
      rw [← h3, ← conjTranspose_mul, h4, conjTranspose_zero]
    have h6 : (1 - E * Eᴴ) * (1 - E * Eᴴ) = 1 - E * Eᴴ := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h2, Matrix.zero_mul, sub_zero]
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_add, h3, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, h1, h4, h5, h6, add_zero, zero_add, add_sub_cancel]
  let g : unitaryGroup (Fin n) ℂ := ⟨_, hg⟩
  have hgE : g.1 * E = E * a.1 := by
    change (E * a.1 * Eᴴ + (1 - E * Eᴴ)) * E = _
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc E Eᴴ,
      hEE, Matrix.mul_one, Matrix.mul_one, sub_self, add_zero]
  have hgN : g ∈ Nor(n) := (mem_normalizer_frameStabilizer_iff hn conjTranspose_one
    (Matrix.one_mul 1) g).2 ⟨a.1, by rw [Matrix.mul_one, Matrix.one_mul]; exact hgE⟩
  refine ⟨⟨g, hgN⟩, Subtype.ext ?_⟩
  rw [coe_normalizerToUnitary]
  change Eᴴ * (g.1 * E) = _
  rw [hgE, ← Matrix.mul_assoc, hEE, Matrix.one_mul]

/-- The map `N(U(n-2))/U(n-2) → U(2)`. -/
def normalizerQuotientToUnitary (hn : 2 ≤ n) :
    NormalizerQuotient (pairStabilizer n) →* unitaryGroup (Fin 2) ℂ :=
  QuotientGroup.lift _ (normalizerToUnitary hn) fun g hg =>
    (normalizerToUnitary_eq_one_iff hn g).2 (Subgroup.mem_subgroupOf.1 hg)

theorem normalizerQuotientToUnitary_mk (hn : 2 ≤ n) (g : Nor(n)) :
    normalizerQuotientToUnitary hn (QuotientGroup.mk g) = normalizerToUnitary hn g :=
  rfl

theorem bijective_normalizerQuotientToUnitary (hn : 2 ≤ n) :
    Bijective (normalizerQuotientToUnitary hn) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun a ha => ?_, fun a => ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact (QuotientGroup.eq_one_iff g).2 (Subgroup.mem_subgroupOf.2
      ((normalizerToUnitary_eq_one_iff hn g).1 ha))
  · obtain ⟨g, hg⟩ := surjective_normalizerToUnitary hn a
    exact ⟨QuotientGroup.mk g, hg⟩

theorem isClosed_normalizer_pairStabilizer (hn : 2 ≤ n) :
    IsClosed (Nor(n) : Set (unitaryGroup (Fin n) ℂ)) := by
  have h : (Nor(n) : Set (unitaryGroup (Fin n) ℂ)) =
      {g | g.1 * twoFrame n = twoFrame n * ((twoFrame n)ᴴ * (g.1 * twoFrame n))} := by
    ext g
    refine ⟨fun hg => mul_twoFrame_of_mem_normalizer hn ⟨g, hg⟩, fun hg => ?_⟩
    refine (mem_normalizer_frameStabilizer_iff hn conjTranspose_one (Matrix.one_mul 1) g).2
      ⟨(twoFrame n)ᴴ * (g.1 * twoFrame n), ?_⟩
    rw [Matrix.mul_one, Matrix.one_mul]
    exact hg
  rw [h]
  have hc : Continuous fun g : unitaryGroup (Fin n) ℂ => g.1 * twoFrame n :=
    continuous_subtype_val.matrix_mul continuous_const
  exact isClosed_eq hc (continuous_const.matrix_mul (continuous_const.matrix_mul hc))

/-- **`N(U(n-2))/U(n-2) ≅ U(2)`** for `U(n-2) ⊆ U(n)`, `n ≥ 2`, as topological groups. -/
def normalizerUnitaryEquiv (hn : 2 ≤ n) :
    NormalizerQuotient (pairStabilizer n) ≃ₜ* unitaryGroup (Fin 2) ℂ :=
  have : CompactSpace Nor(n) :=
    isCompact_iff_compactSpace.1 (isClosed_normalizer_pairStabilizer hn).isCompact
  have hc : Continuous (normalizerQuotientToUnitary hn) :=
    (continuous_normalizerToUnitary hn).quotient_lift _
  let e := MulEquiv.ofBijective _ (bijective_normalizerQuotientToUnitary hn)
  { e with
    continuous_toFun := hc
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hc).symm.continuous }

theorem normalizerUnitaryEquiv_mk (hn : 2 ≤ n) (g : Nor(n)) :
    normalizerUnitaryEquiv hn (QuotientGroup.mk g) = normalizerToUnitary hn g :=
  rfl

theorem mem_diagonalTorus_of_apply_one_zero {a : unitaryGroup (Fin 2) ℂ} (h : a.1 1 0 = 0) :
    a ∈ diagonalTorus := by
  refine mem_diagonalTorus_iff.2 ⟨?_, h⟩
  have h0 := unitaryGroup_conjTranspose_mul a
  have h1 := congrFun (congrFun h0 0) 0
  have h2 := congrFun (congrFun h0 0) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, conjTranspose_apply, h, star_zero,
    zero_mul, add_zero] at h1 h2
  rw [Matrix.one_apply_eq] at h1
  rw [Matrix.one_apply_ne (by decide)] at h2
  exact (mul_eq_zero.1 h2).resolve_left (left_ne_zero_of_mul_eq_one h1)

theorem commute_firstProjection {a : unitaryGroup (Fin 2) ℂ} (h : a ∈ diagonalTorus) :
    a.1 * firstProjection = firstProjection * a.1 := by
  obtain ⟨h1, h2⟩ := mem_diagonalTorus_iff.1 h
  ext i j
  rw [firstProjection, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j
  · exact mul_comm _ _
  · exact (mul_zero _).trans ((congrArg (_ * ·) h1).trans (mul_zero _)).symm
  · exact ((congrArg (· * _) h2).trans (zero_mul _)).trans (zero_mul _).symm
  · exact mul_comm _ _

theorem mem_normalizer_lineStabilizer_iff (hn : 2 ≤ n) (g : Nor(n)) :
    g.1 ∈ Subgroup.normalizer (lineStabilizer n : Set (unitaryGroup (Fin n) ℂ)) ↔
      normalizerToUnitary hn g ∈ diagonalTorus := by
  have hEE := conjTranspose_twoFrame_mul hn
  have h0 : g.1.1 * (twoFrame n * firstProjection) =
      twoFrame n * ((normalizerToUnitary hn g).1 * firstProjection) := by
    rw [← Matrix.mul_assoc, ← twoFrame_mul_normalizerToUnitary hn, Matrix.mul_assoc]
  rw [lineStabilizer, mem_normalizer_frameStabilizer_iff hn conjTranspose_firstProjection
    firstProjection_mul_self, h0]
  constructor
  · rintro ⟨b, hb⟩
    have h1 := congrArg ((twoFrame n)ᴴ * ·) hb
    simp only [← Matrix.mul_assoc, hEE, Matrix.one_mul] at h1
    have h2 := congrFun (congrFun h1 1) 0
    rw [firstProjection, mul_diagonal, diagonal_mul] at h2
    exact mem_diagonalTorus_of_apply_one_zero
      ((mul_one _).symm.trans (h2.trans (zero_mul _)))
  · intro h
    exact ⟨_, by rw [commute_firstProjection h]⟩

/-- **`S = (N(U(n-2)) ∩ N(U(n-1)))/U(n-2)` corresponds to `U(1) × U(1) ⊆ U(2)`.** -/
theorem normalizerUnitaryEquiv_mem_diagonalTorus_iff (hn : 2 ≤ n)
    (a : NormalizerQuotient (pairStabilizer n)) :
    normalizerUnitaryEquiv hn a ∈ diagonalTorus ↔ a ∈ normalizerInfQuotient pairStabilizer_le := by
  rw [mem_normalizerInfQuotient]
  constructor
  · intro ha
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    rw [normalizerUnitaryEquiv_mk] at ha
    exact ⟨g, (mem_normalizer_lineStabilizer_iff hn g).2 ha, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    rw [normalizerUnitaryEquiv_mk]
    exact (mem_normalizer_lineStabilizer_iff hn g).1 hg

/-! ### The orbit types of the diagonal action -/

/-- The matrix `½ (1 + x·σ)` for `|x| = 1` is `a diag(1, 0) aᴴ` with `a ∈ U(2)`. -/
theorem exists_density_eq_conj {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    ∃ a : unitaryGroup (Fin 2) ℂ, density x = a.1 * firstProjection * a.1ᴴ := by
  have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by rw [norm_sq_fin_three, hx, one_pow]
  obtain ⟨p, q, h00, h01, h10, h11⟩ : ∃ p q : ℂ, density x 0 0 = p * star p ∧
      density x 0 1 = p * star q ∧ density x 1 0 = q * star p ∧ density x 1 1 = q * star q := by
    rw [density_apply_zero_zero, density_apply_zero_one, density_apply_one_zero,
      density_apply_one_one]
    have hs : 0 ≤ (1 + x 2) / 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    rcases hs.eq_or_lt with hs | hs
    · have h2 : x 2 = -1 := by linarith
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      refine ⟨0, 1, ?_, ?_, ?_, ?_⟩
      · simp [h2]
      · simp [h0, h1]
      · simp [h0, h1]
      · rw [h2]
        norm_num
    · have hr := Real.sqrt_pos.2 hs
      have hr2 := Real.mul_self_sqrt hs.le
      set r := √((1 + x 2) / 2)
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      have hr2' : (r : ℂ) * r = (1 + x 2) / 2 := by exact_mod_cast congrArg Complex.ofReal hr2
      have hsum' : (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hsum
      have hsr : star (r : ℂ) = r := Complex.conj_ofReal r
      have hsq : star ((x 0 + x 1 * Complex.I) / 2 / r : ℂ) = (x 0 - x 1 * Complex.I) / 2 / r := by
        simp
        ring
      refine ⟨r, (x 0 + x 1 * Complex.I) / 2 / r, ?_, ?_, ?_, ?_⟩
      · rw [hsr, hr2']
      · rw [hsq, mul_div_cancel₀ _ hr0]
      · rw [hsr, div_mul_cancel₀ _ hr0]
      · rw [hsq, div_mul_div_comm, eq_div_iff (mul_ne_zero hr0 hr0), hr2']
        linear_combination (-1 / 4 : ℂ) * hsum' + (x 1 ^ 2 / 4 : ℂ) * Complex.I_sq
  have h1 : p * star p + q * star q = 1 := by
    rw [← h00, ← h11, ← Matrix.trace_fin_two, trace_density]
  have ha : !![p, -star q; q, star p] ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Complex.star_def] at h1
      linear_combination h1
    · ring
    · ring
    · simp only [Complex.star_def] at h1
      linear_combination h1
  refine ⟨⟨_, ha⟩, ?_⟩
  ext i j
  rw [firstProjection, Matrix.mul_apply, Fin.sum_univ_two, mul_diagonal, mul_diagonal]
  fin_cases i <;> fin_cases j
  · exact h00.trans (by simp)
  · exact h01.trans (by simp)
  · exact h10.trans (by simp)
  · exact h11.trans (by simp)

theorem mem_stabilizer_iff_mul (A : DiagonalSphere n) (g : unitaryGroup (Fin n) ℂ) :
    g ∈ stabilizer (unitaryGroup (Fin n) ℂ) A ↔ g.1 * A.1 = A.1 := by
  rw [mem_stabilizer_iff]
  exact ⟨congrArg fun A : DiagonalSphere n => A.1, fun h => Subtype.ext h⟩

/-- **The orbits over the interior of `D³` have type `U(n)/U(n-2)`.** -/
theorem diagonalStructure_of_norm_lt (hn : 2 ≤ n)
    {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : ‖x.1‖ < 1) :
    diagonalStructure hn x = OrbitType.mk (pairStabilizer n) := by
  refine congrArg OrbitType.mk (Subgroup.ext fun g => ?_)
  rw [mem_stabilizer_iff_mul, mem_pairStabilizer, coe_sect, ← Matrix.mul_assoc]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hu := isUnit_det_densityRoot hx
  have h1 := congrArg (· * (densityRoot x.1)⁻¹) h
  simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ hu] using h1

/-- **The orbits over `S²` have type `U(n)/U(n-1)`.** -/
theorem diagonalStructure_of_norm_eq_one (hn : 2 ≤ n)
    {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : ‖x.1‖ = 1) :
    diagonalStructure hn x = OrbitType.mk (lineStabilizer n) := by
  obtain ⟨a, ha⟩ := exists_density_eq_conj hx
  obtain ⟨u, hu⟩ := surjective_normalizerToUnitary hn a
  have huE : u.1.1 * twoFrame n = twoFrame n * a.1 := by
    rw [← hu, twoFrame_mul_normalizerToUnitary hn]
  have hsect : (sect hn x).1 = u.1.1 * (twoFrame n * firstProjection) * a.1ᴴ := by
    rw [coe_sect, densityRoot_of_norm_eq_one hx, ha, ← Matrix.mul_assoc u.1.1, huE,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  refine (orbitType_mk_eq_mk_iff.2 ⟨u.1, Subgroup.ext fun g => ?_⟩).symm
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [mem_stabilizer_iff_mul, hsect]
    change u.1.1 * h.1 * (u.1⁻¹).1 * (u.1.1 * (twoFrame n * firstProjection) * a.1ᴴ) = _
    rw [← Matrix.mul_assoc _ _ a.1ᴴ, Matrix.mul_assoc _ (u.1⁻¹).1, inv_mul_mul_cancel,
      Matrix.mul_assoc u.1.1, mem_frameStabilizer.1 hh]
  · intro hg
    have hg' := (mem_stabilizer_iff_mul _ _).1 hg
    rw [hsect, ← Matrix.mul_assoc] at hg'
    have h1 : g.1 * (u.1.1 * (twoFrame n * firstProjection)) =
        u.1.1 * (twoFrame n * firstProjection) := by
      have h2 := congrArg (· * a.1) hg'
      simpa only [Matrix.mul_assoc, unitaryGroup_conjTranspose_mul, Matrix.mul_one] using h2
    refine ⟨u.1⁻¹ * g * u.1, ?_, ?_⟩
    · rw [lineStabilizer, mem_frameStabilizer]
      change (u.1⁻¹).1 * g.1 * u.1.1 * (twoFrame n * firstProjection) = _
      rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, inv_mul_mul_cancel]
    · change u.1 * (u.1⁻¹ * g * u.1) * u.1⁻¹ = g
      group

/-! ### The disk `D³` with its collar -/

/-- The disk `D³`. -/
local notation "𝔻³" => closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The part `X₁` of `D³` outside the collar is the disk of radius `2/3`. -/
theorem mem_regular_diskCollar_iff (x : 𝔻³) : x ∈ (ballCollar 2).regular ↔ ‖x.1‖ ≤ 2 / 3 := by
  have hn : ∀ (b : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) (t : I),
      ‖((ballCollar 2).onI (b, t)).1‖ = 1 - (t : ℝ) / 3 := fun b t => by
    rw [diskCollar_onI, norm_polar]
    rfl
  constructor
  · intro hx
    by_contra hlt
    rw [not_le] at hlt
    have hx1 := mem_closedBall_zero_iff.1 x.2
    have hx0 : ‖x.1‖ ≠ 0 := by linarith
    refine hx ⟨(⟨‖x.1‖⁻¹ • x.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]⟩,
      ⟨3 * (1 - ‖x.1‖), by linarith, by linarith⟩), ?_, ?_⟩
    · change 3 * (1 - ‖x.1‖) < 1
      linarith
    · apply Subtype.ext
      rw [diskCollar_onI, coe_polar]
      change (1 - 3 * (1 - ‖x.1‖) / 3) • ‖x.1‖⁻¹ • x.1 = x.1
      rw [smul_smul, show 1 - 3 * (1 - ‖x.1‖) / 3 = ‖x.1‖ by ring, mul_inv_cancel₀ hx0, one_smul]
  · rintro hx ⟨⟨b, t⟩, ht, rfl⟩
    rw [hn] at hx
    change (t : ℝ) < 1 at ht
    linarith

/-- **`X₁ ≅ D³`**, `x ↦ (3/2) x`. -/
def regularDiskHomeomorph : (ballCollar 2).regular ≃ₜ 𝔻³ where
  toFun x := ⟨(3 / 2 : ℝ) • x.1.1, by
    have h := (mem_regular_diskCollar_iff x.1).1 x.2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith⟩
  invFun x := ⟨⟨(2 / 3 : ℝ) • x.1, by
      have h := mem_closedBall_zero_iff.1 x.2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith⟩, by
    have h := mem_closedBall_zero_iff.1 x.2
    rw [mem_regular_diskCollar_iff]
    change ‖(2 / 3 : ℝ) • x.1‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith⟩
  left_inv x := Subtype.ext (Subtype.ext (by
    change (2 / 3 : ℝ) • (3 / 2 : ℝ) • x.1.1 = x.1.1
    rw [smul_smul]
    norm_num))
  right_inv x := Subtype.ext (by
    change (3 / 2 : ℝ) • (2 / 3 : ℝ) • x.1 = x.1
    rw [smul_smul]
    norm_num)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem coe_regularDiskHomeomorph (x : (ballCollar 2).regular) :
    (regularDiskHomeomorph x).1 = (3 / 2 : ℝ) • x.1.1 :=
  rfl

/-- `B₁ ⊆ X₁` corresponds to `S² ⊆ D³`. -/
theorem regularDiskHomeomorph_mem_iff (x : (ballCollar 2).regular) :
    regularDiskHomeomorph x ∈ ballBoundary ↔ x ∈ range (ballCollar 2).top := by
  change ‖(regularDiskHomeomorph x).1‖ = 1 ↔ _
  rw [coe_regularDiskHomeomorph, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have htop : ∀ b, ((ballCollar 2).top b).1.1 = (2 / 3 : ℝ) • b.1 := fun b => by
    rw [BoundaryCollar.coe_top_apply, diskCollar_onI, coe_polar]
    change (1 - ((1 : I) : ℝ) / 3) • b.1 = _
    rw [Icc.coe_one]
    norm_num
  constructor
  · intro h
    refine ⟨⟨(3 / 2 : ℝ) • x.1.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by norm_num), h]⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [htop, smul_smul]
    norm_num
  · rintro ⟨b, rfl⟩
    rw [htop, norm_smul, norm_eq_of_mem_sphere, Real.norm_of_nonneg (by norm_num)]
    norm_num

/-! ### `[X, A; Y, S]` under homeomorphisms -/

section Congr

variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] {A : Set X} {S : Set Y} {A' : Set X'} {S' : Set Y'}

/-- The map of pairs `j ∘ f ∘ e` for a map of pairs `f`. -/
def pairMapComp (e : C(X', X)) (he : MapsTo e A' A) (j : C(Y, Y')) (hj : MapsTo j S S')
    (f : PairMap X Y A S) : PairMap X' Y' A' S' :=
  ⟨(j.comp f.1).comp e, hj.comp (f.2.comp he)⟩

theorem pairMapComp_homotopic (e : C(X', X)) (he : MapsTo e A' A) (j : C(Y, Y'))
    (hj : MapsTo j S S') {f f' : PairMap X Y A S}
    (h : ContinuousMap.HomotopicWith f.1 f'.1 fun h => MapsTo h A S) :
    ContinuousMap.HomotopicWith (pairMapComp e he j hj f).1 (pairMapComp e he j hj f').1
      fun h => MapsTo h A' S' := by
  obtain ⟨K⟩ := h
  exact ⟨⟨⟨(j.comp K.toHomotopy.toContinuousMap).comp
      ((ContinuousMap.id I).prodMap e),
    fun x => congrArg j (K.apply_zero (e x)), fun x => congrArg j (K.apply_one (e x))⟩,
    fun t _ hx => hj (K.prop' t (he hx))⟩⟩

/-- **`[X, A; Y, S] ≅ [X', A'; Y', S']`** for homeomorphisms of pairs `(X, A) ≅ (X', A')` and
`(Y, S) ≅ (Y', S')`. -/
def pairClassesCongr (e : X ≃ₜ X') (he : ∀ x, e x ∈ A' ↔ x ∈ A) (j : Y ≃ₜ Y')
    (hj : ∀ y, j y ∈ S' ↔ y ∈ S) : PairClasses X Y A S ≃ PairClasses X' Y' A' S' where
  toFun := Quotient.map (pairMapComp ⟨e.symm, e.symm.continuous⟩
      (fun x hx => (he _).1 (by rwa [ContinuousMap.coe_mk, e.apply_symm_apply]))
      ⟨j, j.continuous⟩ fun y hy => (hj y).2 hy)
    fun _ _ h => pairMapComp_homotopic _ _ _ _ h
  invFun := Quotient.map (pairMapComp ⟨e, e.continuous⟩ (fun x hx => (he x).2 hx)
      ⟨j.symm, j.symm.continuous⟩
      fun y hy => (hj _).1 (by rwa [ContinuousMap.coe_mk, j.apply_symm_apply]))
    fun _ _ h => pairMapComp_homotopic _ _ _ _ h
  left_inv a := by
    induction a using Quotient.inductionOn with
    | h f =>
    refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun x => ?_))
    change j.symm (j (f.1 (e.symm (e x)))) = f.1 x
    rw [j.symm_apply_apply, e.symm_apply_apply]
  right_inv a := by
    induction a using Quotient.inductionOn with
    | h f =>
    refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun x => ?_))
    change j (j.symm (f.1 (e (e.symm x)))) = f.1 x
    rw [j.apply_symm_apply, e.apply_symm_apply]

end Congr

/-! ### Corollary V.7.3 for `U(n) ⊇ U(n-1) ⊇ U(n-2)` over `D³` -/

section Corollary

attribute [local instance] balancedProductSMulLeft

section General

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {P : Type*} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  {Q : Type*} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B}
  {f : Q → regularTop c hP}
  (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
  {τ : X → OrbitType G} (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)

/-- **Corollary V.7.3 when `(X₁, B₁) ≅ (D³, S²)` and `(N, S) ≅ (U(2), U(1) × U(1))`** (Bredon,
*Introduction to Compact Transformation Groups*, p. 263): for `τ` constant the self-equivalences
over `X` up to homotopy correspond to `π₃(U(2)) ≅ ℤ`; the `d`-th power of the generator corresponds
to the self-equivalence given by the `d`-th power of `D³ → D³/S² ≅ S³ ≅ SU(2) ⊆ U(2)`. -/
theorem exists_homotopyGroup_equiv_of_pairs [T2Space X] (hX : HereditarilyParacompact X)
    [T2Space P] [T2Space Q] (e : NormalizerQuotient H × c.regular ≃ₜ P)
    (he : ∀ a a' x, e (a * a', x) = a • e (a', x)) (hep : ∀ a x, pP (e (a, x)) = x)
    (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f q : P))
    (ε : c.regular ≃ₜ 𝔻³) (hε : ∀ x, ε x ∈ ballBoundary ↔ x ∈ range c.top)
    (j : NormalizerQuotient H ≃ₜ unitaryGroup (Fin 2) ℂ)
    (hj : ∀ a, j a ∈ (diagonalTorus : Set (unitaryGroup (Fin 2) ℂ)) ↔
      a ∈ (normalizerInfQuotient hHK : Set (NormalizerQuotient H))) :
    ∃ F : HomotopyGroup (Fin 3) (unitaryGroup (Fin 2) ℂ) 1 ≃
      SpaceOver.SelfEquivalenceClasses (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH),
      ∀ (d : ℤ) (g : PairMap c.regular (NormalizerQuotient H) (range c.top)
        (normalizerInfQuotient hHK : Set (NormalizerQuotient H))),
        (∀ x, j (g.1 x) = (ballPower d).1 (ε x)) →
        F (unitaryGenerator ^ d) = Quotient.mk _ (secondClassSelfEquiv hHK c hP hf hτH hG hH hK hτK
          (pairSecondClassAut hHK c hP hf e he hep hef g)) := by
  obtain ⟨F₀, hF₀⟩ := exists_pairClasses_equiv_selfEquivalenceClasses hHK c hP hf e he hep hτH hG
    hH hK hτK hX hef
  refine ⟨pairClassesUnitaryEquiv.trans ((pairClassesCongr ε hε j hj).symm.trans F₀),
    fun d g hg => ?_⟩
  rw [← hF₀, Equiv.trans_apply, Equiv.trans_apply, pairClassesUnitaryEquiv_zpow]
  refine congrArg F₀ ((Equiv.symm_apply_eq _).2 ?_)
  refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun x => ?_))
  change (ballPower d).1 x = j (g.1 (ε.symm x))
  rw [hg, ε.apply_symm_apply]

end General

variable {P : Type*} [TopologicalSpace P] [MulAction (NormalizerQuotient (pairStabilizer n)) P]
  {pP : P → (ballCollar 2).regular}
  (hP : HasEquivariantCharts (NormalizerQuotient (pairStabilizer n)) pP)
  {Q : Type*} [TopologicalSpace Q]
  [MulAction (normalizerInfQuotient (pairStabilizer_le (n := n))) Q]
  {pQ : Q → sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1}
  {f : Q → regularTop (ballCollar 2) hP}
  (hf : IsReduction (normalizerInfQuotient (pairStabilizer_le (n := n))) pQ
    (regularTopProj (ballCollar 2) hP) f)
  {τ : 𝔻³ → OrbitType (unitaryGroup (Fin n) ℂ)}
  (hτH : ∀ x, (∀ b, x ≠ (ballCollar 2).onI (b, 0)) → τ x = OrbitType.mk (pairStabilizer n))
  (hτK : ∀ b, τ ((ballCollar 2).onI (b, 0)) = OrbitType.mk (lineStabilizer n))

/-- **Corollary V.7.3 over `D³` for `U(n) ⊇ U(n-1) ⊇ U(n-2)`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 263 and Exercise V.9 (p. 295)). Let `n ≥ 2` and let `Y(ρ, (Q, f))` be a
`U(n)`-space over `D³` with orbit type `U(n)/U(n-1)` over `S²` and `U(n)/U(n-2)` over the interior,
`e : N × X₁ ≅ P` a trivialization of the regular bundle with `e(1, b) ∈ f(Q)` for all `b ∈ B₁`
(`τ` constant `S`). Then its self-equivalences over `D³` up to homotopy correspond to
`π₃(U(2)) ≅ ℤ`. -/
theorem nonempty_homotopyGroup_equiv_selfEquivalenceClasses (hn : 2 ≤ n) [T2Space P] [T2Space Q]
    (e : NormalizerQuotient (pairStabilizer n) × (ballCollar 2).regular ≃ₜ P)
    (he : ∀ a a' x, e (a * a', x) = a • e (a', x)) (hep : ∀ a x, pP (e (a, x)) = x)
    (hef : ∀ b, e (1, (ballCollar 2).top b) ∈ range fun q => (f q : P)) :
    Nonempty (HomotopyGroup (Fin 3) (unitaryGroup (Fin 2) ℂ) 1 ≃
      SpaceOver.SelfEquivalenceClasses (secondClassSpaceOver pairStabilizer_le (ballCollar 2) hP hf
        (isFiniteDimRealLieGroup_unitaryGroup_fin n) isClosed_pairStabilizer
        isClosed_lineStabilizer hτK hτH)) :=
  (exists_homotopyGroup_equiv_of_pairs pairStabilizer_le (ballCollar 2) hP hf hτH
    (isFiniteDimRealLieGroup_unitaryGroup_fin n) isClosed_pairStabilizer isClosed_lineStabilizer hτK
    HereditarilyParacompact.of_metrizableSpace e he hep hef regularDiskHomeomorph
    regularDiskHomeomorph_mem_iff (normalizerUnitaryEquiv hn).toHomeomorph
    (normalizerUnitaryEquiv_mem_diagonalTorus_iff hn)).nonempty

end Corollary

end TopComb
