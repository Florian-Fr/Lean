module

public import TopComb.MetricThickening.CriticalSphere.JoinSphereHomology
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.ReflectionPair
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Covering
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SimplyConnected
public import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal

public section

/-!
# The first integral homology of higher simplex rotation quotients

The simply connected Spin group covers `SO(n+1)/A_{n+2}`. Its deck group,
up to taking the opposite group, is the preimage of the simplex rotation group.
The alternating group on at least five vertices is perfect. The central
kernel element `-1` is the square of the Spin lift of a double transposition:
the two disjoint transpositions are reflections in perpendicular edge normals.
This forces the abelianization of the preimage to vanish. The degree-one
Hurewicz theorem and the shift of Remark 5.6 give the homology consequences.

The numbered statements are those of M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via
optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open CategoryTheory CliffordAlgebra Limits Matrix Set TauCeti TopComb TopComb.Discontinuity
open scoped RealInnerProductSpace

namespace TopComb.CriticalSphere

open RegularFrame

private theorem perfect_of_kernel_pair {G H : Type*} [Group G] [Group H]
    (p : G →* H) (hp : Function.Surjective p) (hH : commutator H = ⊤)
    (z s : G) (hz : z ^ 2 = 1) (hs : s ^ 2 = z)
    (hk : ∀ x ∈ p.ker, x = 1 ∨ x = z) :
    commutator G = ⊤ := by
  let q : G →* Group.Abelianization G := Group.Abelianization.of
  have hmap : (commutator G).map p = ⊤ := (map_commutator_of_surjective hp).trans hH
  have hq (x : G) : q x = 1 ∨ q x = q z := by
    have hx : p x ∈ (commutator G).map p := by rw [hmap]; trivial
    obtain ⟨y, hy, he⟩ := hx
    have hqy : q y = 1 := by
      change y ∈ q.ker
      rwa [Group.Abelianization.ker_of]
    have hxy : x / y ∈ p.ker := by rw [MonoidHom.mem_ker, map_div, he, div_self']
    have eq : q (x / y) = q x := by rw [map_div, hqy, div_one]
    rcases hk _ hxy with h | h <;> rw [h] at eq
    · exact Or.inl (eq.symm.trans q.map_one)
    · exact Or.inr eq.symm
  have hqz : q z ^ 2 = 1 := by rw [← map_pow, hz, map_one]
  have hqs : q s ^ 2 = 1 := by
    rcases hq s with h | h
    · rw [h, one_pow]
    · exact h ▸ hqz
  have hzero : q z = 1 := by rw [← hs, map_pow, hqs]
  rw [eq_top_iff]
  intro x _
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]
  exact (hq x).elim id (fun h => h.trans hzero)

private abbrev Q (n : ℕ) := realCliffordForm (n + 1) 0

/-- The compact Spin covering written in matrix coordinates. -/
def spinProjection (n : ℕ) [NeZero (n + 1)] :
    realCliffordSpinGroupZero (n + 1) →ₜ* Rotation n :=
  ((QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (n + 1)).symm :
    QuadraticMap.specialOrthogonalGroup (Q n) →ₜ* Rotation n).comp
    (realCliffordSpinProjectionZero (n + 1))

/-- Applying the matrix-to-quadratic-form equivalence recovers the Clifford vector action. -/
theorem spinProjection_toSpecialOrthogonal (n : ℕ) [NeZero (n + 1)]
    (s : realCliffordSpinGroupZero (n + 1)) :
    QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (n + 1)
      (spinProjection n s) = spinToSpecialOrthogonal (realCliffordForm (n + 1) 0) s := by
  simp [spinProjection]

/-- The inverse image of the simplex rotation group under the Spin covering. -/
abbrev SpinSimplexGroup (n : ℕ) [NeZero (n + 1)] :
    Subgroup (realCliffordSpinGroupZero (n + 1)) :=
  (simplexRotationGroup n).comap (spinProjection n).toMonoidHom

private def edgeVertex {n : ℕ} (i : Vertices n) : Fin (n + 1) → ℝ :=
  WithLp.ofLp ((reference n).ambient i)

private theorem spinForm_polar (n : ℕ) (x y : SphereAmbient n) :
    QuadraticMap.polar (Q n) (WithLp.ofLp x) (WithLp.ofLp y) = 2 * ⟪x, y⟫ := by
  simp only [Q, realCliffordForm_zero_eq_weightedSumSquares_one, QuadraticMap.polar,
    QuadraticMap.weightedSumSquares_apply, Pi.one_apply, one_smul, Pi.add_apply, PiLp.inner_apply,
    Real.inner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem spinForm_polar_vertex {n : ℕ} (i j : Vertices n) :
    QuadraticMap.polar (Q n) (edgeVertex i) (edgeVertex j) =
      2 * (if i = j then 1 else -1 / ((n : ℝ) + 1)) := by
  rw [edgeVertex, edgeVertex, spinForm_polar, (reference n).inner_ambient]

private theorem spinForm_vertex {n : ℕ} (i : Vertices n) : Q n (edgeVertex i) = 1 := by
  have h := spinForm_polar_vertex i i
  rw [QuadraticMap.polar_self, ite_eq_left rfl, two_nsmul] at h
  linarith

private theorem spinForm_edge_pos {n : ℕ} (i j : Vertices n) (hij : i ≠ j) :
    0 < Q n (edgeVertex i - edgeVertex j) := by
  apply posDef_realCliffordForm_zero
  intro h
  apply hij
  exact (reference n).injective_vertex (AngSphere.ext
    ((WithLp.ofLp_injective 2) (sub_eq_zero.mp h)))

private def unitEdge {n : ℕ} (i j : Vertices n) : Fin (n + 1) → ℝ :=
  (Real.sqrt (Q n (edgeVertex i - edgeVertex j)))⁻¹ • (edgeVertex i - edgeVertex j)

private theorem spinForm_unitEdge {n : ℕ} (i j : Vertices n) (hij : i ≠ j) :
    Q n (unitEdge i j) = 1 := by
  have h := spinForm_edge_pos i j hij
  rw [unitEdge, QuadraticMap.map_smul, smul_eq_mul, ← pow_two, inv_pow, Real.sq_sqrt h.le,
    inv_mul_cancel₀ h.ne']

private theorem reflection_unitEdge_vertex {n : ℕ} (i j k : Vertices n) (hij : i ≠ j)
    [hEdge : Invertible (Q n (unitEdge i j))] :
    QuadraticMap.reflection (Q n) (unitEdge i j) (edgeVertex k) =
      edgeVertex (Equiv.swap i j k) := by
  let : Invertible (Q n (edgeVertex i - edgeVertex j)) :=
    invertibleOfNonzero (spinForm_edge_pos i j hij).ne'
  have hr : QuadraticMap.reflection (Q n) (unitEdge i j) =
      QuadraticMap.reflection (Q n) (edgeVertex i - edgeVertex j) :=
    @QuadraticMap.reflection_smul_eq ℝ (Fin (n + 1) → ℝ) _ _ _ (Q n)
      (edgeVertex i - edgeVertex j) _ (Real.sqrt (Q n (edgeVertex i - edgeVertex j)))⁻¹ hEdge
  rw [hr]
  let v := edgeVertex i - edgeVertex j
  by_cases hk : k = i
  · subst k
    rw [Equiv.swap_apply_left]
    exact QuadraticMap.reflection_sub_apply_eq_of_map_eq _ _ _
      ((spinForm_vertex i).trans (spinForm_vertex j).symm)
  by_cases hk' : k = j
  · subst k
    rw [Equiv.swap_apply_right]
    have ha := QuadraticMap.reflection_sub_apply_eq_of_map_eq (Q n) (edgeVertex i) (edgeVertex j)
      ((spinForm_vertex i).trans (spinForm_vertex j).symm)
    have ht := congrArg (fun f : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) => f (edgeVertex i))
      (QuadraticMap.reflection_mul_self (Q n) v)
    change QuadraticMap.reflection (Q n) v
      (QuadraticMap.reflection (Q n) v (edgeVertex i)) = edgeVertex i at ht
    rwa [ha] at ht
  rw [Equiv.swap_apply_of_ne_of_ne hk hk']
  apply QuadraticMap.reflection_apply_of_polar_eq_zero
  rw [QuadraticMap.polar_sub_left, spinForm_polar_vertex, spinForm_polar_vertex,
    ite_eq_right (Ne.symm hk), ite_eq_right (Ne.symm hk'), sub_self]

private theorem unitEdge_disjoint_ortho {n : ℕ} {i j k l : Vertices n}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    (Q n).IsOrtho (unitEdge i j) (unitEdge k l) := by
  apply QuadraticMap.isOrtho_polarBilin.mp
  rw [QuadraticMap.polarBilin_apply_apply]
  simp only [unitEdge, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_sub_left, QuadraticMap.polar_sub_right, spinForm_polar_vertex,
    ite_eq_right hik, ite_eq_right hil, ite_eq_right hjk, ite_eq_right hjl, sub_self, smul_zero]

private theorem spinReflectionPair_sq_of_isOrtho {n : ℕ}
    [Nontrivial (Fin (n + 1) → ℝ)]
    {v w : Fin (n + 1) → ℝ} (hv : Q n v = 1) (hw : Q n w = 1) (h : (Q n).IsOrtho v w) :
    spinReflectionPair (Q n) v w hv hw ^ 2 =
      spinGroup.negOne (Q n) (nondegenerate_realCliffordForm (n + 1) 0).ne_zero := by
  apply Subtype.ext
  calc
    _ = ι (Q n) v * (ι (Q n) w * ι (Q n) v) * ι (Q n) w := by
      simp only [pow_two, Submonoid.coe_mul, coe_spinReflectionPair, mul_assoc]
    _ = -((ι (Q n) v * ι (Q n) v) * (ι (Q n) w * ι (Q n) w)) := by
      rw [ι_mul_ι_comm_of_isOrtho h.symm]
      simp only [mul_neg, neg_mul, mul_assoc]
    _ = _ := by rw [ι_sq_scalar, ι_sq_scalar, hv, hw, map_one, one_mul, spinGroup.coe_negOne]

/-- An even permutation obtained by multiplying two transpositions. -/
@[expose]
def doubleSwap {n : ℕ} {a b c d : Vertices n} (hab : a ≠ b) (hcd : c ≠ d) :
    alternatingGroup (Vertices n) :=
  ⟨Equiv.swap a b * Equiv.swap c d, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hab,
      Equiv.Perm.sign_swap hcd, neg_mul_neg, one_mul]⟩

private theorem spinProjection_edgePair {n : ℕ} [NeZero (n + 1)]
    {a b c d : Vertices n} (hab : a ≠ b) (hcd : c ≠ d) :
    spinProjection n (spinReflectionPair (Q n) (unitEdge a b) (unitEdge c d)
      (spinForm_unitEdge a b hab) (spinForm_unitEdge c d hcd)) =
      alternatingRotation n (doubleSwap hab hcd) := by
  let : Invertible (Q n (unitEdge a b)) := (spinForm_unitEdge a b hab).symm ▸ invertibleOne
  let : Invertible (Q n (unitEdge c d)) := (spinForm_unitEdge c d hcd).symm ▸ invertibleOne
  let P := QuadraticMap.reflection (Q n) (unitEdge a b) *
    QuadraticMap.reflection (Q n) (unitEdge c d)
  let e := WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)
  have hP : e.symm.toLinearMap.comp (P.toLinearMap.comp e.toLinearMap) =
      frameMap (reference n) (reference n) (doubleSwap hab hcd) := by
    apply frameMap_ext (reference n)
    intro i
    apply e.injective
    rw [frameMap_vertex]
    change P (edgeVertex i) = edgeVertex ((Equiv.swap a b * Equiv.swap c d) i)
    rw [mul_apply_eq_comp, reflection_unitEdge_vertex c d i hcd,
      reflection_unitEdge_vertex a b (Equiv.swap c d i) hab, Equiv.Perm.mul_apply]
  let f := QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (n + 1)
  apply f.injective
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have hp : f (spinProjection n (spinReflectionPair (Q n) (unitEdge a b) (unitEdge c d)
        (spinForm_unitEdge a b hab) (spinForm_unitEdge c d hcd))) =
      spinToSpecialOrthogonal (Q n) (spinReflectionPair (Q n) (unitEdge a b) (unitEdge c d)
        (spinForm_unitEdge a b hab) (spinForm_unitEdge c d hcd)) := by
    simp [spinProjection, f]
  rw [hp, coe_spinToSpecialOrthogonal_spinReflectionPair, Subgroup.coe_mul,
    QuadraticMap.coe_reflectionOrthogonal, QuadraticMap.coe_reflectionOrthogonal]
  have hm : (f (alternatingRotation n (doubleSwap hab hcd))).val x =
      Matrix.toLin' (frameMatrix (reference n) (reference n) (doubleSwap hab hcd)) x :=
    QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm_apply _ _ _
  rw [hm]
  have h := congrArg (fun L : SphereAmbient n →ₗ[ℝ] SphereAmbient n => e (L (e.symm x))) hP
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
  rw [← toEuclideanLin_frameMatrix] at h
  exact h

/-- The Spin covering restricted to the inverse image of the simplex rotation group. -/
@[expose]
def spinSimplexProjection (n : ℕ) [NeZero (n + 1)] :
    SpinSimplexGroup n →* simplexRotationGroup n where
  toFun x := ⟨spinProjection n x.val, x.property⟩
  map_one' := Subtype.ext (map_one (spinProjection n))
  map_mul' x y := Subtype.ext (map_mul (spinProjection n) x.val y.val)

/-- The restricted Spin projection has the same underlying map as the full projection. -/
theorem coe_spinSimplexProjection_apply (n : ℕ) [NeZero (n + 1)] (s : SpinSimplexGroup n) :
    (spinSimplexProjection n s : Rotation n) = spinProjection n s.val :=
  rfl

/-- The compact Spin projection onto the rotation group is surjective. -/
theorem spinProjection_surjective (n : ℕ) [NeZero (n + 1)] :
    Function.Surjective (spinProjection n) := by
  have hs : Function.Surjective (realCliffordSpinProjectionZero (n + 1)) := by
    rw [coe_realCliffordSpinProjectionZero]
    exact (realCliffordSpinDoubleCoverZero (n + 1)).rightHom_surjective
  exact
    (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (n + 1)).symm.surjective.comp hs

/-- Every simplex rotation has a lift to the binary simplex group. -/
theorem spinSimplexProjection_surjective (n : ℕ) [NeZero (n + 1)] :
    Function.Surjective (spinSimplexProjection n) := by
  intro y
  obtain ⟨x, hx⟩ := spinProjection_surjective n y.val
  exact ⟨⟨x, by change spinProjection n x ∈ simplexRotationGroup n; rw [hx]; exact y.property⟩,
    Subtype.ext hx⟩

/-- The scalar `-1` in the binary simplex group. -/
def spinSimplexNegOne (n : ℕ) [NeZero (n + 1)] : SpinSimplexGroup n :=
  ⟨spinGroup.negOne (Q n) (nondegenerate_realCliffordForm (n + 1) 0).ne_zero, by
    change spinProjection n (spinGroup.negOne (Q n) _) ∈ simplexRotationGroup n
    simp [spinProjection]⟩

/-- The scalar `-1` of the binary simplex group has square one. -/
theorem spinSimplexNegOne_sq (n : ℕ) [NeZero (n + 1)] : spinSimplexNegOne n ^ 2 = 1 := by
  apply Subtype.ext
  exact (pow_two _).trans (spinGroup.negOne_mul_self _ _)

/-- The scalar `-1` of the binary simplex group differs from the identity. -/
theorem spinSimplexNegOne_ne_one (n : ℕ) [NeZero (n + 1)]
    [Nontrivial (Fin (n + 1) → ℝ)] : spinSimplexNegOne n ≠ 1 :=
  fun h => spinGroup.negOne_ne_one _ _ (congrArg Subtype.val h)

/-- Every Spin lift of the product of two disjoint vertex transpositions squares to the
nontrivial element of the Spin kernel. -/
theorem spinSimplex_sq_of_projection_doubleSwap {n : ℕ} [NeZero (n + 1)]
    [Nontrivial (Fin (n + 1) → ℝ)] {a b c d : Vertices n} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (x : SpinSimplexGroup n)
    (hx : spinProjection n x.val = alternatingRotation n (doubleSwap hab hcd)) :
    x ^ 2 = spinSimplexNegOne n := by
  let y := spinReflectionPair (Q n) (unitEdge a b) (unitEdge c d)
    (spinForm_unitEdge a b hab) (spinForm_unitEdge c d hcd)
  have hy : y ^ 2 = (spinSimplexNegOne n).val :=
    spinReflectionPair_sq_of_isOrtho _ _ (unitEdge_disjoint_ortho hac had hbc hbd)
  have hxy : spinProjection n x.val = spinProjection n y :=
    hx.trans (spinProjection_edgePair hab hcd).symm
  have hxy' : spinToSpecialOrthogonal (Q n) x.val = spinToSpecialOrthogonal (Q n) y := by
    simpa only [spinProjection_toSpecialOrthogonal] using
      congrArg (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (n + 1)) hxy
  apply Subtype.ext
  change x.val ^ 2 = (spinSimplexNegOne n).val
  rcases eq_or_eq_negOne_mul_of_spinToSpecialOrthogonal_eq _ (nondegenerate_realCliffordForm _ 0)
    x.val y hxy' with h | h
  · exact (congrArg (· ^ 2) h).trans hy
  · rw [h, ← hy]
    apply Subtype.ext
    simp only [pow_two, Submonoid.coe_mul, spinGroup.coe_negOne, neg_one_mul, neg_mul_neg]

/-- The kernel of the binary simplex projection consists of the two central lifts
of the identity rotation. -/
theorem mem_ker_spinSimplexProjection {n : ℕ} [NeZero (n + 1)]
    [Nontrivial (Fin (n + 1) → ℝ)] (x : SpinSimplexGroup n)
    (hx : x ∈ (spinSimplexProjection n).ker) :
    x = 1 ∨ x = spinSimplexNegOne n := by
  have h : spinProjection n x.val = 1 := congrArg Subtype.val hx
  have h' : spinToSpecialOrthogonal (Q n) x.val = 1 := by
    have hh := congrArg
      (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (n + 1)) h
    simpa [spinProjection] using hh
  rcases (mem_ker_spinToSpecialOrthogonal_iff (Q n)
    (nondegenerate_realCliffordForm (n + 1) 0) x.val).mp h' with hx | hx
  · exact Or.inl (Subtype.ext hx)
  · exact Or.inr (Subtype.ext hx)

/-- The binary simplex group is perfect in sphere dimensions at least three. -/
theorem commutator_spinSimplexGroup (n : ℕ) [NeZero (n + 1)]
    [Nontrivial (Fin (n + 1) → ℝ)] (hn : 3 ≤ n) :
    commutator (SpinSimplexGroup n) = ⊤ := by
  let a : Vertices n := ⟨0, by omega⟩
  let b : Vertices n := ⟨1, by omega⟩
  let c : Vertices n := ⟨2, by omega⟩
  let d : Vertices n := ⟨3, by omega⟩
  have hab : a ≠ b := fun h => by have h' := congrArg Fin.val h; simp [a, b] at h'
  have hcd : c ≠ d := fun h => by have h' := congrArg Fin.val h; simp [c, d] at h'
  have hac : a ≠ c := fun h => by have h' := congrArg Fin.val h; simp [a, c] at h'
  have had : a ≠ d := fun h => by have h' := congrArg Fin.val h; simp [a, d] at h'
  have hbc : b ≠ c := fun h => by have h' := congrArg Fin.val h; simp [b, c] at h'
  have hbd : b ≠ d := fun h => by have h' := congrArg Fin.val h; simp [b, d] at h'
  let x := spinReflectionPair (Q n) (unitEdge a b) (unitEdge c d)
    (spinForm_unitEdge a b hab) (spinForm_unitEdge c d hcd)
  let s : SpinSimplexGroup n :=
    ⟨x, by
      change spinProjection n x ∈ simplexRotationGroup n
      rw [spinProjection_edgePair hab hcd]
      exact ⟨_, rfl⟩⟩
  have hS : commutator (simplexRotationGroup n) = ⊤ := by
    unfold simplexRotationGroup
    rw [← map_commutator_of_surjective (alternatingRotation n).rangeRestrict_surjective,
      commutator_alternatingGroup_eq_top, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr (alternatingRotation n).rangeRestrict_surjective]
    simp [Vertices, show 5 ≤ n + 2 by omega]
  refine perfect_of_kernel_pair (spinSimplexProjection n) (spinSimplexProjection_surjective n) hS
    (spinSimplexNegOne n) s ?_ ?_ mem_ker_spinSimplexProjection
  · apply Subtype.ext
    apply Subtype.ext
    simp [spinSimplexNegOne, pow_two]
  · exact Subtype.ext (spinReflectionPair_sq_of_isOrtho _ _
      (unitEdge_disjoint_ortho hac had hbc hbd))

/-- The binary simplex subgroup of the compact Spin group is finite. -/
theorem finite_spinSimplexGroup (n : ℕ) [NeZero (n + 1)] :
    (SpinSimplexGroup n : Set (realCliffordSpinGroupZero (n + 1))).Finite := by
  let d := realCliffordSpinDoubleCoverZero (n + 1)
  let : Finite d.rightHom.ker := Set.finite_coe_iff.mpr (by
    rw [← d.range_inl_eq_ker_rightHom, MonoidHom.coe_range]
    exact Set.finite_range _)
  have hQ := isQuotientCoveringMap_realCliffordSpinDoubleCoverZero_rightHom (n + 1)
  have hfin y : Set.Finite ((spinProjection n) ⁻¹' {y}) := by
    let e := QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (n + 1)
    have he : ((spinProjection n) ⁻¹' {y}) =
        ((realCliffordSpinDoubleCoverZero (n + 1)).rightHom ⁻¹' {e y}) := by
      ext x
      simp [spinProjection, e, ContinuousMulEquiv.symm_apply_eq]
    rw [he]
    exact Set.finite_coe_iff.mp (hQ.finite_fiber (e y))
  have hS : (simplexRotationGroup n : Set (Rotation n)).Finite :=
    Set.finite_range (alternatingRotation n)
  convert hS.biUnion (fun y _ => hfin y) using 1
  ext x
  simp [SpinSimplexGroup]

/-- The Spin group covers the simplex rotation quotient with right deck action by the binary simplex group. -/
theorem spinSimplexQuotientCovering (n : ℕ) [NeZero (n + 1)] :
    IsQuotientCoveringMap ((QuotientGroup.mk : Rotation n → SimplexRotationQuotient n) ∘
      spinProjection n) (SpinSimplexGroup n).op := by
  have hquot : Topology.IsQuotientMap (spinProjection n) :=
    Topology.IsQuotientMap.of_surjective_continuous (spinProjection_surjective n)
      (spinProjection n).continuous
  refine ((QuotientGroup.isQuotientMap_mk (simplexRotationGroup n)).comp
    hquot).isQuotientCoveringMap_of_subgroupOp _
    (finite_spinSimplexGroup n).isDiscrete ?_
  intro a b
  change QuotientGroup.mk ((spinProjection n) a) = QuotientGroup.mk ((spinProjection n) b) ↔ _
  rw [QuotientGroup.eq]
  change ((spinProjection n) a)⁻¹ * (spinProjection n) b ∈ simplexRotationGroup n ↔
    (spinProjection n) (a⁻¹ * b) ∈ simplexRotationGroup n
  rw [map_mul, map_inv]

/-- The simplex rotation quotient has zero first integral homology from dimension three on. -/
theorem isZero_rotationQuotientFirstHomology (n : ℕ) (hn : 3 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 1) := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let : Nontrivial (Fin (n + 1) → ℝ) := inferInstance
  let : SimplyConnectedSpace (realCliffordSpinGroupZero (n + 1)) :=
    simplyConnectedSpace_realCliffordSpinGroupZero _ (by omega)
  let : PathConnectedSpace (SimplexRotationQuotient n) :=
    inferInstanceAs (PathConnectedSpace (Quotient (QuotientGroup.leftRel (simplexRotationGroup n))))
  let x : SimplexRotationQuotient n := QuotientGroup.mk (1 : Rotation n)
  let c := spinSimplexQuotientCovering n
  let e : FundamentalGroup _ x ≃* SpinSimplexGroup n :=
    (c.fundamentalGroupEquiv ⟨1, by simp [x]⟩).trans (SpinSimplexGroup n).mulEquivOpMop.symm
  have : Subsingleton (Group.Abelianization (SpinSimplexGroup n)) := by
    have h := commutator_spinSimplexGroup n hn
    unfold Group.Abelianization
    rw [h]
    exact QuotientGroup.subsingleton_quotient_top
  have : Subsingleton (Group.Abelianization (FundamentalGroup _ x)) :=
    e.abelianizationCongr.injective.subsingleton
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact (HurewiczOne.hurewiczHomologyAddEquiv
    (X := TopCat.of (SimplexRotationQuotient n)) x).symm.injective.subsingleton

/-- If `n ≥ 3`, the integral homology in degree `n + 2` of the geodesic critical thickening of
`Sⁿ` vanishes. -/
theorem isZero_criticalGeodesicSphereHomology_shiftedFirst (n : ℕ) (hn : 3 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
        (Real.arccos (-1 / ((n : ℝ) + 1))))))).homology (n + 2)) := by
  simpa only [zero_add, Nat.add_assoc] using
    (isZero_rotationQuotientFirstHomology n hn).of_iso (criticalGeodesicSphereHomologySuccIso n 0)

/-- If `n ≥ 3`, the integral homology in degree `n + 2` of the chordal critical thickening of
`Sⁿ` vanishes. -/
theorem isZero_criticalChordalSphereHomology_shiftedFirst (n : ℕ) (hn : 3 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (TopComb.Examples.Sphere n)
        (Real.sqrt (2 + 2 / ((n : ℝ) + 1))))))).homology (n + 2)) := by
  simpa only [zero_add, Nat.add_assoc] using
    (isZero_rotationQuotientFirstHomology n hn).of_iso (criticalChordalSphereHomologySuccIso n 0)

end TopComb.CriticalSphere
