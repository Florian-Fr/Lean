module

public import TopComb.KTheory.Pull
public import TopComb.KTheory.LineBundles
public import TopComb.Adams.Families
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-!
# Odd families of invertible matrices trivialize multiples of the line bundle on `ℝPᵏ`

An odd continuous family `M : Sᵏ → GL_a(ℂ)` gives an isomorphism of the complex vector bundles
`L_ℂ ⊗ ℂ^a ≅ ℂ^a` over `ℝPᵏ`, `(±u, u ⊗ y) ↦ M(u) y`, which is well defined because
`M(-u) = -M(u)`. With the unitary part `U = M (Mᴴ M)^{-1/2}` (continuous functional calculus) it
is the partial isometry `V(±u) = U(u) (uᴴ ⊗ 1)`: `Vᴴ V = u uᴴ ⊗ 1` and `V Vᴴ = 1`. Hence
`a · [L_ℂ] = a` in `K(ℝPᵏ)`, i.e. `a · ([L_ℂ] − 1) = 0` (Adams, *Vector fields on spheres*;
Atiyah, *K-Theory*, §2.7). A real odd family gives the same by complexification.

* `TopComb.KTheory.unitaryPart`: the unitary part `M (Mᴴ M)^{-1/2}` of an invertible matrix;
* `TopComb.Adams.OddGL.mvnEquiv_rpLineC_kronecker`: `L_ℂ ⊗ 1_a` is equivalent to `1_a`;
* `TopComb.Adams.OddGL.natCast_mul_rpLineC_sub_one`: `a · ([L_ℂ] − 1) = 0` in `K(ℝPᵏ)`;
* `TopComb.Adams.OddGL.natCast_mul_rpLineC_sub_one_real`: the same for real odd families.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Set Filter Topology
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

variable {a : ℕ}

theorem isUnit_conjTranspose_mul_self {m : Mat a} (hm : m.det ≠ 0) : IsUnit (mᴴ * m) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_mul, det_conjTranspose]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (star_ne_zero.mpr hm) hm)

theorem spectrum_conjTranspose_mul_self_subset {m : Mat a} (hm : m.det ≠ 0) :
    spectrum ℝ (mᴴ * m) ⊆ Ioi 0 := by
  intro t ht
  have ht' := ht
  rw [(isHermitian_conjTranspose_mul_self m).spectrum_real_eq_range_eigenvalues] at ht'
  obtain ⟨i, rfl⟩ := ht'
  refine lt_of_le_of_ne (eigenvalues_conjTranspose_mul_self_nonneg m i) fun h0 => ?_
  rw [← h0] at ht
  exact (spectrum.zero_mem_iff ℝ).mp ht (isUnit_conjTranspose_mul_self hm)

theorem continuousOn_invSqrt_Ioi : ContinuousOn invSqrt (Ioi 0) :=
  Real.continuous_sqrt.continuousOn.inv₀ fun _ ht => (Real.sqrt_pos.mpr ht).ne'

/-- The unitary part `m (mᴴ m)^{-1/2}` of an invertible matrix. -/
def unitaryPart (m : Mat a) : Mat a := m * cfc invSqrt (mᴴ * m)

theorem unitaryPart_conjTranspose_mul_self {m : Mat a} (hm : m.det ≠ 0) :
    (unitaryPart m)ᴴ * unitaryPart m = 1 := by
  set w := mᴴ * m with hw
  set s := cfc invSqrt w with hs
  have hspec := spectrum_conjTranspose_mul_self_subset hm
  have hssa : sᴴ = s := cfc_predicate invSqrt w
  have hsw : Commute s w := (Commute.refl w).cfc_real invSqrt
  have hcont : ContinuousOn invSqrt (spectrum ℝ w) := continuousOn_invSqrt_Ioi.mono hspec
  have hssw : s * s * w = 1 := by
    have hwsa : IsSelfAdjoint w := isHermitian_conjTranspose_mul_self m
    have e : s * s * w = cfc (fun t => invSqrt t * invSqrt t * t) w := by
      rw [cfc_mul (fun t => invSqrt t * invSqrt t) (fun t => t) w (hcont.mul hcont)
        continuousOn_id, cfc_id' ℝ w, cfc_mul invSqrt invSqrt w hcont hcont]
    rw [e, ← cfc_one ℝ w]
    refine cfc_congr fun t ht => ?_
    have h0 : 0 < t := hspec ht
    simp only [invSqrt, Pi.one_apply]
    rw [← mul_inv, Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  show (m * s)ᴴ * (m * s) = 1
  rw [conjTranspose_mul, hssa]
  calc s * mᴴ * (m * s) = s * w * s := by rw [hw]; simp only [Matrix.mul_assoc]
    _ = s * s * w := by rw [Matrix.mul_assoc, ← hsw.eq, ← Matrix.mul_assoc]
    _ = 1 := hssw

theorem unitaryPart_mul_conjTranspose_self {m : Mat a} (hm : m.det ≠ 0) :
    unitaryPart m * (unitaryPart m)ᴴ = 1 :=
  mul_eq_one_comm.mp (unitaryPart_conjTranspose_mul_self hm)

theorem unitaryPart_neg (m : Mat a) : unitaryPart (-m) = -unitaryPart m := by
  simp [unitaryPart, conjTranspose_neg]

theorem continuous_unitaryPart {X : Type*} [TopologicalSpace X] {m : X → Mat a}
    (hc : Continuous m) (hm : ∀ x, (m x).det ≠ 0) : Continuous fun x => unitaryPart (m x) := by
  have hw : Continuous fun x => (m x)ᴴ * m x := hc.matrix_conjTranspose.matrix_mul hc
  have hs : Continuous fun x => cfc invSqrt ((m x)ᴴ * m x) := by
    refine Continuous.cfc_of_mem_nhdsSet invSqrt (s := Ioi 0) ?_ hw
      (fun x => isHermitian_conjTranspose_mul_self (m x)) continuousOn_invSqrt_Ioi
    exact isOpen_Ioi.mem_nhdsSet.mpr
      (iUnion_subset fun x => spectrum_conjTranspose_mul_self_subset (hm x))
  exact hc.matrix_mul hs

/-- The matrix of `uᴴ ⊗ 1_a`, from `ℂ^{n} ⊗ ℂ^a` to `ℂ^a`. -/
def rowKron {n : ℕ} (c : Fin n → ℂ) (a : ℕ) : Matrix (Fin a) (Fin n × Fin a) ℂ :=
  Matrix.of fun l jm => if l = jm.2 then star (c jm.1) else 0

theorem rowKron_mul_conjTranspose {n : ℕ} {c : Fin n → ℂ} (hc : c ⬝ᵥ star c = 1) :
    rowKron c a * (rowKron c a)ᴴ = 1 := by
  ext l l'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : l = l'
  · subst h
    rw [one_apply_eq, ← hc, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [rowKron, Ne.symm hb]) (by simp)]
    simp [rowKron, mul_comm]
  · rw [one_apply_ne h]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : l = m
    · subst h1; simp [rowKron, Ne.symm h]
    · simp [rowKron, h1]

theorem conjTranspose_rowKron_mul {n : ℕ} (c : Fin n → ℂ) :
    (rowKron c a)ᴴ * rowKron c a = rankOne c ⊗ₖ (1 : Mat a) := by
  ext ⟨j, m⟩ ⟨j', m'⟩
  rw [Matrix.mul_apply, kroneckerMap_apply]
  by_cases h : m = m'
  · subst h
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [rowKron, hb]) (by simp)]
    simp [rowKron, rankOne_apply]
  · rw [Finset.sum_eq_zero fun b _ => ?_]
    · simp [h]
    · by_cases hb : b = m
      · subst hb; simp [rowKron, h]
      · simp [rowKron, hb]

theorem rowKron_neg {n : ℕ} (c : Fin n → ℂ) : rowKron (-c) a = -rowKron c a := by
  ext l jm
  simp only [rowKron, of_apply, Pi.neg_apply, star_neg, Matrix.neg_apply]
  split_ifs <;> simp

theorem continuous_rowKron {n : ℕ} : Continuous fun c : Fin n → ℂ => rowKron c a :=
  continuous_pi fun l => continuous_pi fun jm => by
    simp only [rowKron, of_apply]
    split_ifs
    · exact (continuous_star.comp (continuous_apply jm.1))
    · exact continuous_const

end TopComb.KTheory

namespace TopComb.Adams.OddGL

open Matrix TopComb.KTheory
open scoped Kronecker

variable {k a : ℕ}

/-- The partial isometry `V(±u) = U(u) (uᴴ ⊗ 1)` on `Sᵏ` of an odd family, `U` the unitary
part. -/
def oddIsoSphere (M : OddGL ℂ k a) (u : Examples.Sphere k) :
    Matrix (Fin a) (Fin (k + 1) × Fin a) ℂ :=
  unitaryPart (M.toFun u) * rowKron (complexifyVec u) a

theorem oddIsoSphere_neg (M : OddGL ℂ k a) (u : Examples.Sphere k) :
    M.oddIsoSphere (-u) = M.oddIsoSphere u := by
  rw [oddIsoSphere, oddIsoSphere, M.map_neg, unitaryPart_neg, complexifyVec_neg, rowKron_neg,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg]

theorem continuous_oddIsoSphere (M : OddGL ℂ k a) : Continuous M.oddIsoSphere :=
  (continuous_unitaryPart M.toFun.continuous M.det_ne_zero).matrix_mul
    (continuous_rowKron.comp (continuous_complexifyVec k))

/-- The partial isometry on `ℝPᵏ` from `L_ℂ ⊗ ℂ^a` to `ℂ^a` of an odd family. -/
def oddIso (M : OddGL ℂ k a) (x : Examples.RP k) : Matrix (Fin a) (Fin (k + 1) × Fin a) ℂ :=
  TauCeti.RealProjectiveSpace.lift k M.oddIsoSphere M.oddIsoSphere_neg x

theorem oddIso_mk (M : OddGL ℂ k a) (u : Examples.Sphere k) :
    M.oddIso (TauCeti.RealProjectiveSpace.mk k u) = M.oddIsoSphere u :=
  TauCeti.RealProjectiveSpace.lift_mk k _ _ u

/-- An odd family `Sᵏ → GL_a(ℂ)` makes `L_ℂ ⊗ 1_a` Murray–von Neumann equivalent to `1_a` on
`ℝPᵏ`. -/
theorem mvnEquiv_rpLineC_kronecker (M : OddGL ℂ k a) :
    MvNEquiv (fun x : Examples.RP k => rpLineC k x ⊗ₖ (1 : Mat a))
      (fun _ : Examples.RP k => (1 : Mat a)) := by
  refine ⟨fun x => ?_, fun _ => Matrix.mul_one 1, M.oddIso,
    continuous_rpLift _ M.continuous_oddIsoSphere, fun x => ?_, fun x => ?_⟩
  · rw [← mul_kronecker_mul, (rpLineC k).mul_self, Matrix.mul_one]
  · induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u => ?_
    beta_reduce
    rw [oddIso_mk, rpLineC_mk, oddIsoSphere, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (unitaryPart (M.toFun u))ᴴ, unitaryPart_conjTranspose_mul_self
        (M.det_ne_zero u), Matrix.one_mul, conjTranspose_rowKron_mul]
  · induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u => ?_
    beta_reduce
    rw [oddIso_mk, oddIsoSphere, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (rowKron _ a), rowKron_mul_conjTranspose (complexifyVec_dotProduct u),
      Matrix.one_mul, unitaryPart_mul_conjTranspose_self (M.det_ne_zero u)]

/-- An odd family `Sᵏ → GL_a(ℂ)` gives `a · ([L_ℂ] − 1) = 0` in `K(ℝPᵏ)`. -/
theorem natCast_mul_rpLineC_sub_one (M : OddGL ℂ k a) :
    (a : K (Examples.RP k)) * ((rpLineC k).toK - 1) = 0 := by
  have h : ((rpLineC k).kron (Proj.one _ a)).toK = (Proj.one (Examples.RP k) a).toK :=
    Proj.toK_eq_of_mvnEquiv ((Proj.mvnEquiv_kronecker _ _).symm.trans
      (M.mvnEquiv_rpLineC_kronecker.congr_right fun _ => rfl))
  rw [Proj.toK_kron, Proj.toK_one] at h
  rw [mul_sub, mul_one, mul_comm, h, sub_self]

/-- A real odd family `Sᵏ → GL_a(ℝ)` gives `a · ([L_ℂ] − 1) = 0` in `K(ℝPᵏ)`. -/
theorem natCast_mul_rpLineC_sub_one_real (M : OddGL ℝ k a) :
    (a : K (Examples.RP k)) * ((rpLineC k).toK - 1) = 0 :=
  M.complexify.natCast_mul_rpLineC_sub_one

end TopComb.Adams.OddGL
