module

public import TopComb.KTheory.Projection
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

/-!
# Line bundles on projective spaces, disc and sphere bundles

Complex line bundles are given here by continuous families of rank-one orthogonal projections
`x ↦ v(x) v(x)ᴴ`, where `v(x)` is a unit vector determined up to a unit scalar (Atiyah,
*K-Theory*, §1.1; Hatcher, *Vector Bundles and K-Theory*, §1.1).

* `TopComb.KTheory.rankOne v`: the matrix `v vᴴ`, a projection for a unit vector `v`
  (`rankOne_mul_self`, `conjTranspose_rankOne`);
* `TopComb.KTheory.Proj.ofUnitVec`: the rank-one projection family of a continuous family of unit
  vectors, trivial through the column partial isometries `TopComb.KTheory.unitCol`;
* `TopComb.KTheory.rpLine n`: the tautological real line bundle `u uᵀ` on `ℝPⁿ`
  (`TauCeti.RealProjectiveSpace n`, which is `TopComb.Examples.RP n`), a family of real
  symmetric idempotent matrices;
* `TopComb.KTheory.rpLineC n`: its complexification `L_ℂ`, the same matrices in `M_{n+1}(ℂ)`;
* `TopComb.KTheory.cpLine n`: the tautological line bundle `H` on `ℂPⁿ` (`z zᴴ` for a unit
  representative `z`);
* `TopComb.KTheory.cpLineSq n`: `H² = H ⊗ H`, the rank-one projection onto the line spanned by
  `z ⊗ z` in `ℂ^{(n+1)²}`, equal to the Kronecker square of `H` (`cpLineSq_eq_kronecker`);
* `TopComb.KTheory.Proj.discBundle P`, `Proj.sphereBundle P`: the disc and sphere bundles
  `D(V) = {(x, v) : P x v = v, ‖v‖ ≤ 1}` and `S(V) = {(x, v) : P x v = v, ‖v‖ = 1}` of the bundle
  `V` of a projection family `P`, closed (compact if `X` is) subsets of `X × ℂ^N`, with their
  projections to `X` and the zero section;
* `TopComb.KTheory.Proj.discHomotopyEquiv P`: the disc bundle deformation retracts onto the zero
  section (`Proj.discContraction`), so the bundle projection `D(V) → X` is a homotopy
  equivalence with homotopy inverse the zero section.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Metric WithLp

/-! ### Rank-one projections -/

section RankOne

variable {N : ℕ}

/-- The rank-one matrix `v vᴴ`; for a unit vector `v` it is the orthogonal projection onto the
line spanned by `v`. -/
def rankOne (v : Fin N → ℂ) : Mat N := vecMulVec v (star v)

theorem rankOne_apply (v : Fin N → ℂ) (i j : Fin N) : rankOne v i j = v i * star (v j) := rfl

theorem rankOne_mul_self {v : Fin N → ℂ} (hv : v ⬝ᵥ star v = 1) :
    rankOne v * rankOne v = rankOne v := by
  rw [rankOne, vecMulVec_mul_vecMulVec, dotProduct_comm, hv, one_smul]

theorem conjTranspose_rankOne (v : Fin N → ℂ) : (rankOne v)ᴴ = rankOne v := by
  rw [rankOne, conjTranspose_vecMulVec, star_star]

theorem rankOne_mulVec (v w : Fin N → ℂ) : rankOne v *ᵥ w = (star v ⬝ᵥ w) • v := by
  ext i
  simp only [rankOne, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem rankOne_mulVec_self {v : Fin N → ℂ} (hv : v ⬝ᵥ star v = 1) : rankOne v *ᵥ v = v := by
  rw [rankOne_mulVec, dotProduct_comm, hv, one_smul]

theorem rankOne_smul (c : ℂ) (hc : c * star c = 1) (v : Fin N → ℂ) :
    rankOne (c • v) = rankOne v := by
  ext i j
  simp only [rankOne_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  linear_combination (v i * star (v j)) * hc

theorem rankOne_neg (v : Fin N → ℂ) : rankOne (-v) = rankOne v := by
  rw [← neg_one_smul ℂ v, rankOne_smul _ (by simp)]

theorem continuous_rankOne : Continuous (rankOne (N := N)) :=
  continuous_id.matrix_vecMulVec continuous_star

/-- The column matrix of a vector; for a unit vector `v` it is a partial isometry from `ℂ` onto
the line spanned by `v`, so `rankOne v` is Murray–von Neumann equivalent to `1 ∈ M_1(ℂ)`. -/
def unitCol (v : Fin N → ℂ) : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun i _ => v i

theorem unitCol_mul_conjTranspose (v : Fin N → ℂ) : unitCol v * (unitCol v)ᴴ = rankOne v := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_one]
  rfl

theorem conjTranspose_unitCol_mul {v : Fin N → ℂ} (hv : v ⬝ᵥ star v = 1) :
    (unitCol v)ᴴ * unitCol v = 1 := by
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, one_apply_eq, ← hv, Matrix.mul_apply]
  simp only [dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem continuous_unitCol : Continuous (unitCol (N := N)) :=
  continuous_matrix fun i _ => continuous_apply i

/-- A continuous family of unit vectors gives a continuous family of rank-one projections. -/
def Proj.ofUnitVec {X : Type*} [TopologicalSpace X] (v : C(X, Fin N → ℂ))
    (hv : ∀ x, v x ⬝ᵥ star (v x) = 1) : Proj X N :=
  ⟨⟨fun x => rankOne (v x), continuous_rankOne.comp v.continuous⟩,
    fun x => rankOne_mul_self (hv x), fun _ => conjTranspose_rankOne _⟩

@[simp]
theorem Proj.ofUnitVec_apply {X : Type*} [TopologicalSpace X] (v : C(X, Fin N → ℂ))
    (hv : ∀ x, v x ⬝ᵥ star (v x) = 1) (x : X) : Proj.ofUnitVec v hv x = rankOne (v x) := rfl

end RankOne

/-! ### The tautological line bundle on real projective space -/

section RealProjective

/-- The lift of a continuous antipodal-invariant function on `Sⁿ` to `ℝPⁿ` is continuous. -/
theorem continuous_rpLift {α : Type*} [TopologicalSpace α] {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → α} (h : ∀ x, f (-x) = f x)
    (hf : Continuous f) : Continuous (TauCeti.RealProjectiveSpace.lift n f h) := by
  refine (TauCeti.RealProjectiveSpace.isQuotientMap_mk n).continuous_iff.2 ?_
  have : TauCeti.RealProjectiveSpace.lift n f h ∘ TauCeti.RealProjectiveSpace.mk n = f :=
    funext (TauCeti.RealProjectiveSpace.lift_mk n f h)
  rwa [this]

/-- The tautological real line bundle on `ℝPⁿ`: the line `±u` gives the real symmetric
idempotent matrix `u uᵀ`. -/
def rpLine (n : ℕ) : C(TauCeti.RealProjectiveSpace n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  ⟨TauCeti.RealProjectiveSpace.lift n (fun u => vecMulVec (ofLp u.1) (ofLp u.1)) fun u => by
      change vecMulVec (-ofLp u.1) (-ofLp u.1) = _
      rw [neg_vecMulVec, vecMulVec_neg, neg_neg],
    continuous_rpLift _ <|
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).matrix_vecMulVec
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)⟩

@[simp]
theorem rpLine_mk (n : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    rpLine n (TauCeti.RealProjectiveSpace.mk n u) = vecMulVec (ofLp u.1) (ofLp u.1) :=
  TauCeti.RealProjectiveSpace.lift_mk n _ _ u

theorem dotProduct_self_of_mem_sphere_real {n : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ofLp u.1 ⬝ᵥ ofLp u.1 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq u.1
  rw [norm_eq_of_mem_sphere u, one_pow] at h
  simpa only [dotProduct, sq] using h.symm

theorem rpLine_mul_self (n : ℕ) (x : TauCeti.RealProjectiveSpace n) :
    rpLine n x * rpLine n x = rpLine n x := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u => ?_
  rw [rpLine_mk, vecMulVec_mul_vecMulVec, dotProduct_self_of_mem_sphere_real, one_smul]

theorem rpLine_transpose (n : ℕ) (x : TauCeti.RealProjectiveSpace n) :
    (rpLine n x)ᵀ = rpLine n x := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u => ?_
  rw [rpLine_mk, transpose_vecMulVec]

/-- The complexification of a unit vector of `ℝⁿ⁺¹`. -/
def complexifyVec {n : ℕ} (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Fin (n + 1) → ℂ :=
  fun i => (ofLp u.1 i : ℂ)

theorem complexifyVec_neg {n : ℕ} (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    complexifyVec (-u) = -complexifyVec u := by
  funext i
  simp [complexifyVec]

theorem complexifyVec_dotProduct {n : ℕ} (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    complexifyVec u ⬝ᵥ star (complexifyVec u) = 1 := by
  have h := dotProduct_self_of_mem_sphere_real u
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one] at h'
  simpa [dotProduct, complexifyVec] using h'

theorem continuous_complexifyVec (n : ℕ) :
    Continuous (complexifyVec (n := n)) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp
    ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))

/-- The matrices of `L_ℂ`, as a continuous map. -/
def rpLineCMap (n : ℕ) : C(TauCeti.RealProjectiveSpace n, Mat (n + 1)) :=
  ⟨TauCeti.RealProjectiveSpace.lift n (fun u => rankOne (complexifyVec u)) fun u => by
      rw [complexifyVec_neg, rankOne_neg],
    continuous_rpLift _ (continuous_rankOne.comp (continuous_complexifyVec n))⟩

theorem rpLineCMap_mk (n : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    rpLineCMap n (TauCeti.RealProjectiveSpace.mk n u) = rankOne (complexifyVec u) :=
  TauCeti.RealProjectiveSpace.lift_mk n _ _ u

/-- The complexification `L_ℂ` of the tautological line bundle on `ℝPⁿ`: the real symmetric
matrix `u uᵀ`, viewed in `M_{n+1}(ℂ)`. -/
def rpLineC (n : ℕ) : Proj (TauCeti.RealProjectiveSpace n) (n + 1) :=
  ⟨rpLineCMap n,
    fun x => by
      induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u => ?_
      rw [rpLineCMap_mk]
      exact rankOne_mul_self (complexifyVec_dotProduct u),
    fun x => by
      induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u => ?_
      rw [rpLineCMap_mk]
      exact conjTranspose_rankOne _⟩

@[simp]
theorem rpLineC_mk (n : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    rpLineC n (TauCeti.RealProjectiveSpace.mk n u) = rankOne (complexifyVec u) :=
  rpLineCMap_mk n u

/-- `L_ℂ` is the complexification of the real tautological line bundle. -/
theorem rpLineC_eq_map (n : ℕ) (x : TauCeti.RealProjectiveSpace n) :
    rpLineC n x = (rpLine n x).map (fun r : ℝ => (r : ℂ)) := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u => ?_
  rw [rpLineC_mk, rpLine_mk]
  ext i j
  simp [rankOne_apply, complexifyVec, vecMulVec_apply]

end RealProjective

/-! ### The tautological line bundle on complex projective space and its square -/

section ComplexProjective

theorem dotProduct_star_of_mem_sphere {N : ℕ} (z : sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    ofLp z.1 ⬝ᵥ star (ofLp z.1) = 1 := by
  rw [← EuclideanSpace.inner_eq_star_dotProduct]
  exact inner_self_eq_one_of_norm_eq_one (norm_eq_of_mem_sphere z)

theorem norm_toLp_eq_one {N : ℕ} {v : Fin N → ℂ} (hv : v ⬝ᵥ star v = 1) :
    ‖toLp 2 v‖ = 1 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (toLp 2 v)
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLp, hv] at h
  have h' : ((‖toLp 2 v‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [Complex.ofReal_pow]; exact h.symm
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (Complex.ofReal_eq_one.1 h')

theorem unit_mul_star (c : sphere (0 : ℂ) 1) : (c : ℂ) * star (c : ℂ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_eq_of_mem_sphere c]
  simp

/-- The lift of a continuous function on `S^{2n+1}` invariant under unit scalars to `ℂPⁿ` is
continuous. -/
theorem continuous_cpLift {α : Type*} [TopologicalSpace α] {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → α}
    (h : ∀ (c : sphere (0 : ℂ) 1) x, f (c • x) = f x) (hf : Continuous f) :
    Continuous (TauCeti.ComplexProjectiveSpace.lift n f h) := by
  refine (TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk n).isQuotientMap.continuous_iff.2 ?_
  have : TauCeti.ComplexProjectiveSpace.lift n f h ∘ TauCeti.ComplexProjectiveSpace.mk n = f :=
    funext (TauCeti.ComplexProjectiveSpace.lift_mk n f h)
  rwa [this]

/-- The matrices of `H`, as a continuous map. -/
def cpLineMap (n : ℕ) : C(TauCeti.ComplexProjectiveSpace n, Mat (n + 1)) :=
  ⟨TauCeti.ComplexProjectiveSpace.lift n (fun z => rankOne (ofLp z.1)) fun c z => by
      change rankOne ((c : ℂ) • ofLp z.1) = _
      exact rankOne_smul _ (unit_mul_star c) _,
    continuous_cpLift _ <|
      continuous_rankOne.comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)⟩

theorem cpLineMap_mk (n : ℕ) (z : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    cpLineMap n (TauCeti.ComplexProjectiveSpace.mk n z) = rankOne (ofLp z.1) :=
  TauCeti.ComplexProjectiveSpace.lift_mk n _ _ z

/-- The tautological line bundle `H` on `ℂPⁿ`: the line through a unit vector `z` gives the
orthogonal projection `z zᴴ` onto it. -/
def cpLine (n : ℕ) : Proj (TauCeti.ComplexProjectiveSpace n) (n + 1) :=
  ⟨cpLineMap n,
    fun x => by
      induction x using TauCeti.ComplexProjectiveSpace.inductionOn with | h z => ?_
      rw [cpLineMap_mk]
      exact rankOne_mul_self (dotProduct_star_of_mem_sphere z),
    fun x => by
      induction x using TauCeti.ComplexProjectiveSpace.inductionOn with | h z => ?_
      rw [cpLineMap_mk]
      exact conjTranspose_rankOne _⟩

@[simp]
theorem cpLine_mk (n : ℕ) (z : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    cpLine n (TauCeti.ComplexProjectiveSpace.mk n z) = rankOne (ofLp z.1) :=
  cpLineMap_mk n z

/-- The vector `v ⊗ w` of `ℂ^{N M}`, indexed through `Fin N × Fin M ≃ Fin (N * M)`. -/
def kronVec {N M : ℕ} (v : Fin N → ℂ) (w : Fin M → ℂ) : Fin (N * M) → ℂ :=
  fun m => v (finProdFinEquiv.symm m).1 * w (finProdFinEquiv.symm m).2

theorem kronVec_finProdFinEquiv {N M : ℕ} (v : Fin N → ℂ) (w : Fin M → ℂ) (i : Fin N)
    (j : Fin M) : kronVec v w (finProdFinEquiv (i, j)) = v i * w j := by
  simp [kronVec]

theorem kronVec_dotProduct {N M : ℕ} (v : Fin N → ℂ) (w : Fin M → ℂ) :
    kronVec v w ⬝ᵥ star (kronVec v w) = (v ⬝ᵥ star v) * (w ⬝ᵥ star w) := by
  simp only [dotProduct, Pi.star_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [kronVec_finProdFinEquiv, star_mul']
  ring

theorem kronVec_smul {N M : ℕ} (a b : ℂ) (v : Fin N → ℂ) (w : Fin M → ℂ) :
    kronVec (a • v) (b • w) = (a * b) • kronVec v w := by
  funext m
  simp only [kronVec, Pi.smul_apply, smul_eq_mul]
  ring

theorem continuous_kronVec {N M : ℕ} :
    Continuous fun p : (Fin N → ℂ) × (Fin M → ℂ) => kronVec p.1 p.2 :=
  continuous_pi fun _ => ((continuous_apply _).comp continuous_fst).mul
    ((continuous_apply _).comp continuous_snd)

theorem rankOne_kronVec {N M : ℕ} (v : Fin N → ℂ) (w : Fin M → ℂ) :
    rankOne (kronVec v w) =
      reindex finProdFinEquiv finProdFinEquiv (kroneckerMap (· * ·) (rankOne v) (rankOne w)) := by
  ext a b
  simp only [rankOne_apply, reindex_apply, submatrix_apply, kroneckerMap_apply, kronVec,
    star_mul']
  ring

/-- The matrices of `H²`, as a continuous map. -/
def cpLineSqMap (n : ℕ) : C(TauCeti.ComplexProjectiveSpace n, Mat ((n + 1) * (n + 1))) :=
  ⟨TauCeti.ComplexProjectiveSpace.lift n (fun z => rankOne (kronVec (ofLp z.1) (ofLp z.1)))
      fun c z => by
        change rankOne (kronVec ((c : ℂ) • ofLp z.1) ((c : ℂ) • ofLp z.1)) = _
        rw [kronVec_smul]
        refine rankOne_smul _ ?_ _
        rw [star_mul', mul_mul_mul_comm, unit_mul_star, one_mul],
    continuous_cpLift _ <| continuous_rankOne.comp <| continuous_kronVec.comp <|
      (((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).prodMk
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)⟩

theorem cpLineSqMap_mk (n : ℕ) (z : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    cpLineSqMap n (TauCeti.ComplexProjectiveSpace.mk n z) =
      rankOne (kronVec (ofLp z.1) (ofLp z.1)) :=
  TauCeti.ComplexProjectiveSpace.lift_mk n _ _ z

/-- The square `H² = H ⊗ H` of the tautological line bundle on `ℂPⁿ`: the orthogonal projection
onto the line spanned by `z ⊗ z` in `ℂ^{(n+1)²}`. -/
def cpLineSq (n : ℕ) : Proj (TauCeti.ComplexProjectiveSpace n) ((n + 1) * (n + 1)) :=
  ⟨cpLineSqMap n,
    fun x => by
      induction x using TauCeti.ComplexProjectiveSpace.inductionOn with | h z => ?_
      rw [cpLineSqMap_mk]
      refine rankOne_mul_self ?_
      rw [kronVec_dotProduct, dotProduct_star_of_mem_sphere, one_mul],
    fun x => by
      induction x using TauCeti.ComplexProjectiveSpace.inductionOn with | h z => ?_
      rw [cpLineSqMap_mk]
      exact conjTranspose_rankOne _⟩

@[simp]
theorem cpLineSq_mk (n : ℕ) (z : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    cpLineSq n (TauCeti.ComplexProjectiveSpace.mk n z) =
      rankOne (kronVec (ofLp z.1) (ofLp z.1)) :=
  cpLineSqMap_mk n z

/-- `H²` is the Kronecker square `H ⊗ H` (reindexed by `Fin (n+1) × Fin (n+1) ≃ Fin ((n+1)²)`). -/
theorem cpLineSq_eq_kronecker (n : ℕ) (x : TauCeti.ComplexProjectiveSpace n) :
    cpLineSq n x = reindex finProdFinEquiv finProdFinEquiv
      (kroneckerMap (· * ·) (cpLine n x) (cpLine n x)) := by
  induction x using TauCeti.ComplexProjectiveSpace.inductionOn with | h z => ?_
  rw [cpLineSq_mk, cpLine_mk]
  exact rankOne_kronVec _ _

end ComplexProjective

/-! ### Disc and sphere bundles -/

namespace Proj

variable {X : Type*} [TopologicalSpace X] {N : ℕ}

/-- The disc bundle `D(V) = {(x, v) : P x v = v, ‖v‖ ≤ 1}` of the bundle `V` of a projection
family `P`, as a subset of `X × ℂ^N`. -/
def discBundle (P : Proj X N) : Set (X × EuclideanSpace ℂ (Fin N)) :=
  {p | P p.1 *ᵥ ofLp p.2 = ofLp p.2 ∧ ‖p.2‖ ≤ 1}

/-- The sphere bundle `S(V) = {(x, v) : P x v = v, ‖v‖ = 1}` of the bundle `V` of a projection
family `P`, as a subset of `X × ℂ^N`. -/
def sphereBundle (P : Proj X N) : Set (X × EuclideanSpace ℂ (Fin N)) :=
  {p | P p.1 *ᵥ ofLp p.2 = ofLp p.2 ∧ ‖p.2‖ = 1}

theorem mem_discBundle {P : Proj X N} {p : X × EuclideanSpace ℂ (Fin N)} :
    p ∈ P.discBundle ↔ P p.1 *ᵥ ofLp p.2 = ofLp p.2 ∧ ‖p.2‖ ≤ 1 := Iff.rfl

theorem mem_sphereBundle {P : Proj X N} {p : X × EuclideanSpace ℂ (Fin N)} :
    p ∈ P.sphereBundle ↔ P p.1 *ᵥ ofLp p.2 = ofLp p.2 ∧ ‖p.2‖ = 1 := Iff.rfl

theorem sphereBundle_subset_discBundle (P : Proj X N) : P.sphereBundle ⊆ P.discBundle :=
  fun _ hp => ⟨hp.1, hp.2.le⟩

theorem continuous_mulVec_snd (P : Proj X N) :
    Continuous fun p : X × EuclideanSpace ℂ (Fin N) => P p.1 *ᵥ ofLp p.2 :=
  (P.continuous.comp continuous_fst).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

theorem isClosed_discBundle (P : Proj X N) : IsClosed P.discBundle :=
  (isClosed_eq P.continuous_mulVec_snd ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).inter
    (isClosed_le continuous_snd.norm continuous_const)

theorem isClosed_sphereBundle (P : Proj X N) : IsClosed P.sphereBundle :=
  (isClosed_eq P.continuous_mulVec_snd ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).inter
    (isClosed_eq continuous_snd.norm continuous_const)

theorem isCompact_discBundle [CompactSpace X] (P : Proj X N) : IsCompact P.discBundle :=
  (isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin N)) 1)).of_isClosed_subset
    P.isClosed_discBundle fun _ hp => ⟨Set.mem_univ _, mem_closedBall_zero_iff.2 hp.2⟩

theorem isCompact_sphereBundle [CompactSpace X] (P : Proj X N) : IsCompact P.sphereBundle :=
  P.isCompact_discBundle.of_isClosed_subset P.isClosed_sphereBundle P.sphereBundle_subset_discBundle

instance [CompactSpace X] (P : Proj X N) : CompactSpace P.discBundle :=
  isCompact_iff_compactSpace.1 P.isCompact_discBundle

instance [CompactSpace X] (P : Proj X N) : CompactSpace P.sphereBundle :=
  isCompact_iff_compactSpace.1 P.isCompact_sphereBundle

/-- The bundle projection `D(V) → X`. -/
def discProj (P : Proj X N) : C(P.discBundle, X) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The bundle projection `S(V) → X`. -/
def sphereProj (P : Proj X N) : C(P.sphereBundle, X) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The inclusion `S(V) → D(V)`. -/
def sphereToDisc (P : Proj X N) : C(P.sphereBundle, P.discBundle) :=
  ⟨fun p => ⟨p.1, P.sphereBundle_subset_discBundle p.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem zero_mem_discBundle (P : Proj X N) (x : X) :
    ((x, 0) : X × EuclideanSpace ℂ (Fin N)) ∈ P.discBundle :=
  ⟨by rw [WithLp.ofLp_zero, mulVec_zero], by simp⟩

/-- The zero section `X → D(V)`. -/
def zeroSection (P : Proj X N) : C(X, P.discBundle) :=
  ⟨fun x => ⟨(x, 0), P.zero_mem_discBundle x⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

@[simp]
theorem discProj_apply (P : Proj X N) (p : P.discBundle) : P.discProj p = p.1.1 := rfl

@[simp]
theorem sphereProj_apply (P : Proj X N) (p : P.sphereBundle) : P.sphereProj p = p.1.1 := rfl

@[simp]
theorem sphereToDisc_apply_coe (P : Proj X N) (p : P.sphereBundle) :
    (P.sphereToDisc p : X × EuclideanSpace ℂ (Fin N)) = p := rfl

@[simp]
theorem zeroSection_apply_coe (P : Proj X N) (x : X) :
    (P.zeroSection x : X × EuclideanSpace ℂ (Fin N)) = (x, 0) := rfl

theorem discProj_comp_zeroSection (P : Proj X N) :
    P.discProj.comp P.zeroSection = ContinuousMap.id X := rfl

theorem discProj_comp_sphereToDisc (P : Proj X N) :
    P.discProj.comp P.sphereToDisc = P.sphereProj := rfl

theorem smul_mem_discBundle (P : Proj X N) {p : X × EuclideanSpace ℂ (Fin N)}
    (hp : p ∈ P.discBundle) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (p.1, t • p.2) ∈ P.discBundle := by
  refine ⟨?_, ?_⟩
  · change P p.1 *ᵥ ofLp (t • p.2) = ofLp (t • p.2)
    rw [WithLp.ofLp_smul, ← smul_one_smul ℂ t (ofLp p.2), mulVec_smul, hp.1]
  · change ‖t • p.2‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg ht0]
    nlinarith [norm_nonneg p.2, hp.2]

/-- The straight-line deformation retraction `(t, (x, v)) ↦ (x, (1 - t) v)` of the disc bundle
onto its zero section. -/
def discContraction (P : Proj X N) :
    ContinuousMap.Homotopy (ContinuousMap.id P.discBundle) (P.zeroSection.comp P.discProj) where
  toFun q := ⟨(q.2.1.1, (1 - (q.1 : ℝ)) • q.2.1.2),
    P.smul_mem_discBundle q.2.2 (sub_nonneg.2 q.1.2.2) (sub_le_self _ q.1.2.1)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk ?_
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  map_zero_left q := by
    apply Subtype.ext
    simp
  map_one_left q := by
    apply Subtype.ext
    simp

/-- The bundle projection `D(V) → X` is a homotopy equivalence, with homotopy inverse the zero
section. -/
def discHomotopyEquiv (P : Proj X N) : ContinuousMap.HomotopyEquiv P.discBundle X where
  toFun := P.discProj
  invFun := P.zeroSection
  left_inv := ⟨P.discContraction.symm⟩
  right_inv := by
    rw [discProj_comp_zeroSection]

end Proj

end TopComb.KTheory
