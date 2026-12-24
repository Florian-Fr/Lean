module

public import TopComb.ClassifyingSpaces.CyclicPeriodicity.Multiplication
public import TopComb.ClassifyingSpaces.CyclicPeriodicity.ScalarSpheres
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.QuotSMulTop

/-!
# The cohomology of the orbit spaces `S(ℂⁿ⁺¹)/μ_m`

The group `μ_m` of the `m`-th roots of unity acts on the unit sphere `S(ℂⁿ⁺¹)` by scalar
multiplication. The Gysin sequence of `S(ℂⁿ⁺¹)/μ_m → S(ℂⁿ⁺¹)/S¹ = ℂPⁿ`, whose Euler class is `m c`,
determines the cohomology with coefficients in a module `M`: it is `M/mM` in the even degrees
`2, 4, …, 2n`, the `m`-torsion of `M` in the odd degrees `1, 3, …, 2n - 1`, isomorphic to `M` in
degree `2n + 1`, and zero above.

## References

* T. tom Dieck, *Transformation Groups*, III.(2.7), Exercise 2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti Module Metric
open TopComb.PairLocalization (H pull)

namespace TopComb

/-! ### Two lemmas on multiples of an isomorphism -/

section Algebra

variable {K : Type*} [CommRing K] {A A' B M : Type*} [AddCommGroup A] [Module K A] [AddCommGroup A']
  [Module K A'] [AddCommGroup B] [Module K B] [AddCommGroup M] [Module K M]

/-- If `f : A → B` is surjective with kernel the image of `m e`, where `e` is an isomorphism onto
`A ≅ M`, then `B ≅ M/mM`. -/
theorem nonempty_equiv_quotSMulTop (m : ℕ) {f : A →ₗ[K] B} {e : A' →ₗ[K] A}
    (hf : Function.Surjective f) (hef : Function.Exact (m • e) f) (he : Function.Surjective e)
    (φ : A ≃ₗ[K] M) : Nonempty (B ≃ₗ[K] QuotSMulTop (m : K) M) := by
  let g : A →ₗ[K] QuotSMulTop (m : K) M := (Submodule.mkQ _) ∘ₗ φ.toLinearMap
  have hg : Function.Surjective g := (Submodule.mkQ_surjective _).comp φ.surjective
  have hk : LinearMap.ker f = LinearMap.ker g := by
    ext a
    rw [LinearMap.mem_ker, hef a, LinearMap.mem_ker]
    refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm
    rw [Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨φ (e b), trivial, ?_⟩
      rw [← map_smul, Nat.cast_smul_eq_nsmul, LinearMap.smul_apply]
      rfl
    · rintro ⟨b, -, hb⟩
      obtain ⟨c, hc⟩ := he (φ.symm b)
      refine ⟨c, φ.injective ?_⟩
      rw [LinearMap.smul_apply, hc, map_nsmul, LinearEquiv.apply_symm_apply,
        ← Nat.cast_smul_eq_nsmul K, hb]
      rfl
  exact ⟨(f.quotKerEquivOfSurjective hf).symm.trans ((Submodule.quotEquivOfEq _ _ hk).trans
    (g.quotKerEquivOfSurjective hg))⟩

/-- If `g : B → A` is injective with image the kernel of `m e`, where `e` is injective on `A ≅ M`,
then `B` is the `m`-torsion of `M`. -/
theorem nonempty_equiv_torsionBy (m : ℕ) {g : B →ₗ[K] A} {e : A →ₗ[K] A'}
    (hg : Function.Injective g) (hge : Function.Exact g (m • e)) (he : Function.Injective e)
    (φ : A ≃ₗ[K] M) : Nonempty (B ≃ₗ[K] Submodule.torsionBy K M (m : K)) := by
  have hr : (LinearMap.range g).map φ.toLinearMap = Submodule.torsionBy K M (m : K) := by
    ext x
    rw [Submodule.mem_torsionBy_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have h : m • e a = 0 := (hge a).2 ha
      have h' : (m : K) • a = 0 := he (by
        rw [map_zero, map_smul, Nat.cast_smul_eq_nsmul, h])
      change (m : K) • φ a = 0
      rw [← map_smul, h', map_zero]
    · intro hx
      refine ⟨φ.symm x, (hge _).1 ?_, φ.apply_symm_apply x⟩
      rw [LinearMap.smul_apply, ← map_nsmul, ← Nat.cast_smul_eq_nsmul K, ← map_smul, hx, map_zero,
        map_zero]
  exact ⟨(LinearEquiv.ofInjective g hg).trans ((φ.submoduleMap _).trans (LinearEquiv.ofEq _ _ hr))⟩

end Algebra

/-! ### The sphere and the projective space -/

namespace ScalarSphere

variable (n : ℕ)

/-- The real isometry `ℂⁿ⁺¹ ≅ ℝ²ⁿ⁺²` restricts to a homeomorphism of unit spheres. -/
def homeomorphRealSphere :
    ScalarSphere n ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1)))) 1 where
  toFun x := ⟨complexEuclideanRealLinearIsometryEquiv (n + 1) x.vec,
    mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans x.norm_vec)⟩
  invFun y := ofVec ((complexEuclideanRealLinearIsometryEquiv (n + 1)).symm y.1)
    ((LinearIsometryEquiv.norm_map _ _).trans (mem_sphere_zero_iff_norm.1 y.2))
  left_inv x := vec_injective (LinearIsometryEquiv.symm_apply_apply _ x.vec)
  right_inv y := Subtype.ext (LinearIsometryEquiv.apply_symm_apply _ y.1)
  continuous_toFun :=
    ((LinearIsometryEquiv.continuous _).comp continuous_vec).subtype_mk _
  continuous_invFun :=
    ((LinearIsometryEquiv.continuous _).comp continuous_subtype_val).subtype_mk _

/-- `S(ℂⁿ⁺¹)` is a sphere of dimension `2n + 1`. -/
def homeomorphSphere : ScalarSphere n ≃ₜ TopCat.sphere.{0} (2 * n + 1) :=
  (homeomorphRealSphere n).trans Homeomorph.ulift.symm

/-- `S(ℂⁿ⁺¹)` is path connected. -/
instance : PathConnectedSpace (ScalarSphere n) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℂ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_real_of_complex, finrank_euclideanSpace_fin]
    norm_cast
    omega
  exact isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere hrank (0 : EuclideanSpace ℂ (Fin (n + 1))) zero_le_one)

/-- The orbit space `S(ℂⁿ⁺¹)/S¹` is the complex projective space `ℂPⁿ`. -/
def orbitHomeomorph : orbitRel.Quotient Circle (ScalarSphere n) ≃ₜ ComplexProjectiveSpace n where
  toFun := Quotient.lift (fun x ↦ ComplexProjectiveSpace.mk n x) fun x y ⟨g, hg⟩ ↦
    (ComplexProjectiveSpace.mk_eq_mk_iff n x y).2 ⟨⟨g, mem_sphere_zero_iff_norm.2 g.norm_coe⟩, hg⟩
  invFun := ComplexProjectiveSpace.lift n (fun x ↦ Quotient.mk (orbitRel Circle (ScalarSphere n)) x)
    fun c _ ↦ Quotient.sound ⟨⟨c.1, c.2⟩, rfl⟩
  left_inv x := Quotient.inductionOn x fun y ↦ ComplexProjectiveSpace.lift_mk n _ _ y
  right_inv x := by
    induction x using ComplexProjectiveSpace.inductionOn with
    | h x => rw [ComplexProjectiveSpace.lift_mk]; rfl
  continuous_toFun := (ComplexProjectiveSpace.continuous_mk n).quotient_lift _
  continuous_invFun := by
    have h : Continuous fun x : ScalarSphere n ↦
        (Quotient.mk _ x : orbitRel.Quotient Circle (ScalarSphere n)) := continuous_quotient_mk'
    exact (ComplexProjectiveSpace.isOpenQuotientMap_mk n).isQuotientMap.continuous_iff.2
      (h.congr fun x ↦ (ComplexProjectiveSpace.lift_mk n _ _ x).symm)

variable {n} {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- The cohomology of `S(ℂⁿ⁺¹)` vanishes outside of the degrees `0` and `2n + 1`. -/
theorem subsingleton_cohomology {i : ℕ} (h₀ : i ≠ 0) (hi : i ≠ 2 * n + 1) :
    Subsingleton (H M (TopCat.of (ScalarSphere n)) i) := by
  obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
  have := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_topCatSphere_of_ne K M (2 * n + 1) q hi)
  exact
    (homotopyPullback (homeomorphSphere n).toHomotopyEquiv M (q + 1)).symm.injective.subsingleton

/-- The cohomology of `S(ℂⁿ⁺¹)/S¹` vanishes in odd degrees. -/
theorem subsingleton_cohomology_orbit_of_odd {i : ℕ} (hi : Odd i) :
    Subsingleton (H M (TopCat.of (orbitRel.Quotient Circle (ScalarSphere n))) i) := by
  have := ModuleCat.subsingleton_of_isZero
    (ComplexProjectiveSpace.isZero_singularCohomology_of_odd (n := n) (ModuleCat.of K K) M hi)
  exact (homotopyPullback (orbitHomeomorph n).toHomotopyEquiv M i).symm.injective.subsingleton

/-- The cohomology of `S(ℂⁿ⁺¹)/S¹` vanishes above degree `2n`. -/
theorem subsingleton_cohomology_orbit_of_lt {i : ℕ} (hi : 2 * n < i) :
    Subsingleton (H M (TopCat.of (orbitRel.Quotient Circle (ScalarSphere n))) i) := by
  have := ModuleCat.subsingleton_of_isZero
    (ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := n) (ModuleCat.of K K) M hi)
  exact (homotopyPullback (orbitHomeomorph n).toHomotopyEquiv M i).symm.injective.subsingleton

/-- The cohomology of `S(ℂⁿ⁺¹)/S¹` in the even degrees up to `2n` is `M`. -/
def cohomologyOrbitEquiv {i : ℕ} (hi : i ≤ n) :
    H M (TopCat.of (orbitRel.Quotient Circle (ScalarSphere n))) (2 * i) ≃ₗ[K] M :=
  (homotopyPullback (orbitHomeomorph n).toHomotopyEquiv M (2 * i)).symm.trans
    (ComplexProjectiveSpace.singularCohomologyEquivSelf K M hi)

/-- The class `c ∈ H²(S(ℂⁿ⁺¹)/S¹; K)`. -/
def orbitChern (n : ℕ) (K : Type) [CommRing K] :
    H (ModuleCat.of K K) (TopCat.of (orbitRel.Quotient Circle (ScalarSphere n))) 2 :=
  CircleNumeration.chern K (toJoin n) (toJoin_smul n)

/-- A numeration of the circle space `S(ℂⁿ⁺¹)`. -/
def numeration (n : ℕ) : CircleNumeration (ScalarSphere n) :=
  (CircleNumeration.nonempty ⟨toJoin n, toJoin_smul n⟩).some

/-- The product with `c` is bijective on `Hᵏ(S(ℂⁿ⁺¹)/S¹; M)` for `k + 2 ≤ 2n`. -/
theorem bijective_cup_orbitChern {k : ℕ} (hk : k + 2 ≤ 2 * n) :
    Function.Bijective (cupRight M (orbitChern n K) k (k + 2) rfl) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := (CircleNumeration.exact_moduleGysin_cup M (numeration n) (toJoin n)
      (toJoin_smul n) (k + 1) k rfl x).1 hx
    have := subsingleton_cohomology (n := n) M (i := k + 1) (by omega) (by omega)
    rw [Subsingleton.elim y 0, map_zero]
  · intro y
    have := subsingleton_cohomology (n := n) M (i := k + 2) (by omega) (by omega)
    exact (CircleNumeration.exact_cup_moduleProj M (numeration n) (toJoin n) (toJoin_smul n) k
      (k + 2) rfl y).1 (Subsingleton.elim _ _)

/-! ### The orbit spaces of the roots of unity -/

variable {m : ℕ}

/-- **The Gysin sequence of `S(ℂⁿ⁺¹)/μ_m → S(ℂⁿ⁺¹)/S¹`**, with the Euler class `m c`. -/
theorem exists_gysin_scalarSphere (hm : m ≠ 0) :
    ∃ ψ : ∀ j p, j + 1 = p + 2 → (H M (TopCat.of (orbitRel.Quotient (circleRoots m)
        (ScalarSphere n))) j →ₗ[K] H M (TopCat.of (orbitRel.Quotient Circle (ScalarSphere n))) p),
      (∀ p j (h : p + 2 = j), Function.Exact (m • cupRight M (orbitChern n K) p j h)
        (pull M (TopCat.ofHom (CircleNumeration.rootsProj (P := ScalarSphere n) m)) j)) ∧
      (∀ j p (h : j + 1 = p + 2), Function.Exact
        (pull M (TopCat.ofHom (CircleNumeration.rootsProj (P := ScalarSphere n) m)) j) (ψ j p h)) ∧
      ∀ j p (h : j + 1 = p + 2),
        Function.Exact (ψ j p h) (m • cupRight M (orbitChern n K) p (j + 1) h.symm) := by
  have he := (isLineEulerClass_smul_circleChern K m).pullback (numeration n) (toJoin n)
    (toJoin_smul n)
  have hc (p j : ℕ) (h : p + 2 = j) : cupRight M (TopCat.singularCohomologyMap (TopCat.ofHom
      (MilnorJoin.onOrbits (toJoin n) (toJoin_smul n))) 2 (m • circleChern K)) p j h =
        m • cupRight M (orbitChern n K) p j h := by
    refine LinearMap.ext fun a ↦ ?_
    simp only [orbitChern, cupRight, map_nsmul, LinearMap.smul_apply]
  obtain ⟨⟨ψ, h₁, h₂, h₃⟩, -⟩ := he.exists_gysin_roots M hm
  refine ⟨ψ, fun p j h ↦ ?_, h₂, fun j p h ↦ ?_⟩
  · rw [← hc]
    exact h₁ p j h
  · rw [← hc]
    exact h₃ j p h

variable (n) in
/-- **`H²ⁱ(S(ℂⁿ⁺¹)/μ_m; M) ≅ M/mM` for `0 < i ≤ n`.** -/
theorem nonempty_cohomology_rootsOrbit_even (hm : m ≠ 0) {i : ℕ} (h₀ : 0 < i) (hi : i ≤ n) :
    Nonempty (H M (TopCat.of (orbitRel.Quotient (circleRoots m) (ScalarSphere n))) (2 * i) ≃ₗ[K]
      QuotSMulTop (m : K) M) := by
  obtain ⟨ψ, h₁, h₂, -⟩ := exists_gysin_scalarSphere (n := n) M hm
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  refine nonempty_equiv_quotSMulTop m ?_ (h₁ (2 * j) (2 * (j + 1)) (by ring))
    (bijective_cup_orbitChern M (n := n) (k := 2 * j) (by omega)).2
    (cohomologyOrbitEquiv M hi)
  intro x
  have := subsingleton_cohomology_orbit_of_odd (n := n) M (i := 2 * j + 1) ⟨j, rfl⟩
  exact (h₂ (2 * (j + 1)) (2 * j + 1) (by ring) x).1 (Subsingleton.elim _ _)

/-- The connecting map of the Gysin sequence is injective in odd degrees. -/
theorem injective_gysin_of_odd {i : ℕ}
    {ψ : H M (TopCat.of (orbitRel.Quotient (circleRoots m) (ScalarSphere n))) (2 * i + 1) →ₗ[K]
      H M (TopCat.of (orbitRel.Quotient Circle (ScalarSphere n))) (2 * i)}
    (h : Function.Exact (pull M (TopCat.ofHom (CircleNumeration.rootsProj (P := ScalarSphere n) m))
      (2 * i + 1)) ψ) : Function.Injective ψ := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (h x).1 hx
  have := subsingleton_cohomology_orbit_of_odd (n := n) M (i := 2 * i + 1) ⟨i, rfl⟩
  rw [Subsingleton.elim y 0, map_zero]

variable (n) in
/-- **`H²ⁱ⁺¹(S(ℂⁿ⁺¹)/μ_m; M)` is the `m`-torsion of `M` for `i < n`.** -/
theorem nonempty_cohomology_rootsOrbit_odd (hm : m ≠ 0) {i : ℕ} (hi : i < n) :
    Nonempty (H M (TopCat.of (orbitRel.Quotient (circleRoots m) (ScalarSphere n))) (2 * i + 1)
      ≃ₗ[K] Submodule.torsionBy K M (m : K)) := by
  obtain ⟨ψ, -, h₂, h₃⟩ := exists_gysin_scalarSphere (n := n) M hm
  exact nonempty_equiv_torsionBy m (injective_gysin_of_odd M (h₂ (2 * i + 1) (2 * i) rfl))
    (h₃ (2 * i + 1) (2 * i) rfl) (bijective_cup_orbitChern M (n := n) (by omega)).1
    (cohomologyOrbitEquiv M hi.le)

variable (n) in
/-- **`H²ⁿ⁺¹(S(ℂⁿ⁺¹)/μ_m; M) ≅ M`.** -/
theorem nonempty_cohomology_rootsOrbit_top (hm : m ≠ 0) :
    Nonempty (H M (TopCat.of (orbitRel.Quotient (circleRoots m) (ScalarSphere n))) (2 * n + 1)
      ≃ₗ[K] M) := by
  obtain ⟨ψ, -, h₂, h₃⟩ := exists_gysin_scalarSphere (n := n) M hm
  refine ⟨(LinearEquiv.ofBijective (ψ (2 * n + 1) (2 * n) rfl)
    ⟨injective_gysin_of_odd M (h₂ (2 * n + 1) (2 * n) rfl), fun x ↦ ?_⟩).trans
      (cohomologyOrbitEquiv M le_rfl)⟩
  have := subsingleton_cohomology_orbit_of_lt (n := n) M (i := 2 * n + 1 + 1) (by omega)
  exact (h₃ (2 * n + 1) (2 * n) rfl x).1 (Subsingleton.elim _ _)

variable (n) in
/-- **The cohomology of `S(ℂⁿ⁺¹)/μ_m` vanishes above degree `2n + 1`.** -/
theorem subsingleton_cohomology_rootsOrbit (hm : m ≠ 0) {i : ℕ} (hi : 2 * n + 1 < i) :
    Subsingleton (H M (TopCat.of (orbitRel.Quotient (circleRoots m) (ScalarSphere n))) i) := by
  obtain ⟨ψ, -, h₂, -⟩ := exists_gysin_scalarSphere (n := n) M hm
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  have := subsingleton_cohomology_orbit_of_lt (n := n) M (i := p + 1) (by omega)
  have := subsingleton_cohomology_orbit_of_lt (n := n) M (i := p) (by omega)
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (h₂ (p + 1) p rfl x).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, map_zero]

variable (n K m) in
/-- **`H⁰(S(ℂⁿ⁺¹)/μ_m; K) ≅ K`.** -/
theorem nonempty_cohomology_rootsOrbit_zero :
    Nonempty (H (ModuleCat.of K K) (TopCat.of (orbitRel.Quotient (circleRoots m)
      (ScalarSphere n))) 0 ≃+ K) := by
  have : PathConnectedSpace (orbitRel.Quotient (circleRoots m) (ScalarSphere n)) :=
    Quotient.instPathConnectedSpace
  exact ⟨(AddEquiv.ofBijective _ (bijective_cohomologyUnit K
    (TopCat.of (orbitRel.Quotient (circleRoots m) (ScalarSphere n))))).symm⟩

end ScalarSphere

end TopComb
