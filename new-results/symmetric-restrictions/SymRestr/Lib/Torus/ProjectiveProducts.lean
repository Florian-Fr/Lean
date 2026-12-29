module

public import SymRestr.Lib.Torus.Characters
public import TopComb.ChernClasses.ProjectiveFrames
public import TopComb.KunnethProducts.Kunneth

/-!
# Products of complex projective spaces

The torus `T = (S¹)ˢ` acts freely on the product `(S^{2n-1})ˢ` of unit spheres of `ℂⁿ`, with orbit
space `(ℂP^{n-1})ˢ`. For a field `K` the monomials `x^a` with `a_j < n` are linearly independent in
`H^*((ℂP^{n-1})ˢ; K)`, where `x_j` is the class of the `j`-th coordinate of `T`. So a polynomial in
`H^*(BT; K) = K[x₁, …, x_s]` that vanishes on `(ℂP^{n-1})ˢ` has no such monomial.

* `SymRestr.exists_basis_projective`: the powers `1, x, …, x^{n-1}` form a basis of
  `H^*(ℂP^{n-1}; K)`;
* `SymRestr.coeff_eq_zero_of_classify`: a polynomial that vanishes on `(ℂP^{n-1})ˢ` has no monomial
  `x^a` with `a_j < n` for all `j`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti TopComb Module ComplexProjectionBundle

namespace SymRestr

variable (K : Type) [Field K]

theorem hasRank_modelBundle (n : ℕ) : (modelBundle n).HasRank n := fun _ ↦ by
  rw [fiber_trivial, finrank_top, finrank_euclideanSpace_fin]

/-- The class of the tautological bundle of `ℂP^{n-1}` in the cohomology ring. -/
def projectiveClass (n : ℕ) : CohomologyRing K (TopCat.of (modelBundle n).Projective) :=
  cohomologyOf 2 ((modelBundle n).taut K)

/-- The powers `1, x, …, x^{n-1}` form a basis of the cohomology of `ℂP^{n-1}`. -/
theorem exists_basis_projective (n : ℕ) :
    ∃ b : Basis (Fin n) K (CohomologyRing K (TopCat.of (modelBundle n).Projective)),
      ∀ i, b i = projectiveClass K n ^ i.1 := by
  have h := (hasRank_modelBundle n).bijective_sum_taut K
  let L : (Fin n → K) →ₗ[K] CohomologyRing K (TopCat.of (modelBundle n).Projective) :=
    Fintype.linearCombination K fun i ↦ projectiveClass K n ^ i.1
  have hL : Function.Bijective L := by
    have h' := h.comp (Function.Bijective.piMap fun _ : Fin n ↦
      bijective_algebraMap_cohomologyRing (K := K) (X := Unit))
    refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mp h'
    refine Eq.trans ?_ (Fintype.linearCombination_apply K _ a).symm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.map_apply, AlgHom.commutes, Algebra.smul_def]
    rfl
  refine ⟨(Pi.basisFun K (Fin n)).map (LinearEquiv.ofBijective L hL), fun i ↦ ?_⟩
  rw [Basis.map_apply, Pi.basisFun_apply]
  exact (Fintype.linearCombination_apply_single K _ i 1).trans (one_smul K _)

theorem span_modelTaut (n p : ℕ) : ⊤ ≤ Submodule.span K (range
    (degreeFamily (d := fun i : Fin n ↦ 2 * i.1)
      (H := CohomologyGroup K (TopCat.of (modelBundle n).Projective))
        (fun i ↦ degreePow ((modelBundle n).taut K) i.1) p)) :=
  (basis_modelTaut n K p).2

/-- The cohomology groups of the projective space are finite dimensional. -/
theorem finite_cohomology_projective (n p : ℕ) :
    Module.Finite K (CohomologyGroup K (TopCat.of (modelBundle n).Projective) p) :=
  ⟨Submodule.fg_def.2 ⟨_, finite_range _, top_le_iff.1 (span_modelTaut K n p)⟩⟩

/-- The relation `xⁿ = 0` in the cohomology of `ℂP^{n-1}`. -/
theorem projectiveClass_pow (n : ℕ) : projectiveClass K n ^ n = 0 := by
  have h : degreePow ((modelBundle n).taut K) n = 0 := by
    have : IsEmpty (DegreeIndex (fun i : Fin n ↦ 2 * i.1) (2 * n)) :=
      ⟨fun i ↦ by have h1 : 2 * i.1.1 = 2 * n := i.2; have := i.1.2; omega⟩
    have h := span_modelTaut K n (2 * n) (x := degreePow ((modelBundle n).taut K) n) trivial
    rwa [range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h
  rw [projectiveClass, ← cohomologyOf_degreePow, h, map_zero]

variable (s n : ℕ)

/-- The orbit map `(S^{2n-1})ˢ → (ℂP^{n-1})ˢ`. -/
def linePi : C(Fin s → (modelBundle n).Sph, Fin s → (modelBundle n).Projective) :=
  ⟨Pi.map fun _ ↦ (modelBundle n).line, by fun_prop⟩

theorem isOrbitMap_linePi : IsOrbitSpaceMap (Fin s → Circle) (linePi s n) where
  isOpenQuotientMap := .piMap fun _ ↦ (modelBundle n).isOrbitMap_line.isOpenQuotientMap
  eq_iff x y := by
    refine funext_iff.trans ((forall_congr' fun j ↦
      (modelBundle n).isOrbitMap_line.eq_iff (x j) (y j)).trans ?_)
    exact Classical.skolem.trans (exists_congr fun g ↦ funext_iff.symm)

/-- An equivariant map from `(S^{2n-1})ˢ` to `ET`. -/
def spheresToJoin : C(Fin s → (modelBundle n).Sph, MilnorJoin (Fin s → Circle)) :=
  (torusBackward s).comp ⟨Pi.map fun _ ↦ (modelBundle n).toJoin, by fun_prop⟩

theorem spheresToJoin_smul (g : Fin s → Circle) (x : Fin s → (modelBundle n).Sph) :
    spheresToJoin s n (g • x) = g • spheresToJoin s n x :=
  (congrArg (torusBackward s) (funext fun j ↦ (modelBundle n).toJoin_smul (g j) (x j))).trans
    (torusBackward_smul s g _)

/-- The classifying map `(ℂP^{n-1})ˢ → BT`. -/
def spheresClassify : C(Fin s → (modelBundle n).Projective, MilnorJoin.Base (Fin s → Circle)) :=
  (isOrbitMap_linePi s n).classify (spheresToJoin s n) (spheresToJoin_smul s n)

/-- The classifying map pulls `x_j` back to the class of the `j`-th factor, up to a unit. -/
theorem exists_unit_classify_X : ∃ ε : Kˣ, ∀ j : Fin s,
    cohomologyRingMap (TopCat.ofHom (spheresClassify s n))
      (torusRingEquiv K s (MvPolynomial.X j)) =
        (ε : K) • cohomologyRingMap (TopCat.ofHom (ContinuousMap.eval j :
          C(Fin s → (modelBundle n).Projective, _))) (projectiveClass K n) := by
  obtain ⟨ε, hε⟩ := exists_unit_chernGenerator K
  refine ⟨ε⁻¹, fun j ↦ ?_⟩
  have h := cohomologyMap_orbitClass_character K (isOrbitMap_linePi s n) (spheresToJoin s n)
    (spheresToJoin_smul s n) (modelBundle n).isOrbitMap_line (modelBundle n).toJoin
    (modelBundle n).toJoin_smul (torusProj j) (ContinuousMap.eval j) (fun _ _ ↦ rfl)
    (ContinuousMap.eval j) fun _ ↦ rfl
  have h' : characterClass K (torusProj j) = (ε : K) • torusChern K j := by
    rw [characterClass, hε, map_smul, torusChern]
  rw [h', map_smul] at h
  rw [torusRingEquiv_X, cohomologyRingMap_of, projectiveClass, cohomologyRingMap_of]
  refine Eq.trans ?_ (congrArg (fun z ↦ ((ε⁻¹ : Kˣ) : K) • cohomologyOf 2 z) h.symm)
  rw [map_smul, smul_smul, Units.inv_mul, one_smul]
  rfl

omit n in
variable {K s} in
/-- A scalar can be taken out of an ordered product of powers. -/
theorem prod_ofFn_smul_pow {A : Type*} [Ring A] [Algebra K A] (e : K) (y : Fin s → A)
    (c : Fin s → ℕ) : (List.ofFn fun j ↦ (e • y j) ^ c j).prod =
      e ^ (∑ j, c j) • (List.ofFn fun j ↦ y j ^ c j).prod := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      ih (fun j ↦ y j.succ) fun j ↦ c j.succ, smul_pow, smul_mul_smul_comm, Fin.sum_univ_succ,
      pow_add]

/-- **Products of projective spaces.** If the class of a polynomial `P` in `H^*(BT; K)` vanishes on
`(ℂP^{n-1})ˢ`, the polynomial has no monomial `x^a` with `a_j < n` for all `j`. -/
theorem coeff_eq_zero_of_classify (P : MvPolynomial (Fin s) K)
    (h : cohomologyRingMap (TopCat.ofHom (spheresClassify s n)) (torusRingEquiv K s P) = 0)
    (a : Fin s →₀ ℕ) (ha : ∀ j, a j < n) : P.coeff a = 0 := by
  classical
  obtain ⟨ε, hε⟩ := exists_unit_classify_X K s n
  obtain ⟨b, hb⟩ := exists_basis_projective K n
  obtain ⟨B, hB⟩ := exists_basis_cohomologyRing_pi (K := K)
    (fun _ : Fin s ↦ (modelBundle n).Projective) (fun _ ↦ finite_cohomology_projective K n)
    (fun _ ↦ Fin n) fun _ ↦ b
  let φ : MvPolynomial (Fin s) K →ₐ[K] _ :=
    (cohomologyRingMap (TopCat.ofHom (spheresClassify s n))).comp (torusRingEquiv K s).toAlgHom
  -- the image of a monomial
  have hφ (c : Fin s →₀ ℕ) (r : K) : φ (MvPolynomial.monomial c r) =
      (r * (ε : K) ^ ∑ j, c j) • (List.ofFn fun j ↦ cohomologyRingMap (TopCat.ofHom
        (ContinuousMap.eval j : C(Fin s → (modelBundle n).Projective, _)))
          (projectiveClass K n ^ c j)).prod := by
    have h₁ : MvPolynomial.monomial c r =
        r • (List.ofFn fun j ↦ (MvPolynomial.X j : MvPolynomial (Fin s) K) ^ c j).prod := by
      rw [List.prod_ofFn, MvPolynomial.monomial_eq, MvPolynomial.smul_eq_C_mul,
        Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    rw [h₁, map_smul, map_list_prod, List.map_ofFn, mul_smul]
    simp only [map_pow]
    refine congrArg (r • ·) (Eq.trans ?_ (prod_ofFn_smul_pow (ε : K) _ _))
    refine congrArg (fun l ↦ (List.ofFn l).prod) (funext fun j ↦ ?_)
    exact (map_pow φ _ _).trans (congrArg (· ^ c j) (hε j))
  let a' : Fin s → Fin n := fun j ↦ ⟨a j, ha j⟩
  -- its coordinate at `a`
  have hr (c : Fin s →₀ ℕ) (r : K) : B.repr (φ (MvPolynomial.monomial c r)) a' =
      if c = a then r * (ε : K) ^ ∑ j, a j else 0 := by
    rw [hφ, map_smul, Finsupp.smul_apply]
    by_cases hc : ∀ j, c j < n
    · have h₁ : (List.ofFn fun j ↦ cohomologyRingMap (TopCat.ofHom (ContinuousMap.eval j :
          C(Fin s → (modelBundle n).Projective, _))) (projectiveClass K n ^ c j)).prod =
            B fun j ↦ ⟨c j, hc j⟩ := by
        rw [hB]
        exact congrArg (fun l ↦ (List.ofFn l).prod) (funext fun j ↦ by rw [hb])
      rw [h₁, Basis.repr_self, Finsupp.single_apply]
      by_cases h : c = a
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, smul_eq_mul, mul_one]
      · rw [ite_eq_right h, ite_eq_right, smul_zero]
        exact fun h' ↦ h (Finsupp.ext fun j ↦ congrArg Fin.val (congrFun h' j))
    · have hne : c ≠ a := fun h ↦ hc (h ▸ ha)
      push Not at hc
      obtain ⟨j, hj⟩ := hc
      have h₁ : projectiveClass K n ^ c j = 0 := pow_eq_zero_of_le hj (projectiveClass_pow K n)
      rw [ite_eq_right hne, List.prod_eq_zero (List.mem_ofFn.2 ⟨j, ?_⟩), map_zero,
        Finsupp.zero_apply, smul_zero]
      rw [h₁, map_zero]
  have h₀ : B.repr (φ P) a' = P.coeff a * (ε : K) ^ ∑ j, a j := by
    conv_lhs => rw [P.as_sum, map_sum, map_sum, Finsupp.finsetSum_apply]
    simp_rw [hr]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 h, zero_mul]
  have h₁ : φ P = 0 := h
  rw [h₁, map_zero, Finsupp.zero_apply] at h₀
  exact (mul_eq_zero.1 h₀.symm).resolve_right (pow_ne_zero _ ε.ne_zero)

end SymRestr
