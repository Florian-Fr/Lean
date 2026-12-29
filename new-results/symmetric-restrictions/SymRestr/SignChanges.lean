module

public import SymRestr.Fields
public import SymRestr.Polynomials
public import SymRestr.Lib.Torus.Ideal
public import TopComb.Index.Products.Stiefel
public import Mathlib.RepresentationTheory.Basic

/-!
# Sign changes of the coordinates

The group `{±1}ᵏ` acts on `ℝᵏ` by sign changes of the coordinates, and so on the Stiefel manifold of
linear isometries `X : ℝᵏ → ℝⁿ`.

* `SymRestr.exists_zero_signs`: a criterion for zeros of equivariant maps whose coordinates change
  by characters of `{±1}ᵏ`;
* `SymRestr.klartag_novikov`: every `{±1}ᵏ`-equivariant map from the Stiefel manifold to a real
  representation `R` without invariant vectors with `dim R ≤ n - k` has a zero;
* `SymRestr.signDegree d k`: the number `D^±_d(k)` of exponents `α ∈ ℕᵏ` with `|α| = d` and `α₁`
  odd;
* `SymRestr.sign_restriction`: for `n ≥ k + ∑ D^±_{dᵢ}(k)` any continuous fields of forms of degrees
  `d₁, …, dₘ` over the `k`-dimensional subspaces of `ℝⁿ` have a common `{±1}ᵏ`-symmetric
  restriction.
-/

@[expose] public section

noncomputable section

open Set Module MvPolynomial Topology

namespace SymRestr

variable {k n : ℕ}

/-! ### The action by sign changes -/

/-- The multiplication by a sign as an isometry of `ℝ`. -/
def signReal (u : ℤˣ) : ℝ ≃ₗᵢ[ℝ] ℝ := if u = 1 then .refl ℝ ℝ else .neg ℝ

theorem signReal_apply (u : ℤˣ) (x : ℝ) : signReal u x = ((u : ℤ) : ℝ) * x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [signReal]
  · simp [signReal, show ¬((-1 : ℤˣ) = 1) by decide]

/-- The action of `{±1}ᵏ` on `ℝᵏ` by sign changes of the coordinates. -/
def signIsometry (k : ℕ) : (Fin k → ℤˣ) →*
    (EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) where
  toFun ε := LinearIsometryEquiv.piLpCongrRight 2 fun i => signReal (ε i)
  map_one' := by ext; simp [signReal_apply]
  map_mul' _ _ := by ext; simp [signReal_apply, mul_assoc]

theorem signIsometry_apply (ε : Fin k → ℤˣ) (y : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    signIsometry k ε y i = ((ε i : ℤ) : ℝ) * y i := by
  simp [signIsometry, signReal_apply]

/-- The group `{±1}ᵏ` of the sign changes of the coordinates. -/
def signGroup (k : ℕ) : Subgroup (EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :=
  (signIsometry k).range

/-- The isometry given by an orthonormal frame. -/
def frameIsometry (f : TopComb.Z2.Stiefel k n) :
    EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.isometryOfOrthonormal
    (v := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis)
    ((EuclideanSpace.basisFun (Fin k) ℝ).toBasis.constr ℝ
      fun i => (WithLp.toLp 2 (f.vec i) : EuclideanSpace ℝ (Fin n)))
    (by simp) (by
      convert f.orthonormal using 1
      funext i
      simp)

theorem frameIsometry_apply (f : TopComb.Z2.Stiefel k n) (y : EuclideanSpace ℝ (Fin k)) :
    frameIsometry f y = ∑ i, y i • (WithLp.toLp 2 (f.vec i) : EuclideanSpace ℝ (Fin n)) := by
  change (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.constr ℝ _ y = _
  rw [Basis.constr_apply_fintype]
  rfl

theorem continuous_frameIsometry : Continuous (frameIsometry (k := k) (n := n)) :=
  continuous_isometry_of_apply fun y => by
    simp only [frameIsometry_apply]
    exact continuous_finsetSum _ fun i _ => ((PiLp.continuous_toLp 2 _).comp
      ((continuous_apply i).comp (TopComb.Z2.Stiefel.continuous_vec _ _))).const_smul (y i)

theorem frameIsometry_negAt (f : TopComb.Z2.Stiefel k n) (i : Fin k) :
    frameIsometry (f.negAt i) =
      (frameIsometry f).comp (signIsometry k (Pi.mulSingle i (-1))).toLinearIsometry := by
  ext1 y
  change _ = frameIsometry f (signIsometry k _ y)
  rw [frameIsometry_apply, frameIsometry_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [signIsometry_apply, TopComb.Z2.Stiefel.vec_negAt]
  by_cases h : j = i
  · subst h
    simp [WithLp.toLp_neg]
  · simp [h]

/-! ### The criterion for characters -/

theorem degreeOf_pairProd_le (i : Fin k) : degreeOf i (TopComb.Products.pairProd k) ≤ k - 1 := by
  classical
  have hX (a b : Fin k) : degreeOf i (X a + X b : MvPolynomial (Fin k) (ZMod 2)) ≤
      (if a = i then 1 else 0) + if b = i then 1 else 0 := by
    refine (degreeOf_add_le _ _ _).trans ?_
    rw [degreeOf_X, degreeOf_X]
    refine max_le ?_ ?_
    · rw [if_congr (eq_comm (a := i)) rfl rfl]
      exact Nat.le_add_right _ _
    · rw [if_congr (eq_comm (a := i) (b := b)) rfl rfl]
      exact Nat.le_add_left _ _
  refine (degreeOf_prod_le _ _ _).trans ((Finset.sum_le_sum fun a _ =>
    (degreeOf_prod_le _ _ _).trans (Finset.sum_le_sum fun b _ => hX a b)).trans ?_)
  simp only [Finset.sum_add_distrib]
  have h1 : ∑ a : Fin k, ∑ _b ∈ Finset.Ioi a, (if a = i then 1 else 0 : ℕ) = k - 1 - i := by
    rw [Finset.sum_eq_single i (fun a _ h => by simp [h]) (by simp)]
    simp
  have h2 : ∑ a : Fin k, ∑ b ∈ Finset.Ioi a, (if b = i then 1 else 0 : ℕ) = i := by
    simp only [Finset.sum_ite_eq', Finset.mem_Ioi]
    rw [Finset.sum_boole]
    simp [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  rw [h1, h2]
  omega

theorem sum_X_ne_zero {I : Finset (Fin k)} (hI : I.Nonempty) :
    ∑ i ∈ I, (X i : MvPolynomial (Fin k) (ZMod 2)) ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := hI
  intro h
  have h1 := congrArg (eval (Pi.single j (1 : ZMod 2))) h
  rw [map_sum, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (fun h => absurd hj h)] at h1
  simp at h1

/-- **Zeros of `{±1}ᵏ`-equivariant maps.** Let `I_l`, `l ∈ ι`, be nonempty subsets of `{1, …, k}`
such that at most `n - k` of them contain `i`, for every `i`. Let `F` be a continuous map from the
linear isometries `ℝᵏ → ℝⁿ` to `ℝ^ι` whose coordinate `l` changes by the character
`ε ↦ ∏_{i ∈ I_l} εᵢ`. Then `F` has a zero. -/
theorem exists_zero_signs {ι : Type*} [Fintype ι] (I : ι → Finset (Fin k))
    (hI : ∀ l, (I l).Nonempty) (hn : ∀ i, k + (Finset.univ.filter fun l => i ∈ I l).card ≤ n)
    (F : (EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) → ι → ℝ) (hF : Continuous F)
    (hε : ∀ ε X l, F (X.comp (signIsometry k ε).toLinearIsometry) l =
      (∏ i ∈ I l, ((ε i : ℤ) : ℝ)) * F X l) : ∃ X, F X = 0 := by
  classical
  rcases k.eq_zero_or_pos with rfl | hk
  · obtain ⟨X⟩ := exists_isometry_euclidean n.zero_le
    exact ⟨X, funext fun l => ((hI l).choose).elim0⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by have := hn ⟨0, hk⟩; omega)
  have hpair : TopComb.Products.pairProd k ≠ 0 := fun h =>
    TopComb.Products.pairProd_not_mem_span k (h ▸ Ideal.zero_mem _)
  obtain ⟨f, hf⟩ := TopComb.Products.exists_zero_stiefel_of_not_mem_span I
    (not_mem_powIdeal_of_degreeOf_lt (mul_ne_zero
      (Finset.prod_ne_zero_iff.2 fun l _ => sum_X_ne_zero (hI l)) hpair) fun i => by
        refine (Nat.add_le_add_right (degreeOf_mul_le _ _ _) 1).trans ?_
        have h1 := degreeOf_pairProd_le i
        have h2 : degreeOf i (∏ l, ∑ j ∈ I l, (X j : MvPolynomial (Fin k) (ZMod 2))) ≤
            (Finset.univ.filter fun l => i ∈ I l).card := by
          rw [Finset.card_filter]
          refine (degreeOf_prod_le _ _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j hj => ?_)
          rw [degreeOf_X]
          split_ifs <;> simp_all
        have := hn i
        omega)
    (fun f => F (frameIsometry f)) (hF.comp continuous_frameIsometry) fun f i l => by
      rw [frameIsometry_negAt, hε]
      congr 1
      by_cases h : i ∈ I l
      · rw [ite_eq_left h, Finset.prod_eq_single_of_mem i h fun j _ hj => by simp [hj]]
        simp
      · rw [ite_eq_right h, Finset.prod_eq_one fun j hj => by
          simp [show j ≠ i from fun h' => h (h' ▸ hj)]]
  exact ⟨_, hf⟩

/-! ### Representations without invariant vectors -/

section Representation

variable {R : Type*} [AddCommGroup R] [Module ℝ R]

/-- The space of a representation of `{±1}ᵏ` is spanned by common eigenvectors. -/
theorem span_eigenvectors (ρ : Representation ℝ (Fin k → ℤˣ) R) (T : Finset (Fin k)) :
    Submodule.span ℝ {v : R | ∀ i ∈ T, ρ (Pi.mulSingle i (-1)) v = v ∨
      ρ (Pi.mulSingle i (-1)) v = -v} = ⊤ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    refine eq_top_iff.2 (ih ▸ Submodule.span_le.2 fun v hv => ?_)
    set g := ρ (Pi.mulSingle j (-1))
    have hg (v : R) : g (g v) = v := by
      have h : g * g = 1 := by
        rw [← map_mul, ← Pi.mulSingle_mul, neg_one_mul, neg_neg, Pi.mulSingle_one, map_one]
      exact LinearMap.congr_fun h v
    have hcomm (i : Fin k) (v : R) : ρ (Pi.mulSingle i (-1)) (g v) =
        g (ρ (Pi.mulSingle i (-1)) v) := by
      have h : ρ (Pi.mulSingle i (-1)) * g = g * ρ (Pi.mulSingle i (-1)) := by
        rw [← map_mul, ← map_mul, mul_comm]
      exact LinearMap.congr_fun h v
    have h1 : v = (1 / 2 : ℝ) • (v + g v) + (1 / 2 : ℝ) • (v - g v) := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ v, smul_smul]
      norm_num
    rw [h1]
    refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span fun i hi => ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span fun i hi => ?_))
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact .inl (by rw [map_add, hg, add_comm])
      · rw [map_add, hcomm]
        rcases hv i hi with h | h <;> rw [h]
        · exact .inl rfl
        · exact .inr (by rw [map_neg, neg_add])
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact .inr (by rw [map_sub, hg, neg_sub])
      · rw [map_sub, hcomm]
        rcases hv i hi with h | h <;> rw [h]
        · exact .inl rfl
        · exact .inr (by rw [map_neg, neg_sub', sub_neg_eq_add])

/-- A common eigenvector of the generators changes by a character of `{±1}ᵏ`. -/
theorem exists_character (ρ : Representation ℝ (Fin k → ℤˣ) R) {v : R}
    (hv : ∀ i, ρ (Pi.mulSingle i (-1)) v = v ∨ ρ (Pi.mulSingle i (-1)) v = -v) :
    ∃ I : Finset (Fin k), ∀ ε, ρ ε v = (∏ i ∈ I, ((ε i : ℤ) : ℝ)) • v := by
  classical
  let I : Finset (Fin k) := Finset.univ.filter fun i => ρ (Pi.mulSingle i (-1)) v ≠ v
  have h1 (i : Fin k) (u : ℤˣ) : ρ (Pi.mulSingle i u) v =
      (if i ∈ I then ((u : ℤ) : ℝ) else 1) • v := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · by_cases h : ρ (Pi.mulSingle i (-1)) v = v
      · rw [h, ite_eq_right (by simp [I, h]), one_smul]
      · rw [(hv i).resolve_left h, ite_eq_left (by simp [I, h])]
        simp
  refine ⟨I, fun ε => ?_⟩
  have h2 (T : Finset (Fin k)) : ρ (∏ i ∈ T, Pi.mulSingle i (ε i)) v =
      (∏ i ∈ T, if i ∈ I then ((ε i : ℤ) : ℝ) else 1) • v := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, map_mul, mul_apply_eq_comp, ih,
        map_smul, h1, smul_smul, mul_comm]
  have h3 := h2 Finset.univ
  rw [Finset.univ_prod_mulSingle] at h3
  rw [h3, Finset.prod_ite_mem, Finset.univ_inter]

/-- **The theorem of Klartag and Novikov.** Let `R` be a real representation of the group `{±1}ᵏ`
without nonzero invariant vectors, and let `dim R ≤ n - k`. Then every continuous
`{±1}ᵏ`-equivariant map from the Stiefel manifold of the linear isometries `ℝᵏ → ℝⁿ` to `R` has a
zero. -/
theorem klartag_novikov [FiniteDimensional ℝ R] [TopologicalSpace R] [IsTopologicalAddGroup R]
    [ContinuousSMul ℝ R] [T2Space R] (ρ : Representation ℝ (Fin k → ℤˣ) R)
    (hρ : ∀ v, (∀ ε, ρ ε v = v) → v = 0) (hn : k + finrank ℝ R ≤ n)
    (F : (EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) → R) (hF : Continuous F)
    (hε : ∀ ε X, F (X.comp (signIsometry k ε).toLinearIsometry) = ρ ε (F X)) :
    ∃ X, F X = 0 := by
  classical
  obtain ⟨B, hBs, hBspan, hBli⟩ := exists_linearIndependent ℝ {v : R | ∀ i ∈ Finset.univ,
    ρ (Pi.mulSingle i (-1)) v = v ∨ ρ (Pi.mulSingle i (-1)) v = -v}
  rw [span_eigenvectors] at hBspan
  let b : Basis B ℝ R := .mk hBli (by simp [hBspan])
  have : Fintype B := FiniteDimensional.fintypeBasisIndex b
  have hb (l : B) : b l = l := by simp [b]
  choose I hI using fun l : B => exists_character ρ fun i => hBs l.2 i (Finset.mem_univ i)
  have hne (l : B) : (I l).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact b.ne_zero l ((hb l).trans (hρ _ fun ε => by rw [hI, h]; simp))
  obtain ⟨X, hX⟩ := exists_zero_signs I hne (fun i => (Nat.add_le_add_left
    ((Finset.card_le_univ _).trans (finrank_eq_card_basis b).ge) k).trans hn)
    (fun X => b.equivFun (F X))
    ((LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap).comp hF) fun ε X l => by
      have h1 : F X = ∑ l, b.equivFun (F X) l • b l := (b.sum_equivFun _).symm
      have h2 : ρ ε (F X) = ∑ l, ((∏ i ∈ I l, ((ε i : ℤ) : ℝ)) * b.equivFun (F X) l) • b l := by
        conv_lhs => rw [h1, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, hb, hI, smul_smul, mul_comm]
      rw [hε, h2]
      exact congrFun (b.equivFun_symm_apply _ ▸ b.equivFun.apply_symm_apply
        fun l => (∏ i ∈ I l, ((ε i : ℤ) : ℝ)) * b.equivFun (F X) l) l
  exact ⟨X, b.equivFun.map_eq_zero_iff.1 hX⟩

end Representation

/-! ### Forms with sign symmetries -/

variable {d : ℕ}

theorem exists_real_polynomial (Q : Form (EuclideanSpace ℝ (Fin k)) d) :
    ∃ p : MvPolynomial (Fin k) ℝ, p.IsHomogeneous d ∧ ∀ y, Q y = eval y p :=
  mem_formSpace_iff_polynomial.1 Q.2

/-- The polynomial of a form on `ℝᵏ`. -/
def realPoly (Q : Form (EuclideanSpace ℝ (Fin k)) d) : MvPolynomial (Fin k) ℝ :=
  (exists_real_polynomial Q).choose

theorem eval_realPoly (Q : Form (EuclideanSpace ℝ (Fin k)) d) (y : EuclideanSpace ℝ (Fin k)) :
    eval y (realPoly Q) = Q y :=
  ((exists_real_polynomial Q).choose_spec.2 y).symm

theorem eq_realPoly {Q : Form (EuclideanSpace ℝ (Fin k)) d} {p : MvPolynomial (Fin k) ℝ}
    (h : ∀ y : EuclideanSpace ℝ (Fin k), eval y p = Q y) : p = realPoly Q :=
  MvPolynomial.funext fun y => (h (WithLp.toLp 2 y)).trans (eval_realPoly Q (WithLp.toLp 2 y)).symm

/-- The coefficient of a form on `ℝᵏ` at the monomial `y^α`. -/
def realCoeff (α : Fin k →₀ ℕ) : Form (EuclideanSpace ℝ (Fin k)) d →ₗ[ℝ] ℝ where
  toFun Q := (realPoly Q).coeff α
  map_add' Q R := by
    have h : realPoly Q + realPoly R = realPoly (Q + R) := eq_realPoly fun y => by
      rw [map_add, eval_realPoly, eval_realPoly, Form.add_apply]
    rw [← h]
    exact map_add (coeffAddMonoidHom α) _ _
  map_smul' c Q := by
    have h : C c * realPoly Q = realPoly (c • Q) := eq_realPoly fun y => by
      rw [map_mul, eval_C, eval_realPoly, Form.smul_apply]
    rw [RingHom.id_apply, smul_eq_mul, ← h, coeff_C_mul]

theorem realCoeff_apply (α : Fin k →₀ ℕ) (Q : Form (EuclideanSpace ℝ (Fin k)) d) :
    realCoeff α Q = (realPoly Q).coeff α := rfl

theorem realCoeff_eq_zero {α : Fin k →₀ ℕ} (hα : α.degree ≠ d)
    (Q : Form (EuclideanSpace ℝ (Fin k)) d) : realCoeff α Q = 0 :=
  (exists_real_polynomial Q).choose_spec.1.coeff_eq_zero hα

/-- The coordinates in which the exponent `α` is odd. -/
def oddSupport (α : Fin k →₀ ℕ) : Finset (Fin k) := Finset.univ.filter fun i => Odd (α i)

theorem realCoeff_comp_sign (ε : Fin k → ℤˣ) (α : Fin k →₀ ℕ)
    (Q : Form (EuclideanSpace ℝ (Fin k)) d) :
    realCoeff α (Q.comp (signIsometry k ε).toLinearIsometry.toContinuousLinearMap) =
      (∏ i ∈ oddSupport α, ((ε i : ℤ) : ℝ)) * realCoeff α Q := by
  have h : aeval (fun i => C ((ε i : ℤ) : ℝ) * X i) (realPoly Q) =
      realPoly (Q.comp (signIsometry k ε).toLinearIsometry.toContinuousLinearMap) := by
    refine eq_realPoly fun y => ?_
    refine Eq.trans ?_ (eval_realPoly Q (signIsometry k ε y))
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    change ((aeval _).comp (aeval _)) _ = aeval _ _
    rw [comp_aeval]
    congr 2
    funext i
    simp [signIsometry_apply]
  rw [realCoeff_apply, ← h, coeff_aeval_C_mul_X, realCoeff_apply, oddSupport, Finset.prod_filter]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases Int.units_eq_one_or (ε i) with h | h
  · simp [h]
  · split_ifs with ho
    · simp [h, ho.neg_one_pow]
    · simp [h, (Nat.not_odd_iff_even.1 ho).neg_one_pow]

/-- A form is invariant under sign changes if and only if it involves only monomials with even
exponents. -/
theorem isInvariant_sign_iff {Q : Form (EuclideanSpace ℝ (Fin k)) d} :
    IsInvariant (signGroup k) Q ↔ ∀ α, (oddSupport α).Nonempty → realCoeff α Q = 0 := by
  classical
  constructor
  · rintro h α ⟨i, hi⟩
    have h1 := realCoeff_comp_sign (Pi.mulSingle i (-1)) α Q
    rw [show Q.comp (signIsometry k (Pi.mulSingle i (-1))).toLinearIsometry.toContinuousLinearMap
      = Q from Form.ext (h _ ⟨_, rfl⟩), Finset.prod_eq_single_of_mem i hi
        fun j _ hj => by simp [hj]] at h1
    simp only [Pi.mulSingle_eq_same, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
    linarith
  · rintro h _ ⟨ε, rfl⟩ y
    have h1 : realPoly (Q.comp (signIsometry k ε).toLinearIsometry.toContinuousLinearMap) =
        realPoly Q := MvPolynomial.ext _ _ fun α => by
      refine (realCoeff_comp_sign ε α Q).trans ?_
      rcases (oddSupport α).eq_empty_or_nonempty with h0 | h0
      · rw [h0, Finset.prod_empty, one_mul, realCoeff_apply]
      · rw [h α h0, mul_zero, ← realCoeff_apply, h α h0]
    rw [← eval_realPoly Q y, ← h1, eval_realPoly]
    rfl

/-- The exponents of degree `d` with an odd entry. -/
abbrev OddIndex (k d : ℕ) : Type := {α : Fin k →₀ ℕ // α.degree = d ∧ (oddSupport α).Nonempty}

instance : Finite (OddIndex k d) :=
  have h : {α : Fin k →₀ ℕ | α.degree = d ∧ (oddSupport α).Nonempty}.Finite :=
    (Finsupp.finite_of_degree_eq d).subset fun _ h => h.1
  h.to_subtype

instance : Fintype (OddIndex k d) := .ofFinite _

/-- The number `D^±_d(k) = #{α ∈ ℕᵏ : |α| = d, α₁ odd}`. -/
def signDegree (d k : ℕ) [NeZero k] : ℕ := {α : Fin k → ℕ | ∑ i, α i = d ∧ Odd (α 0)}.ncard

theorem ncard_odd [NeZero k] (d : ℕ) (i : Fin k) :
    {l : OddIndex k d | i ∈ oddSupport l.1}.ncard = signDegree d k := by
  let σ : Equiv.Perm (Fin k) := Equiv.swap 0 i
  let F : OddIndex k d → Fin k → ℕ := fun l j => l.1 (σ j)
  have hF : Function.Injective F := fun l l' h => by
    refine Subtype.ext (Finsupp.ext fun j => ?_)
    simpa [F] using congrFun h (σ.symm j)
  rw [signDegree, ← ncard_image_of_injective _ hF]
  congr 1
  ext α
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨?_, by simpa [F, σ, oddSupport] using hl⟩
    rw [← l.2.1, Finsupp.degree_eq_sum]
    exact Equiv.sum_comp σ fun i => l.1 i
  · rintro ⟨h1, h2⟩
    have h3 : i ∈ oddSupport (Finsupp.equivFunOnFinite.symm fun j => α (σ.symm j)) := by
      simpa [oddSupport, σ] using h2
    refine ⟨⟨Finsupp.equivFunOnFinite.symm fun j => α (σ.symm j), ?_, ⟨i, h3⟩⟩, h3, ?_⟩
    · rw [Finsupp.degree_eq_sum, ← h1]
      exact Equiv.sum_comp σ.symm α
    · funext j
      simp [F]

/-- **(2.5) for continuous fields.** Let `k ≥ 1` and `n ≥ k + ∑ᵢ D^±_{dᵢ}(k)`. Then any continuous
fields of forms of degrees `d₁, …, dₘ` over the `k`-dimensional subspaces of `ℝⁿ` have a common
`{±1}ᵏ`-symmetric restriction. -/
theorem sign_restriction [NeZero k] {m : ℕ} {d : Fin m → ℕ} (hn : k + ∑ i, signDegree (d i) k ≤ n)
    (P : ∀ i, UnorientedFormField (EuclideanSpace ℝ (Fin n)) k (d i)) :
    UnorientedFormField.HasCommonRestriction (signGroup k) finrank_euclideanSpace_fin P := by
  classical
  obtain ⟨X, hX⟩ := exists_zero_signs (fun l : Σ i, OddIndex k (d i) => oddSupport l.2.1)
    (fun l => l.2.2.2) (fun i => by
      refine le_trans (Nat.add_le_add_left (le_of_eq ?_) k) hn
      rw [Finset.card_filter, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ncard_odd (d j) i, Finset.sum_boole, ncard_eq_toFinset_card']
      simp)
    (fun X l => realCoeff l.2.1 ((P l.1).restrict finrank_euclideanSpace_fin X))
    (continuous_pi fun l => (LinearMap.continuous_of_finiteDimensional _).comp
      ((P l.1).continuous_restrict finrank_euclideanSpace_fin)) fun ε X l => by
      rw [← realCoeff_comp_sign]
      congr 1
      exact Form.ext fun y => (P l.1).restrict_comp finrank_euclideanSpace_fin
        finrank_euclideanSpace_fin (signIsometry k ε) X y
  refine ⟨X, fun i => isInvariant_sign_iff.2 fun α hα => ?_⟩
  by_cases hd : α.degree = d i
  · exact congrFun hX ⟨i, α, hd, hα⟩
  · exact realCoeff_eq_zero hd _

/-- **(2.5) for forms.** -/
theorem sign_restriction_forms [NeZero k] {m : ℕ} {d : Fin m → ℕ}
    (hn : k + ∑ i, signDegree (d i) k ≤ n) : AlwaysRestricts (signGroup k) d n := fun P =>
  let ⟨X, hX⟩ := sign_restriction hn fun i => UnorientedFormField.ofForm (P i) k
  ⟨X, hX⟩

end SymRestr
