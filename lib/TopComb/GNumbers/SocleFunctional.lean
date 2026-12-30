module

public import TopComb.GNumbers.StressDimension
public import TopComb.SubcomplexBounds.Dimensions

/-!
# The functional of an element of the socle

Let `H = K[L] / (Θ)` be the reduction of the face ring of a complex `L` with a perfect pairing given
by a functional `δ` in degree `n`, and let `l` be a linear form. Let `y` be an element of degree `i`
of `H` whose products `x_v y` with the variables are multiples `l z_v` of `l`. If the multiplication
by `l` is injective in degree `i + 1`, then `x_w z_v = x_v z_w`, and the values
`φ (x_v g) = δ (g z_v)` define a functional on the polynomials of degree `n - i + 1`.

* `TopComb.GNumbers.socleFunctional`: the functional `φ`.
* `TopComb.GNumbers.socleFunctional_X_mul`: `φ (x_v g) = δ (g z_v)`.
* `TopComb.GNumbers.mem_of_forall_monomial_mem`: the elements of degree `e ≥ 1` of the kernel of the
  reduction are spanned by the monomials of the nonfaces and the multiples of the linear forms.
* `TopComb.GNumbers.exists_sub_mul_mem_of_missingFaces`: **if `φ` vanishes on the monomials of the
  missing faces with `n - i + 1` vertices, then `y` is a multiple of `l`.**
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module
  TopComb.SubcomplexBounds

namespace TopComb.GNumbers

variable {ι K : Type*} [Field K]

/-! ### Exponents -/

section Exponents

variable [DecidableEq ι]

theorem faceExponent_erase_add {F : Finset ι} {v : ι} (hv : v ∈ F) :
    faceExponent (F.erase v) + Finsupp.single v 1 = faceExponent F := by
  ext w
  rw [Finsupp.add_apply, Finsupp.single_apply]
  simp only [faceExponent, Finsupp.indicator_apply]
  by_cases h : v = w
  · subst h
    simp [hv]
  · simp [h, Ne.symm h]

theorem X_mul_monomial_faceExponent_erase {F : Finset ι} {v : ι} (hv : v ∈ F) :
    X v * monomial (faceExponent (F.erase v)) (1 : K) = monomial (faceExponent F) 1 := by
  rw [X, monomial_mul_monomial, one_mul, add_comm, faceExponent_erase_add hv]

omit [DecidableEq ι] in
theorem X_mul_monomial_tsub {m : ι →₀ ℕ} {v : ι} (hv : v ∈ m.support) :
    X v * monomial (m - Finsupp.single v 1) (1 : K) = monomial m 1 := by
  rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)))]

omit [DecidableEq ι] in
theorem degree_tsub_single {m : ι →₀ ℕ} {v : ι} (hv : v ∈ m.support) :
    (m - Finsupp.single v 1).degree + 1 = m.degree := by
  have h := congrArg Finsupp.degree (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))))
  rw [map_add, Finsupp.degree_single] at h
  omega

/-- A monomial whose support is not a face is the monomial of a missing face, or it is the product
of a variable and a monomial whose support is not a face. -/
theorem isMissingFace_or_exists_tsub {L : PreAbstractSimplicialComplex ι} {m : ι →₀ ℕ}
    (hm : m.support ∉ augFaces L) :
    (Leray.IsMissingFace (augFaces L) m.support ∧ m = faceExponent m.support) ∨
      ∃ v ∈ m.support, (m - Finsupp.single v 1).support ∉ augFaces L := by
  rcases exists_two_le_or_eq_faceExponent m with ⟨u, hu⟩ | hsq
  · refine .inr ⟨u, Finsupp.mem_support_iff.mpr (by omega), fun h => hm ?_⟩
    refine augFaces_down _ h _ fun v hv => ?_
    rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply]
    have := Finsupp.mem_support_iff.mp hv
    split_ifs with h
    · subst h
      omega
    · omega
  · by_cases hmiss : Leray.IsMissingFace (augFaces L) m.support
    · exact .inl ⟨hmiss, hsq⟩
    · have h1 : ¬ ∀ s ⊂ m.support, s ∈ augFaces L := fun h => hmiss ⟨hm, h⟩
      push Not at h1
      obtain ⟨s, hs, hsL⟩ := h1
      obtain ⟨v, hv, hvs⟩ := Finset.exists_of_ssubset hs
      refine .inr ⟨v, hv, fun h => hsL (augFaces_down _ h _ fun w hw => ?_)⟩
      rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_of_ne
        (by rintro rfl; exact hvs hw), Nat.sub_zero]
      exact Finsupp.mem_support_iff.mp (hs.subset hw)

end Exponents

/-! ### The kernel of the reduction -/

section Kernel

variable [Fintype ι] {n : ℕ} {L : PreAbstractSimplicialComplex ι} {Θ : Matrix (Fin n) ι K}

theorem monomial_mem_ker_reduction {m : ι →₀ ℕ} (hm : m.support ∉ augFaces L) (c : K) :
    monomial m c ∈ RingHom.ker (reduction L Θ) := by
  refine reduction_eq_zero_iff.mpr ⟨monomial m c, 0, fun m' hm' => ?_, by simp⟩
  rwa [Finset.mem_singleton.mp (support_monomial_subset hm')]

theorem toMvPolynomial_mem_ker_reduction (j : Fin n) :
    Θ.toMvPolynomial j ∈ RingHom.ker (reduction L Θ) := by
  classical
  refine reduction_eq_zero_iff.mpr ⟨0, Pi.single j 1, by simp, ?_⟩
  rw [zero_add, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
    fun h => absurd (Finset.mem_univ j) h, Pi.single_eq_same, one_mul]

/-- **The homogeneous elements of the kernel of the reduction**: they are spanned by the monomials
of the nonfaces and the multiples of the linear forms. -/
theorem mem_of_forall_monomial_mem {W : Submodule K (MvPolynomial ι K)} {e : ℕ}
    (h₁ : ∀ m : ι →₀ ℕ, m.degree = e + 1 → m.support ∉ augFaces L → monomial m 1 ∈ W)
    (h₂ : ∀ j, ∀ g : MvPolynomial ι K, g.IsHomogeneous e → Θ.toMvPolynomial j * g ∈ W)
    {p : MvPolynomial ι K} (hp : p.IsHomogeneous (e + 1))
    (h : p ∈ RingHom.ker (reduction L Θ)) : p ∈ W := by
  classical
  obtain ⟨r, q, hr, rfl⟩ := reduction_eq_zero_iff.mp h
  have h3 := homogeneousComponent_of_mem (m := e + 1) hp
  rw [ite_eq_left rfl, map_add, map_sum] at h3
  rw [← h3]
  refine W.add_mem ?_ (W.sum_mem fun j _ => ?_)
  · rw [homogeneousComponent_apply]
    refine W.sum_mem fun m hm => ?_
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hm
    have h4 := W.smul_mem (r.coeff m) (h₁ m hd (hr m hm))
    rwa [smul_monomial, smul_eq_mul, mul_one] at h4
  · rw [mul_comm, homogeneousComponent_succ_mul (Matrix.toMvPolynomial_isHomogeneous Θ j)]
    exact h₂ j _ (homogeneousComponent_isHomogeneous _ _)

end Kernel

/-! ### The functional -/

section Functional

variable (δ : MvPolynomial ι K →ₗ[K] K) (z : ι → MvPolynomial ι K)

open scoped Classical in
/-- The functional with the values `δ (x^m z_v / x_v)` on the monomials `x^m`, for a chosen variable
`x_v` that divides `x^m`. -/
noncomputable def socleFunctional : MvPolynomial ι K →ₗ[K] K :=
  (basisMonomials ι K).constr K fun m => if h : m.support.Nonempty then
    δ (monomial (m - Finsupp.single h.choose 1) 1 * z h.choose) else 0

theorem socleFunctional_monomial (m : ι →₀ ℕ) (hm : m.support.Nonempty) :
    ∃ v ∈ m.support, socleFunctional δ z (monomial m 1) =
      δ (monomial (m - Finsupp.single v 1) 1 * z v) := by
  refine ⟨hm.choose, hm.choose_spec, ?_⟩
  have h := (basisMonomials ι K).constr_basis K (fun m : ι →₀ ℕ => if h : m.support.Nonempty then
    δ (monomial (m - Finsupp.single h.choose 1) 1 * z h.choose) else 0) m
  rw [dite_eq_left hm, coe_basisMonomials] at h
  rw [← h, socleFunctional]

variable {δ z} {J : Ideal (MvPolynomial ι K)} {n : ℕ} (hδ : IsDegreeFunctional J n δ) {i e : ℕ}
  (hie : i + e = n) (hz : ∀ v, (z v).IsHomogeneous i)
  (hsymm : ∀ v w, X w * z v - X v * z w ∈ J)
include hδ hie hz hsymm

/-- **The functional of the elements `z_v`**: `φ (x_v g) = δ (g z_v)`. -/
theorem socleFunctional_X_mul (v : ι) {g : MvPolynomial ι K} (hg : g.IsHomogeneous e) :
    socleFunctional δ z (X v * g) = δ (g * z v) := by
  classical
  have key : ∀ m : ι →₀ ℕ, m.degree = e →
      socleFunctional δ z (X v * monomial m 1) = δ (monomial m 1 * z v) := by
    intro m hm
    have hv : v ∈ (Finsupp.single v 1 + m).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    obtain ⟨w, hw, h⟩ := socleFunctional_monomial δ z _ ⟨v, hv⟩
    rw [X, monomial_mul_monomial, one_mul, h]
    by_cases hvw : v = w
    · subst hvw
      rw [add_tsub_cancel_left]
    · have hwm : w ∈ m.support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hvw),
          zero_add] at hw
        exact Finsupp.mem_support_iff.mpr hw
      have h1 : Finsupp.single v 1 + m - Finsupp.single w 1 =
          Finsupp.single v 1 + (m - Finsupp.single w 1) := by
        ext u
        have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hwm)
        rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hu : u = w
        · subst hu
          rw [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne (a := w) hu]
          omega
      set m' := m - Finsupp.single w 1 with hm'
      have h2 : m'.degree + 1 = e := hm ▸ degree_tsub_single hwm
      have h3 : (monomial m' (1 : K)).IsHomogeneous m'.degree := isHomogeneous_monomial _ rfl
      have h4 := hδ.map_eq_zero _ (J.mul_mem_left (monomial m' 1) (hsymm v w)) (by
        rw [show n = m'.degree + (1 + i) by omega]
        exact h3.mul (((isHomogeneous_X K w).mul (hz v)).sub ((isHomogeneous_X K v).mul (hz w))))
      rw [mul_sub, map_sub, sub_eq_zero] at h4
      rw [h1, ← X_mul_monomial_tsub (K := K) hwm, ← hm', add_comm, monomial_add_single, pow_one,
        show monomial m' 1 * X v * z w = monomial m' 1 * (X v * z w) by ring, ← h4]
      congr 1
      ring
  rw [g.as_sum, Finset.mul_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 := key m (not_imp_comm.mp hg.coeff_eq_zero (mem_support_iff.mp hm))
  have h2 : (monomial m (g.coeff m) : MvPolynomial ι K) = g.coeff m • monomial m 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h2, mul_smul_comm, map_smul, h1, smul_mul_assoc, map_smul]

end Functional

/-! ### Elements of the socle -/

section Socle

variable [Fintype ι] [DecidableEq ι] {n : ℕ} {L : PreAbstractSimplicialComplex ι}
  {Θ : Matrix (Fin n) ι K} {δ : MvPolynomial ι K →ₗ[K] K}
  (hδ : IsDegreeFunctional (RingHom.ker (reduction L Θ)) n δ) {i e : ℕ} (hie : i + (e + 1) = n)
  {l y : MvPolynomial ι K} {z : ι → MvPolynomial ι K}
include hδ hie

/-- If the functional of the elements `z_v` vanishes on the monomials of the missing faces with
`n - i + 1` vertices, it vanishes on the elements of that degree of the kernel of the reduction. -/
theorem socleFunctional_eq_zero (hz : ∀ v, (z v).IsHomogeneous i)
    (hsymm : ∀ v w, X w * z v - X v * z w ∈ RingHom.ker (reduction L Θ))
    (hmiss : ∀ F, Leray.IsMissingFace (augFaces L) F → F.card = e + 2 →
      ∃ v ∈ F, δ (monomial (faceExponent (F.erase v)) 1 * z v) = 0)
    {p : MvPolynomial ι K} (hp : p.IsHomogeneous (e + 1 + 1))
    (h : p ∈ RingHom.ker (reduction L Θ)) : socleFunctional δ z p = 0 := by
  have key (v : ι) {g : MvPolynomial ι K} (hg : g.IsHomogeneous (e + 1)) :=
    socleFunctional_X_mul hδ hie hz hsymm v hg
  refine LinearMap.mem_ker.mp (mem_of_forall_monomial_mem (W := LinearMap.ker (socleFunctional δ z))
    (fun m hm hmL => ?_) (fun j g hg => ?_) hp h)
  · rw [LinearMap.mem_ker]
    rcases isMissingFace_or_exists_tsub hmL with ⟨hF, hmF⟩ | ⟨v, hv, hvL⟩
    · have hc : m.support.card = e + 2 := by rw [← hm, hmF, degree_faceExponent, ← hmF]
      obtain ⟨v, hv, h0⟩ := hmiss _ hF hc
      rw [hmF, ← X_mul_monomial_faceExponent_erase hv, key v
        (isHomogeneous_monomial _ (by rw [degree_faceExponent, Finset.card_erase_of_mem hv, hc];
                                      rfl)), h0]
    · have h1 := degree_tsub_single hv
      have h2 : (monomial (m - Finsupp.single v 1) (1 : K)).IsHomogeneous (e + 1) :=
        isHomogeneous_monomial _ (by omega)
      rw [← X_mul_monomial_tsub hv, key v h2]
      refine hδ.map_eq_zero _ (Ideal.mul_mem_right _ _ (monomial_mem_ker_reduction hvL 1)) ?_
      rw [show n = e + 1 + i by omega]
      exact h2.mul (hz v)
  · have hj : (Θ.toMvPolynomial j).IsHomogeneous 1 := Matrix.toMvPolynomial_isHomogeneous Θ j
    refine mem_of_forall_X_mul_mem (i := e)
      (W := (LinearMap.ker (socleFunctional δ z)).comap (LinearMap.mulLeft K (Θ.toMvPolynomial j)))
      (fun v q hq => ?_) hg
    have h1 : (Θ.toMvPolynomial j * q).IsHomogeneous (e + 1) := Nat.add_comm 1 e ▸ hj.mul hq
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mulLeft_apply, mul_left_comm, key v h1]
    refine hδ.map_eq_zero _ (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_right _ _ (toMvPolynomial_mem_ker_reduction j))) ?_
    have h2 := h1.mul (hz v)
    rwa [show e + 1 + i = n by omega] at h2

/-- **Elements of the socle and missing faces.** Let `y` have degree `i` and `x_v y = l z_v` in the
reduction, for all variables `x_v`, and let the multiplication by `l` be injective in degree
`i + 1`. If the numbers `δ (x^{F - v} z_v)` are zero for all missing faces `F` with `n - i + 1`
vertices, then `y` is a multiple of `l`. -/
theorem exists_sub_mul_mem_of_missingFaces (hl : l.IsHomogeneous 1) (hy : y.IsHomogeneous i)
    (hz : ∀ v, (z v).IsHomogeneous i)
    (hyz : ∀ v, X v * y - l * z v ∈ RingHom.ker (reduction L Θ))
    (hinj : ∀ q : MvPolynomial ι K, q.IsHomogeneous (i + 1) →
      l * q ∈ RingHom.ker (reduction L Θ) → q ∈ RingHom.ker (reduction L Θ))
    (hmiss : ∀ F, Leray.IsMissingFace (augFaces L) F → F.card = e + 2 →
      ∃ v ∈ F, δ (monomial (faceExponent (F.erase v)) 1 * z v) = 0) :
    ∃ t, y - l * t ∈ RingHom.ker (reduction L Θ) := by
  set J := RingHom.ker (reduction L Θ) with hJ
  have hsymm : ∀ v w, X w * z v - X v * z w ∈ J := fun v w => by
    refine hinj _ ?_ ?_
    · rw [add_comm]
      exact ((isHomogeneous_X K w).mul (hz v)).sub ((isHomogeneous_X K v).mul (hz w))
    · have := J.sub_mem (J.mul_mem_left (X v) (hyz w)) (J.mul_mem_left (X w) (hyz v))
      convert this using 1
      ring
  have key (v : ι) {g : MvPolynomial ι K} (hg : g.IsHomogeneous (e + 1)) :=
    socleFunctional_X_mul hδ hie hz hsymm v hg
  have hzero : ∀ p ∈ J, p.IsHomogeneous (e + 1 + 1) → socleFunctional δ z p = 0 := fun p hp h =>
    socleFunctional_eq_zero hδ hie hz hsymm hmiss h hp
  obtain ⟨t, ht, hφ⟩ : ∃ t : MvPolynomial ι K,
      (∀ a : MvPolynomial ι K, a.IsHomogeneous 1 → (a * t).IsHomogeneous i) ∧
      ∀ q : MvPolynomial ι K, q.IsHomogeneous (e + 1 + 1) → δ (t * q) = socleFunctional δ z q := by
    cases i with
    | zero =>
      refine ⟨0, fun a _ => by rw [mul_zero]; exact isHomogeneous_zero _ _ _, fun q hq => ?_⟩
      rw [zero_mul, map_zero, hzero q (hδ.mem_of_lt _ q (by omega) hq) hq]
    | succ i =>
      obtain ⟨t, ht, h⟩ := hδ.exists_eq_mul (i := i) (j := e + 1 + 1) (by omega) _ hzero
      exact ⟨t, fun a ha => Nat.add_comm 1 i ▸ ha.mul ht, h⟩
  have hzt : ∀ v, z v - X v * t ∈ J := fun v => by
    refine hδ.mem_of_forall i (e + 1) _ hie ((hz v).sub (ht _ (isHomogeneous_X K v)))
      fun q hq => ?_
    rw [mul_sub, map_sub, ← key v hq,
      ← hφ _ (Nat.add_comm 1 (e + 1) ▸ (isHomogeneous_X K v).mul hq), sub_eq_zero]
    congr 1
    ring
  refine ⟨t, hδ.mem_of_forall i (e + 1) _ hie (hy.sub (ht l hl)) fun q hq => ?_⟩
  refine LinearMap.mem_ker.mp (mem_of_forall_X_mul_mem (i := e)
    (W := LinearMap.ker (δ ∘ₗ LinearMap.mulRight K (y - l * t))) (fun v q hq => ?_) hq)
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulRight_apply]
  refine hδ.map_eq_zero _ ?_ ?_
  · have := J.mul_mem_left q (J.add_mem (hyz v) (J.mul_mem_left l (hzt v)))
    convert this using 1
    ring
  · have h1 := ((isHomogeneous_X K v).mul hq).mul (hy.sub (ht l hl))
    rwa [show 1 + e + i = n by omega] at h1

end Socle

end TopComb.GNumbers
