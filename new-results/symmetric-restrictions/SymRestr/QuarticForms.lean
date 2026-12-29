module

public import SymRestr.Constancy
public import SymRestr.TheoremBQuadratic

/-!
# Quartic forms with two circles and with one torus

Statements (a) and (c) of the introduction, in terms of an orthogonal pair of planes `W₁`, `W₂`.

* `SymRestr.exists_planes_iff`: orthogonal pairs of planes are the images of the coordinate planes
  under linear isometries of `ℂ²`;
* `SymRestr.isInvariant_two_iff`: a form of degree `2r` on `ℂ²` is `T²`-invariant if and only if it
  is a form of degree `r` in `|z₁|²`, `|z₂|²`;
* `SymRestr.intro_a`: every quartic form on `ℝⁿ` has the form
  `α|y₁|⁴ + β|y₁|²|y₂|² + γ|y₂|⁴` on `W₁ ⊕ W₂` for some `W₁`, `W₂` if and only if `n ≥ 11`;
* `SymRestr.intro_c`: every quartic form on `ℝⁿ`, `n ≥ 10`, is constant on
  `{y₁ + y₂ : |y₁| = 1, |y₂| = lam}` for some `W₁`, `W₂`;
* `SymRestr.intro_a_generic`, `SymRestr.intro_c_generic`: for `n ≤ 10`, respectively `n ≤ 8`, the
  quartic forms without the property form an open dense set;
* `SymRestr.intro_a_convex`, `SymRestr.intro_c_convex`: there are such forms `P` arbitrarily close
  to `|y|⁴` for which `{P ≤ 1}` is a smooth strictly convex body;
* `SymRestr.theorem_B_i_convex`, `SymRestr.theorem_B_iii_convex`, `SymRestr.remark_3_3_convex`: the
  same for the other lower bounds for forms of even degrees.
-/

@[expose] public section

noncomputable section

open Set Topology Module MvPolynomial ComplexConjugate

namespace SymRestr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

/-! ### Orthogonal pairs of planes -/

/-- The inclusion of the coordinate plane with the index `j` in `ℂˢ`. -/
def coordIncl {s : ℕ} (j : Fin s) : ℂ →ₗᵢ[ℝ] CSpace s where
  toFun c := coordVec j c
  map_add' c c' := by ext i; by_cases h : i = j <;> simp [h]
  map_smul' r c := by ext i; by_cases h : i = j <;> simp [h]
  norm_map' c := norm_coordVec j c

/-- The image `X({z₂ = 0})` or `X({z₁ = 0})` of a coordinate plane. -/
def imagePlane (X : CSpace 2 →ₗᵢ[ℝ] E) (j : Fin 2) : Submodule ℝ E :=
  LinearMap.range (X.comp (coordIncl j)).toLinearMap

theorem mem_imagePlane {X : CSpace 2 →ₗᵢ[ℝ] E} {j : Fin 2} {y : E} :
    y ∈ imagePlane X j ↔ ∃ c, X (coordVec j c) = y := Iff.rfl

theorem add_coordVec (z : CSpace 2) : coordVec 0 (z 0) + coordVec 1 (z 1) = z := by
  rw [← Fin.sum_univ_two fun j => coordVec j (z j), sum_coordVec]

/-- The orthogonal pairs `(W₁, W₂)` of planes in `E` are the pairs of images of the two coordinate
planes under linear isometries `X : ℂ² → E`. -/
theorem exists_planes_iff {R : Submodule ℝ E → Submodule ℝ E → Prop} :
    (∃ W₁ W₂ : Submodule ℝ E, finrank ℝ W₁ = 2 ∧ finrank ℝ W₂ = 2 ∧ W₁ ⟂ W₂ ∧ R W₁ W₂) ↔
      ∃ X : CSpace 2 →ₗᵢ[ℝ] E, R (imagePlane X 0) (imagePlane X 1) := by
  constructor
  · rintro ⟨W₁, W₂, h₁, h₂, hW, h⟩
    have : FiniteDimensional ℝ W₁ := .of_finrank_pos (by omega)
    have : FiniteDimensional ℝ W₂ := .of_finrank_pos (by omega)
    let e₁ : ℂ ≃ₗᵢ[ℝ] W₁ := (stdOrthonormalBasis ℝ ℂ).equiv (stdOrthonormalBasis ℝ W₁)
      (finCongr (Complex.finrank_real_complex.trans h₁.symm))
    let e₂ : ℂ ≃ₗᵢ[ℝ] W₂ := (stdOrthonormalBasis ℝ ℂ).equiv (stdOrthonormalBasis ℝ W₂)
      (finCongr (Complex.finrank_real_complex.trans h₂.symm))
    let X : CSpace 2 →ₗᵢ[ℝ] E :=
      { toFun := fun z => (e₁ (z 0) : E) + e₂ (z 1)
        map_add' := fun z w => by simp [add_add_add_comm]
        map_smul' := fun c z => by
          change (e₁ (c • z 0) : E) + e₂ (c • z 1) = c • ((e₁ (z 0) : E) + e₂ (z 1))
          rw [map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul, smul_add]
        norm_map' := fun z => by
          have h3 : inner ℝ (e₁ (z 0) : E) (e₂ (z 1)) = 0 :=
            Submodule.isOrtho_iff_inner_eq.1 hW _ (e₁ (z 0)).2 _ (e₂ (z 1)).2
          have h4 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h3
          have h5 := EuclideanSpace.norm_sq_eq z
          rw [Fin.sum_univ_two] at h5
          change ‖(e₁ (z 0) : E) + e₂ (z 1)‖ = ‖z‖
          have h6 : ‖(e₁ (z 0) : E)‖ = ‖z 0‖ := e₁.norm_map _
          have h7 : ‖(e₂ (z 1) : E)‖ = ‖z 1‖ := e₂.norm_map _
          rw [h6, h7] at h4
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          rw [h5, sq, h4]
          ring }
    have hX (z : CSpace 2) : X z = (e₁ (z 0) : E) + e₂ (z 1) := rfl
    have h0 : imagePlane X 0 = W₁ := by
      ext y
      rw [mem_imagePlane]
      constructor
      · rintro ⟨c, rfl⟩
        rw [hX]
        simp
      · intro hy
        refine ⟨e₁.symm ⟨y, hy⟩, ?_⟩
        rw [hX]
        simp
    have h1 : imagePlane X 1 = W₂ := by
      ext y
      rw [mem_imagePlane]
      constructor
      · rintro ⟨c, rfl⟩
        rw [hX]
        simp
      · intro hy
        refine ⟨e₂.symm ⟨y, hy⟩, ?_⟩
        rw [hX]
        simp
    exact ⟨X, by rwa [h0, h1]⟩
  · rintro ⟨X, h⟩
    have hf (j : Fin 2) : finrank ℝ (imagePlane X j) = 2 :=
      (LinearMap.finrank_range_of_inj (X.comp (coordIncl j)).injective).trans
        Complex.finrank_real_complex
    refine ⟨_, _, hf 0, hf 1, Submodule.isOrtho_iff_inner_eq.2 ?_, h⟩
    rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
    refine (X.inner_map_map (coordVec 0 c) (coordVec 1 c')).trans ?_
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp

/-- A statement on the sums `y₁ + y₂` of vectors in the images of the two coordinate planes. -/
theorem forall_imagePlane_iff {X : CSpace 2 →ₗᵢ[ℝ] E} {R : ℝ → ℝ → E → Prop} :
    (∀ y₁ ∈ imagePlane X 0, ∀ y₂ ∈ imagePlane X 1, R ‖y₁‖ ‖y₂‖ (y₁ + y₂)) ↔
      ∀ z : CSpace 2, R ‖z 0‖ ‖z 1‖ (X z) := by
  have hn (j : Fin 2) (c : ℂ) : ‖X (coordVec j c)‖ = ‖c‖ := by rw [X.norm_map, norm_coordVec]
  constructor
  · intro h z
    have h1 := h _ ⟨z 0, rfl⟩ _ ⟨z 1, rfl⟩
    change R ‖X (coordVec 0 (z 0))‖ ‖X (coordVec 1 (z 1))‖
      (X (coordVec 0 (z 0)) + X (coordVec 1 (z 1))) at h1
    rwa [hn, hn, ← map_add, add_coordVec] at h1
  · rintro h _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
    have h1 := h (coordVec 0 c + coordVec 1 c')
    change R ‖X (coordVec 0 c)‖ ‖X (coordVec 1 c')‖ (X (coordVec 0 c) + X (coordVec 1 c'))
    rw [hn, hn, ← map_add]
    simpa using h1

/-! ### The invariant forms of `T²` -/

/-- **The invariant forms.** A form of degree `2r` on `ℂ²` is invariant under `T²` if and only if it
is a homogeneous polynomial of degree `r` in `|z₁|²` and `|z₂|²`. -/
theorem isInvariant_two_iff {r : ℕ} {Q : Form (CSpace 2) (2 * r)} :
    IsInvariant (torusGroup 2) Q ↔ ∃ c : ℕ → ℝ, ∀ z, Q z =
      ∑ k ∈ Finset.range (r + 1), c k * ((‖z 0‖ ^ 2) ^ k * (‖z 1‖ ^ 2) ^ (r - k)) := by
  classical
  constructor
  · intro h
    let e (k : ℕ) : ExpPair 2 :=
      Finsupp.equivFunOnFinite.symm (Sum.elim ![k, r - k] ![k, r - k])
    have hp : poly Q = ∑ k ∈ Finset.range (r + 1), monomial (e k) (coeffForm (e k) Q) := by
      refine MvPolynomial.ext _ _ fun m => ?_
      change coeffForm m Q = _
      simp only [coeff_sum, coeff_monomial]
      by_cases hm : ∃ k ∈ Finset.range (r + 1), e k = m
      · obtain ⟨k, hk, rfl⟩ := hm
        rw [Finset.sum_eq_single_of_mem k hk fun k' _ hne => ite_eq_right fun h' => hne ?_,
          ite_eq_left rfl]
        exact DFunLike.congr_fun h' (.inl 0)
      · rw [Finset.sum_eq_zero fun k hk => ite_eq_right fun h' => hm ⟨k, hk, h'⟩]
        by_cases hw : weight m = 0
        · refine coeffForm_eq_zero (fun hd => hm ?_) Q
          have h0 := congrFun hw 0
          have h1 := congrFun hw 1
          rw [degree_expPair] at hd
          simp only [weight, Pi.zero_apply] at h0 h1
          refine ⟨m (.inl 0), Finset.mem_range.2 (by omega), expPair_ext ?_ ?_ ?_ ?_⟩ <;>
            simp [e] <;> omega
        · exact isInvariant_torus_iff.1 h m hw
    refine ⟨fun k => (coeffForm (e k) Q).re, fun z => ?_⟩
    have h1 : (Q z : ℂ) = ∑ k ∈ Finset.range (r + 1), coeffForm (e k) Q *
        (((‖z 0‖ ^ 2) ^ k * (‖z 1‖ ^ 2) ^ (r - k) : ℝ) : ℂ) := by
      rw [← eval_poly, hp, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type,
        Fin.prod_univ_two, Fin.prod_univ_two]
      have h2 (w : ℂ) (k : ℕ) : (((‖w‖ ^ 2) ^ k : ℝ) : ℂ) = w ^ k * conj w ^ k := by
        rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [Complex.ofReal_mul, h2, h2]
      refine congrArg (coeffForm (e k) Q * ·) ?_
      change z 0 ^ k * z 1 ^ (r - k) * (conj (z 0) ^ k * conj (z 1) ^ (r - k)) = _
      ring
    have h2 := congrArg Complex.re h1
    rw [Complex.ofReal_re, Complex.re_sum] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun k _ => Complex.re_mul_ofReal _ _
  · rintro ⟨c, hc⟩ _ ⟨t, rfl⟩ z
    simp [hc]

/-! ### Statement (a): two circles -/

/-- The quartic form `P` has two circles: there are orthogonal planes `W₁`, `W₂` with
`P(y) = α|y₁|⁴ + β|y₁|²|y₂|² + γ|y₂|⁴` for `y = y₁ + y₂`, `y_j ∈ W_j`. -/
def HasTwoCircles (P : Form E 4) : Prop :=
  ∃ W₁ W₂ : Submodule ℝ E, finrank ℝ W₁ = 2 ∧ finrank ℝ W₂ = 2 ∧ W₁ ⟂ W₂ ∧
    ∃ α β γ : ℝ, ∀ y₁ ∈ W₁, ∀ y₂ ∈ W₂,
      P (y₁ + y₂) = α * ‖y₁‖ ^ 4 + β * ‖y₁‖ ^ 2 * ‖y₂‖ ^ 2 + γ * ‖y₂‖ ^ 4

/-- The quartic forms with two circles are those with a `T²`-symmetric restriction. -/
theorem hasTwoCircles_iff {P : Form E 4} : HasTwoCircles P ↔
    HasCommonRestriction (d := fun _ : Fin 1 => 2 * 2) (torusGroup 2) fun _ => P := by
  rw [HasTwoCircles, exists_planes_iff]
  refine exists_congr fun X => ?_
  have h1 (α β γ : ℝ) := forall_imagePlane_iff (X := X) (R := fun a b y =>
    P y = α * a ^ 4 + β * a ^ 2 * b ^ 2 + γ * b ^ 4)
  simp only [h1]
  refine Iff.trans ?_ ((isInvariant_two_iff (r := 2)
    (Q := Form.comp (d := 2 * 2) P X.toContinuousLinearMap)).symm.trans
      ⟨fun h _ => h, fun h => h 0⟩)
  constructor
  · rintro ⟨α, β, γ, h⟩
    refine ⟨![γ, β, α] ∘ Fin.ofNat 3, fun z => (h z).trans ?_⟩
    simp [Finset.sum_range_succ, Fin.ofNat]
    ring
  · rintro ⟨c, h⟩
    refine ⟨c 2, c 1, c 0, fun z => (h z).trans ?_⟩
    simp [Finset.sum_range_succ]
    ring

variable {n : ℕ}

/-- A set of forms whose image under `P ↦ (P)` in the tuples of length `1` is open and dense. -/
theorem isOpen_dense_of_tuples {R : Form E d → Prop} {R' : (Fin 1 → Form E d) → Prop}
    (h : ∀ P, R P ↔ R' fun _ => P)
    (h' : IsOpen {P | ¬R' P} ∧ Dense {P | ¬R' P}) : IsOpen {P | ¬R P} ∧ Dense {P | ¬R P} := by
  let e := (Homeomorph.funUnique (Fin 1) (Form E d)).symm
  have h1 : {P | ¬R P} = e ⁻¹' {P | ¬R' P} := by
    ext P
    exact not_congr (h P)
  rw [h1]
  exact ⟨h'.1.preimage e.continuous, h'.2.preimage e.isOpenMap⟩

/-- A dense set of forms of degree `2r` contains forms arbitrarily close to `|y|^{2r}` whose
sublevel sets are smooth strictly convex bodies. -/
theorem exists_smoothConvexBody [FiniteDimensional ℝ E] {r : ℕ} (hr : r ≠ 0)
    {D : Set (Form E (2 * r))} (hD : Dense D) {N : Set (Form E (2 * r))}
    (hN : N ∈ 𝓝 (roundForm E r)) : ∃ P ∈ D, P ∈ N ∧ IsSmoothConvexBody P := by
  obtain ⟨P, hP, hPD⟩ := mem_closure_iff_nhds.1 (hD (roundForm E r)) _
    (Filter.Eventually.and hN (eventually_isSmoothConvexBody hr))
  exact ⟨P, hPD, hP⟩

/-- **Statement (a), failure.** For `n ≤ 10` the quartic forms on `ℝⁿ` without two circles form an
open dense set. -/
theorem intro_a_generic (hn : n ≤ 10) :
    IsOpen {P : Form (EuclideanSpace ℝ (Fin n)) 4 | ¬HasTwoCircles P} ∧
      Dense {P : Form (EuclideanSpace ℝ (Fin n)) 4 | ¬HasTwoCircles P} :=
  isOpen_dense_of_tuples (fun _ => hasTwoCircles_iff)
    (theorem_B_i_lower (r := fun _ : Fin 1 => 2) (by simpa [Nat.choose] using hn))

/-- **Statement (a).** Every quartic form on `ℝⁿ` has two circles if and only if `n ≥ 11`. -/
theorem intro_a : (∀ P : Form (EuclideanSpace ℝ (Fin n)) 4, HasTwoCircles P) ↔ 11 ≤ n := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨P, hP⟩ := (intro_a_generic (n := n) (by omega)).2.nonempty
    exact hP (h P)
  · intro hn P
    exact hasTwoCircles_iff.2 (theorem_B_i_upper (r := fun _ : Fin 1 => 2)
      (.inl ⟨by decide, by simpa [Nat.choose] using hn⟩) fun _ => P)

/-- **Statement (a), convex bodies.** For `n ≤ 10` there are quartic forms `P` on `ℝⁿ` without two
circles, arbitrarily close to `|y|⁴`, for which `{P ≤ 1}` is a smooth strictly convex body. -/
theorem intro_a_convex (hn : n ≤ 10) {N : Set (Form (EuclideanSpace ℝ (Fin n)) 4)}
    (hN : N ∈ 𝓝 (roundForm (EuclideanSpace ℝ (Fin n)) 2)) :
    ∃ P ∈ N, IsSmoothConvexBody P ∧ ¬HasTwoCircles P :=
  let ⟨P, h1, h2, h3⟩ := exists_smoothConvexBody two_ne_zero (intro_a_generic hn).2 hN
  ⟨P, h2, h3, h1⟩

/-! ### Statement (c): one torus -/

/-- The form `P` is constant on one torus: there are orthogonal planes `W₁`, `W₂` such that `P` is
constant on `{y₁ + y₂ : y_j ∈ W_j, |y₁| = 1, |y₂| = lam}`. -/
def HasConstantTorus (lam : ℝ) (P : Form E d) : Prop :=
  ∃ W₁ W₂ : Submodule ℝ E, finrank ℝ W₁ = 2 ∧ finrank ℝ W₂ = 2 ∧ W₁ ⟂ W₂ ∧
    ∃ c : ℝ, ∀ y₁ ∈ W₁, ∀ y₂ ∈ W₂, ‖y₁‖ = 1 → ‖y₂‖ = lam → P (y₁ + y₂) = c

theorem hasConstantTorus_iff {lam : ℝ} (hl : 0 < lam) {P : Form E d} : HasConstantTorus lam P ↔
    ∃ X : CSpace 2 →ₗᵢ[ℝ] E, IsConstantOnTorus lam (P.comp X.toContinuousLinearMap) := by
  rw [HasConstantTorus, exists_planes_iff]
  refine exists_congr fun X => ?_
  have h1 (c : ℝ) := forall_imagePlane_iff (X := X) (R := fun a b y => a = 1 → b = lam → P y = c)
  simp only [h1]
  constructor
  · rintro ⟨c, h⟩ z w h1 h2 h3 h4
    exact (h z h1 h2).trans (h w h3 h4).symm
  · intro h
    exact ⟨_, fun z h1 h2 => h z (basePoint lam) h1 h2 (by simp [basePoint])
      (by simp [basePoint, abs_of_pos hl])⟩

/-- Property (a) implies property (c). -/
theorem HasTwoCircles.hasConstantTorus {P : Form E 4} (h : HasTwoCircles P) (lam : ℝ) :
    HasConstantTorus lam P := by
  obtain ⟨W₁, W₂, h₁, h₂, h₃, α, β, γ, h⟩ := h
  refine ⟨W₁, W₂, h₁, h₂, h₃, α * 1 ^ 4 + β * 1 ^ 2 * lam ^ 2 + γ * lam ^ 4,
    fun y₁ hy₁ y₂ hy₂ hn₁ hn₂ => ?_⟩
  rw [h y₁ hy₁ y₂ hy₂, hn₁, hn₂]

/-- **Statement (c).** Let `lam > 0` and `n ≥ 10`. Every quartic form on `ℝⁿ` is constant on
`{y₁ + y₂ : y_j ∈ W_j, |y₁| = 1, |y₂| = lam}` for some orthogonal planes `W₁`, `W₂`. -/
theorem intro_c {lam : ℝ} (hl : 0 < lam) (hn : 10 ≤ n) (P : Form (EuclideanSpace ℝ (Fin n)) 4) :
    HasConstantTorus lam P :=
  let ⟨X, hX⟩ := remark_3_3_upper (r := fun _ : Fin 1 => 2) hl (.inr (by simpa using hn)) fun _ => P
  (hasConstantTorus_iff hl).2 ⟨X, hX 0⟩

/-- **Statement (c), failure.** For `lam > 0` and `n ≤ 8` the quartic forms on `ℝⁿ` that are not
constant on any torus `{y₁ + y₂ : y_j ∈ W_j, |y₁| = 1, |y₂| = lam}` form an open dense set. -/
theorem intro_c_generic {lam : ℝ} (hl : 0 < lam) (hn : n ≤ 8) :
    IsOpen {P : Form (EuclideanSpace ℝ (Fin n)) 4 | ¬HasConstantTorus lam P} ∧
      Dense {P : Form (EuclideanSpace ℝ (Fin n)) 4 | ¬HasConstantTorus lam P} :=
  isOpen_dense_of_tuples (fun _ => (hasConstantTorus_iff hl).trans
      (exists_congr fun _ => ⟨fun h _ => h, fun h => h 0⟩))
    (remark_3_3_lower (r := fun _ : Fin 1 => 2) hl (by simpa using hn))

/-- **Statement (c), convex bodies.** For `lam > 0` and `n ≤ 8` there are quartic forms `P` on `ℝⁿ`
that are not constant on any torus `{y₁ + y₂ : y_j ∈ W_j, |y₁| = 1, |y₂| = lam}`, arbitrarily close
to `|y|⁴`, for which `{P ≤ 1}` is a smooth strictly convex body. -/
theorem intro_c_convex {lam : ℝ} (hl : 0 < lam) (hn : n ≤ 8)
    {N : Set (Form (EuclideanSpace ℝ (Fin n)) 4)}
    (hN : N ∈ 𝓝 (roundForm (EuclideanSpace ℝ (Fin n)) 2)) :
    ∃ P ∈ N, IsSmoothConvexBody P ∧ ¬HasConstantTorus lam P :=
  let ⟨P, h1, h2, h3⟩ := exists_smoothConvexBody two_ne_zero (intro_c_generic hl hn).2 hN
  ⟨P, h2, h3, h1⟩

/-! ### Convex bodies for the other lower bounds -/

/-- **Theorem B(i), convex bodies.** For `n ≤ 2S + 2` the tuples without a common `T²`-symmetric
restriction can be chosen arbitrarily close to `(|y|^{2r₁}, …, |y|^{2rₘ})`, with smooth strictly
convex bodies `{Pᵢ ≤ 1}`. -/
theorem theorem_B_i_convex {m : ℕ} {r : Fin m → ℕ} (hr : ∀ i, r i ≠ 0)
    (hn : n ≤ 2 * ∑ i, (r i + 2).choose 3 + 2)
    {N : Set (∀ i, Form (EuclideanSpace ℝ (Fin n)) (2 * r i))}
    (hN : N ∈ 𝓝 fun i => roundForm (EuclideanSpace ℝ (Fin n)) (r i)) :
    ∃ P ∈ N, (∀ i, IsSmoothConvexBody (P i)) ∧ ¬HasCommonRestriction (torusGroup 2) P :=
  let ⟨P, h1, h2, h3⟩ := exists_smoothConvexBodies hr (theorem_B_i_lower hn).2 hN
  ⟨P, h2, h3, h1⟩

/-- **Theorem B(iii), convex bodies.** For `s ≥ 1` and `n ≤ (m + 1)s` the `m`-tuples of quadratic
forms without a common `Tˢ`-symmetric restriction can be chosen arbitrarily close to
`(|y|², …, |y|²)`, with smooth strictly convex bodies `{Pᵢ ≤ 1}`. -/
theorem theorem_B_iii_convex {m s : ℕ} (hs : 1 ≤ s) (hn : n ≤ (m + 1) * s)
    {N : Set (Fin m → Form (EuclideanSpace ℝ (Fin n)) 2)}
    (hN : N ∈ 𝓝 fun _ => roundForm (EuclideanSpace ℝ (Fin n)) 1) :
    ∃ P ∈ N, (∀ i, IsSmoothConvexBody (P i)) ∧
      ¬HasCommonRestriction (d := fun _ => 2) (torusGroup s) P :=
  let ⟨P, h1, h2, h3⟩ := exists_smoothConvexBodies (r := fun _ : Fin m => 1)
    (fun _ => one_ne_zero) (theorem_B_iii_lower hs hn).2 hN
  ⟨P, h2, h3, h1⟩

/-- **Remark 3.3, convex bodies.** For `lam > 0` and `n ≤ S₁ + 2` the tuples that are not constant
on a common torus can be chosen arbitrarily close to `(|y|^{2r₁}, …, |y|^{2rₘ})`, with smooth
strictly convex bodies `{Pᵢ ≤ 1}`. -/
theorem remark_3_3_convex {m : ℕ} {r : Fin m → ℕ} (hr : ∀ i, r i ≠ 0) {lam : ℝ} (hl : 0 < lam)
    (hn : n ≤ ∑ i, r i * (r i + 1) + 2)
    {N : Set (∀ i, Form (EuclideanSpace ℝ (Fin n)) (2 * r i))}
    (hN : N ∈ 𝓝 fun i => roundForm (EuclideanSpace ℝ (Fin n)) (r i)) :
    ∃ P ∈ N, (∀ i, IsSmoothConvexBody (P i)) ∧
      ¬∃ X : CSpace 2 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ i, IsConstantOnTorus lam ((P i).comp X.toContinuousLinearMap) :=
  let ⟨P, h1, h2, h3⟩ := exists_smoothConvexBodies hr (remark_3_3_lower hl hn).2 hN
  ⟨P, h2, h3, h1⟩

end SymRestr
