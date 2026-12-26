module

public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TopComb.GTheorem.Necessity

/-!
# Dimension estimates for reductions of face rings

Let `K` be a simplicial complex on a finite set `ι` of vertices, `k` a field, and `Θ` a matrix of
`D` linear forms. Let `A = k[K] / (Θ)` be the face ring modulo these forms, and `f̃_e` the number of
faces of `K` with `e` vertices. No assumption on the topology of `K` is made, and `D` is arbitrary.
The only assumption is that the restrictions of the forms to small faces span the linear forms on
these faces (`TopComb.FaceRing.SpansFace`).

* `TopComb.SubcomplexBounds.finrank_gradedPiece_le_augFaceCount`: `dim A_e ≤ f̃_e`, as `A_e` is
  spanned by the squarefree monomials of the faces.
* `TopComb.SubcomplexBounds.augFaceCount_succ_le_finrank_gradedPiece`:
  `f̃_{e+1} ≤ dim A_{e+1} + (D - e) f̃_e`.

The second estimate counts relations. In the paper of K. Adiprasito, *Combinatorial Lefschetz
theorems beyond positivity*, arXiv:1812.10454, proof of Corollary 4.8, it is deduced from the
description of the dual space of `A_{e+1}` by stresses, due to C. W. Lee, and to T.-S. Tay, N. White
and W. Whiteley: a stress is a weight on the faces with `e + 1` vertices that satisfies `D - e`
linear conditions for each face with `e` vertices. The proof here works with the relations
themselves. The polynomials of degree `e + 1` that are zero in `A` are spanned by

* the monomials whose support is not a face,
* one relation for each monomial whose support is a face and that is not squarefree,
* `D - e` relations for each face `σ` with `e` vertices, the products of the monomial of `σ` with
  the combinations of the forms that vanish on `σ`.

All other relations are combinations of relations for monomials with a larger support
(`TopComb.SubcomplexBounds.linForm_mul_monomial_mem`), by explicit identities that are the syzygies
between the restrictions of the forms to a face.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.SubcomplexBounds

/-! ### Exponents -/

section Exponent

variable {ι : Type*}

/-- The exponent of the squarefree monomial of a finite set. -/
noncomputable def faceExponent (σ : Finset ι) : ι →₀ ℕ := Finsupp.indicator σ fun _ _ => 1

theorem faceExponent_of_mem {σ : Finset ι} {v : ι} (h : v ∈ σ) : faceExponent σ v = 1 :=
  Finsupp.indicator_of_mem h _

@[simp] theorem support_faceExponent (σ : Finset ι) : (faceExponent σ).support = σ := by
  ext v
  rw [Finsupp.mem_support_iff]
  by_cases h : v ∈ σ
  · simp [faceExponent_of_mem h, h]
  · simp [faceExponent, Finsupp.indicator_of_notMem h, h]

@[simp] theorem degree_faceExponent (σ : Finset ι) : (faceExponent σ).degree = σ.card := by
  rw [Finsupp.degree_apply, support_faceExponent, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun v hv => faceExponent_of_mem hv

/-- An exponent has an entry that is at least two, or it is squarefree. -/
theorem exists_two_le_or_eq_faceExponent (m : ι →₀ ℕ) :
    (∃ u, 2 ≤ m u) ∨ m = faceExponent m.support := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  ext v
  by_cases hv : v ∈ m.support
  · have h1 := Finsupp.mem_support_iff.mp hv
    have h2 : ¬ 2 ≤ m v := fun h2 => h ⟨v, h2⟩
    rw [faceExponent_of_mem hv]
    omega
  · rw [faceExponent, Finsupp.indicator_of_notMem hv, Finsupp.notMem_support_iff.mp hv]

theorem exists_two_le_of_card_ne {m : ι →₀ ℕ} (h : m.support.card ≠ m.degree) : ∃ u, 2 ≤ m u :=
  (exists_two_le_or_eq_faceExponent m).resolve_right fun h' => h (by
    conv_rhs => rw [h', degree_faceExponent])

theorem card_support_le_degree (m : ι →₀ ℕ) : m.support.card ≤ m.degree := by
  rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)

/-- Subtracting one from an entry that is at least two does not change the support. -/
theorem exists_eq_add_single {m : ι →₀ ℕ} {u : ι} (h : 2 ≤ m u) : ∃ h : ι →₀ ℕ,
    m = h + Finsupp.single u 1 ∧ h.support = m.support ∧ 1 ≤ h u := by
  classical
  refine ⟨m - Finsupp.single u 1, (tsub_add_cancel_of_le ?_).symm, ?_, ?_⟩
  · exact Finsupp.single_le_iff.mpr (by omega)
  · ext v
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.tsub_apply]
    by_cases hv : u = v
    · subst hv; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne (Ne.symm hv), Nat.sub_zero]
  · rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega

theorem support_add_single [DecidableEq ι] (h : ι →₀ ℕ) (v : ι) :
    (h + Finsupp.single v 1).support = insert v h.support := by
  ext w
  rw [Finsupp.mem_support_iff, Finset.mem_insert, Finsupp.mem_support_iff, Finsupp.add_apply]
  by_cases hw : w = v
  · subst hw; simp
  · simp [hw, Finsupp.single_eq_of_ne hw]

theorem degree_add_single (h : ι →₀ ℕ) (v : ι) :
    (h + Finsupp.single v 1).degree = h.degree + 1 := by
  rw [map_add, Finsupp.degree_single]

end Exponent

/-! ### Linear forms -/

section LinForm

variable {ι k : Type*} [Fintype ι] [Field k]

variable (ι k) in
/-- The linear form with given coefficients. -/
noncomputable def linForm : (ι → k) →ₗ[k] MvPolynomial ι k := Fintype.linearCombination k X

theorem linForm_apply (a : ι → k) : linForm ι k a = ∑ v, a v • X v :=
  Fintype.linearCombination_apply _ _ _

omit [Fintype ι] in
theorem X_mul_monomial (v : ι) (m : ι →₀ ℕ) :
    (X v : MvPolynomial ι k) * monomial m 1 = monomial (m + Finsupp.single v 1) 1 := by
  rw [X, monomial_mul_monomial, one_mul, add_comm]

theorem linForm_mul_monomial (a : ι → k) (m : ι →₀ ℕ) : linForm ι k a * monomial m 1 =
    ∑ v, a v • monomial (m + Finsupp.single v 1) 1 := by
  rw [linForm_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_mul_assoc, X_mul_monomial]

theorem linForm_single [DecidableEq ι] (v : ι) : linForm ι k (Pi.single v 1) = X v := by
  rw [linForm, Fintype.linearCombination_apply_single, one_smul]

variable {D : ℕ}

theorem toMvPolynomial_eq_linForm (Θ : Matrix (Fin D) ι k) (j : Fin D) :
    Θ.toMvPolynomial j = linForm ι k (Θ j) := by
  rw [linForm_apply, Matrix.toMvPolynomial]
  exact Finset.sum_congr rfl fun v _ => by rw [← C_mul_X_eq_monomial, smul_eq_C_mul]

omit [Fintype ι] in
/-- If the forms span the linear forms on `σ`, for each vertex `u` of `σ` some combination of the
forms restricts to the coordinate `x_u` on `σ`. -/
theorem _root_.TopComb.FaceRing.SpansFace.exists_dual [DecidableEq ι] {Θ : Matrix (Fin D) ι k}
    {σ : Finset ι} (h : SpansFace Θ σ) {u : ι} (hu : u ∈ σ) :
    ∃ a ∈ Submodule.span k (Set.range Θ), ∀ v ∈ σ, a v = if v = u then 1 else 0 := by
  obtain ⟨N, hN⟩ := spansFace_iff.mp h
  refine ⟨∑ j, N ⟨u, hu⟩ j • Θ j,
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
    fun v hv => ?_⟩
  have h1 := congrFun (congrFun hN ⟨u, hu⟩) ⟨v, hv⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  rw [Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h1.trans (if_congr ?_ rfl rfl))
  · rfl
  · rw [Subtype.mk.injEq, eq_comm]

/-- Linear forms are zero in the reduction. -/
theorem reduction_linForm_eq_zero (K : PreAbstractSimplicialComplex ι) {Θ : Matrix (Fin D) ι k}
    {a : ι → k} (ha : a ∈ Submodule.span k (Set.range Θ)) :
    reduction K Θ (linForm ι k a) = 0 := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    classical
    obtain ⟨j, rfl⟩ := h
    refine reduction_eq_zero_iff.mpr ⟨0, Pi.single j 1, by simp, ?_⟩
    rw [zero_add, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
      fun h => absurd (Finset.mem_univ j) h, Pi.single_eq_same, one_mul, toMvPolynomial_eq_linForm]
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, map_smul, ha, smul_zero]

theorem reduction_monomial_eq_zero {K : PreAbstractSimplicialComplex ι} (Θ : Matrix (Fin D) ι k)
    {m : ι →₀ ℕ} (hm : m.support ∉ augFaces K) :
    reduction K Θ (monomial m 1) = 0 := by
  classical
  refine reduction_eq_zero_iff.mpr ⟨monomial m 1, 0, fun n hn => ?_, by simp⟩
  rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hn
  rwa [hn]

end LinForm

/-! ### Faces and exponents -/

section Count

variable {ι : Type*} (K : PreAbstractSimplicialComplex ι)

/-- The faces of `K` with `e` vertices, where the empty set is a face. -/
abbrev AugFacesOfCard (e : ℕ) : Type _ := {σ : Finset ι // σ ∈ augFaces K ∧ σ.card = e}

theorem natCard_augFacesOfCard (e : ℕ) : Nat.card (AugFacesOfCard K e) = K.augFaceCount e := by
  cases e with
  | zero =>
    rw [augFaceCount_zero, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun s t => Subtype.ext ((Finset.card_eq_zero.mp s.2.2).trans
      (Finset.card_eq_zero.mp t.2.2).symm)⟩, ⟨⟨∅, empty_mem_augFaces, Finset.card_empty⟩⟩⟩
  | succ e =>
    rw [augFaceCount_succ, faceCount_def, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    constructor
    · rintro ⟨h | h, hc⟩
      · rw [h, Finset.card_empty] at hc
        exact absurd hc.symm (Nat.succ_ne_zero e)
      · exact ⟨h, hc⟩
    · exact fun h => ⟨.inr h.1, h.2⟩

end Count

variable {ι k : Type*} [Fintype ι] [Field k] {D : ℕ} {K : PreAbstractSimplicialComplex ι}
  {Θ : Matrix (Fin D) ι k}

/-! ### The upper estimate -/

/-- **The squarefree monomials of the faces span the reduction.** -/
theorem gradedPiece_le_span_faceExponent {e : ℕ}
    (hΘ : ∀ σ ∈ K, σ.card < e → SpansFace Θ σ) :
    gradedPiece K Θ e ≤ Submodule.span k (Set.range fun σ : AugFacesOfCard K e =>
      reduction K Θ (monomial (faceExponent σ.1) 1)) := by
  classical
  set S := Submodule.span k (Set.range fun σ : AugFacesOfCard K e =>
    reduction K Θ (monomial (faceExponent σ.1) 1)) with hS
  have key : ∀ (n : ℕ) (m : ι →₀ ℕ), Fintype.card ι - m.support.card = n → m.degree = e →
      reduction K Θ (monomial m 1) ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m hn hm
      by_cases hK : m.support ∈ augFaces K
      swap
      · rw [reduction_monomial_eq_zero Θ hK]
        exact zero_mem _
      by_cases hc : m.support.card = m.degree
      · have h1 : m = faceExponent m.support :=
          (exists_two_le_or_eq_faceExponent m).resolve_left fun ⟨u, hu⟩ => by
            have hu' : u ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
            have := Finset.sum_lt_sum (s := m.support) (f := fun _ => 1) (g := m)
              (fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))
              ⟨u, hu', hu⟩
            rw [← Finset.card_eq_sum_ones, ← Finsupp.degree_apply, hc] at this
            exact this.false
        rw [h1]
        exact Submodule.subset_span ⟨⟨m.support, hK, hc.trans hm⟩, rfl⟩
      · obtain ⟨u, hu⟩ := exists_two_le_of_card_ne hc
        have hum : u ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
        obtain ⟨h, hmh, hsupp, -⟩ := exists_eq_add_single hu
        have hlt := lt_of_le_of_ne (card_support_le_degree m) hc
        obtain ⟨a, ha, ha'⟩ := (hΘ _ ((mem_augFaces_of_nonempty ⟨u, hum⟩).mp hK)
          (hlt.trans_eq hm)).exists_dual hum
        have h0 : reduction K Θ (linForm ι k a * monomial h 1) = 0 := by
          rw [map_mul, reduction_linForm_eq_zero K ha, zero_mul]
        rw [linForm_mul_monomial, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← hmh,
          ha' u hum, ite_eq_left rfl, one_smul, map_add, add_eq_zero_iff_eq_neg] at h0
        rw [h0, map_sum]
        refine neg_mem (Submodule.sum_mem _ fun v hv => ?_)
        rw [map_smul]
        by_cases hvm : v ∈ m.support
        · rw [ha' v hvm, ite_eq_right (Finset.ne_of_mem_erase hv), zero_smul]
          exact zero_mem _
        · refine Submodule.smul_mem _ _ (ih _ ?_ _ rfl ?_)
          · have h1 : (h + Finsupp.single v 1).support.card = m.support.card + 1 := by
              rw [support_add_single, hsupp, Finset.card_insert_of_notMem hvm]
            have h2 := Finset.card_le_univ (h + Finsupp.single v 1).support
            omega
          · rw [degree_add_single, ← hm]
            conv_rhs => rw [hmh]
            rw [degree_add_single]
  rintro _ ⟨p, hp, rfl⟩
  change reduction K Θ p ∈ S
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hdeg : m.degree = e :=
    by_contra fun h => mem_support_iff.mp hm (IsHomogeneous.coeff_eq_zero hp h)
  have : monomial m (p.coeff m) = p.coeff m • monomial m (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul]
  exact Submodule.smul_mem _ _ (key _ m rfl hdeg)

/-- **The upper estimate.** Let `A` be the face ring of the complex `K` modulo linear forms whose
restrictions to each face with fewer than `e` vertices span the linear forms on the face. The
dimension of the part of degree `e` of `A` is at most the number of faces with `e` vertices. -/
theorem finrank_gradedPiece_le_augFaceCount {e : ℕ}
    (hΘ : ∀ σ ∈ K, σ.card < e → SpansFace Θ σ) :
    finrank k (gradedPiece K Θ e) ≤ K.augFaceCount e := by
  classical
  have : Fintype (AugFacesOfCard K e) := Fintype.ofFinite _
  have := FiniteDimensional.span_of_finite k (Set.finite_range fun σ : AugFacesOfCard K e =>
    reduction K Θ (monomial (faceExponent σ.1) 1))
  refine (Submodule.finrank_mono (gradedPiece_le_span_faceExponent hΘ)).trans ?_
  rw [← natCard_augFacesOfCard, Nat.card_eq_fintype_card]
  exact finrank_range_le_card _

/-! ### The relations -/

/-- **Reduction of the relations to larger supports.** Let `V` be a space of linear forms, and let
`δ σ u` be a form in `V` that restricts to `x_u` on `σ`, for each face `σ` with at most `e` vertices
and `u ∈ σ`. Let `rep m` be a variable whose exponent in the monomial `x^m` is at least two if there
is one. Suppose that a space `W` of polynomials contains

* the monomials of degree `e + 1` whose support is not a face,
* the product `δ σ (rep m) · x^m / x_{rep m}` for each monomial `x^m` of degree `e + 1` whose
  support `σ` is a face and that is not squarefree,
* the products `a · x_σ` for the faces `σ` with `e` vertices and the forms `a` in `V` that vanish
  on `σ`.

Then `W` contains all products of the forms in `V` with the monomials of degree `e`. -/
theorem linForm_mul_monomial_mem [DecidableEq ι] {e : ℕ} {V : Submodule k (ι → k)}
    {W : Submodule k (MvPolynomial ι k)} {δ : Finset ι → ι → ι → k} {rep : (ι →₀ ℕ) → ι}
    (hδV : ∀ σ ∈ augFaces K, σ.card ≤ e → ∀ u ∈ σ, δ σ u ∈ V)
    (hδ : ∀ σ ∈ augFaces K, σ.card ≤ e → ∀ u ∈ σ, ∀ v ∈ σ, δ σ u v = if v = u then 1 else 0)
    (hrep : ∀ m : ι →₀ ℕ, (∃ u, 2 ≤ m u) → 2 ≤ m (rep m))
    (hW1 : ∀ m : ι →₀ ℕ, m.degree = e + 1 → m.support ∉ augFaces K → monomial m 1 ∈ W)
    (hW2 : ∀ m : ι →₀ ℕ, m.degree = e + 1 → m.support ∈ augFaces K → 2 ≤ m (rep m) →
      linForm ι k (δ m.support (rep m)) * monomial (m - Finsupp.single (rep m) 1) 1 ∈ W)
    (hW3 : ∀ σ ∈ augFaces K, σ.card = e → ∀ a ∈ V, (∀ v ∈ σ, a v = 0) →
      linForm ι k a * monomial (faceExponent σ) 1 ∈ W)
    {m : ι →₀ ℕ} (hm : m.degree = e) {a : ι → k} (ha : a ∈ V) :
    linForm ι k a * monomial m 1 ∈ W := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι - m.support.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing m a with
  | _ n ih =>
  by_cases hK : m.support ∈ augFaces K
  swap
  · rw [linForm_mul_monomial]
    refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (hW1 _ ?_ fun h => hK ?_)
    · rw [degree_add_single, hm]
    · exact augFaces_down _ h _ (by rw [support_add_single]; exact Finset.subset_insert _ _)
  set σ := m.support with hσ
  have hσe : σ.card ≤ e := (card_support_le_degree m).trans_eq hm
  -- Products with a form that vanishes on `σ` lead to monomials with a larger support.
  have ih' : ∀ h : ι →₀ ℕ, h.support = σ → h.degree + 1 = e → ∀ a ∈ V, ∀ b : ι → k,
      (∀ v ∈ σ, b v = 0) → linForm ι k a * (linForm ι k b * monomial h 1) ∈ W := by
    intro h hh hhe a ha b hb
    rw [linForm_mul_monomial, Finset.mul_sum]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [mul_smul_comm]
    by_cases hv : v ∈ σ
    · rw [hb v hv, zero_smul]
      exact zero_mem _
    · refine Submodule.smul_mem _ _ (ih _ ?_ ?_ ha rfl)
      · have h1 : (h + Finsupp.single v 1).support.card = σ.card + 1 := by
          rw [support_add_single, hh, Finset.card_insert_of_notMem hv]
        have h2 := Finset.card_le_univ (h + Finsupp.single v 1).support
        omega
      · rw [degree_add_single, hhe]
  -- The coordinate `x_u` is `δ σ u` up to a form that vanishes on `σ`.
  have hX : ∀ u ∈ σ, ∃ b : ι → k, (∀ v ∈ σ, b v = 0) ∧
      (X u : MvPolynomial ι k) = linForm ι k (δ σ u) - linForm ι k b := by
    intro u hu
    refine ⟨δ σ u - Pi.single u 1, fun v hv => ?_, ?_⟩
    · rw [Pi.sub_apply, hδ σ hK hσe u hu v hv, Pi.single_apply, sub_self]
    · rw [map_sub, linForm_single, sub_sub_cancel]
  -- The forms `δ σ u`.
  have hA : ∀ u ∈ σ, linForm ι k (δ σ u) * monomial m 1 ∈ W := by
    intro u hu
    set n := m + Finsupp.single u 1 with hn'
    have hnσ : n.support = σ := by rw [hn', support_add_single, Finset.insert_eq_of_mem hu]
    have hnd : n.degree = e + 1 := by rw [hn', degree_add_single, hm]
    have hnu : n u = m u + 1 := by rw [hn', Finsupp.add_apply, Finsupp.single_eq_same]
    have hmu : m u ≠ 0 := Finsupp.mem_support_iff.mp hu
    have hr := hrep n ⟨u, by omega⟩
    have hW := hW2 n hnd (hnσ ▸ hK) hr
    rw [hnσ] at hW
    by_cases hw : rep n = u
    · rwa [hw, hn', add_tsub_cancel_right] at hW
    set w := rep n
    have hmw : 2 ≤ m w := by
      rwa [hn', Finsupp.add_apply, Finsupp.single_eq_of_ne hw, add_zero] at hr
    have hwσ : w ∈ σ := Finsupp.mem_support_iff.mpr (by omega)
    obtain ⟨h, hmh, hhs, -⟩ := exists_eq_add_single hmw
    have hnw : n - Finsupp.single w 1 = h + Finsupp.single u 1 := by
      rw [hn', hmh, add_right_comm, add_tsub_cancel_right]
    have hhe : h.degree + 1 = e := by rw [← hm, hmh, degree_add_single]
    obtain ⟨b, hb, hb'⟩ := hX u hu
    obtain ⟨c, hc, hc'⟩ := hX w hwσ
    rw [hnw, ← X_mul_monomial, hb'] at hW
    rw [hmh, ← X_mul_monomial, hc']
    have h1 := ih' h hhs hhe _ (hδV σ hK hσe w hwσ) b hb
    have h2 := ih' h hhs hhe _ (hδV σ hK hσe u hu) c hc
    convert sub_mem (add_mem hW h1) h2 using 1
    ring
  -- The forms that vanish on `σ`.
  have hB : ∀ a ∈ V, (∀ v ∈ σ, a v = 0) → linForm ι k a * monomial m 1 ∈ W := by
    intro a ha ha0
    rcases exists_two_le_or_eq_faceExponent m with ⟨u, hu⟩ | h
    · have huσ : u ∈ σ := Finsupp.mem_support_iff.mpr (by omega)
      obtain ⟨h, hmh, hhs, -⟩ := exists_eq_add_single hu
      have hhe : h.degree + 1 = e := by rw [← hm, hmh, degree_add_single]
      obtain ⟨b, hb, hb'⟩ := hX u huσ
      rw [hmh, ← X_mul_monomial, hb']
      have h1 := ih' h hhs hhe _ (hδV σ hK hσe u huσ) a ha0
      have h2 := ih' h hhs hhe _ ha b hb
      convert sub_mem h1 h2 using 1
      ring
    · rw [h]
      refine hW3 _ hK ?_ a ha ha0
      rw [← hm]
      conv_rhs => rw [h, degree_faceExponent]
  have h1 : a = (a - ∑ u ∈ σ, a u • δ σ u) + ∑ u ∈ σ, a u • δ σ u := (sub_add_cancel _ _).symm
  have h2 : ∑ u ∈ σ, a u • δ σ u ∈ V :=
    Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (hδV σ hK hσe u hu)
  rw [h1, map_add, add_mul]
  refine add_mem (hB _ (sub_mem ha h2) fun v hv => ?_) ?_
  · rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single v, Pi.smul_apply,
      hδ σ hK hσe v hv v hv, ite_eq_left rfl, smul_eq_mul, mul_one, sub_self]
    · intro u hu huv
      rw [Pi.smul_apply, hδ σ hK hσe u hu v hv, ite_eq_right huv.symm, smul_zero]
    · exact fun h => absurd hv h
  · rw [map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun u hu => ?_
    rw [map_smul, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (hA u hu)

/-- The kernel of the reduction in degree `e + 1` consists of combinations of monomials of nonfaces
and of products of the forms with monomials of degree `e`. -/
theorem mem_of_reduction_eq_zero {e : ℕ} {W : Submodule k (MvPolynomial ι k)}
    (hW1 : ∀ m : ι →₀ ℕ, m.degree = e + 1 → m.support ∉ augFaces K → monomial m 1 ∈ W)
    (hW : ∀ m : ι →₀ ℕ, m.degree = e → ∀ j, linForm ι k (Θ j) * monomial m 1 ∈ W)
    {p : MvPolynomial ι k} (hp : p.IsHomogeneous (e + 1)) (h : reduction K Θ p = 0) : p ∈ W := by
  classical
  have hsum : ∀ (q : MvPolynomial ι k) (φ : MvPolynomial ι k →ₗ[k] MvPolynomial ι k),
      (∀ m ∈ q.support, φ (monomial m 1) ∈ W) → φ q ∈ W := by
    intro q φ hq
    rw [q.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have : monomial m (q.coeff m) = q.coeff m • monomial m (1 : k) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul]
    exact Submodule.smul_mem _ _ (hq m hm)
  obtain ⟨r, q, hr, hpr⟩ := reduction_eq_zero_iff.mp h
  rw [← homogeneousComponent_eq_self hp, hpr, map_add, map_sum]
  refine add_mem (hsum _ LinearMap.id fun m hm => ?_) (Submodule.sum_mem _ fun j _ => ?_)
  · have hd : m.degree = e + 1 := by
      by_contra h
      exact MvPolynomial.mem_support_iff.mp hm
        (IsHomogeneous.coeff_eq_zero (homogeneousComponent_isHomogeneous _ _) h)
    replace hm := MvPolynomial.mem_support_iff.mp hm
    change (homogeneousComponent (e + 1) r).coeff m ≠ 0 at hm
    rw [coeff_homogeneousComponent] at hm
    exact hW1 m hd (hr m (MvPolynomial.mem_support_iff.mpr fun h => hm (by rw [h, ite_self])))
  · rw [mul_comm, homogeneousComponent_succ_mul (Matrix.toMvPolynomial_isHomogeneous Θ j),
      toMvPolynomial_eq_linForm]
    refine hsum _ (LinearMap.mulLeft k (linForm ι k (Θ j))) fun m hm => hW m ?_ j
    by_contra h
    exact MvPolynomial.mem_support_iff.mp hm
      (IsHomogeneous.coeff_eq_zero (homogeneousComponent_isHomogeneous _ _) h)

/-! ### The lower estimate -/

omit [Fintype ι] in
/-- The combinations of `D` forms that vanish on a face with `e` vertices have dimension at most
`D - e`. -/
theorem finrank_vanishing_le [Finite ι] {e : ℕ} {σ : Finset ι} (hσ : SpansFace Θ σ)
    (hc : σ.card = e) :
    finrank k (Submodule.span k (Set.range Θ) ⊓
      LinearMap.ker (LinearMap.funLeft k k ((↑) : σ → ι)) : Submodule k (ι → k)) ≤ D - e := by
  classical
  have := Fintype.ofFinite ι
  set V := Submodule.span k (Set.range Θ) with hV
  set r := (LinearMap.funLeft k k ((↑) : σ → ι)).domRestrict V with hr
  have h1 : LinearMap.range r = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun k σ).span_eq, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    obtain ⟨a, ha, ha'⟩ := hσ.exists_dual u.2
    refine ⟨⟨a, ha⟩, funext fun v => ?_⟩
    rw [Pi.basisFun_apply, Pi.single_apply]
    exact (ha' v v.2).trans (if_congr Subtype.ext_iff.symm rfl rfl)
  have h2 := r.finrank_range_add_finrank_ker
  rw [h1, finrank_top, finrank_pi, Fintype.card_coe, hc] at h2
  have h3 : finrank k (LinearMap.ker r) =
      finrank k (V ⊓ LinearMap.ker (LinearMap.funLeft k k ((↑) : σ → ι)) : Submodule k _) := by
    rw [hr, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype]
  have h4 : finrank k V ≤ D := (finrank_range_le_card Θ).trans_eq (Fintype.card_fin D)
  omega

/-- **The lower estimate.** Let `A` be the face ring of the complex `K` modulo `D` linear forms
whose restrictions to each face with at most `e` vertices span the linear forms on the face, and
let `f̃_i` be the number of faces with `i` vertices. Then
`f̃_{e+1} ≤ dim A_{e+1} + (D - e) f̃_e`. -/
theorem augFaceCount_succ_le_finrank_gradedPiece {e : ℕ}
    (hΘ : ∀ σ ∈ K, σ.card ≤ e → SpansFace Θ σ) :
    K.augFaceCount (e + 1) ≤
      finrank k (gradedPiece K Θ (e + 1)) + (D - e) * K.augFaceCount e := by
  classical
  have hΘ' : ∀ σ ∈ augFaces K, σ.card ≤ e → SpansFace Θ σ := by
    rintro σ (rfl | hσ) hc
    · exact spansFace_iff.mpr ⟨0, Subsingleton.elim _ _⟩
    · exact hΘ σ hσ hc
  set V := Submodule.span k (Set.range Θ) with hV
  have hδ : ∀ (σ : Finset ι) (u : ι), ∃ a : ι → k, σ ∈ augFaces K → σ.card ≤ e → u ∈ σ →
      a ∈ V ∧ ∀ v ∈ σ, a v = if v = u then 1 else 0 := fun σ u => by
    by_cases h : σ ∈ augFaces K ∧ σ.card ≤ e ∧ u ∈ σ
    · obtain ⟨a, h1, h2⟩ := (hΘ' σ h.1 h.2.1).exists_dual h.2.2
      exact ⟨a, fun _ _ _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose δ hδ using hδ
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty (AugFacesOfCard K (e + 1)) := ⟨fun σ => by
      have := σ.2.2
      rw [Finset.eq_empty_of_isEmpty σ.1, Finset.card_empty] at this
      omega⟩
    rw [← natCard_augFacesOfCard, Nat.card_of_isEmpty]
    exact Nat.zero_le _
  have hrep : ∀ m : ι →₀ ℕ, ∃ u, (∃ u, 2 ≤ m u) → 2 ≤ m u := fun m => by
    by_cases h : ∃ u, 2 ≤ m u
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨Classical.arbitrary ι, fun h' => absurd h' h⟩
  choose rep hrep using hrep
  -- The exponents of degree `e + 1`, and those that are not squarefree monomials of faces.
  let M := {m : ι →₀ ℕ // m.degree = e + 1}
  have hM : finrank k (homogeneousSubmodule ι k (e + 1)) = Nat.card M :=
    TauCeti.finrank_homogeneousSubmodule ι k (e + 1)
  have hMfin : Finite M := by
    refine Set.Finite.to_subtype (s := {m : ι →₀ ℕ | m.degree = e + 1}) ?_
    refine (Finset.finite_toSet (Finset.univ.finsuppAntidiag (e + 1))).subset fun m hm => ?_
    rw [Finset.mem_coe, Finset.mem_finsuppAntidiag]
    exact ⟨(Finsupp.degree_eq_sum m).symm.trans hm, Finset.subset_univ _⟩
  let good : M → Prop := fun m => m.1.support ∈ augFaces K ∧ m.1.support.card = e + 1
  let B := {m : M // ¬ good m}
  have : Fintype M := Fintype.ofFinite _
  have : Fintype B := Fintype.ofFinite _
  have : Fintype (AugFacesOfCard K e) := Fintype.ofFinite _
  have hgood : K.augFaceCount (e + 1) ≤ Fintype.card {m : M // good m} := by
    rw [← natCard_augFacesOfCard, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun σ => ⟨⟨faceExponent σ.1,
      (degree_faceExponent _).trans σ.2.2⟩, by
        change (faceExponent σ.1).support ∈ augFaces K ∧ (faceExponent σ.1).support.card = e + 1
        rw [support_faceExponent]; exact σ.2⟩) fun σ τ h => ?_
    have h1 := congrArg (fun m : {m : M // good m} => m.1.1.support) h
    simp only [support_faceExponent] at h1
    exact Subtype.ext h1
  have hcard : Fintype.card {m : M // good m} + Fintype.card B = Nat.card M := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    exact Nat.add_sub_cancel' (Fintype.card_subtype_le _)
  -- The space of relations.
  let g : B → MvPolynomial ι k := fun m => if m.1.1.support ∈ augFaces K then
    linForm ι k (δ m.1.1.support (rep m.1.1)) * monomial (m.1.1 - Finsupp.single (rep m.1.1) 1) 1
    else monomial m.1.1 1
  let N : AugFacesOfCard K e → Submodule k (ι → k) := fun σ =>
    V ⊓ LinearMap.ker (LinearMap.funLeft k k ((↑) : σ.1 → ι))
  let Φ : ((σ : AugFacesOfCard K e) → N σ) →ₗ[k] MvPolynomial ι k :=
    ∑ σ, (LinearMap.mulRight k (monomial (faceExponent σ.1) 1)) ∘ₗ linForm ι k ∘ₗ
      (N σ).subtype ∘ₗ LinearMap.proj σ
  have hgfin := FiniteDimensional.span_of_finite k (Set.finite_range g)
  set W := Submodule.span k (Set.range g) ⊔ LinearMap.range Φ with hW
  have hWfin : finrank k W ≤ Fintype.card B + (D - e) * K.augFaceCount e := by
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (add_le_add (finrank_range_le_card g) ((LinearMap.finrank_range_le Φ).trans ?_))
    rw [finrank_pi_fintype, ← natCard_augFacesOfCard, Nat.card_eq_fintype_card, mul_comm,
      ← smul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun σ _ =>
      finrank_vanishing_le (hΘ' _ σ.2.1 σ.2.2.le) σ.2.2
  have hW1 : ∀ m : ι →₀ ℕ, m.degree = e + 1 → m.support ∉ augFaces K → monomial m 1 ∈ W := by
    intro m hm hK
    refine Submodule.mem_sup_left (Submodule.subset_span ⟨⟨⟨m, hm⟩, fun h => hK h.1⟩, ?_⟩)
    exact ite_eq_right hK
  have hW2 : ∀ m : ι →₀ ℕ, m.degree = e + 1 → m.support ∈ augFaces K → 2 ≤ m (rep m) →
      linForm ι k (δ m.support (rep m)) * monomial (m - Finsupp.single (rep m) 1) 1 ∈ W := by
    intro m hm hK h2
    refine Submodule.mem_sup_left (Submodule.subset_span ⟨⟨⟨m, hm⟩, fun h => ?_⟩, ?_⟩)
    · have hu : rep m ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
      have := Finset.sum_lt_sum (s := m.support) (f := fun _ => 1) (g := m)
        (fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)) ⟨_, hu, h2⟩
      rw [← Finset.card_eq_sum_ones, ← Finsupp.degree_apply, hm] at this
      exact this.ne h.2
    · exact ite_eq_left hK
  have hW3 : ∀ σ ∈ augFaces K, σ.card = e → ∀ a ∈ V, (∀ v ∈ σ, a v = 0) →
      linForm ι k a * monomial (faceExponent σ) 1 ∈ W := by
    intro σ hσ hc a ha ha0
    refine Submodule.mem_sup_right ⟨Pi.single ⟨σ, hσ, hc⟩ ⟨a, ha, funext fun v => ha0 v v.2⟩, ?_⟩
    rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨σ, hσ, hc⟩]
    · simp
    · intro τ _ hτ
      simp [Pi.single_eq_of_ne hτ]
    · exact fun h => absurd (Finset.mem_univ _) h
  -- The relations span the kernel.
  set P := homogeneousSubmodule ι k (e + 1) with hP
  have : FiniteDimensional k P := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  have : FiniteDimensional k W := Submodule.finiteDimensional_sup _ _
  set π := (reduction K Θ).toLinearMap.domRestrict P with hπ
  have hker : finrank k (LinearMap.ker π) ≤ finrank k W := by
    rw [← Submodule.finrank_map_subtype_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨p, hp, rfl⟩
    refine mem_of_reduction_eq_zero (Θ := Θ) hW1 (fun m hm j => ?_) p.2 hp
    exact linForm_mul_monomial_mem (V := V) (δ := δ) (rep := rep)
      (fun σ h1 h2 u hu => (hδ σ u h1 h2 hu).1) (fun σ h1 h2 u hu => (hδ σ u h1 h2 hu).2)
      hrep hW1 hW2 hW3 hm (Submodule.subset_span ⟨j, rfl⟩)
  have hrank := π.finrank_range_add_finrank_ker
  have hrange : LinearMap.range π = gradedPiece K Θ (e + 1) := LinearMap.range_domRestrict _ _
  rw [hrange, hM, ← hcard] at hrank
  omega

end TopComb.SubcomplexBounds
