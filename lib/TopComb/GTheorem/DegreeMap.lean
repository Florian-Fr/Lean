module

public import TopComb.GTheorem.DifferentialIdentity
public import TopComb.GTheorem.FacetPoint
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.LinearCombination

/-!
# The degree map of a complex in characteristic two

Let `g f`, for `f` in a finite type `φ`, be lists of `n` different elements of `ι`, the facets of a
pure complex. Let `Θ` be a matrix with `n` rows over a field `K` such that the minors of the facets
are not zero, and let `t` be a vector such that the coordinates of the points `x^f` with `Θ x^f = t`
on the facets are not zero. The degree map assigns to a polynomial `p` in the variables `x_v`,
`v ∈ ι`, the sum

`∑ f, p(x^f) / (det Θ_f ∏_{v ∈ f} x^f_v)`.

This is the formula for the volume polynomials of C. W. Lee, *P.L.-spheres, convex polytopes, and
stress*, Discrete Comput. Geom. 15 (1996), 389–421, and for the integration in the equivariant
cohomology of toric varieties of M. Brion; it is used in this context by K. Karu, E. Xiao, *On the
anisotropy theorem of Papadakis and Petrotou*, arXiv:2204.07758.

* `TopComb.GTheorem.degreeMap`: the degree map.
* `TopComb.GTheorem.degreeMap_mul_linearForm`: multiplication by the linear form
  `∑ v, (∑ i, λ_i Θ_{i,v}) x_v` changes the value by the factor `∑ i, λ_i t_i`.
* `TopComb.GTheorem.degreeMap_monomial_of_degree_lt`: if `K` has characteristic two and every set of
  `n - 1` elements lies in none or two of the facets, the degree map vanishes on the polynomials of
  degree less than `n`.
* `TopComb.GTheorem.iterateD_degreeMap`: **the differential identity.** For exponents `m`, `N` and
  vertices `w_0, …, w_{n-1}` with `x^m x_{w_0} ⋯ x_{w_{n-1}} = (x^N) ^ 2`, the partial derivative of
  `deg(p ^ 2 x^m)` with respect to the entries `Θ_{j, w_j}` is `deg(p x^N) ^ 2`.
-/

@[expose] public section

open MvPolynomial

namespace TopComb.GTheorem

variable {ι K φ : Type*} [DecidableEq ι] [Field K] {n : ℕ} [Fintype φ]

/-- The factor of the facet `g` in the degree map. -/
noncomputable def facetWeight (Θ : Matrix (Fin n) ι K) (t : Fin n → K) (g : Fin n → ι) : K :=
  (facetMatrix Θ g).det⁻¹ * (∏ a, facetPoint Θ t g (g a))⁻¹

/-- **The degree map**: `p ↦ ∑ f, p(x^f) / (det Θ_f ∏_{v ∈ f} x^f_v)`, where `x^f` is the vector
with support in the facet `g f` and `Θ x^f = t`. -/
noncomputable def degreeMap (Θ : Matrix (Fin n) ι K) (t : Fin n → K) (g : φ → Fin n → ι) :
    MvPolynomial ι K →ₗ[K] K :=
  ∑ f, facetWeight Θ t (g f) • (aeval (R := K) (facetPoint Θ t (g f))).toLinearMap

variable {Θ : Matrix (Fin n) ι K} {t : Fin n → K} {g : φ → Fin n → ι}

theorem degreeMap_apply (p : MvPolynomial ι K) :
    degreeMap Θ t g p = ∑ f, facetWeight Θ t (g f) * eval (facetPoint Θ t (g f)) p := by
  rw [degreeMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul, ← coe_aeval_eq_eval]
  rfl

omit [DecidableEq ι] in
theorem eval_monomial_eq_zero {m : ι →₀ ℕ} {x : ι → K} {v : ι} (hv : v ∈ m.support) (hx : x v = 0)
    (c : K) : eval x (monomial m c) = 0 := by
  rw [eval_monomial, Finsupp.prod, Finset.prod_eq_zero hv, mul_zero]
  rw [hx, zero_pow (Finsupp.mem_support_iff.mp hv)]

omit [DecidableEq ι] in
theorem eval_monomial_toMultiset (m : ι →₀ ℕ) (x : ι → K) (c : K) :
    eval x (monomial m c) = c * (m.toMultiset.map x).prod := by
  rw [eval_monomial, Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index]
  · exact fun _ => pow_zero _
  · exact fun _ _ _ => pow_add _ _ _

section Fintype

variable [Fintype ι]

variable (Θ) in
/-- The linear form `∑ v, (∑ i, λ_i Θ_{i,v}) x_v`. -/
noncomputable def linearForm (c : Fin n → K) : MvPolynomial ι K :=
  ∑ v, C (∑ i, c i * Θ i v) * X v

omit [DecidableEq ι] in
theorem eval_linearForm {x : ι → K} (hx : ∀ i, ∑ v, Θ i v * x v = t i) (c : Fin n → K) :
    eval x (linearForm Θ c) = ∑ i, c i * t i := by
  simp only [linearForm, map_sum, map_mul, eval_C, eval_X, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hx i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => mul_assoc _ _ _

/-- **The linear forms act by scalars.** -/
theorem degreeMap_mul_linearForm (hg : ∀ f, Function.Injective (g f))
    (hΘ : ∀ f, (facetMatrix Θ (g f)).det ≠ 0) (c : Fin n → K) (p : MvPolynomial ι K) :
    degreeMap Θ t g (p * linearForm Θ c) = (∑ i, c i * t i) * degreeMap Θ t g p := by
  rw [degreeMap_apply, degreeMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, eval_linearForm fun i => sum_mul_facetPoint (hg f) (hΘ f) i]
  ring

omit [DecidableEq ι] in
theorem monomial_mul_linearForm (m : ι →₀ ℕ) (c : Fin n → K) :
    monomial m 1 * linearForm Θ c =
      ∑ v, (∑ i, c i * Θ i v) • monomial (m + Finsupp.single v 1) (1 : K) := by
  rw [linearForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [smul_eq_C_mul, monomial_add_single, pow_one]
  ring

/-! ### Vanishing in low degrees -/

variable [CharP K 2]

omit [Fintype ι] in
/-- The faces with `n - 1` elements. -/
theorem degreeMap_monomial_ridge (hg : ∀ f, Function.Injective (g f))
    (hΘ : ∀ f, (facetMatrix Θ (g f)).det ≠ 0) (ht : ∀ f a, facetPoint Θ t (g f) (g f a) ≠ 0)
    (hr : ∀ σ : Finset ι, σ.card + 1 = n → (∃ f, σ ⊆ Finset.univ.image (g f)) →
      (Finset.univ.filter fun f => σ ⊆ Finset.univ.image (g f)).card = 2)
    {m : ι →₀ ℕ} (hm : ∀ v, m v ≤ 1) (hd : m.support.card + 1 = n) :
    degreeMap Θ t g (monomial m 1) = 0 := by
  classical
  have h0 : ∀ f, ¬ m.support ⊆ Finset.univ.image (g f) →
      facetWeight Θ t (g f) * eval (facetPoint Θ t (g f)) (monomial m 1) = 0 := by
    intro f hf
    obtain ⟨v, hv, hvf⟩ := Finset.not_subset.mp hf
    rw [eval_monomial_eq_zero hv (facetPoint_of_notMem fun a ha =>
      hvf (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)), mul_zero]
  rw [degreeMap_apply, ← Finset.sum_filter_of_ne (p := fun f => m.support ⊆ Finset.univ.image (g f))
    fun f _ h => by_contra fun h' => h (h0 f h')]
  by_cases hex : ∃ f, m.support ⊆ Finset.univ.image (g f)
  swap
  · push Not at hex
    rw [Finset.filter_false_of_mem fun f _ => hex f, Finset.sum_empty]
  obtain ⟨f, f', hff, hS⟩ := Finset.card_eq_two.mp (hr _ hd hex)
  rw [hS, Finset.sum_pair hff]
  -- The value on a facet that contains the face.
  have key : ∀ f, m.support ⊆ Finset.univ.image (g f) → ∃ u ∉ m.support,
      Finset.univ.image (g f) = insert u m.support ∧
      facetWeight Θ t (g f) * eval (facetPoint Θ t (g f)) (monomial m 1) =
        ((facetMatrix Θ (g f)).det * facetPoint Θ t (g f) u)⁻¹ := by
    intro f hf
    have hc : (Finset.univ.image (g f)).card = m.support.card + 1 := by
      rw [Finset.card_image_of_injective _ (hg f), Finset.card_univ, Fintype.card_fin, hd]
    obtain ⟨u, hu0⟩ := Finset.card_eq_one.mp (show
      (Finset.univ.image (g f) \ m.support).card = 1 by
        rw [Finset.card_sdiff_of_subset hf, hc, Nat.add_sub_cancel_left])
    have hu : u ∉ m.support := (Finset.mem_sdiff.mp (hu0 ▸ Finset.mem_singleton_self u)).2
    have hu' : insert u m.support = Finset.univ.image (g f) := by
      rw [Finset.insert_eq, ← hu0, Finset.sdiff_union_of_subset hf]
    refine ⟨u, hu, hu'.symm, ?_⟩
    have h1 : ∏ a, facetPoint Θ t (g f) (g f a) =
        facetPoint Θ t (g f) u * ∏ v ∈ m.support, facetPoint Θ t (g f) v := by
      rw [← Finset.prod_image (s := Finset.univ) (g := g f) (f := facetPoint Θ t (g f))
        fun a _ b _ h => hg f h, ← hu', Finset.prod_insert hu]
    have h2 : eval (facetPoint Θ t (g f)) (monomial m 1) =
        ∏ v ∈ m.support, facetPoint Θ t (g f) v := by
      rw [eval_monomial, one_mul]
      refine Finset.prod_congr rfl fun v hv => ?_
      have := hm v
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      rw [show m v = 1 by omega]
      exact pow_one _
    have h3 : ∏ v ∈ m.support, facetPoint Θ t (g f) v ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (hf hv)
      exact ht f a
    rw [facetWeight, h1, h2, mul_inv, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ h3, mul_one]
  have hf := (Finset.mem_filter.mp (hS.symm ▸ Finset.mem_insert_self f {f'})).2
  have hf' := (Finset.mem_filter.mp
    (hS.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f'))).2
  obtain ⟨u, hu, h1, h2⟩ := key f hf
  obtain ⟨u', hu', h1', h2'⟩ := key f' hf'
  rw [h2, h2', det_mul_facetPoint (hg f) (hg f') (hΘ f) (hΘ f') hu hu' h1 h1']
  exact CharTwo.add_self_eq_zero _

omit [CharP K 2] in
/-- For a set of vertices of a facet and a further vertex `u` of the facet there is a linear
combination of the linear forms that is `x_u` on the facet, and its value at `t` is not zero. -/
theorem facetPoint_mul_degreeMap (hg : ∀ f, Function.Injective (g f))
    (hΘ : ∀ f, (facetMatrix Θ (g f)).det ≠ 0) (f : φ) (u : ι) (m : ι →₀ ℕ) :
    facetPoint Θ t (g f) u * degreeMap Θ t g (monomial m 1) =
      ∑ v, (∑ i, facetInv Θ (g f) u i * Θ i v) *
        degreeMap Θ t g (monomial (m + Finsupp.single v 1) 1) := by
  have h := degreeMap_mul_linearForm (t := t) hg hΘ (facetInv Θ (g f) u) (monomial m 1)
  rw [monomial_mul_linearForm, map_sum] at h
  rw [facetPoint, ← h]
  exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]

omit [Fintype ι] [CharP K 2] in
theorem degreeMap_monomial_eq_zero_of_not_subset {m : ι →₀ ℕ}
    (h : ∀ f, ¬ m.support ⊆ Finset.univ.image (g f)) (c : K) :
    degreeMap Θ t g (monomial m c) = 0 := by
  rw [degreeMap_apply]
  refine Finset.sum_eq_zero fun f _ => ?_
  obtain ⟨v, hv, hvf⟩ := Finset.not_subset.mp (h f)
  rw [eval_monomial_eq_zero hv (facetPoint_of_notMem fun a ha =>
    hvf (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)), mul_zero]

/-- The faces with fewer than `n` elements. -/
theorem degreeMap_monomial_squarefree (hg : ∀ f, Function.Injective (g f))
    (hΘ : ∀ f, (facetMatrix Θ (g f)).det ≠ 0) (ht : ∀ f a, facetPoint Θ t (g f) (g f a) ≠ 0)
    (hr : ∀ σ : Finset ι, σ.card + 1 = n → (∃ f, σ ⊆ Finset.univ.image (g f)) →
      (Finset.univ.filter fun f => σ ⊆ Finset.univ.image (g f)).card = 2)
    (e : ℕ) {m : ι →₀ ℕ} (hm : ∀ v, m v ≤ 1) (hd : m.support.card + e + 1 = n) :
    degreeMap Θ t g (monomial m 1) = 0 := by
  classical
  induction e generalizing m with
  | zero => exact degreeMap_monomial_ridge hg hΘ ht hr hm hd
  | succ e ih =>
    by_cases hex : ∃ f, m.support ⊆ Finset.univ.image (g f)
    swap
    · push Not at hex
      exact degreeMap_monomial_eq_zero_of_not_subset hex 1
    obtain ⟨f, hf⟩ := hex
    obtain ⟨u, hu, hum⟩ := Finset.exists_of_ssubset (hf.ssubset_of_ne fun h => by
      have := congrArg Finset.card h
      rw [Finset.card_image_of_injective _ (hg f), Finset.card_univ, Fintype.card_fin] at this
      omega)
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hu
    refine (mul_eq_zero.mp ((facetPoint_mul_degreeMap hg hΘ f (g f a) m).trans
      (Finset.sum_eq_zero fun v _ => ?_))).resolve_left (ht f a)
    by_cases hv : v ∈ m.support
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (hf hv)
      rw [sum_facetInv_mul (hg f) (hΘ f), ite_eq_right fun h : a = b => hum (h ▸ hv), zero_mul]
    · rw [ih, mul_zero]
      · intro v'
        rw [Finsupp.add_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h
          rw [Finsupp.notMem_support_iff.mp hv]
        · exact hm v'
      · rw [Finsupp.support_add_single hv one_ne_zero, Finset.card_cons]
        omega

/-- **The degree map vanishes in degrees less than `n`.** -/
theorem degreeMap_monomial_of_degree_lt (hg : ∀ f, Function.Injective (g f))
    (hΘ : ∀ f, (facetMatrix Θ (g f)).det ≠ 0) (ht : ∀ f a, facetPoint Θ t (g f) (g f a) ≠ 0)
    (hr : ∀ σ : Finset ι, σ.card + 1 = n → (∃ f, σ ⊆ Finset.univ.image (g f)) →
      (Finset.univ.filter fun f => σ ⊆ Finset.univ.image (g f)).card = 2)
    (m : ι →₀ ℕ) (hd : m.degree < n) (c : K) : degreeMap Θ t g (monomial m c) = 0 := by
  classical
  have h1 : (monomial m c : MvPolynomial ι K) = c • monomial m 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul]
  suffices h : degreeMap Θ t g (monomial m 1) = 0 by rw [h, smul_zero]
  clear h1 c
  -- Induction on the degree and on the number of vertices outside the support.
  induction hN : m.degree using Nat.strong_induction_on generalizing m with
  | _ N ih1 =>
  induction hM : Fintype.card ι - m.support.card using Nat.strong_induction_on generalizing m with
  | _ M ih2 =>
  by_cases hsq : ∀ v, m v ≤ 1
  · have h2 : m.support.card = m.degree := by
      rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun v hv => ?_
      have := hsq v
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      omega
    exact degreeMap_monomial_squarefree hg hΘ ht hr (n - 1 - m.support.card) hsq (by omega)
  push Not at hsq
  obtain ⟨u, hu⟩ := hsq
  have hus : u ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
  by_cases hex : ∃ f, m.support ⊆ Finset.univ.image (g f)
  swap
  · push Not at hex
    exact degreeMap_monomial_eq_zero_of_not_subset hex 1
  obtain ⟨f, hf⟩ := hex
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (hf hus)
  set m' := m - Finsupp.single u 1 with hm'
  have hmm : m' + Finsupp.single u 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hdeg : m'.degree + 1 = m.degree := by
    conv_rhs => rw [← hmm, map_add, Finsupp.degree_single]
  have hsupp : m'.support = m.support := by
    ext v
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hm', Finsupp.tsub_apply,
      Finsupp.single_apply]
    split_ifs with h
    · subst h
      omega
    · rw [Nat.sub_zero]
  have h2 := facetPoint_mul_degreeMap (t := t) hg hΘ f u m'
  rw [ih1 m'.degree (by omega) m' (by omega) rfl, mul_zero, Finset.sum_eq_single u] at h2
  · subst ha
    rw [sum_facetInv_mul (hg f) (hΘ f), ite_eq_left rfl, one_mul, hmm] at h2
    exact h2.symm
  · intro v _ hv
    by_cases hvm : v ∈ m.support
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (hf hvm)
      subst ha
      rw [sum_facetInv_mul (hg f) (hΘ f), ite_eq_right fun h : a = b => hv (h ▸ rfl), zero_mul]
    · have hvm' : v ∉ m'.support := by rwa [hsupp]
      have hs' : (m' + Finsupp.single v 1).support.card = m.support.card + 1 := by
        rw [Finsupp.support_add_single hvm' one_ne_zero, Finset.card_cons, hsupp]
      have hle : (m' + Finsupp.single v 1).support.card ≤ Fintype.card ι := Finset.card_le_univ _
      have hd' : (m' + Finsupp.single v 1).degree = m.degree := by
        rw [map_add, Finsupp.degree_single, hdeg]
      rw [ih2 _ (by omega) (m' + Finsupp.single v 1) (by omega) (hd'.trans hN) rfl, mul_zero]
  · exact fun h => absurd (Finset.mem_univ u) h

end Fintype

/-! ### The differential identity -/

variable [CharP K 2]

/-- The derivative of the term of one facet. -/
theorem iterateD_facetTerm {g : Fin n → ι} (hg : Function.Injective g)
    (hΘ : (facetMatrix Θ g).det ≠ 0) (ht : ∀ a, facetPoint Θ t g (g a) ≠ 0)
    {D : Fin n → Derivation ℤ K K} {w : Fin n → ι}
    (hD : ∀ j i v, D j (Θ i v) = if i = j ∧ v = w j then 1 else 0) (hDt : ∀ j i, D j (t i) = 0)
    {M N : Multiset ι} (hM : Finset.univ.val.map w + M = N + N) :
    iterateD n (fun j => D j) (facetWeight Θ t g * (M.map (facetPoint Θ t g)).prod) =
      (facetWeight Θ t g * (N.map (facetPoint Θ t g)).prod) ^ 2 := by
  set P := ∏ a, facetPoint Θ t g (g a) with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => ht a
  have h1 : facetWeight Θ t g * (M.map (facetPoint Θ t g)).prod = P⁻¹ ^ 2 *
      ((facetMatrix Θ g).det⁻¹ *
        ((Finset.univ.val.map g + M).map (facetPoint Θ t g)).prod) := by
    have h2 : ((Finset.univ.val.map g).map (facetPoint Θ t g)).prod = P := by
      rw [Multiset.map_map]
      rfl
    rw [Multiset.map_add, Multiset.prod_add, h2, facetWeight, ← hP]
    field_simp
  have hsq : ∀ (j : Fin n) (y : K), D j (P⁻¹ ^ 2 * y) = P⁻¹ ^ 2 * D j y := fun j y => by
    have h : (2 : K) = 0 := CharTwo.two_eq_zero
    rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, h,
      zero_smul, smul_zero, add_zero, smul_eq_mul]
  rw [h1, iterateD_mul hsq, iterateD_prod_add (n := n) (g := g) (N := N)
    (fun j v => derivation_facetPoint hg hΘ (hD j) (hDt j) v)
    (fun j v i => derivation_facetInv hg hΘ (hD j) v i)
    (fun j => derivation_facetDet_inv hg (hD j)) (by rw [← hM]; abel)]
  have h3 : (Matrix.of fun a i => facetInv Θ g (g a) i) = (facetMatrix Θ g)⁻¹ := by
    ext a i
    exact facetInv_apply hg a i
  rw [h3, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, facetWeight, ← hP]
  ring

/-- **The differential identity** of S. Papadakis and V. Petrotou (arXiv:2012.09815) and K. Karu and
E. Xiao (arXiv:2204.07758). Let `K` be a field of characteristic two with derivations `D j` such
that `D j` is the derivative with respect to the entry `Θ_{j, w_j}`. If
`x^m x_{w_0} ⋯ x_{w_{n-1}} = (x^N) ^ 2`, then `D (n - 1) ⋯ D 0` maps `deg(p ^ 2 x^m)` to
`deg(p x^N) ^ 2`, for every polynomial `p`. -/
theorem iterateD_degreeMap (hg : ∀ f, Function.Injective (g f))
    (hΘ : ∀ f, (facetMatrix Θ (g f)).det ≠ 0) (ht : ∀ f a, facetPoint Θ t (g f) (g f a) ≠ 0)
    {D : Fin n → Derivation ℤ K K} {w : Fin n → ι}
    (hD : ∀ j i v, D j (Θ i v) = if i = j ∧ v = w j then 1 else 0) (hDt : ∀ j i, D j (t i) = 0)
    {m N : ι →₀ ℕ} (hm : Finset.univ.val.map w + m.toMultiset = N.toMultiset + N.toMultiset)
    (p : MvPolynomial ι K) :
    iterateD n (fun j => D j) (degreeMap Θ t g (p ^ 2 * monomial m 1)) =
      degreeMap Θ t g (p * monomial N 1) ^ 2 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h2' : (2 : MvPolynomial ι K) = 0 := by
    rw [show (2 : MvPolynomial ι K) = C 2 from (map_ofNat C 2).symm, h2, C_0]
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have h3 : (p + q) ^ 2 * monomial m 1 = p ^ 2 * monomial m 1 + q ^ 2 * monomial m (1 : K) := by
      linear_combination (p * q * monomial m 1) * h2'
    rw [h3, map_add, iterateD_add fun j x y => map_add (D j) x y, hp, hq, add_mul, map_add]
    linear_combination (-(degreeMap Θ t g (p * monomial N 1) *
      degreeMap Θ t g (q * monomial N 1))) * h2
  | monomial e c =>
    have hc : ∀ (j : Fin n) (y : K), D j (c ^ 2 * y) = c ^ 2 * D j y := fun j y => by
      rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat,
        h2, zero_smul, smul_zero, add_zero, smul_eq_mul]
    rw [degreeMap_apply, degreeMap_apply,
      iterateD_sum (fun j => map_zero _) fun j x y => map_add _ x y]
    have h3 : ∀ s : Finset φ, ∀ y : φ → K, (∑ f ∈ s, y f) ^ 2 = ∑ f ∈ s, y f ^ 2 := fun s y => by
      classical
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow two_ne_zero]
      | insert f s hf ih =>
        rw [Finset.sum_insert hf, Finset.sum_insert hf, ← ih]
        linear_combination (y f * ∑ f ∈ s, y f) * h2
    rw [h3]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h4 : (monomial e c ^ 2 * monomial m 1 : MvPolynomial ι K) =
        monomial (e + e + m) (c ^ 2) := by
      rw [_root_.sq, monomial_mul_monomial, monomial_mul_monomial, mul_one, _root_.sq]
    have h5 : (monomial e c * monomial N 1 : MvPolynomial ι K) = monomial (e + N) c := by
      rw [monomial_mul_monomial, mul_one]
    rw [h4, h5, eval_monomial_toMultiset, eval_monomial_toMultiset, mul_left_comm, iterateD_mul hc,
      iterateD_facetTerm (hg f) (hΘ f) (ht f) hD hDt (N := (e + N).toMultiset)]
    · ring
    · rw [map_add, map_add, map_add, add_left_comm, hm]
      abel

end TopComb.GTheorem
