module

public import TopComb.Index.Products.Ideal
public import TopComb.Index.Spaces
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section

/-!
# Borsuk–Ulam theorems for `(ℤ/2)^k` acting on Stiefel manifolds

Let generator `i` of `(ℤ/2)^k` act on the Stiefel manifold `V_k(ℝ^n)` (`Z2.Stiefel k n`) by
negating the `i`-th vector of a frame (`Z2.Stiefel.negAt`). The Stiefel manifold is the subset of
`(S^{n-1})^k` cut out by the `k(k-1)/2` equations `⟨vᵢ, vⱼ⟩ = 0`, `i < j`, and `⟨vᵢ, vⱼ⟩` changes
sign under the generators `i` and `j` only. An equivariant map on `V_k(ℝ^n)` without zeros
therefore gives an equivariant map without zeros on `(S^{n-1})^k` with `k(k-1)/2` additional
coordinates, and the Fadell–Husseini criterion for products of spheres
(`Products.exists_zero_of_not_mem_span`) applies. This is the argument of the proof of
Theorem 3.3 of arXiv:1902.00935 (Y. H. Chan, S. Chen, F. Frick, J. T. Hull, *Borsuk-Ulam theorems
for products of spheres and Stiefel manifolds revisited*), with the parity condition in its ideal
form. The equivariant extension from `V_k(ℝ^n)` to `(S^{n-1})^k` is obtained from the Tietze
extension theorem by averaging over `(ℤ/2)^k`; the paper gives an explicit formula through the
Gram–Schmidt process.

The generators and the summands of the targets are numbered from `0` in Lean.

* `Products.exists_zero_stiefel_of_not_mem_span`: if `(∏ⱼ ∑_{i ∈ χ j} uᵢ) · ∏_{i<j} (uᵢ + uⱼ)` is
  not in `⟨u₀ⁿ, …, u_{k-1}ⁿ⟩ ⊆ 𝔽₂[u₀, …, u_{k-1}]`, every equivariant map `V_k(ℝ^n) → ⨁ⱼ V_{χ j}`
  has a zero (Theorem 3.3 of arXiv:1902.00935, with the hypothesis in ideal form).
* `Products.pairProd_not_mem_span`: `∏_{i<j} (uᵢ + uⱼ) ∉ ⟨u₀, u₁², …, u_{k-1}^k⟩`, since its
  coefficient at `u₁ u₂² ⋯ u_{k-1}^{k-1}` is one, as for the Vandermonde determinant (Lemma 3.2 of
  arXiv:1902.00935, in ideal form).
* `Products.exists_zero_stiefel`: every equivariant map `V_k(ℝ^n) → ℝ^{n-1} ⊕ ℝ^{n-2} ⊕ ⋯ ⊕
  ℝ^{n-k}`, generator `j` acting by `-1` on the summand `ℝ^{n-(j+1)}` only, has a zero
  (Theorem 1.1 of arXiv:1902.00935).
* `Products.exists_zero_stiefel_le`: the same with `c j ≤ n - (j+1)` coordinates in summand `j`.
* `Products.exists_zero_stiefel_fadellHusseini`: every equivariant map
  `V_k(ℝ^n) → (V_{ε₀} ⊕ ⋯ ⊕ V_{ε_{k-1}})^{⊕(n-k)}` has a zero (the theorem of E. Fadell and
  S. Husseini, *An ideal-valued cohomological index theory with applications to Borsuk–Ulam and
  Bourgin–Yang theorems*, Ergodic Theory Dynam. Systems 8* (1988), quoted as Theorem 3.1 of
  arXiv:1902.00935).
-/

noncomputable section

open MvPolynomial Finset

namespace TopComb

namespace Z2.Stiefel

variable {k n : ℕ}

theorem ext {f g : Stiefel k n} (h : f.vec = g.vec) : f = g := Subtype.ext h

/-- The frame `(ε₀ v₀, …, ε_{k-1} v_{k-1})` with `εᵢ = -1` for `i ∈ T` and `εᵢ = 1` otherwise:
the action of the element `T` of `(ℤ/2)^k`. -/
def flip (T : Finset (Fin k)) (f : Stiefel k n) : Stiefel k n :=
  (⟨fun i => if i ∈ T then -f.vec i else f.vec i, by
    rw [orthonormal_iff_ite]
    intro i j
    have h := orthonormal_iff_ite.mp f.orthonormal i j
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
    · simpa [hi, hj, WithLp.toLp_neg] using h
    · have hij : i ≠ j := fun e => hj (e ▸ hi)
      simp only [hij, ↓reduceIte] at h
      simp [hi, hj, WithLp.toLp_neg, h, hij]
    · have hij : i ≠ j := fun e => hi (e ▸ hj)
      simp only [hij, ↓reduceIte] at h
      simp [hi, hj, WithLp.toLp_neg, h, hij]
    · simpa [hi, hj] using h⟩ : TauCeti.finiteOrthonormalFrame ℝ k n)

theorem vec_flip (T : Finset (Fin k)) (f : Stiefel k n) :
    (f.flip T).vec = fun i => if i ∈ T then -f.vec i else f.vec i := rfl

/-- The frame with its `i`-th vector negated: the action of the `i`-th generator of `(ℤ/2)^k` on
`V_k(ℝ^n)`. -/
def negAt (i : Fin k) (f : Stiefel k n) : Stiefel k n := f.flip {i}

theorem vec_negAt (i : Fin k) (f : Stiefel k n) :
    (f.negAt i).vec = Function.update f.vec i (-f.vec i) := by
  funext l
  by_cases h : l = i
  · subst h
    simp [negAt, vec_flip]
  · simp [negAt, vec_flip, h]

theorem flip_empty (f : Stiefel k n) : f.flip ∅ = f := ext (by simp [vec_flip])

theorem flip_insert {a : Fin k} {T : Finset (Fin k)} (ha : a ∉ T) (f : Stiefel k n) :
    f.flip (insert a T) = (f.flip T).negAt a := by
  refine ext (funext fun l => ?_)
  rw [vec_negAt]
  by_cases h : l = a
  · subst h
    simp [vec_flip, ha]
  · simp [vec_flip, h]

/-- A map equivariant for the generators is equivariant for every element of `(ℤ/2)^k`. -/
theorem apply_flip {ι : Type*} {F : Stiefel k n → ι → ℝ} (σ : ι → Fin k → ℝ)
    (heq : ∀ f i j, F (f.negAt i) j = σ j i * F f j) (T : Finset (Fin k)) (f : Stiefel k n)
    (j : ι) : F (f.flip T) j = (∏ l ∈ T, σ j l) * F f j := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [flip_empty]
  | insert a T ha ih => rw [flip_insert ha, heq, ih, prod_insert ha, mul_assoc]

/-- A frame of `ℝ^{m+1}` as a point of `(S^m)^k`. -/
def toSpheres {m : ℕ} (f : Stiefel k (m + 1)) : Fin k → Examples.Sphere m := fun i =>
  ⟨WithLp.toLp 2 (f.vec i), by simpa [mem_sphere_zero_iff_norm] using f.orthonormal.1 i⟩

theorem continuous_toSpheres (k m : ℕ) : Continuous (toSpheres (k := k) (m := m)) :=
  continuous_pi fun i => ((PiLp.continuous_toLp 2 _).comp
    ((continuous_apply i).comp (continuous_vec _ _))).subtype_mk _

theorem isClosedEmbedding_toSpheres (k m : ℕ) :
    Topology.IsClosedEmbedding (toSpheres (k := k) (m := m)) := by
  have : CompactSpace (Stiefel k (m + 1)) :=
    inferInstanceAs (CompactSpace (TauCeti.finiteOrthonormalFrame ℝ k (m + 1)))
  refine (continuous_toSpheres k m).isClosedEmbedding fun f g h => ext (funext fun i => ?_)
  have := congrArg (fun x : Fin k → Examples.Sphere m => (x i : EuclideanSpace ℝ (Fin (m + 1)))) h
  simpa [toSpheres] using congrArg WithLp.ofLp this

end Z2.Stiefel

namespace Products

/-- `∏_{i<j} (uᵢ + uⱼ)` in `𝔽₂[u₀, …, u_{k-1}]`: the Euler class of `⨁_{i<j} V_{\{i, j\}}`, the
representation of the equations `⟨vᵢ, vⱼ⟩ = 0` that cut `V_k(ℝ^n)` out of `(S^{n-1})^k`. -/
def pairProd (k : ℕ) : MvPolynomial (Fin k) (ZMod 2) :=
  ∏ i : Fin k, ∏ j ∈ Ioi i, (MvPolynomial.X i + MvPolynomial.X j)

/-- Over `𝔽₂`, `∏_{i<j} (uᵢ + uⱼ)` is the Vandermonde determinant `det (u_i^j)`. -/
theorem pairProd_eq_det (k : ℕ) :
    pairProd k =
      (Matrix.vandermonde (MvPolynomial.X : Fin k → MvPolynomial (Fin k) (ZMod 2))).det := by
  rw [Matrix.det_vandermonde, pairProd]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [CharTwo.sub_eq_add, add_comm]

/-- The coefficient of `u₀⁰ u₁¹ ⋯ u_{k-1}^{k-1}` in `∏_{i<j} (uᵢ + uⱼ)` is one: in the expansion
of the Vandermonde determinant only the identity permutation contributes this monomial. -/
theorem coeff_pairProd (k : ℕ) :
    (pairProd k).coeff (Finsupp.equivFunOnFinite.symm fun i : Fin k => (i : ℕ)) = 1 := by
  classical
  rw [pairProd_eq_det, Matrix.det_apply, coeff_sum, Finset.sum_eq_single 1]
  · simp [Matrix.vandermonde_apply, prod_X_pow_eq_monomial]
  · intro σ _ hσ
    have hp : ∏ i,
        Matrix.vandermonde (MvPolynomial.X : Fin k → MvPolynomial (Fin k) (ZMod 2)) (σ i) i =
        ∏ i, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^ ((σ.symm i : Fin k) : ℕ) :=
      Fintype.prod_equiv σ _ _ fun i => by simp [Matrix.vandermonde_apply]
    rw [Units.smul_def, hp, prod_X_pow_eq_monomial, coeff_smul, coeff_monomial]
    split_ifs with h
    swap
    · exact smul_zero _
    exfalso
    apply hσ
    have h' := (Finsupp.equivFunOnFinite).symm.injective h
    refine Equiv.ext fun i => ?_
    have hi : (σ.symm (σ i) : ℕ) = σ i := congrFun h' (σ i)
    simp only [Equiv.symm_apply_apply] at hi
    exact (Fin.ext hi).symm
  · simp

/-- **Lemma 3.2 of arXiv:1902.00935, ideal form.** `∏_{i<j} (uᵢ + uⱼ)` does not lie in
`⟨u_i^{i+1}⟩`: the Euler class of `⨁_{i<j} V_{\{i, j\}}` is not in the Fadell–Husseini index of
`S^0 × S^1 × ⋯ × S^{k-1}` (the paper indexes the spheres in the opposite order). -/
theorem pairProd_not_mem_span (k : ℕ) :
    pairProd k ∉ Ideal.span (Set.range fun i : Fin k => MvPolynomial.X i ^ ((i : ℕ) + 1)) := by
  rw [not_mem_span_X_pow_iff]
  exact ⟨Finsupp.equivFunOnFinite.symm fun i : Fin k => (i : ℕ), fun i => le_rfl,
    by rw [coeff_pairProd]; exact one_ne_zero⟩

/-- Enlarging the exponents shrinks the ideal `⟨X_i^{a_i+1}⟩`. -/
theorem not_mem_span_X_pow_mono {σ R : Type*} [CommSemiring R] {a b : σ → ℕ} (hab : a ≤ b)
    {P : MvPolynomial σ R} (h : P ∉ Ideal.span (Set.range fun i => MvPolynomial.X i ^ (a i + 1))) :
    P ∉ Ideal.span (Set.range fun i => MvPolynomial.X i ^ (b i + 1)) := by
  rw [not_mem_span_X_pow_iff] at h ⊢
  obtain ⟨e, he, hc⟩ := h
  exact ⟨e, fun i => (he i).trans (hab i), hc⟩

/-- Toggling the membership of `i`. -/
def toggle {k : ℕ} (i : Fin k) (T : Finset (Fin k)) : Finset (Fin k) :=
  if i ∈ T then T.erase i else insert i T

theorem toggle_involutive {k : ℕ} (i : Fin k) : Function.Involutive (toggle i) := by
  intro T
  by_cases h : i ∈ T
  · simp [toggle, h]
  · simp [toggle, h]

theorem prod_toggle {k : ℕ} (i : Fin k) (T : Finset (Fin k)) (s : Fin k → ℝ)
    (hs : s i * s i = 1) : ∏ l ∈ toggle i T, s l = s i * ∏ l ∈ T, s l := by
  unfold toggle
  split_ifs with h
  · rw [← mul_prod_erase T s h, ← mul_assoc, hs, one_mul]
  · rw [prod_insert h]

/-- The action of the element `T` of `(ℤ/2)^k` on `(S^m)^k`: the antipodal map on the factors in
`T`. -/
def flipSpheres {k m : ℕ} (T : Finset (Fin k)) (x : Fin k → Examples.Sphere m) :
    Fin k → Examples.Sphere m :=
  fun i => if i ∈ T then -x i else x i

theorem continuous_flipSpheres {k m : ℕ} (T : Finset (Fin k)) :
    Continuous (flipSpheres (m := m) T) := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ T
  · simpa [flipSpheres, h] using
      (continuous_apply (A := fun _ : Fin k => Examples.Sphere m) i).neg
  · simpa [flipSpheres, h] using continuous_apply (A := fun _ : Fin k => Examples.Sphere m) i

theorem flipSpheres_update {k m : ℕ} (i : Fin k) (T : Finset (Fin k))
    (x : Fin k → Examples.Sphere m) :
    flipSpheres T (Function.update x i (-x i)) = flipSpheres (toggle i T) x := by
  funext l
  by_cases hl : l = i
  · subst hl
    by_cases h : l ∈ T <;> simp [flipSpheres, toggle, h]
  · by_cases h : l ∈ T <;> by_cases hi : i ∈ T <;> simp [flipSpheres, toggle, h, hl, hi]

theorem flipSpheres_toSpheres {k m : ℕ} (T : Finset (Fin k)) (f : Z2.Stiefel k (m + 1)) :
    flipSpheres T f.toSpheres = (f.flip T).toSpheres := by
  funext l
  refine Subtype.ext ?_
  by_cases h : l ∈ T <;> simp [flipSpheres, Z2.Stiefel.toSpheres, Z2.Stiefel.vec_flip, h,
    WithLp.toLp_neg]

/-- **Borsuk–Ulam for `(ℤ/2)^k` acting on Stiefel manifolds, ideal form (the argument of
Theorem 3.3 of arXiv:1902.00935).** Let generator `i` of `(ℤ/2)^k` act on `V_k(ℝ^{m+1})` by
negating the `i`-th vector, and let `χ : ι → Finset (Fin k)` be characters indexed by a finite
type. If `(∏ⱼ ∑_{i ∈ χ j} uᵢ) · ∏_{i<j} (uᵢ + uⱼ) ∉ ⟨u_i^{m+1}⟩` in `𝔽₂[u₀, …, u_{k-1}]`, every
continuous `F : V_k(ℝ^{m+1}) → ℝ^ι` whose coordinate `j` changes sign under generator `i` exactly
when `i ∈ χ j` has a zero.

Theorem 3.3 of arXiv:1902.00935 states the hypothesis as `r(n-1, …, n-1; V ⊕ ⨁_{|α|=2} V_α) = 1`
for Ramos's parity invariant `r`; here it is the Fadell–Husseini criterion for `(S^m)^k` and the
same representation. The proof extends `F` to an equivariant map on `(S^m)^k` (Tietze extension
and averaging over `(ℤ/2)^k`) and adds the coordinates `⟨vᵢ, vⱼ⟩`, `i < j`; a common zero of all
coordinates is an orthonormal frame at which `F` vanishes. -/
theorem exists_zero_stiefel_of_not_mem_span {k m : ℕ} {ι : Type*} [Fintype ι]
    (χ : ι → Finset (Fin k))
    (hFH : (∏ j, ∑ i ∈ χ j, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) * pairProd k ∉
      Ideal.span (Set.range fun i => MvPolynomial.X i ^ (m + 1)))
    (F : Z2.Stiefel k (m + 1) → ι → ℝ) (hF : Continuous F)
    (heq : ∀ f i j, F (f.negAt i) j = (if i ∈ χ j then -1 else 1) * F f j) :
    ∃ f, F f = 0 := by
  classical
  by_contra! hno
  set σ : ι → Fin k → ℝ := fun j i => if i ∈ χ j then -1 else 1
  have hσ (j : ι) (i : Fin k) : σ j i * σ j i = 1 := by
    simp only [σ]
    split_ifs <;> norm_num
  -- Extend each coordinate of `F` to `(S^m)^k` (Tietze).
  have hext (j : ι) : ∃ g : C(Fin k → Examples.Sphere m, ℝ),
      g ∘ Z2.Stiefel.toSpheres = fun f => F f j :=
    ContinuousMap.exists_extension' (Z2.Stiefel.isClosedEmbedding_toSpheres k m)
      ⟨fun f => F f j, (continuous_apply j).comp hF⟩
  choose g hg using hext
  -- Average over `(ℤ/2)^k`.
  let G (x : Fin k → Examples.Sphere m) (j : ι) : ℝ :=
    ∑ T : Finset (Fin k), (∏ l ∈ T, σ j l) * g j (flipSpheres T x)
  -- The equations of the Stiefel manifold.
  let P (x : Fin k → Examples.Sphere m) (p : Σ i : Fin k, ↥(Ioi i)) : ℝ :=
    inner ℝ (x p.1 : EuclideanSpace ℝ (Fin (m + 1))) (x p.2.1)
  let χ' : ι ⊕ (Σ i : Fin k, ↥(Ioi i)) → Finset (Fin k) :=
    Sum.elim χ fun p => {p.1, p.2.1}
  have hpoly : (∏ j, ∑ i ∈ χ' j, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) =
      (∏ j, ∑ i ∈ χ j, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) * pairProd k := by
    rw [Fintype.prod_sum_type]
    congr 1
    rw [pairProd, Fintype.prod_sigma]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_coe_sort (Ioi i)]
    refine prod_congr rfl fun j _ => ?_
    exact sum_pair (ne_of_lt (mem_Ioi.mp j.2))
  have hGeq (x : Fin k → Examples.Sphere m) (i : Fin k) (j : ι) :
      G (Function.update x i (-x i)) j = σ j i * G x j := by
    simp only [G, flipSpheres_update]
    rw [mul_sum]
    refine (Fintype.sum_equiv (toggle_involutive i).toPerm _ _ fun T => ?_).symm
    simp only [Function.Involutive.coe_toPerm]
    rw [prod_toggle i T _ (hσ j i), toggle_involutive i T]
    ring
  have hPeq (x : Fin k → Examples.Sphere m) (i : Fin k) (p : Σ i : Fin k, ↥(Ioi i)) :
      P (Function.update x i (-x i)) p =
        (if i ∈ ({p.1, p.2.1} : Finset (Fin k)) then -1 else 1) * P x p := by
    obtain ⟨a, b, hb⟩ := p
    have hab : a ≠ b := ne_of_lt (mem_Ioi.mp hb)
    simp only [P, mem_insert, mem_singleton]
    by_cases ha : i = a
    · subst ha
      simp [hab.symm, coe_neg_sphere, inner_neg_left]
    · by_cases hb' : i = b
      · subst hb'
        simp [hab, coe_neg_sphere, inner_neg_right]
      · simp [ha, hb', Ne.symm ha, Ne.symm hb']
  obtain ⟨x, hx⟩ := exists_zero_of_not_mem_span (fun _ => m) χ' (by rwa [hpoly])
    (fun x => Sum.elim (G x) (P x))
    (by
      refine continuous_pi fun c => ?_
      rcases c with j | p
      · exact continuous_finsetSum _ fun T _ => continuous_const.mul
          ((g j).continuous.comp (continuous_flipSpheres T))
      · exact (continuous_subtype_val.comp (continuous_apply _)).inner
          (continuous_subtype_val.comp (continuous_apply _)))
    (fun x i c => by
      rcases c with j | p
      · exact hGeq x i j
      · exact hPeq x i p)
  -- `x` is an orthonormal frame.
  have hP (p : Σ i : Fin k, ↥(Ioi i)) : P x p = 0 := congrFun hx (Sum.inr p)
  let f : Z2.Stiefel k (m + 1) :=
    (⟨fun i => (x i : EuclideanSpace ℝ (Fin (m + 1))).ofLp, by
      rw [orthonormal_iff_ite]
      intro i j
      simp only [WithLp.toLp_ofLp]
      by_cases hij : i = j
      · subst hij
        simp [norm_eq_of_mem_sphere]
      · simp only [hij, ↓reduceIte]
        rcases lt_or_gt_of_ne hij with h | h
        · exact hP ⟨i, j, mem_Ioi.mpr h⟩
        · rw [real_inner_comm]
          exact hP ⟨j, i, mem_Ioi.mpr h⟩⟩ : TauCeti.finiteOrthonormalFrame ℝ k (m + 1))
  have hfx : f.toSpheres = x := funext fun i => Subtype.ext (by simp [Z2.Stiefel.toSpheres, f,
    Z2.Stiefel.vec])
  apply hno f
  funext j
  have hG : G x j = 0 := congrFun hx (Sum.inl j)
  have hsum : G x j = ∑ _T : Finset (Fin k), F f j := by
    refine sum_congr rfl fun T _ => ?_
    rw [← hfx, flipSpheres_toSpheres]
    have := congrFun (hg j) (f.flip T)
    simp only [Function.comp_apply] at this
    rw [this, Z2.Stiefel.apply_flip σ (fun f i j => heq f i j) T f j, ← mul_assoc,
      ← prod_mul_distrib, prod_congr rfl fun l _ => hσ j l, prod_const_one, one_mul]
  rw [hsum, sum_const, nsmul_eq_mul] at hG
  exact (mul_eq_zero.mp hG).resolve_left (by positivity)

/-- **Borsuk–Ulam for Stiefel manifolds with fewer coordinates.** Let generator `i` of
`(ℤ/2)^k` act on `V_k(ℝ^n)` by negating the `i`-th vector, and let `c j + j + 1 ≤ n` for every
`j < k`. Every continuous map `F : V_k(ℝ^n) → ℝ^{c 0} ⊕ ⋯ ⊕ ℝ^{c (k-1)}` (coordinates indexed by
`Σ j, Fin (c j)`) on which generator `i` acts by `-1` exactly on the summand `ℝ^{c i}` has a
zero. For `c j = n - (j + 1)` this is Theorem 1.1 of arXiv:1902.00935, for `c j = n - k` the
Fadell–Husseini theorem (Theorem 3.1 of arXiv:1902.00935). -/
theorem exists_zero_stiefel_le {k n : ℕ} (c : Fin k → ℕ) (hc : ∀ j : Fin k, c j + j + 1 ≤ n)
    (F : Z2.Stiefel k n → (Σ j : Fin k, Fin (c j)) → ℝ) (hF : Continuous F)
    (heq : ∀ f i p, F (f.negAt i) p = (if i = p.1 then -1 else 1) * F f p) :
    ∃ f, F f = 0 := by
  classical
  cases n with
  | zero =>
    obtain rfl : k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact h
      · have := hc ⟨0, h⟩
        omega
    exact ⟨TauCeti.finiteOrthonormalFrame.standard ℝ (le_refl 0), funext fun p => p.1.elim0⟩
  | succ m =>
    refine exists_zero_stiefel_of_not_mem_span (fun p => {p.1}) ?_ F hF
      fun f i p => by simpa only [mem_singleton] using heq f i p
    have hprod : ∏ p : (Σ j : Fin k, Fin (c j)),
        ∑ i ∈ ({p.1} : Finset (Fin k)), (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) =
          ∏ j, MvPolynomial.X j ^ c j := by
      rw [Fintype.prod_sigma]
      simp
    rw [hprod, mul_comm, not_mem_span_mul_iff _ (fun _ => m) c fun j => by
      have := hc j
      simp only
      omega]
    exact not_mem_span_X_pow_mono (a := fun i : Fin k => (i : ℕ)) (fun i => by
      have := hc i
      simp only
      omega) (pairProd_not_mem_span k)

/-- **Theorem 1.1 of arXiv:1902.00935 (Y. H. Chan, S. Chen, F. Frick, J. T. Hull).** Let generator
`i` of `(ℤ/2)^k` act on `V_k(ℝ^n)`, `k ≤ n`, by negating the `i`-th vector. Every continuous map
`F : V_k(ℝ^n) → ℝ^{n-1} ⊕ ℝ^{n-2} ⊕ ⋯ ⊕ ℝ^{n-k}` (coordinates indexed by
`Σ j : Fin k, Fin (n - (j + 1))`) on which generator `i` acts by `-1` exactly on the summand
`ℝ^{n-(i+1)}` has a zero. The generators are numbered from `0`. -/
theorem exists_zero_stiefel {k n : ℕ} (hk : k ≤ n)
    (F : Z2.Stiefel k n → (Σ j : Fin k, Fin (n - (j + 1))) → ℝ) (hF : Continuous F)
    (heq : ∀ f i p, F (f.negAt i) p = (if i = p.1 then -1 else 1) * F f p) :
    ∃ f, F f = 0 :=
  exists_zero_stiefel_le (fun j => n - (j + 1)) (fun j => by have := j.isLt; omega) F hF heq

/-- **The Fadell–Husseini theorem for Stiefel manifolds (E. Fadell, S. Husseini, 1988;
Theorem 3.1 of arXiv:1902.00935).** Let generator `i` of `(ℤ/2)^k` act on `V_k(ℝ^n)`, `k ≤ n`,
by negating the `i`-th vector. Every continuous map
`F : V_k(ℝ^n) → (V_{ε₀} ⊕ ⋯ ⊕ V_{ε_{k-1}})^{⊕(n-k)}` (coordinates indexed by
`Fin k × Fin (n - k)`, generator `i` changing the sign of the coordinates `(i, t)` only) has a
zero. -/
theorem exists_zero_stiefel_fadellHusseini {k n : ℕ} (hk : k ≤ n)
    (F : Z2.Stiefel k n → Fin k × Fin (n - k) → ℝ) (hF : Continuous F)
    (heq : ∀ f i p, F (f.negAt i) p = (if i = p.1 then -1 else 1) * F f p) :
    ∃ f, F f = 0 := by
  let e := Equiv.sigmaEquivProd (Fin k) (Fin (n - k))
  obtain ⟨f, hf⟩ := exists_zero_stiefel_le (fun _ => n - k) (fun j => by have := j.isLt; omega)
    (fun f p => F f (e p)) (continuous_pi fun p => (continuous_apply (e p)).comp hF)
    fun f i p => heq f i (e p)
  exact ⟨f, funext fun p => by simpa [e] using congrFun hf (e.symm p)⟩

end Products

end TopComb
