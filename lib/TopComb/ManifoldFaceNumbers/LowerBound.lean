module

public import TopComb.ManifoldFaceNumbers.Lefschetz
public import TopComb.ManifoldFaceNumbers.EulerCharacteristic

/-!
# Lower bounds for homology manifolds in characteristic two

Let `L` be a closed homology manifold of dimension `d ≥ 1` over a field of characteristic two,
`D = d + 1`, and let `β_i` be its reduced Betti numbers.

* `TopComb.ManifoldFaceNumbers.exists_sub_genericForm_mul_mem_star`: **the Lefschetz property of
  the links**: multiplication by the generic linear form maps the part of degree `s` of the reduced
  face ring of the star of a vertex onto the part of degree `s + 1`, if `d < 2 (s + 1) ≤ 2 d`.
* `TopComb.ManifoldFaceNumbers.exists_reduction_eq_genericForm_mul`: under the same condition
  multiplication by the generic linear form maps the part of degree `s + 1` of the reduced face ring
  of `L` onto the part of degree `s + 2`.
* `TopComb.ManifoldFaceNumbers.novikSwartzNumber_add_le_succ`:
  `h''_{r+1} - h''_r ≥ (D choose r) β_r` for `r + 1 ≤ D / 2`.
* `TopComb.ManifoldFaceNumbers.choose_mul_alternatingBetti_le`: **the generalized lower bound
  inequalities for manifolds**
  `h_{r+1} - h_r ≥ (d+2 choose r+1) (β_r - β_{r-1} + β_{r-2} - ⋯)` for `r + 1 ≤ D / 2`.
* `TopComb.ManifoldFaceNumbers.choose_two_mul_le`: `h_2 - h_1 ≥ (d+2 choose 2) β_1` for connected
  manifolds of dimension `d ≥ 3`, and `TopComb.ManifoldFaceNumbers.choose_two_mul_le_choose`:
  `(d+2 choose 2) β_1 ≤ binom (n - d - 1) 2` for a manifold with `n` vertices.
* `TopComb.ManifoldFaceNumbers.choose_two_mul_finrank_homology_le`: the last inequality for the
  triangulations of a connected closed topological manifold.

The inequality for `h_2 - h_1` was conjectured by G. Kalai and is Theorem 5.2 of I. Novik and E.
Swartz, *Socles of Buchsbaum modules, complexes and posets*, arXiv:0711.0783, for orientable
homology manifolds over an arbitrary field. The bound for `β_1` in terms of the number of vertices
is a case of a conjecture of W. Kühnel, which K. Adiprasito proved for the rational Betti numbers up
to the middle degree, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454. The
proof here follows Novik and Swartz; the surjectivity of the multiplication by a linear form is
derived from the anisotropy of the degree map.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module
  TopComb.FaceRingLocalCohomology TopComb.FaceNumbers

namespace TopComb.ManifoldFaceNumbers

section Star

variable {ι F : Type*} [LinearOrder ι] [Fintype ι] [Field F]
  {L : PreAbstractSimplicialComplex ι} {e : ℕ} {Θ : Matrix (Fin (e + 1 + 1)) ι F}
  {t : Fin (e + 1 + 1) → F}

/-- A multiple of `x_v` with a polynomial that vanishes on the star of `v` is zero in the reduction
of the face ring. -/
theorem reduction_X_mul_eq_zero_of_mem {v : ι} {p : MvPolynomial ι F}
    (h : p ∈ starIdeal F L {v} ⊔ formIdeal Θ) : reduction L Θ (MvPolynomial.X v * p) = 0 := by
  rw [reduction_eq_zero_iff_mem]
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
  rw [mul_add]
  exact add_mem (Ideal.mem_sup_left (X_mul_mem_starIdeal_empty ha))
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hb))

variable [CharP F 2] (hL : IsHomologyManifold F L (e + 1)) (hne : L ≠ ⊥)
  (hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0)
  (ht : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → ∀ a, facetPoint Θ t g (g a) ≠ 0)
include hL hne hΘ ht

theorem degreeMap_mul_monomial_eq_zero_of_mem {v : ι} {i : ℕ} {p : MvPolynomial ι F}
    (hp : p.IsHomogeneous i) (h : p ∈ starIdeal F L {v} ⊔ formIdeal Θ) {q : MvPolynomial ι F}
    {j : ℕ} (hq : q.IsHomogeneous j) (hij : i + j + 1 = e + 1 + 1) :
    degreeMap Θ t (facetList L (e + 1 + 1)) (p * q * MvPolynomial.X v) = 0 := by
  refine (isFacetSystem_of_isHomologyManifold hL hne hΘ ht).degreeMap_eq_zero_of_isHomogeneous
    (hij ▸ (hp.mul hq).mul (isHomogeneous_X F v)) ?_
  rw [show p * q * MvPolynomial.X v = MvPolynomial.X v * p * q by ring, map_mul,
    reduction_X_mul_eq_zero_of_mem h, zero_mul]

variable (h0 : ∀ v, Θ 0 v ≠ 0)
include h0

/-- The radical of the pairing `(p, q) ↦ deg(p q x_v)`. -/
theorem mem_star_of_forall_degreeMap {v : ι} (hvL : {v} ∈ L) {i j : ℕ} (hij : i + j = e + 1)
    {p : MvPolynomial ι F} (hp : p.IsHomogeneous i) (h : ∀ q : MvPolynomial ι F, q.IsHomogeneous j →
      degreeMap Θ t (facetList L (e + 1 + 1)) (p * q * MvPolynomial.X v) = 0) :
    p ∈ starIdeal F L {v} ⊔ formIdeal Θ := by
  by_contra hpv
  obtain ⟨m, hm, hmv, hdeg⟩ := exists_degreeMap_ne_zero_of_notMem hL hne hΘ ht h0 (by omega) hp hvL
    hpv
  have hmm : m - Finsupp.single v 1 + Finsupp.single v 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have h1 : (m - Finsupp.single v 1).degree = j := by
    have := congrArg Finsupp.degree hmm
    rw [map_add, Finsupp.degree_single] at this
    omega
  refine hdeg ?_
  rw [← hmm, monomial_add_single, pow_one, ← mul_assoc]
  exact h _ (isHomogeneous_monomial _ h1)

variable {D : Fin (e + 1 + 1) → ι → Derivation ℤ F F}
  (hD : ∀ j w i v, D j w (Θ i v) = if i = j ∧ v = w then 1 else 0) (hDt : ∀ j w i, D j w (t i) = 0)
include hD hDt

/-- **Anisotropy for the stars.** For a polynomial `p` of degree `i` with `2 i ≤ e + 1` that does
not vanish on the star of `v` there is a monomial of degree `e + 2 - 2 i` that contains `x_v` such
that the degree of its product with `p ^ 2` is not zero. -/
theorem exists_degreeMap_sq_ne_zero_of_notMem {v : ι} (hvL : {v} ∈ L) {i : ℕ}
    (hi : 2 * i ≤ e + 1) {p : MvPolynomial ι F} (hp : p.IsHomogeneous i)
    (h : p ∉ starIdeal F L {v} ⊔ formIdeal Θ) :
    ∃ m : ι →₀ ℕ, m.degree = e + 1 + 1 - 2 * i ∧ m v ≠ 0 ∧
      degreeMap Θ t (facetList L (e + 1 + 1)) (p ^ 2 * monomial m 1) ≠ 0 := by
  have hsys := isFacetSystem_of_isHomologyManifold hL hne hΘ ht
  obtain ⟨N, hN, hNv, hne'⟩ :=
    exists_degreeMap_ne_zero_of_notMem hL hne hΘ ht h0 (by omega) hp hvL h
  have hNc : N.toMultiset.card = e + 1 + 1 - i := by rw [Finsupp.card_toMultiset, ← hN]; rfl
  have hvN : v ∈ N.toMultiset := by
    rw [Finsupp.mem_toMultiset]
    exact Finsupp.mem_support_iff.mpr hNv
  obtain ⟨M', hM', hMc'⟩ := exists_multiset_le_card_eq (N := N.toMultiset.erase v)
    (k := e + 1 - 2 * i) (by rw [Multiset.card_erase_of_mem hvN, hNc, Nat.pred_eq_sub_one]; omega)
  set M := v ::ₘ M' with hM
  have hMN : M ≤ N.toMultiset := by
    rw [hM, ← Multiset.cons_erase hvN]
    exact Multiset.cons_le_cons v hM'
  have hMc : M.card = e + 1 + 1 - 2 * i := by
    rw [hM, Multiset.card_cons, hMc']
    omega
  obtain ⟨w, hw⟩ := exists_map_eq_multiset (n := e + 1 + 1) (N.toMultiset + (N.toMultiset - M)) (by
    rw [Multiset.card_add, Multiset.card_sub hMN]
    omega)
  refine ⟨Multiset.toFinsupp M, ?_, ?_, fun h0 => hne' ?_⟩
  · rw [← hMc]
    conv_rhs => rw [← Multiset.toFinsupp_toMultiset M, Finsupp.card_toMultiset]
    rfl
  · rw [Multiset.toFinsupp_apply]
    exact (Multiset.count_pos.mpr (Multiset.mem_cons_self v M')).ne'
  · have h1 := iterateD_degreeMap hsys.injective hsys.det_ne_zero hsys.facetPoint_ne_zero
      (D := fun j => D j (w j)) (fun j i v => hD j (w j) i v) (fun j i => hDt j (w j) i)
      (m := Multiset.toFinsupp M) (N := N) (by
        rw [hw, Multiset.toFinsupp_toMultiset, add_assoc, Multiset.sub_add_cancel hMN]) p
    rw [h0, iterateD_zero_of_map_zero fun j => map_zero _] at h1
    exact pow_eq_zero_iff two_ne_zero |>.mp h1.symm

variable {c : ι → F} {E : ι → Derivation ℤ F F} (hE : ∀ u v, E u (c v) = if v = u then 1 else 0)
  (hEΘ : ∀ u i v, E u (Θ i v) = 0) (hEt : ∀ u i, E u (t i) = 0)
include hE hEΘ hEt

/-- **The Lefschetz property for the stars**: multiplication by the linear form with generic
coefficients is injective in the degrees `i` with `2 i < e + 1`. -/
theorem genericForm_mul_notMem_star {v : ι} (hvL : {v} ∈ L) {i : ℕ} (hi : 2 * i < e + 1)
    {p : MvPolynomial ι F} (hp : p.IsHomogeneous i) (h : p ∉ starIdeal F L {v} ⊔ formIdeal Θ) :
    genericForm c * p ∉ starIdeal F L {v} ⊔ formIdeal Θ := by
  obtain ⟨m, hm, hmv, hne'⟩ :=
    exists_degreeMap_sq_ne_zero_of_notMem hL hne hΘ ht h0 hD hDt hvL hi.le hp h
  -- the monomial is `x_v x_u x^m'`
  have hmm : m - Finsupp.single v 1 + Finsupp.single v 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  set m₁ := m - Finsupp.single v 1 with hm₁
  have hd₁ : m₁.degree + 1 = e + 1 + 1 - 2 * i := by
    rw [← hm, ← hmm, map_add, Finsupp.degree_single]
  obtain ⟨u, hu⟩ : ∃ u, m₁ u ≠ 0 := by
    by_contra h'
    push Not at h'
    rw [show m₁ = 0 from Finsupp.ext h', map_zero] at hd₁
    omega
  have hmm₂ : m₁ - Finsupp.single u 1 + Finsupp.single u 1 = m₁ :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  set m₂ := m₁ - Finsupp.single u 1 with hm₂
  have hd₂ : m₂.degree + 1 = m₁.degree := by
    rw [← hmm₂, map_add, Finsupp.degree_single]
  intro hker
  have h1 : degreeMap Θ t (facetList L (e + 1 + 1))
      (genericForm c * p ^ 2 * monomial (m₂ + Finsupp.single v 1) 1) = 0 := by
    have := degreeMap_mul_monomial_eq_zero_of_mem hL hne hΘ ht
      (isHomogeneous_genericForm.mul hp) hker
      (hp.mul (isHomogeneous_monomial (1 : F) (rfl : m₂.degree = _))) (by omega)
    rwa [show genericForm c * p * (p * monomial m₂ 1) * MvPolynomial.X v =
      genericForm c * p ^ 2 * monomial (m₂ + Finsupp.single v 1) 1 by
        rw [monomial_add_single, pow_one]; ring] at this
  refine hne' ?_
  set m' := m₂ + Finsupp.single v 1 with hm'
  have hmu : m' + Finsupp.single u 1 = m := by rw [hm', add_right_comm, hmm₂, hmm]
  clear_value m'
  have h2 : degreeMap Θ t (facetList L (e + 1 + 1)) (genericForm c * p ^ 2 * monomial m' 1) =
      ∑ v, c v * degreeMap Θ t (facetList L (e + 1 + 1))
        (p ^ 2 * monomial (m' + Finsupp.single v 1) 1) := by
    rw [genericForm, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h3 : C (c v) * MvPolynomial.X v * p ^ 2 * monomial m' 1 =
        c v • (p ^ 2 * monomial (m' + Finsupp.single v 1) 1) := by
      rw [monomial_add_single, pow_one, smul_eq_C_mul]
      ring
    rw [h3, map_smul, smul_eq_mul]
  have h3 := congrArg (E u) (h2.symm.trans h1)
  rw [map_zero, map_sum, Finset.sum_eq_single u] at h3
  · rw [Derivation.leibniz, derivation_degreeMap_of_forall (hEΘ u) (hEt u), hE, ite_eq_left rfl,
      smul_zero, zero_add, smul_eq_mul, mul_one, hmu] at h3
    exact h3
  · intro v _ hv
    rw [Derivation.leibniz, derivation_degreeMap_of_forall (hEΘ u) (hEt u), hE, ite_eq_right hv,
      smul_zero, smul_zero, add_zero]
  · exact fun h => absurd (Finset.mem_univ u) h

/-- **The dual Lefschetz property for the stars.** Modulo the polynomials that vanish on the star of
`v`, every polynomial of degree `s + 1` is a multiple of the generic linear form, if
`e + 1 < 2 (s + 1) ≤ 2 (e + 1)`. -/
theorem exists_sub_genericForm_mul_mem_star {v : ι} (hvL : {v} ∈ L) {s : ℕ}
    (hs : e + 1 < 2 * (s + 1)) (hse : s ≤ e) {q : MvPolynomial ι F} (hq : q.IsHomogeneous (s + 1)) :
    ∃ r : MvPolynomial ι F, r.IsHomogeneous s ∧
      q - genericForm c * r ∈ starIdeal F L {v} ⊔ formIdeal Θ := by
  have hl : (genericForm c).IsHomogeneous 1 := isHomogeneous_genericForm
  set J := starIdeal F L {v} ⊔ formIdeal Θ with hJ
  set V := homogeneousSubmodule ι F (e - s)
  set W := homogeneousSubmodule ι F (s + 1)
  have hfin : ∀ s, FiniteDimensional F (homogeneousSubmodule ι F s) := fun s =>
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ s)
  let B : W →ₗ[F] V →ₗ[F] F := LinearMap.mk₂ F (fun q p =>
      degreeMap Θ t (facetList L (e + 1 + 1))
        ((p : MvPolynomial ι F) * (q : MvPolynomial ι F) * MvPolynomial.X v))
    (fun a b p => by rw [Submodule.coe_add, mul_add, add_mul, map_add])
    (fun a q p => by rw [Submodule.coe_smul, mul_smul_comm, smul_mul_assoc, map_smul])
    (fun q a b => by rw [Submodule.coe_add, add_mul, add_mul, map_add])
    (fun a q p => by rw [Submodule.coe_smul, smul_mul_assoc, smul_mul_assoc, map_smul])
  have hB : ∀ (q : W) (p : V), B q p = degreeMap Θ t (facetList L (e + 1 + 1))
      ((p : MvPolynomial ι F) * (q : MvPolynomial ι F) * MvPolynomial.X v) := fun _ _ => rfl
  let mu : homogeneousSubmodule ι F s →ₗ[F] W :=
    ((LinearMap.mulLeft F (genericForm c)).domRestrict _).codRestrict W fun r => by
      have := hl.mul r.2
      rwa [add_comm] at this
  have hmu : ∀ r, (mu r : MvPolynomial ι F) = genericForm c * r := fun _ => rfl
  set U := LinearMap.range mu ⊔ LinearMap.ker B with hU
  have hkerB : ∀ q : W, q ∈ LinearMap.ker B → (q : MvPolynomial ι F) ∈ J := fun q hq => by
    refine mem_star_of_forall_degreeMap hL hne hΘ ht h0 hvL (i := s + 1) (j := e - s) (by omega) q.2
      fun p hp => ?_
    have := congrArg (fun f => f ⟨p, hp⟩) (LinearMap.mem_ker.mp hq)
    rw [mul_comm (q : MvPolynomial ι F)]
    exact this
  by_cases hqU : (⟨q, hq⟩ : W) ∈ U
  · obtain ⟨_, ⟨r, rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.mp hqU
    refine ⟨r, r.2, ?_⟩
    have h1 : q - genericForm c * r = b := by
      rw [← hmu, sub_eq_iff_eq_add', ← Submodule.coe_add, hab]
    rw [h1]
    exact hkerB b hb
  · exfalso
    obtain ⟨f, hfq, hfU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hqU inferInstance
    have hf0 : ∀ x ∈ U, f x = 0 := fun x hx => by
      have : f x ∈ U.map f := ⟨x, hx, rfl⟩
      rwa [hfU] at this
    have hfr : f ∈ LinearMap.range B.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      exact (Submodule.mem_dualAnnihilator f).mpr fun x hx => hf0 x (Submodule.mem_sup_right hx)
    obtain ⟨φ, hφ⟩ := hfr
    obtain ⟨p, rfl⟩ := (Module.evalEquiv F V).surjective φ
    have hfp : ∀ x : W, f x = B x p := fun x => by rw [← hφ]; rfl
    have h1 : (p : MvPolynomial ι F) ∈ J := by
      by_contra hpJ
      refine genericForm_mul_notMem_star hL hne hΘ ht h0 hD hDt hE hEΘ hEt hvL (by omega) p.2 hpJ
        (mem_star_of_forall_degreeMap hL hne hΘ ht h0 hvL (j := s) (by omega) (hl.mul p.2)
          fun r hr => ?_)
      have h2 := hf0 (mu ⟨r, hr⟩) (Submodule.mem_sup_left ⟨_, rfl⟩)
      rw [hfp, hB, hmu] at h2
      rwa [show genericForm c * (p : MvPolynomial ι F) * r = p * (genericForm c * r) by ring]
    refine hfq ?_
    rw [hfp, hB]
    exact degreeMap_mul_monomial_eq_zero_of_mem hL hne hΘ ht p.2 h1 hq (by omega)

/-- **The dual Lefschetz property.** In the reduction of the face ring of `L`, every element of
degree `s + 2` is a multiple of the generic linear form, if `e + 1 < 2 (s + 1) ≤ 2 (e + 1)`. -/
theorem exists_reduction_eq_genericForm_mul {s : ℕ} (hs : e + 1 < 2 * (s + 1)) (hse : s ≤ e)
    {q : MvPolynomial ι F} (hq : q.IsHomogeneous (s + 1 + 1)) :
    ∃ r : MvPolynomial ι F, r.IsHomogeneous (s + 1) ∧
      reduction L Θ q = reduction L Θ (genericForm c * r) := by
  have key : ∀ m ∈ q.support, ∃ r : MvPolynomial ι F, r.IsHomogeneous (s + 1) ∧
      reduction L Θ (monomial m (q.coeff m)) = reduction L Θ (genericForm c * r) := by
    intro m hm
    have hd : m.degree = s + 1 + 1 := by
      by_contra hne'
      exact mem_support_iff.mp hm (hq.coeff_eq_zero hne')
    obtain ⟨v, hv⟩ : ∃ v, m v ≠ 0 := by
      by_contra h'
      push Not at h'
      rw [show m = 0 from Finsupp.ext h', map_zero] at hd
      omega
    have hmm : m - Finsupp.single v 1 + Finsupp.single v 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
    have hd' : (m - Finsupp.single v 1).degree = s + 1 := by
      have := congrArg Finsupp.degree hmm
      rw [map_add, Finsupp.degree_single] at this
      omega
    set a := monomial (m - Finsupp.single v 1) (q.coeff m) with ha
    have ha' : monomial m (q.coeff m) = MvPolynomial.X v * a := by
      rw [ha, mul_comm, ← pow_one (MvPolynomial.X v), ← monomial_add_single, hmm]
    by_cases hvL : {v} ∈ L
    · obtain ⟨r, hr, hmem⟩ := exists_sub_genericForm_mul_mem_star hL hne hΘ ht h0 hD hDt hE hEΘ hEt
        hvL hs hse (isHomogeneous_monomial _ hd' : a.IsHomogeneous (s + 1))
      refine ⟨MvPolynomial.X v * r, by have := (isHomogeneous_X F v).mul hr; rwa [add_comm] at this,
        ?_⟩
      rw [ha', ← sub_eq_zero, ← map_sub, show MvPolynomial.X v * a - genericForm c *
        (MvPolynomial.X v * r) = MvPolynomial.X v * (a - genericForm c * r) by ring]
      exact reduction_X_mul_eq_zero_of_mem hmem
    · refine ⟨0, isHomogeneous_zero _ _ _, ?_⟩
      rw [mul_zero, map_zero, ha', reduction_eq_zero_iff_mem]
      exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (X_mem_starIdeal_empty hvL))
  choose! r hr hr' using key
  refine ⟨∑ m ∈ q.support, r m, IsHomogeneous.sum _ _ _ hr, ?_⟩
  conv_lhs => rw [q.as_sum]
  rw [Finset.mul_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl hr'

end Star

/-! ### The inequalities -/

section Inequalities

/-- The number `h'_s` does not depend on the field in a tower of fields. -/
theorem schenzelNumber_ringHom {ι F k : Type*} [LinearOrder ι] [Finite ι] [Field F] [Field k]
    {L : PreAbstractSimplicialComplex ι} (φ : k →+* F) (D s : ℕ) :
    schenzelNumber F L D s = schenzelNumber k L D s := by
  have := Fintype.ofFinite ι
  have h1 : ∀ j, finrank F (homologyOfCard F (augFaces L) j) =
      finrank k (homologyOfCard k (augFaces L) j) :=
    finrank_homologyOfCard_ringHom φ (isLowerSet_augFaces L)
  simp only [schenzelNumber, h1]

variable {ι : Type*} [LinearOrder ι] [Finite ι] {k : Type*} [Field k] [CharP k 2]
  {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **The numbers `h'_{s+1}` and `h''_s`.** Let `L` be a closed homology manifold of dimension `d`
over a field of characteristic two. Then `h'_{s+1} ≤ h''_s` for `d < 2 s ≤ 2 d`. -/
theorem schenzelNumber_succ_le (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {s : ℕ}
    (hs : d < 2 * s) (hsd : s ≤ d) :
    schenzelNumber k L (d + 1) (s + 1) ≤ novikSwartzNumber k L (d + 1) s := by
  have := Fintype.ofFinite ι
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  simp only [Nat.succ_eq_add_one] at hs hsd hL ⊢
  have φ := algebraMap k (GenericField k ι (e + 1 + 1))
  have hL' := hL.ringHom φ
  set F := GenericField k ι (e + 1 + 1)
  set Θ := genericMatrix k ι (e + 1 + 1) with hΘdef
  set l := genericForm (genericRow k ι (e + 1 + 1)) with hl'
  have hl : l.IsHomogeneous 1 := isHomogeneous_genericForm
  have hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0 :=
    fun _ hg => det_genericMatrix_ne_zero hg
  set I := truncatedKernel L Θ {s | s < e + 1 + 1} with hI
  have hrank : (finrank F ((homogeneousSubmodule ι F (s + 1)).map
      (I.restrictScalars F).mkQ) : ℤ) = novikSwartzNumber k L (e + 1 + 1) (s + 1) := by
    rw [finrank_map_truncatedKernel_eq hL' hne hΘ, novikSwartzNumber_ringHom φ]
  have hrank' : (finrank F (gradedPiece L Θ (s + 1 + 1)) : ℤ) =
      schenzelNumber k L (e + 1 + 1) (s + 1 + 1) := by
    rw [finrank_gradedPiece_of_isBuchsbaum hL'.isBuchsbaum hL'.isPure hne
      (spansFace_of_isPure hL'.isPure hΘ), schenzelNumber_ringHom φ]
  have hfin : FiniteDimensional F (homogeneousSubmodule ι F (s + 1)) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let a := (I.restrictScalars F).mkQ.domRestrict (homogeneousSubmodule ι F (s + 1))
  let b := ((reduction L Θ).toLinearMap.comp (LinearMap.mulLeft F l)).domRestrict
    (homogeneousSubmodule ι F (s + 1))
  have hker : LinearMap.ker a ≤ LinearMap.ker b := fun p hp => by
    have h1 : (p : MvPolynomial ι F) ∈ I := (Submodule.Quotient.mk_eq_zero _).mp hp
    have h2 := ((mem_truncatedKernel_iff Θ _ p.2).mp h1).1
    change reduction L Θ (l * p) = 0
    rw [hl', genericForm, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [mul_assoc, map_mul, reduction_X_mul_eq_zero Θ h2, mul_zero]
  have h1 := (finrank_range_le_of_ker_le a b hker).1
  have h2 : LinearMap.range b = gradedPiece L Θ (s + 1 + 1) := by
    rw [gradedPiece_eq_map]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      refine ⟨l * p, ?_, rfl⟩
      have := hl.mul p.2
      rwa [Nat.add_comm 1 (s + 1)] at this
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨r, hr, hqr⟩ := exists_reduction_eq_genericForm_mul hL' hne hΘ
        (fun _ hg => facetPoint_genericMatrix_ne_zero hg) genericMatrix_zero_ne_zero
        (D := fun j w => genericDeriv k ι (e + 1 + 1) (j.castSucc, w))
        genericDeriv_genericMatrix (fun _ _ i => genericDeriv_firstUnitVector _ i)
        (E := fun u => genericDeriv k ι (e + 1 + 1) (Fin.last _, u))
        genericDeriv_genericRow genericDeriv_last_genericMatrix
        (fun _ i => genericDeriv_firstUnitVector _ i) hs (by omega) hq
      exact ⟨⟨r, hr⟩, hqr.symm⟩
  rw [h2, LinearMap.range_domRestrict] at h1
  rw [← hrank, ← hrank']
  exact_mod_cast h1

/-- **The lower bound for `h''_{r+1} - h''_r`.** Let `L` be a closed homology manifold of dimension
`d` over a field of characteristic two and `β_r = dim H̃_r(L; k)`. Then
`h''_r + (d+1 choose r) β_r ≤ h''_{r+1}` for `r + 1 ≤ (d + 1) / 2`. -/
theorem novikSwartzNumber_add_le_succ (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {r : ℕ}
    (hr : 2 * (r + 1) ≤ d + 1) : novikSwartzNumber k L (d + 1) r +
      (d + 1).choose r * finrank k (homologyOfCard k (augFaces L) (r + 1)) ≤
        novikSwartzNumber k L (d + 1) (r + 1) := by
  have := Fintype.ofFinite ι
  have h1 := schenzelNumber_succ_le hL hne (s := d - r) (by omega) (by omega)
  have h2 := novikSwartzNumber_sub_of_charTwo hL hne (s := r + 1) (by omega) (by omega)
  have hb := hasBettiSymmetry_of_charTwo hL hne
  rw [show d + 1 - (r + 1) = d - r by omega] at h2
  rw [h2, show d - r + 1 = d + 1 - r by omega] at h1
  refine le_trans (le_of_eq ?_) h1
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have h3 := novikSwartzNumber_self (k := k) (K := L) (D := d + 1)
      (fun σ hσ => hL.isPure.card_le hσ) (Nat.succ_ne_zero d)
    rw [novikSwartzNumber, ite_eq_right (lt_irrefl _), sub_zero] at h3
    have h4 := hb 1 (d + 1) le_rfl (by omega) (by omega)
    rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero] at h4
    rw [Nat.sub_zero, h3, novikSwartzNumber_zero hne, Nat.choose_zero_right, ← h4]
    push_cast
    ring
  · have h3 := novikSwartzNumber_sub_of_charTwo hL hne (s := r) (by omega) (by omega)
    have h4 := hb (r + 1) (d + 1 - r) (by omega) (by omega) (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero] at h4
    rw [← h3, novikSwartzNumber, ite_eq_left (by omega), Nat.choose_symm (by omega), h4]
    ring

/-- **The generalized lower bound inequalities for manifolds in characteristic two.** Let `L` be a
closed homology manifold of dimension `d` over a field of characteristic two. Then
`(d+2 choose r+1) (β_r - β_{r-1} + β_{r-2} - ⋯) ≤ h_{r+1} - h_r` for `r + 1 ≤ (d + 1) / 2`, where
`β_i = dim H̃_i(L; k)`. -/
theorem choose_mul_alternatingBetti_le (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {r : ℕ}
    (hr : 2 * (r + 1) ≤ d + 1) : (d + 2).choose (r + 1) * alternatingBetti k L (r + 2) ≤
      L.hNumber (d + 1) (r + 1) - L.hNumber (d + 1) r := by
  have := Fintype.ofFinite ι
  have h1 := novikSwartzNumber_add_le_succ hL hne hr
  rw [novikSwartzNumber, novikSwartzNumber, ite_eq_left (by omega), ite_eq_left (by omega),
    schenzelNumber_eq, schenzelNumber_eq] at h1
  have h2 := alternatingBetti_succ (k := k) (K := L) r
  have h3 := alternatingBetti_succ (k := k) (K := L) (r + 1)
  have h4 : ((d + 2).choose (r + 1) : ℤ) = (d + 1).choose r + (d + 1).choose (r + 1) := by
    exact_mod_cast Nat.choose_succ_succ' (d + 1) r
  rw [h4, h3]
  linear_combination h1 - ((d + 1).choose r : ℤ) * h2

/-- **The inequality for `g_2`.** Let `L` be a closed homology manifold of dimension `d ≥ 3` over a
field of characteristic two with `H̃_0(L; k) = 0`. Then `(d+2 choose 2) β_1 ≤ h_2 - h_1`. -/
theorem choose_two_mul_le (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) (hd : 3 ≤ d)
    (hconn : finrank k (homologyOfCard k (augFaces L) 1) = 0) :
    (d + 2).choose 2 * (finrank k (homologyOfCard k (augFaces L) 2) : ℤ) ≤
      L.hNumber (d + 1) 2 - L.hNumber (d + 1) 1 := by
  have := Fintype.ofFinite ι
  have h1 := choose_mul_alternatingBetti_le hL hne (r := 1) (by omega)
  rwa [alternatingBetti_succ, alternatingBetti_succ, alternatingBetti, Finset.sum_range_one,
    finrank_homologyOfCard_zero hne, hconn, Nat.cast_zero, mul_zero, sub_zero, sub_zero] at h1

/-- **The number of vertices and the first Betti number.** Let `L` be a closed homology manifold of
dimension `d ≥ 3` with `n` vertices over a field of characteristic two with `H̃_0(L; k) = 0`. Then
`(d+2 choose 2) β_1 ≤ binom (n - d - 1) 2`. -/
theorem choose_two_mul_le_choose (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) (hd : 3 ≤ d)
    (hconn : finrank k (homologyOfCard k (augFaces L) 1) = 0) :
    (d + 2).choose 2 * finrank k (homologyOfCard k (augFaces L) 2) ≤
      (L.faceCount 0 - d - 1).choose 2 := by
  have := Fintype.ofFinite ι
  have h1 := choose_two_mul_le hL hne hd hconn
  have h2 := schenzelNumber_le_choose hL.isBuchsbaum hL.isPure hne 2
  have h3 := novikSwartzNumber_nonneg hL.isBuchsbaum hL.isPure hne 1
  rw [schenzelNumber_eq, alternatingBetti_succ, alternatingBetti, Finset.sum_range_one,
    finrank_homologyOfCard_zero hne, hconn, Nat.cast_zero, mul_zero, sub_zero, mul_zero,
    add_zero] at h2
  rw [novikSwartzNumber, ite_eq_left (by omega), schenzelNumber_one hne, hconn, Nat.cast_zero,
    mul_zero, sub_zero, hNumber_one (Nat.succ_le_succ (Nat.zero_le d))] at h3
  rw [hNumber_one (Nat.succ_le_succ (Nat.zero_le d))] at h1
  obtain ⟨a, ha⟩ : ∃ a, L.faceCount 0 = d + 1 + a := ⟨L.faceCount 0 - (d + 1), by omega⟩
  rw [ha] at h1 h2 ⊢
  rw [show d + 1 + a - (d + 1) + 2 - 1 = a + 1 by omega, Nat.choose_succ_succ' a 1,
    Nat.choose_one_right] at h2
  rw [show d + 1 + a - d - 1 = a by omega]
  zify
  push_cast at h1 h2
  linarith

/-- **The number of vertices and the first Betti number of a closed manifold.** Let `K` be a
triangulation with `n` vertices of a connected closed topological manifold `M` of dimension `d ≥ 3`.
Then `(d+2 choose 2) dim H_1(M; F) ≤ binom (n - d - 1) 2` for every field `F` of characteristic
two. -/
theorem choose_two_mul_finrank_homology_le {ι : Type} [Fintype ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {M : Type} [TopologicalSpace M] [T2Space M]
    [PathConnectedSpace M] {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (F : Type) [Field F]
    [CharP F 2] (hd : 3 ≤ d) (hne : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ M) :
    (d + 2).choose 2 * finrank F (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} F) 1).obj (ModuleCat.of F F)).obj (TopCat.of M)) ≤
        (K.faceCount 0 - d - 1).choose 2 := by
  rw [finrank_singularHomology_poly F hne e, ite_eq_right one_ne_zero, add_zero]
  exact choose_two_mul_le_choose (isHomologyManifold_of_chartedSpace_ringHom F e) hne hd
    (finrank_homologyOfCard_one_eq_zero F hne e)

end Inequalities

end TopComb.ManifoldFaceNumbers
