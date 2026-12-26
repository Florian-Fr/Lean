module

public import TopComb.GTheorem.Necessity
public import TopComb.ManifoldFaceNumbers.Pairing

/-!
# The g-theorem for homology manifolds in characteristic two

Let `L` be a closed homology manifold of dimension `d ≥ 1` over a field of characteristic two and
`D = d + 1`. The reduction of the face ring of `L` by the generic linear system of parameters,
divided by the elements of degree less than `D` that vanish on the stars of all vertices, has the
Hilbert function `h''_0, …, h''_D`. This file shows that the Lefschetz properties hold for this
quotient.

* `TopComb.ManifoldFaceNumbers.exists_degreeMap_sq_ne_zero`: **anisotropy**: for a polynomial `p` of
  degree `i ≤ D / 2` whose class in the quotient is not zero there is a monomial `x^m` of degree
  `D - 2 i` with `deg(p ^ 2 x^m) ≠ 0`.
* `TopComb.ManifoldFaceNumbers.genericForm_mul_notMem`,
  `TopComb.ManifoldFaceNumbers.genericForm_pow_mul_notMem`: **the Lefschetz properties**: for the
  generic linear form `ℓ`, multiplication by `ℓ` is injective in the degrees `i < D / 2`, and
  multiplication by `ℓ ^ (D - 2 i)` is injective in the degrees `1 ≤ i ≤ D / 2`.
* `TopComb.ManifoldFaceNumbers.exists_isMSequence_of_isHomologyManifold`: **the g-theorem for
  homology manifolds**: the numbers `1`, `h''_i - h''_{i-1}` for `1 ≤ i ≤ D / 2` form an M-sequence.
* `TopComb.ManifoldFaceNumbers.novikSwartzNumber_le_succ`: `h''_i ≤ h''_{i+1}` for `i + 1 ≤ D / 2`.

The inequalities for manifolds were conjectured by G. Kalai. I. Novik and E. Swartz, *Gorenstein
rings through face rings of manifolds*, arXiv:0806.1017, derive them from the g-conjecture for
spheres. K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454,
proved the Lefschetz property for spheres and manifolds. The anisotropy is the theorem of S.
Papadakis and V. Petrotou, arXiv:2012.09815, for spheres, and of K. Adiprasito, S. Papadakis and V.
Petrotou, arXiv:2101.07245, for more general complexes. The proof here applies the differential
identity for the degree map to the manifold itself.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.ManifoldFaceNumbers

/-! ### The quotient by a linear form -/

section Quotient

variable {ι F : Type*} [Fintype ι] [Field F]

/-- **The quotient by a linear form that is injective in degree `i`.** Let `I` be an ideal that
contains the homogeneous components of its elements, and `l` a linear form such that `l p ∈ I`
implies `p ∈ I` for the polynomials `p` of degree `i`. Then the dimension of the part of degree
`i + 1` of the quotient by `I` drops by the dimension of the part of degree `i`, if one divides by
`l`. -/
theorem finrank_sup_span_succ {I : Ideal (MvPolynomial ι F)}
    (hI : ∀ p ∈ I, ∀ j, homogeneousComponent j p ∈ I) {l : MvPolynomial ι F}
    (hl : l.IsHomogeneous 1) {i : ℕ} (hinj : ∀ p : MvPolynomial ι F, p.IsHomogeneous i →
      l * p ∈ I → p ∈ I) :
    finrank F ((homogeneousSubmodule ι F (i + 1)).map
        ((I ⊔ Ideal.span {l}).restrictScalars F).mkQ) +
      finrank F ((homogeneousSubmodule ι F i).map (I.restrictScalars F).mkQ) =
        finrank F ((homogeneousSubmodule ι F (i + 1)).map (I.restrictScalars F).mkQ) := by
  have hfin : ∀ s, FiniteDimensional F (homogeneousSubmodule ι F s) := fun s =>
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ s)
  set P := homogeneousSubmodule ι F (i + 1) with hP
  set a := (I.restrictScalars F).mkQ.domRestrict P with ha
  set b := ((I ⊔ Ideal.span {l}).restrictScalars F).mkQ.domRestrict P with hb
  let c : homogeneousSubmodule ι F i →ₗ[F] _ :=
    ((I.restrictScalars F).mkQ.comp (LinearMap.mulLeft F l)).domRestrict _
  have hamem : ∀ p : P, p ∈ LinearMap.ker a ↔ (p : MvPolynomial ι F) ∈ I :=
    fun p => LinearMap.mem_ker.trans (Submodule.Quotient.mk_eq_zero _)
  have hbmem : ∀ p : P, p ∈ LinearMap.ker b ↔ (p : MvPolynomial ι F) ∈ I ⊔ Ideal.span {l} :=
    fun p => LinearMap.mem_ker.trans (Submodule.Quotient.mk_eq_zero _)
  have h1 := finrank_range_add_finrank_map_ker a b fun p hp =>
    (hbmem p).mpr (Ideal.mem_sup_left ((hamem p).mp hp))
  have h2 : (LinearMap.ker b).map a = LinearMap.range c := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ((hbmem p).mp hp)
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      refine ⟨⟨homogeneousComponent i q, homogeneousComponent_isHomogeneous i q⟩, ?_⟩
      refine (Submodule.Quotient.eq _).mpr ?_
      have h3 := congrArg (homogeneousComponent (i + 1)) hxy
      rw [map_add, mul_comm q, homogeneousComponent_succ_mul hl, homogeneousComponent_of_mem p.2,
        ite_eq_left rfl] at h3
      change l * homogeneousComponent i q - (p : MvPolynomial ι F) ∈ I
      rw [← h3, sub_add_cancel_right]
      exact neg_mem (hI x hx _)
    · rintro ⟨q, rfl⟩
      have h3 : l * (q : MvPolynomial ι F) ∈ P := by
        have := hl.mul q.2
        rwa [add_comm] at this
      exact ⟨⟨_, h3⟩, (hbmem _).mpr (Ideal.mem_sup_right (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton_self l))), rfl⟩
  have h3 : LinearMap.ker c = LinearMap.ker ((I.restrictScalars F).mkQ.domRestrict
      (homogeneousSubmodule ι F i)) := by
    ext q
    refine (LinearMap.mem_ker.trans (Submodule.Quotient.mk_eq_zero _)).trans
      (Iff.trans ?_ (LinearMap.mem_ker.trans (Submodule.Quotient.mk_eq_zero _)).symm)
    exact ⟨hinj q q.2, fun h => Ideal.mul_mem_left _ _ h⟩
  have h4 := le_antisymm (finrank_range_le_of_ker_le _ _ h3.ge).1
    (finrank_range_le_of_ker_le _ _ h3.le).1
  rw [h2, h4, hb, LinearMap.range_domRestrict, ha, LinearMap.range_domRestrict,
    LinearMap.range_domRestrict] at h1
  exact h1

omit [Fintype ι] in
theorem sup_span_ne_top {I : Ideal (MvPolynomial ι F)}
    (hI : ∀ p ∈ I, ∀ j, homogeneousComponent j p ∈ I) (htop : I ≠ ⊤) {l : MvPolynomial ι F}
    (hl : l.IsHomogeneous 1) : I ⊔ Ideal.span {l} ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have h3 := congrArg (homogeneousComponent 0) hxy
  rw [map_add, mul_comm q, homogeneousComponent_zero_mul hl, add_zero,
    homogeneousComponent_of_mem (isHomogeneous_one ι F), ite_eq_left rfl] at h3
  exact htop ((Ideal.eq_top_iff_one _).mpr (h3 ▸ hI x hx 0))

end Quotient

/-! ### Anisotropy and the Lefschetz properties -/

section Anisotropy

variable {ι F : Type*} [LinearOrder ι] [Fintype ι] [Field F] [CharP F 2]
  {L : PreAbstractSimplicialComplex ι} {e : ℕ} {Θ : Matrix (Fin (e + 1 + 1)) ι F}
  {t : Fin (e + 1 + 1) → F} (hL : IsHomologyManifold F L (e + 1)) (hne : L ≠ ⊥)
  (hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0)
  (ht : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → ∀ a, facetPoint Θ t g (g a) ≠ 0)
  (h0 : ∀ v, Θ 0 v ≠ 0) {D : Fin (e + 1 + 1) → ι → Derivation ℤ F F}
  (hD : ∀ j w i v, D j w (Θ i v) = if i = j ∧ v = w then 1 else 0) (hDt : ∀ j w i, D j w (t i) = 0)
include hL hne hΘ ht h0 hD hDt

/-- **Anisotropy.** For a polynomial `p` of degree `i` with `2 i ≤ e + 2` that does not vanish on
the stars of all vertices there is a monomial of degree `e + 2 - 2 i` such that the degree of its
product with `p ^ 2` is not zero. -/
theorem exists_degreeMap_sq_ne_zero {i : ℕ} (hi : 2 * i ≤ e + 1 + 1) {p : MvPolynomial ι F}
    (hp : p.IsHomogeneous i) (h : p ∉ starKernelLift L Θ) :
    ∃ m : ι →₀ ℕ, m.degree = e + 1 + 1 - 2 * i ∧
      degreeMap Θ t (facetList L (e + 1 + 1)) (p ^ 2 * monomial m 1) ≠ 0 := by
  have hsys := isFacetSystem_of_isHomologyManifold hL hne hΘ ht
  obtain ⟨N, hN, hne'⟩ := exists_degreeMap_ne_zero hL hne hΘ ht h0 (by omega) hp h
  have hNc : N.toMultiset.card = e + 1 + 1 - i := by rw [Finsupp.card_toMultiset, ← hN]; rfl
  obtain ⟨M, hMN, hMc⟩ := exists_multiset_le_card_eq (N := N.toMultiset)
    (k := e + 1 + 1 - 2 * i) (by omega)
  obtain ⟨w, hw⟩ := exists_map_eq_multiset (n := e + 1 + 1) (N.toMultiset + (N.toMultiset - M)) (by
    rw [Multiset.card_add, Multiset.card_sub hMN]
    omega)
  refine ⟨Multiset.toFinsupp M, ?_, fun h0 => hne' ?_⟩
  · rw [← hMc]
    conv_rhs => rw [← Multiset.toFinsupp_toMultiset M, Finsupp.card_toMultiset]
    rfl
  · have h1 := iterateD_degreeMap hsys.injective hsys.det_ne_zero hsys.facetPoint_ne_zero
      (D := fun j => D j (w j)) (fun j i v => hD j (w j) i v) (fun j i => hDt j (w j) i)
      (m := Multiset.toFinsupp M) (N := N) (by
        rw [hw, Multiset.toFinsupp_toMultiset, add_assoc, Multiset.sub_add_cancel hMN]) p
    rw [h0, iterateD_zero_of_map_zero fun j => map_zero _] at h1
    exact pow_eq_zero_iff two_ne_zero |>.mp h1.symm

variable {c : ι → F} {E : ι → Derivation ℤ F F} (hE : ∀ u v, E u (c v) = if v = u then 1 else 0)
  (hEΘ : ∀ u i v, E u (Θ i v) = 0) (hEt : ∀ u i, E u (t i) = 0)
include hE hEΘ hEt

/-- Anisotropy of the form `p ↦ ℓ p ^ 2` for a linear form `ℓ` with generic coefficients. -/
theorem exists_degreeMap_genericForm_mul_sq_ne_zero {i : ℕ} (hi : 2 * i < e + 1 + 1)
    {p : MvPolynomial ι F} (hp : p.IsHomogeneous i) (h : p ∉ starKernelLift L Θ) :
    ∃ m : ι →₀ ℕ, m.degree + 1 = e + 1 + 1 - 2 * i ∧
      degreeMap Θ t (facetList L (e + 1 + 1)) (genericForm c * p ^ 2 * monomial m 1) ≠ 0 := by
  obtain ⟨m, hm, hne'⟩ := exists_degreeMap_sq_ne_zero hL hne hΘ ht h0 hD hDt hi.le hp h
  obtain ⟨u, hu⟩ : ∃ u, m u ≠ 0 := by
    by_contra h'
    push Not at h'
    rw [show m = 0 from Finsupp.ext h', map_zero] at hm
    omega
  have hmm : m - Finsupp.single u 1 + Finsupp.single u 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  refine ⟨m - Finsupp.single u 1, ?_, fun h1 => hne' ?_⟩
  · rw [← hm]
    conv_rhs => rw [← hmm, map_add, Finsupp.degree_single]
  set m' := m - Finsupp.single u 1 with hm'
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
      smul_zero, zero_add, smul_eq_mul, mul_one, hmm] at h3
    exact h3
  · intro v _ hv
    rw [Derivation.leibniz, derivation_degreeMap_of_forall (hEΘ u) (hEt u), hE, ite_eq_right hv,
      smul_zero, smul_zero, add_zero]
  · exact fun h => absurd (Finset.mem_univ u) h

/-- **The weak Lefschetz property** in low degrees. -/
theorem genericForm_mul_notMem {i : ℕ} (hi : 2 * i < e + 1 + 1) (hie : i ≤ e)
    {p : MvPolynomial ι F} (hp : p.IsHomogeneous i) (h : p ∉ starKernelLift L Θ) :
    genericForm c * p ∉ starKernelLift L Θ := by
  obtain ⟨m, hm, hdeg⟩ := exists_degreeMap_genericForm_mul_sq_ne_zero hL hne hΘ ht h0 hD hDt hE hEΘ
    hEt hi hp h
  intro hker
  refine hdeg ?_
  have h1 := degreeMap_mul_eq_zero hL hne hΘ ht (i := 1 + i) (j := i + m.degree) (by omega)
    (by omega) (isHomogeneous_genericForm.mul hp)
    (hp.mul (isHomogeneous_monomial (1 : F) rfl)) hker
  rwa [show genericForm c * p ^ 2 * monomial m 1 = genericForm c * p * (p * monomial m 1) by ring]

/-- **The strong Lefschetz property**: multiplication by `ℓ ^ (e + 2 - 2 i)` is injective on the
quotient in the degrees `1 ≤ i ≤ (e + 2) / 2`. -/
theorem genericForm_pow_mul_notMem {i : ℕ} (hi0 : i ≠ 0) (hi : 2 * i ≤ e + 1 + 1)
    {p : MvPolynomial ι F} (hp : p.IsHomogeneous i) (h : p ∉ starKernelLift L Θ) :
    genericForm c ^ (e + 1 + 1 - 2 * i) * p ∉ starKernelLift L Θ := by
  have key : ∀ a, 2 * (i + a) ≤ e + 1 + 1 + 1 → genericForm c ^ a * p ∉ starKernelLift L Θ := by
    intro a
    induction a with
    | zero => intro _; rwa [pow_zero, one_mul]
    | succ a ih =>
      intro ha
      have h1 := (isHomogeneous_genericForm (c := c)).pow a |>.mul hp
      have h2 := genericForm_mul_notMem hL hne hΘ ht h0 hD hDt hE hEΘ hEt
        (show 2 * (1 * a + i) < e + 1 + 1 by omega) (by omega) h1 (ih (by omega))
      rwa [← mul_assoc, ← pow_succ'] at h2
  intro hker
  obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' (e + 1 + 1 - 2 * i)
  · have h1 := (isHomogeneous_genericForm (c := c)).pow a |>.mul hp
    obtain ⟨m, hm, hdeg⟩ := exists_degreeMap_sq_ne_zero hL hne hΘ ht h0 hD hDt
      (show 2 * (1 * a + i) ≤ e + 1 + 1 by omega) h1 (key a (by omega))
    refine hdeg ?_
    have h2 := degreeMap_mul_eq_zero hL hne hΘ ht (i := 1 * (e + 1 + 1 - 2 * i) + i)
      (j := i + m.degree) (by omega) (by omega)
      ((isHomogeneous_genericForm.pow _).mul hp)
      (hp.mul (isHomogeneous_monomial (1 : F) rfl)) hker
    rw [ha] at h2
    rwa [show (genericForm c ^ a * p) ^ 2 * monomial m 1 =
      genericForm c ^ (2 * a) * p * (p * monomial m 1) by ring]
  · have h1 := (isHomogeneous_genericForm (c := c)).pow a |>.mul hp
    obtain ⟨m, hm, hdeg⟩ := exists_degreeMap_genericForm_mul_sq_ne_zero hL hne hΘ ht h0 hD hDt hE
      hEΘ hEt (show 2 * (1 * a + i) < e + 1 + 1 by omega) h1 (key a (by omega))
    refine hdeg ?_
    have h2 := degreeMap_mul_eq_zero hL hne hΘ ht (i := 1 * (e + 1 + 1 - 2 * i) + i)
      (j := i + m.degree) (by omega) (by omega)
      ((isHomogeneous_genericForm.pow _).mul hp)
      (hp.mul (isHomogeneous_monomial (1 : F) rfl)) hker
    rw [ha] at h2
    rwa [show genericForm c * (genericForm c ^ a * p) ^ 2 * monomial m 1 =
      genericForm c ^ (2 * a + 1) * p * (p * monomial m 1) by ring]

end Anisotropy

/-! ### The theorem -/

section GTheorem

variable {ι : Type*} [LinearOrder ι] [Finite ι] {k : Type*} [Field k] [CharP k 2]
  {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **The g-theorem for homology manifolds in characteristic two** (after K. Adiprasito,
arXiv:1812.10454, and I. Novik and E. Swartz, arXiv:0806.1017). Let `L` be a closed homology
manifold of dimension `d ≥ 1` over a field of characteristic two. Then the numbers `g_0 = 1`,
`g_i = h''_i - h''_{i-1}` for `1 ≤ i ≤ (d + 1) / 2`, and `0` for `i > (d + 1) / 2` are an
M-sequence: there is an order ideal of monomials with `g_i` elements of degree `i`. -/
theorem exists_isMSequence_of_isHomologyManifold (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥)
    (hd : d ≠ 0) : ∃ g : ℕ → ℕ, IsMSequence g ∧ g 0 = 1 ∧
      (∀ i, 2 * (i + 1) ≤ d + 1 → (g (i + 1) : ℤ) =
        novikSwartzNumber k L (d + 1) (i + 1) - novikSwartzNumber k L (d + 1) i) ∧
      ∀ i, d + 1 < 2 * i → g i = 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  simp only [Nat.succ_eq_add_one]
  have φ := algebraMap k (GenericField k ι (e + 1 + 1))
  have hL' := hL.ringHom φ
  set F := GenericField k ι (e + 1 + 1)
  set Θ := genericMatrix k ι (e + 1 + 1) with hΘdef
  set l := genericForm (genericRow k ι (e + 1 + 1)) with hl'
  have hl : l.IsHomogeneous 1 := isHomogeneous_genericForm
  have hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0 :=
    fun _ hg => det_genericMatrix_ne_zero hg
  set I := truncatedKernel L Θ {s | s < e + 1 + 1} with hI
  have hcomp : ∀ p ∈ I, ∀ j, homogeneousComponent j p ∈ I := fun p hp j =>
    (mem_truncatedKernel_iff Θ _ (homogeneousComponent_isHomogeneous j p)).mpr (hp j)
  have hrank : ∀ s, (finrank F ((homogeneousSubmodule ι F s).map (I.restrictScalars F).mkQ) : ℤ) =
      novikSwartzNumber k L (e + 1 + 1) s := fun s => by
    rw [finrank_map_truncatedKernel_eq hL' hne hΘ, novikSwartzNumber_ringHom φ]
  have hItop : I ≠ ⊤ := by
    intro htop
    have h1 := hrank 0
    rw [novikSwartzNumber_zero hne, htop] at h1
    have h3 : (homogeneousSubmodule ι F 0).map
        ((⊤ : Ideal (MvPolynomial ι F)).restrictScalars F).mkQ = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr ?_
      rintro _ ⟨p, -, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr Submodule.mem_top
    rw [h3, finrank_bot] at h1
    exact zero_ne_one h1
  have hM := (isMSequence_finrank (sup_span_ne_top hcomp hItop hl)).truncate ((e + 1 + 1) / 2)
  refine ⟨_, hM, hM.zero, fun i hi => ?_, fun i hi => ite_eq_right (by omega)⟩
  have hmem : ∀ {i : ℕ} {p : MvPolynomial ι F}, i < e + 1 + 1 → p.IsHomogeneous i →
      (p ∈ I ↔ p ∈ starKernelLift L Θ) := fun hi hp =>
    (mem_truncatedKernel_iff Θ _ hp).trans (and_iff_left fun h => absurd hi h)
  have h1 := finrank_sup_span_succ hcomp hl (i := i) fun p hp hlp => by
    rw [hmem (by omega) hp]
    by_contra hker
    refine genericForm_mul_notMem hL' hne hΘ (fun _ hg => facetPoint_genericMatrix_ne_zero hg)
      genericMatrix_zero_ne_zero (D := fun j w => genericDeriv k ι (e + 1 + 1) (j.castSucc, w))
      genericDeriv_genericMatrix (fun _ _ i => genericDeriv_firstUnitVector _ i)
      (E := fun u => genericDeriv k ι (e + 1 + 1) (Fin.last _, u))
      genericDeriv_genericRow genericDeriv_last_genericMatrix
      (fun _ i => genericDeriv_firstUnitVector _ i) (by omega) (by omega) hp hker ?_
    exact (hmem (by omega) (hl.mul hp)).mp hlp
  rw [← hrank, ← hrank, ← h1]
  rw [ite_eq_left (show i + 1 ≤ (e + 1 + 1) / 2 by omega)]
  push_cast
  ring

/-- **The generalized lower bound inequalities for homology manifolds in characteristic two**:
`h''_i ≤ h''_{i+1}` for `i + 1 ≤ (d + 1) / 2`. -/
theorem novikSwartzNumber_le_succ (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {i : ℕ}
    (hi : 2 * (i + 1) ≤ d + 1) :
    novikSwartzNumber k L (d + 1) i ≤ novikSwartzNumber k L (d + 1) (i + 1) := by
  obtain ⟨g, -, -, hg, -⟩ := exists_isMSequence_of_isHomologyManifold hL hne (by omega)
  have h := hg i hi
  have := Int.natCast_nonneg (g (i + 1))
  linarith

end GTheorem

end TopComb.ManifoldFaceNumbers
