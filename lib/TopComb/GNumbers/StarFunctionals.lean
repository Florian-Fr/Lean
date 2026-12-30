module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TopComb.Expansion.Graph
public import TopComb.GNumbers.LowerBound
public import TopComb.GNumbers.Stars

/-!
# Affine stresses on the stars of faces, and the independence number

Let `L` be a finite complex, `d` a natural number and `σ` a face of `L` with `t` vertices. The
affine `i`-stresses of a generic embedding are the linear functionals on the polynomials that vanish
on the ideal `stressIdeal k L d`.

* `TopComb.GNumbers.exists_functional_closedStar`: **stresses on the star of a face.** If the link
  of `σ` has a nonzero affine `i`-stress, there is a functional that vanishes on the ideal of the
  star of `σ`, in particular on the ideal of `L` and on all monomials whose support is not a face
  of the star, and that is not zero on the products of the vertices of `ρ` for all `ρ ⊆ σ` with `i`
  elements. For the smaller sets `ρ` it is not zero on some multiple of degree `i` of the product.
  No assumption on the topology of `L` is made.
* `TopComb.GNumbers.stressPiece_link_ne_bot`, `TopComb.GNumbers.IsSphereInClass.stressPiece_link`:
  the assumption on the link holds for homology spheres with `g_i(link L σ) ≥ 1`, and for the
  spheres without large missing faces.
* `TopComb.GNumbers.card_le_finrank_stressPiece`: the number of elements of an independent set of
  vertices whose links have nonzero affine `i`-stresses is at most the dimension of the space of
  affine `i`-stresses.
* `TopComb.GNumbers.IsSphereInClass.card_le_gNumber`,
  `TopComb.GNumbers.IsSphereInClass.indepNum_le_gNumber`: **`g_i ≥ α`**, where `α` is the
  independence number of the graph, for the homology spheres of dimension `d` whose missing faces
  have dimension at most `d - i`, for `1 ≤ i ≤ d / 2`.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.GNumbers

universe u v

/-! ### Monomials -/

section Monomials

variable {ι K : Type*} [Field K]

/-- A nonzero graded piece of a quotient contains the class of a monomial that is not zero. -/
theorem exists_monomial_notMem {I : Ideal (MvPolynomial ι K)} {i : ℕ} (h : quotientPiece I i ≠ ⊥) :
    ∃ m : ι →₀ ℕ, m.degree = i ∧ monomial m 1 ∉ I := by
  rw [Ne, quotientPiece_eq_bot_iff] at h
  push Not at h
  obtain ⟨p, hp, hpI⟩ := h
  by_contra! hno
  refine hpI ?_
  rw [p.as_sum]
  refine I.sum_mem fun m hm => ?_
  rw [← mul_one (p.coeff m), ← C_mul_monomial]
  exact I.mul_mem_left _ (hno m (not_imp_comm.mp hp.coeff_eq_zero (mem_support_iff.mp hm)))

/-- A monomial of degree at least `ρ.card` is the product of variables that are indexed by `ρ` and
another monomial. -/
theorem exists_monomial_eq_prod_mul [DecidableEq ι] (ρ : Finset ι) (m : ι →₀ ℕ)
    (h : ρ.card ≤ m.degree) : ∃ (w : ι → ι) (m' : ι →₀ ℕ), m'.degree + ρ.card = m.degree ∧ m' ≤ m ∧
      (monomial m 1 : MvPolynomial ι K) = (∏ v ∈ ρ, X (w v)) * monomial m' 1 := by
  induction ρ using Finset.induction_on with
  | empty => exact ⟨id, m, by simp, le_rfl, by simp⟩
  | insert a ρ ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h ⊢
    obtain ⟨w, m', h1, h2, h3⟩ := ih (by omega)
    obtain ⟨u, hu⟩ : m'.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 => by
      rw [h0, map_zero] at h1
      omega
    have hle : Finsupp.single u 1 ≤ m' := Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu))
    have h4 := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single] at h4
    refine ⟨Function.update w a u, m' - Finsupp.single u 1, by omega, tsub_le_self.trans h2, ?_⟩
    have h5 : (monomial m' 1 : MvPolynomial ι K) =
        X u * monomial (m' - Finsupp.single u 1) 1 := by
      rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
    have h6 : ∏ v ∈ ρ, (X (Function.update w a u v) : MvPolynomial ι K) = ∏ v ∈ ρ, X (w v) :=
      Finset.prod_congr rfl fun v hv => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hv ha)]
    rw [Finset.prod_insert ha, Function.update_self, h6, h3, h5]
    ring

end Monomials

/-! ### Functionals on the stars of faces -/

section Functionals

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- Let `σ` be a face of `L` whose link has a nonzero affine `i`-stress. Each product of at most `i`
distinct vertices of `σ` has a multiple by a monomial of degree `i` that is not in the ideal of the
star of `σ`. -/
theorem exists_prod_X_mul_monomial_notMem {σ : Finset ι} (hσ : σ ∈ L) {i : ℕ}
    (hi : i + σ.card ≤ d + 1) (h : stressPiece k (link L σ) (d - σ.card) i ≠ ⊥) {ρ : Finset ι}
    (hρ : ρ ⊆ σ) (hc : ρ.card ≤ i) : ∃ m : ι →₀ ℕ, m.degree + ρ.card = i ∧
      m.support ∈ augFaces (link L σ) ∧
      (∏ v ∈ ρ, X v) * monomial m 1 ∉ stressIdeal k (closedStar L σ) d := by
  rcases Nat.lt_or_ge d σ.card with hd | hd
  · obtain rfl : i = 0 := by omega
    obtain rfl := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
    refine ⟨0, rfl, .inl Finsupp.support_zero, ?_⟩
    rw [Finset.prod_empty, one_mul]
    exact one_notMem_stressIdeal
  · obtain ⟨m, hm, hmI⟩ := exists_monomial_notMem h
    obtain ⟨w, m', h1, h2, h3⟩ := exists_monomial_eq_prod_mul
      (K := GenericField k ι (d - σ.card + 1)) ρ m (hm ▸ hc)
    refine ⟨m', h1.trans hm, augFaces_down m.support ?_ _ (Finsupp.support_mono h2), ?_⟩
    · by_contra hms
      exact hmI (monomial_mem_stressIdeal hms 1)
    · rw [stressIdeal_eq_genericIdeal]
      rw [h3, stressIdeal_eq_genericIdeal] at hmI
      exact prod_X_mul_monomial_notMem (.inr hσ) (by omega) hρ w m' hmI

omit [Fintype ι] [DecidableEq ι] in
theorem infinite_genericField [Nonempty ι] (n : ℕ) : Infinite (GenericField k ι n) :=
  Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial (Fin (n + 1) × ι) k) _)

/-- **Affine stresses on the star of a face** (Corollary 3.4 of arXiv:2604.16905, in terms of
functionals, for all finite complexes; see also Remark 3.5 there). Let `σ` be a face of `L` with
`t` vertices, `i + t ≤ d + 1`, such that the link of `σ` has a nonzero affine `i`-stress. There is a
linear functional `φ` on the polynomials with the following properties. It vanishes on the ideal of
the star of `σ`, hence on the ideal of `L` and on the monomials whose support is not a face of the
star. It is not zero on `∏_{v ∈ ρ} x_v` for all `ρ ⊆ σ` with `i` elements. For all `ρ ⊆ σ` with at
most `i` elements it is not zero on a multiple of degree `i` of the product by a monomial that is
supported on a face of the link. -/
theorem exists_functional_closedStar {σ : Finset ι} (hσ : σ ∈ L) {i : ℕ}
    (hi : i + σ.card ≤ d + 1) (h : stressPiece k (link L σ) (d - σ.card) i ≠ ⊥) :
    ∃ φ : MvPolynomial ι (GenericField k ι (d + 1)) →ₗ[GenericField k ι (d + 1)]
        GenericField k ι (d + 1),
      (∀ p ∈ stressIdeal k (closedStar L σ) d, φ p = 0) ∧
      (∀ p ∈ stressIdeal k L d, φ p = 0) ∧
      (∀ m : ι →₀ ℕ, m.support ∉ augFaces (closedStar L σ) → ∀ a, φ (monomial m a) = 0) ∧
      (∀ ρ ⊆ σ, ρ.card = i → φ (∏ v ∈ ρ, X v) ≠ 0) ∧
      ∀ ρ ⊆ σ, ρ.card ≤ i → ∃ m : ι →₀ ℕ, m.degree + ρ.card = i ∧
        m.support ∈ augFaces (link L σ) ∧ φ ((∏ v ∈ ρ, X v) * monomial m 1) ≠ 0 := by
  have : Nonempty ι := ((L.isRelLowerSet_faces hσ).1).to_type
  have := infinite_genericField (k := k) (ι := ι) (d + 1)
  set I := (stressIdeal k (closedStar L σ) d).restrictScalars (GenericField k ι (d + 1))
  choose m h1 h2 h3 using fun ρ : {ρ : Finset ι // ρ ⊆ σ ∧ ρ.card ≤ i} =>
    exists_prod_X_mul_monomial_notMem hσ hi h ρ.2.1 ρ.2.2
  have : Finite {ρ : Finset ι // ρ ⊆ σ ∧ ρ.card ≤ i} := inferInstance
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := GenericField k ι (d + 1))
    (fun ρ => I.mkQ ((∏ v ∈ ρ.1, X v) * monomial (m ρ) 1))
    fun ρ h0 => h3 ρ (mkQ_eq_zero_iff.mp h0)
  have h4 : ∀ p ∈ stressIdeal k (closedStar L σ) d, (f ∘ₗ I.mkQ) p = 0 := fun p hp =>
    (congrArg f (mkQ_eq_zero_iff.mpr hp)).trans (map_zero f)
  refine ⟨f ∘ₗ I.mkQ, h4, fun p hp => h4 p (stressIdeal_anti closedStar_le hp),
    fun m hm a => h4 _ (monomial_mem_stressIdeal hm a), fun ρ hρ hc h0 => ?_,
    fun ρ hρ hc => ⟨m ⟨ρ, hρ, hc⟩, h1 _, h2 _, hf ⟨ρ, hρ, hc⟩⟩⟩
  have h5 := h1 ⟨ρ, hρ, hc.le⟩
  have h6 : m ⟨ρ, hρ, hc.le⟩ = 0 := (Finsupp.degree_eq_zero_iff _).mp (by dsimp only at h5; omega)
  refine hf ⟨ρ, hρ, hc.le⟩ ?_
  rw [h6, ← C_apply, C_1, mul_one]
  exact h0

/-- **Affine stresses on the star of a face, in terms of monomials.** Under the assumptions of
`TopComb.GNumbers.exists_functional_closedStar` there is one functional that vanishes on the ideal
of the star of `σ` and on the monomials whose support is not a face of the star, such that for every
`ρ ⊆ σ` with at most `i` elements it is not zero on a monomial of degree `i` whose support contains
`ρ`. If `ρ` has `i` elements, this monomial is `∏_{v ∈ ρ} x_v`. -/
theorem exists_functional_closedStar_monomial {σ : Finset ι} (hσ : σ ∈ L) {i : ℕ}
    (hi : i + σ.card ≤ d + 1) (h : stressPiece k (link L σ) (d - σ.card) i ≠ ⊥) :
    ∃ φ : MvPolynomial ι (GenericField k ι (d + 1)) →ₗ[GenericField k ι (d + 1)]
        GenericField k ι (d + 1),
      (∀ p ∈ stressIdeal k (closedStar L σ) d, φ p = 0) ∧
      (∀ p ∈ stressIdeal k L d, φ p = 0) ∧
      (∀ m : ι →₀ ℕ, m.support ∉ augFaces (closedStar L σ) → ∀ a, φ (monomial m a) = 0) ∧
      ∀ ρ ⊆ σ, ρ.card ≤ i → ∃ m : ι →₀ ℕ, m.degree = i ∧ ρ ⊆ m.support ∧
        φ (monomial m 1) ≠ 0 := by
  obtain ⟨φ, h1, h2, h3, -, h4⟩ := exists_functional_closedStar hσ hi h
  refine ⟨φ, h1, h2, h3, fun ρ hρ hc => ?_⟩
  obtain ⟨m, hm, -, h5⟩ := h4 ρ hρ hc
  have h6 : (∏ v ∈ ρ, X v) * monomial m 1 =
      (monomial (∑ v ∈ ρ, Finsupp.single v 1 + m) 1 :
        MvPolynomial ι (GenericField k ι (d + 1))) := by
    rw [← one_mul (1 : GenericField k ι (d + 1)), ← monomial_mul_monomial, monomial_sum_one,
      one_mul]
    rfl
  refine ⟨∑ v ∈ ρ, Finsupp.single v 1 + m, ?_, fun v hv => ?_, h6 ▸ h5⟩
  · rw [map_add, map_sum]
    simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', hv, ite_true]
    omega

omit [DecidableEq ι] in
/-- The spaces of affine `0`-stresses are not zero. -/
theorem stressPiece_zero_ne_bot : stressPiece k L d 0 ≠ ⊥ := fun h =>
  one_notMem_stressIdeal (quotientPiece_eq_bot_iff.mp h 1 (isHomogeneous_one _ _))

variable [CharP k 2]

/-- **Links in spheres.** If `g_i` of the link of a face `σ` with `t` vertices of a homology sphere
is positive, `2 i ≤ d + 1 - t`, then the link has a nonzero affine `i`-stress. -/
theorem stressPiece_link_ne_bot (hL : IsGorensteinStar k L d) {σ : Finset ι} (hσ : σ ∈ L) {i : ℕ}
    (hi : 2 * i ≤ d + 1 - σ.card) (h : 1 ≤ gNumber (link L σ) (d + 1 - σ.card) i) :
    stressPiece k (link L σ) (d - σ.card) i ≠ ⊥ := by
  rcases Nat.lt_or_ge d σ.card with hd | hd
  · obtain rfl : i = 0 := by omega
    exact stressPiece_zero_ne_bot
  · rw [Nat.sub_add_comm hd] at hi h
    exact (one_le_gNumber_iff (hL.isHomologyManifold.isGorensteinStar_link hσ (by omega)) hi).mp h

/-- **Links in spheres without large missing faces.** The link of a face with `t` vertices of a
homology sphere of dimension `d` whose missing faces have dimension at most `j` has a nonzero affine
`i`-stress, if `2 i + t ≤ d + 1` and `j + i + t ≤ d + 1`. -/
theorem IsSphereInClass.stressPiece_link {j : ℕ} (h : IsSphereInClass k j d L) {σ : Finset ι}
    (hσ : σ ∈ L) {i : ℕ} (hi : 2 * i + σ.card ≤ d + 1) (hij : j + i + σ.card ≤ d + 1) :
    stressPiece k (L.link σ) (d - σ.card) i ≠ ⊥ := by
  rcases Nat.lt_or_ge d σ.card with hd | hd
  · obtain rfl : i = 0 := by omega
    exact stressPiece_zero_ne_bot
  · have h1 := h.link hσ hd
    exact (one_le_gNumber_iff h1.isGorensteinStar (by omega)).mp
      (h1.one_le_gNumber (by omega) (by omega))

end Functionals

/-! ### Independent sets of vertices -/

section Independent

variable {k : Type u} [Field k] {ι : Type v} [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}
  {d : ℕ}

/-- **Independent sets and affine stresses.** Let `I` be a set of vertices of a finite complex `L`,
no two of them joined by an edge, whose links have nonzero affine `i`-stresses, `1 ≤ i ≤ d`. Then
the space of affine `i`-stresses of `L` has at least dimension `I.card`. -/
theorem card_le_finrank_stressPiece [Fintype ι] {i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) {I : Finset ι}
    (hI : ∀ v ∈ I, {v} ∈ L) (hind : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → {v, w} ∉ L)
    (h : ∀ v ∈ I, stressPiece k (link L {v}) (d - 1) i ≠ ⊥) :
    I.card ≤ finrank (GenericField k ι (d + 1)) (stressPiece k L d i) := by
  have key (v : I) : ∃ (φ : MvPolynomial ι (GenericField k ι (d + 1)) →ₗ[GenericField k ι (d + 1)]
      GenericField k ι (d + 1)) (q : MvPolynomial ι (GenericField k ι (d + 1))),
      (∀ p ∈ stressIdeal k L d, φ p = 0) ∧ (X v.1 * q).IsHomogeneous i ∧ φ (X v.1 * q) ≠ 0 ∧
      ∀ w ∈ I, w ≠ v.1 → ∀ p, φ (X w * p) = 0 := by
    obtain ⟨φ, h1, h2, -, -, h3⟩ := exists_functional_closedStar (d := d) (hI v v.2) (i := i)
      (by rw [Finset.card_singleton]; omega) (by rw [Finset.card_singleton]; exact h v v.2)
    obtain ⟨m, hm, -, hφ⟩ := h3 {v.1} subset_rfl (by rwa [Finset.card_singleton])
    rw [Finset.card_singleton] at hm
    rw [Finset.prod_singleton] at hφ
    refine ⟨φ, monomial m 1, h2, ?_, hφ, fun w hw hne p => h1 _ (Ideal.mul_mem_right _ _ ?_)⟩
    · have h4 := (isHomogeneous_X (GenericField k ι (d + 1)) v.1).mul
        (isHomogeneous_monomial (1 : GenericField k ι (d + 1)) (d := m) (n := i - 1) (by omega))
      rwa [show 1 + (i - 1) = i by omega] at h4
    · rw [stressIdeal_eq_genericIdeal]
      refine X_mem_faceFormIdeal fun hstar => hind w hw v v.2 hne ?_
      exact (mem_closedStar.mp hstar).2
  choose φ q h1 h2 h3 h4 using key
  let I' := (stressIdeal k L d).restrictScalars (GenericField k ι (d + 1))
  let y : I → stressPiece k L d i := fun v => ⟨I'.mkQ (X v.1 * q v), _, h2 v, rfl⟩
  have hy : LinearIndependent (GenericField k ι (d + 1)) y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg v
    have h5 : ∑ w, g w • (X w.1 * q w) ∈ stressIdeal k L d := by
      refine mkQ_eq_zero_iff.mp ?_
      have h6 := congrArg Subtype.val hg
      rw [Submodule.coe_sum] at h6
      rw [map_sum]
      simp only [map_smul]
      exact h6
    have h6 := h1 v _ h5
    rw [map_sum, Finset.sum_eq_single v] at h6
    · rw [map_smul, smul_eq_mul] at h6
      exact (mul_eq_zero.mp h6).resolve_right (h3 v)
    · intro w _ hw
      rw [map_smul, h4 v w w.2 (fun h => hw (Subtype.ext h)), smul_zero]
    · exact fun h => absurd (Finset.mem_univ v) h
  simpa only [Fintype.card_coe] using hy.fintype_card_le_finrank

/-- **The g-numbers and independent sets of vertices** (Proposition 3.6 of arXiv:2604.16905). Let
`L` be a homology sphere of dimension `d` over a field of characteristic two, for example the field
with two elements, whose missing faces have dimension at most `j`. If `1 ≤ i`, `2 i ≤ d` and
`j + i ≤ d`, then every set of vertices of `L` such that no two of them are joined by an edge has at
most `g_i(L)` elements. -/
theorem IsSphereInClass.card_le_gNumber [CharP k 2] [Finite ι] {i j : ℕ}
    (h : IsSphereInClass k j d L) (hi : 1 ≤ i) (hid : 2 * i ≤ d) (hij : j + i ≤ d) {I : Finset ι}
    (hI : ∀ v ∈ I, {v} ∈ L) (hind : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → {v, w} ∉ L) :
    (I.card : ℤ) ≤ gNumber L (d + 1) i := by
  have := Fintype.ofFinite ι
  rw [← finrank_stressPiece h.isGorensteinStar (by omega)]
  exact_mod_cast card_le_finrank_stressPiece hi (by omega) hI hind fun v hv => by
    have h1 := h.stressPiece_link (hI v hv) (i := i) (by rw [Finset.card_singleton]; omega)
      (by rw [Finset.card_singleton]; omega)
    rwa [Finset.card_singleton] at h1

/-- **The g-numbers and the independence number** (Proposition 3.6 of arXiv:2604.16905). Let `L` be
a homology sphere of dimension `d` over a field of characteristic two whose missing faces have
dimension at most `j`. If `1 ≤ i`, `2 i ≤ d` and `j + i ≤ d`, then the independence number of the
graph of `L` is at most `g_i(L)`. The graph has the vertices and the edges of `L`; elements of the
ground set `ι` that are not vertices of `L` do not count. -/
theorem IsSphereInClass.indepNum_le_gNumber [CharP k 2] [Finite ι] {i j : ℕ}
    (h : IsSphereInClass k j d L) (hi : 1 ≤ i) (hid : 2 * i ≤ d) (hij : j + i ≤ d) :
    (((Expansion.skeletonGraph L.faces).induce {v | {v} ∈ L}).indepNum : ℤ) ≤
      gNumber L (d + 1) i := by
  have := Fintype.ofFinite {v | {v} ∈ L}
  obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum
    (G := (Expansion.skeletonGraph L.faces).induce {v | {v} ∈ L})
  rw [← hs.card_eq, ← Finset.card_map (Function.Embedding.subtype _)]
  refine h.card_le_gNumber hi hid hij (fun v hv => ?_) fun v hv w hw hne hvw => ?_
  · obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hv
    exact v.2
  · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
    exact hs.isIndepSet hv' hw' (fun h => hne (congrArg _ h)) ⟨hne, hvw⟩

end Independent

end TopComb.GNumbers
