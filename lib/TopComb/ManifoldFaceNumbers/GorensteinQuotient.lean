module

public import TopComb.ManifoldFaceNumbers.Pairing

/-!
# The socle of the reduced face ring of a homology manifold in characteristic two

Let `L` be a closed homology manifold of dimension `d ≥ 1` over a field `F` of characteristic two,
`D = d + 1`, and `H = F[L] / (Θ)` the reduction of its face ring by `D` linear forms in general
position.

* `TopComb.ManifoldFaceNumbers.finrank_paramSocle_inf_gradedPiece`: **the socle**: the part of
  degree `i < D` of the socle of `H` has the dimension `(D choose i) dim H̃_{i-1}(L; F)`.
* `TopComb.ManifoldFaceNumbers.mem_truncatedKernel_of_forall_X_mul_mem`: **the Gorenstein
  property**: if one divides `H` by the parts of degree `i < D` of its socle, the socle of the
  quotient is zero in the degrees `i < D`.
* `TopComb.ManifoldFaceNumbers.finrank_quotient_top`: the part of degree `D` of the quotient has
  dimension one, if `H̃_0(L; F) = 0`.

These are Theorem 1.3 and Theorem 1.4 of I. Novik and E. Swartz, *Gorenstein rings through face
rings of manifolds*, arXiv:0806.1017, in characteristic two. There they are proved for connected
orientable homology manifolds over an arbitrary field. The general position of the linear forms is
expressed by three conditions: all maximal minors of `Θ` and all entries of its first row are not
zero, and for a vector `t` the solutions `x` of `Θ x = t` that are supported on `D` coordinates have
no zero among them.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module
  TopComb.FaceRingLocalCohomology

namespace TopComb.ManifoldFaceNumbers

variable {ι F : Type*} [LinearOrder ι] [Fintype ι] [Field F] [CharP F 2]
  {L : PreAbstractSimplicialComplex ι} {e : ℕ} {Θ : Matrix (Fin (e + 1 + 1)) ι F}
  {t : Fin (e + 1 + 1) → F} (hL : IsHomologyManifold F L (e + 1)) (hne : L ≠ ⊥)
  (hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → (facetMatrix Θ g).det ≠ 0)
  (ht : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g → ∀ a, facetPoint Θ t g (g a) ≠ 0)
  (h0 : ∀ v, Θ 0 v ≠ 0)
include hL hne hΘ ht h0

/-- If all products of `p` with the variables are in the radical, then `p` is in the radical. -/
theorem mem_starKernelLift_of_forall_degreeMap {i : ℕ} (hi : i ≤ e + 1) {p : MvPolynomial ι F}
    (hp : p.IsHomogeneous i) (h : ∀ (v : ι) (m : ι →₀ ℕ), i + m.degree = e + 1 →
      degreeMap Θ t (facetList L (e + 1 + 1)) (MvPolynomial.X v * p * monomial m 1) = 0) :
    p ∈ starKernelLift L Θ := by
  by_contra hker
  obtain ⟨m, hm, hdeg⟩ := exists_degreeMap_ne_zero hL hne hΘ ht h0 hi hp hker
  obtain ⟨u, hu⟩ : ∃ u, m u ≠ 0 := by
    by_contra h'
    push Not at h'
    rw [show m = 0 from Finsupp.ext h', map_zero] at hm
    omega
  have hmm : m - Finsupp.single u 1 + Finsupp.single u 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have h1 : (m - Finsupp.single u 1).degree + 1 = m.degree := by
    conv_rhs => rw [← hmm, map_add, Finsupp.degree_single]
  refine hdeg ?_
  rw [← hmm, monomial_add_single, pow_one, show p * (monomial (m - Finsupp.single u 1) 1 *
    MvPolynomial.X u) = MvPolynomial.X u * p * monomial (m - Finsupp.single u 1) 1 by ring]
  exact h u _ (by omega)

/-- **The socle of the reduced face ring.** The socle of `F[L] / (Θ)` has the dimension
`(e+2 choose i) dim H̃_{i-1}(L; F)` in the degrees `i ≤ e + 1`. -/
theorem finrank_paramSocle_inf_gradedPiece {i : ℕ} (hi : i ≤ e + 1) :
    finrank F (paramSocle L Θ ⊓ gradedPiece L Θ i : Submodule F (ParamQuotient L Θ)) =
      (e + 1 + 1).choose i * finrank F (homologyOfCard F (augFaces L) i) := by
  rw [← finrank_starKernel_inf_gradedPiece hL.isBuchsbaum hL.isPure hne
    (spansFace_of_isPure hL.isPure hΘ) i]
  have h1 : paramSocle L Θ ⊓ gradedPiece L Θ i =
      (starKernel L Θ).restrictScalars F ⊓ gradedPiece L Θ i := by
    refine le_antisymm ?_ (inf_le_inf_right _ (starKernel_le_paramSocle Θ))
    rintro _ ⟨hy, p, hp, rfl⟩
    refine ⟨(reduction_mem_starKernel_iff Θ).mpr ?_, p, hp, rfl⟩
    refine mem_starKernelLift_of_forall_degreeMap hL hne hΘ ht h0 hi hp fun v m hm => ?_
    refine (isFacetSystem_of_isHomologyManifold hL hne hΘ ht).degreeMap_eq_zero_of_isHomogeneous
      ((show 1 + i + m.degree = e + 1 + 1 by omega) ▸
        ((isHomogeneous_X F v).mul hp).mul (isHomogeneous_monomial (1 : F) rfl)) ?_
    change reduction L Θ (MvPolynomial.X v * p * monomial m 1) = 0
    have h2 := hy v
    rw [show paramQuotientMk L Θ (stanleyReisnerVar F L.faceIdeal v) =
      reduction L Θ (MvPolynomial.X v) by
        rw [reduction, AlgHom.comp_apply, stanleyReisnerMk_X]] at h2
    have h3 : reduction L Θ (MvPolynomial.X v) * reduction L Θ p = 0 := h2
    rw [map_mul, map_mul, h3, zero_mul]
  rw [h1]

/-- **The Gorenstein property.** Let `I` be the ideal of the polynomials whose components of degree
less than `e + 2` vanish on the stars of all vertices and whose other components are zero in
`F[L] / (Θ)`. If the products of a homogeneous polynomial `p` of degree less than `e + 2` with all
variables are in `I`, then `p ∈ I`: the socle of the quotient by `I` is concentrated in degree
`e + 2`. -/
theorem mem_truncatedKernel_of_forall_X_mul_mem {i : ℕ} (hi : i ≤ e + 1) {p : MvPolynomial ι F}
    (hp : p.IsHomogeneous i)
    (h : ∀ v, MvPolynomial.X v * p ∈ truncatedKernel L Θ {s | s < e + 1 + 1}) :
    p ∈ truncatedKernel L Θ {s | s < e + 1 + 1} := by
  refine (mem_truncatedKernel_iff Θ _ hp).mpr
    ⟨mem_starKernelLift_of_forall_degreeMap hL hne hΘ ht h0 hi hp fun v m hm => ?_,
      fun h' => absurd (show i < e + 1 + 1 by omega) h'⟩
  have hXp : (MvPolynomial.X v * p).IsHomogeneous (1 + i) := (isHomogeneous_X F v).mul hp
  have h1 := (mem_truncatedKernel_iff Θ _ hXp).mp (h v)
  rcases Nat.eq_zero_or_pos m.degree with hm0 | hm0
  · refine (isFacetSystem_of_isHomologyManifold hL hne hΘ ht).degreeMap_eq_zero_of_isHomogeneous
      ((show 1 + i + m.degree = e + 1 + 1 by omega) ▸
        hXp.mul (isHomogeneous_monomial (1 : F) rfl)) ?_
    rw [map_mul, h1.2 fun h2 : 1 + i < e + 1 + 1 => absurd h2 (by omega), zero_mul]
  · exact degreeMap_mul_eq_zero hL hne hΘ ht hm0.ne' (by omega) hXp
      (isHomogeneous_monomial (1 : F) rfl) h1.1

omit ht h0 in
/-- The part of degree `e + 2` of the quotient has dimension one, if `H̃_0(L; F) = 0`. -/
theorem finrank_quotient_top (hconn : finrank F (homologyOfCard F (augFaces L) 1) = 0) :
    finrank F ((homogeneousSubmodule ι F (e + 1 + 1)).map
      ((truncatedKernel L Θ {s | s < e + 1 + 1}).restrictScalars F).mkQ) = 1 := by
  have h1 := finrank_map_truncatedKernel_eq hL hne hΘ (e + 1 + 1)
  rw [novikSwartzNumber_self (fun σ hσ => hL.isPure.card_le hσ) (Nat.succ_ne_zero _)] at h1
  have h2 := hasBettiSymmetry_of_charTwo hL hne 1 (e + 1 + 1) le_rfl (by omega) (by omega)
  rw [ite_eq_left rfl, ite_eq_right (by omega), hconn, add_zero, zero_add] at h2
  rw [← h2] at h1
  exact_mod_cast h1

end TopComb.ManifoldFaceNumbers
