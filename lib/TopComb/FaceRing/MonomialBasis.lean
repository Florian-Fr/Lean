module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
public import TopComb.FaceRing.LinearForms
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The monomial basis and the Hilbert series of a face ring

The face ring (Stanley–Reisner ring) `K.StanleyReisnerRing R` of a complex `K` is the quotient of the
polynomial ring on the vertices by the monomials whose support is not a face; see R. P. Stanley,
*Combinatorics and Commutative Algebra*, chapter II.

* `TopComb.FaceRing.monomialBasis`: the monomials whose support is empty or a face of `K` are a
  basis of the face ring over every commutative ring `R`.
* `TopComb.FaceRing.facePiece R K i`: the part of degree `i`, with the basis `facePieceBasis`.
* `TopComb.FaceRing.finrank_facePiece`: the **Hilbert function** of the face ring of a finite
  complex in terms of the `f`-vector: the part of degree `i` has rank
  `∑_{j ≤ i} f̃_j · multichoose j (i - j)`, where `f̃_j` is the number of faces with `j` vertices;
  for `i ≥ 1` this is `∑_{1 ≤ j ≤ i} f̃_j binom (i - 1) (j - 1)` (`finrank_facePiece_succ`).
* `TopComb.FaceRing.hilbertSeries_mul_one_sub_pow`: the **Hilbert series** `H` in terms of the
  `h`-vector: `H · (1 - X) ^ d = h_0 + h_1 X + … + h_d X ^ d` if all faces have at most `d` vertices.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex

namespace TopComb.FaceRing

variable {ι : Type*} (R : Type*) [CommRing R] (K : PreAbstractSimplicialComplex ι)

/-! ### The monomial basis -/

/-- The exponents of the monomials whose support is empty or a face of `K`. -/
def FaceExponent : Type _ := {m : ι →₀ ℕ // m.support = ∅ ∨ m.support ∈ K}

variable {R K} in
theorem mk_eq_zero_iff_coeff {p : MvPolynomial ι R} :
    stanleyReisnerMk R K.faceIdeal p = 0 ↔
      ∀ m : ι →₀ ℕ, (m.support = ∅ ∨ m.support ∈ K) → p.coeff m = 0 := by
  rw [stanleyReisnerMk_eq_zero_iff, mem_stanleyReisnerIdeal_iff]
  simp only [coe_mem_faceIdeal_iff, mem_support_iff]
  exact ⟨fun h m hm => by_contra fun h0 => h m h0 hm, fun h m h0 hm => h0 (h m hm)⟩

theorem linearIndependent_faceMonomials :
    LinearIndependent R fun m : FaceExponent K => stanleyReisnerMk R K.faceIdeal (monomial m.1 1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg m hm
  have h : stanleyReisnerMk R K.faceIdeal (∑ m ∈ s, monomial m.1 (g m)) = 0 := by
    rw [map_sum, ← hg]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have := mk_eq_zero_iff_coeff.mp h m.1 m.2
  rw [coeff_sum, Finset.sum_eq_single m (fun m' _ hne => ?_) fun h => absurd hm h] at this
  · simpa using this
  · rw [coeff_monomial, ite_eq_right fun h => hne (Subtype.ext h)]

theorem span_faceMonomials :
    Submodule.span R (Set.range fun m : FaceExponent K =>
      stanleyReisnerMk R K.faceIdeal (monomial m.1 1)) = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro x -
  obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective R K.faceIdeal x
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases hm : m.support = ∅ ∨ m.support ∈ K
  · have : monomial m (p.coeff m) = p.coeff m • monomial m (1 : R) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩)
  · have : stanleyReisnerMk R K.faceIdeal (monomial m (p.coeff m)) = 0 := by
      refine mk_eq_zero_iff_coeff.mpr fun m' hm' => ?_
      rw [coeff_monomial, ite_eq_right]
      rintro rfl
      exact hm hm'
    rw [this]
    exact zero_mem _

/-- **The monomial basis of the face ring**: the monomials whose support is empty or a face. -/
noncomputable def monomialBasis : Module.Basis (FaceExponent K) R (K.StanleyReisnerRing R) :=
  Module.Basis.mk (linearIndependent_faceMonomials R K) (span_faceMonomials R K).ge

theorem monomialBasis_apply (m : FaceExponent K) :
    monomialBasis R K m = stanleyReisnerMk R K.faceIdeal (monomial m.1 1) := by
  rw [monomialBasis, Module.Basis.mk_apply]

/-- The face ring is a free module over the coefficients. -/
theorem free_stanleyReisnerRing : Module.Free R (K.StanleyReisnerRing R) :=
  Module.Free.of_basis (monomialBasis R K)

/-! ### Homogeneous parts -/

/-- The part of degree `i` of the face ring. -/
noncomputable def facePiece (i : ℕ) : Submodule R (K.StanleyReisnerRing R) :=
  (homogeneousSubmodule ι R i).map (stanleyReisnerMk R K.faceIdeal).toLinearMap

theorem facePiece_eq_span (i : ℕ) :
    facePiece R K i = Submodule.span R (Set.range fun m : {m : FaceExponent K // m.1.degree = i} =>
      monomialBasis R K m.1) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    change stanleyReisnerMk R K.faceIdeal p ∈ _
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdeg : m.degree = i :=
      by_contra fun h => mem_support_iff.mp hm (IsHomogeneous.coeff_eq_zero hp h)
    by_cases hmK : m.support = ∅ ∨ m.support ∈ K
    · have : monomial m (p.coeff m) = p.coeff m • monomial m (1 : R) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [this, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨⟨⟨m, hmK⟩, hdeg⟩, monomialBasis_apply R K _⟩)
    · have : stanleyReisnerMk R K.faceIdeal (monomial m (p.coeff m)) = 0 := by
        refine mk_eq_zero_iff_coeff.mpr fun m' hm' => ?_
        rw [coeff_monomial, ite_eq_right]
        rintro rfl
        exact hmK hm'
      rw [this]
      exact zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact ⟨monomial m.1.1 1, isHomogeneous_monomial _ m.2, (monomialBasis_apply R K m.1).symm⟩

/-- The basis of the part of degree `i` by monomials. -/
noncomputable def facePieceBasis (i : ℕ) :
    Module.Basis {m : FaceExponent K // m.1.degree = i} R (facePiece R K i) :=
  (Module.Basis.span ((monomialBasis R K).linearIndependent.comp _ Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (facePiece_eq_span R K i).symm)

/-! ### The Hilbert function -/

/-- The number of monomials of degree `i` with support `σ`. -/
theorem card_filter_support_eq [DecidableEq ι] (σ : Finset ι) (i : ℕ) :
    ((σ.finsuppAntidiag i).filter fun m => m.support = σ).card =
      if σ.card ≤ i then σ.card.multichoose (i - σ.card) else 0 := by
  set u : ι →₀ ℕ := Finsupp.indicator σ fun _ _ => 1 with hu
  have hu1 : ∀ v ∈ σ, u v = 1 := fun v hv => by rw [hu, Finsupp.indicator_of_mem hv]
  have hu0 : ∀ v ∉ σ, u v = 0 := fun v hv => by rw [hu, Finsupp.indicator_of_notMem hv]
  split_ifs with h
  · rw [← Finset.card_finsuppAntidiag_nat_eq_multichoose]
    symm
    refine Finset.card_bij (fun m _ => m + u) ?_ (fun a _ b _ h => add_right_cancel h) ?_
    · intro m hm
      obtain ⟨hs, hsub⟩ := Finset.mem_finsuppAntidiag.mp hm
      rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
      have hsupp : (m + u).support = σ := by
        ext v
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]
        by_cases hv : v ∈ σ
        · simp [hv, hu1 v hv]
        · have : m v = 0 := Finsupp.notMem_support_iff.mp fun h => hv (hsub h)
          simp [hv, hu0 v hv, this]
      refine ⟨⟨?_, hsupp.le⟩, hsupp⟩
      change ∑ v ∈ σ, (m v + u v) = i
      rw [Finset.sum_add_distrib, hs, Finset.sum_congr rfl hu1, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    · intro m hm
      obtain ⟨hm1, hsupp⟩ := Finset.mem_filter.mp hm
      obtain ⟨hs, -⟩ := Finset.mem_finsuppAntidiag.mp hm1
      have hle : u ≤ m := fun v => by
        by_cases hv : v ∈ σ
        · rw [hu1 v hv]
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hsupp ▸ hv))
        · rw [hu0 v hv]; exact Nat.zero_le _
      have hadd : m - u + u = m := tsub_add_cancel_of_le hle
      refine ⟨m - u, Finset.mem_finsuppAntidiag.mpr ⟨?_, ?_⟩, hadd⟩
      · have h1 : ∑ v ∈ σ, (m - u) v + σ.card = i := by
          rw [← hs]
          conv_rhs => rw [← hadd]
          change _ = ∑ v ∈ σ, ((m - u) v + u v)
          rw [Finset.sum_add_distrib, Finset.sum_congr rfl hu1, Finset.sum_const, smul_eq_mul, mul_one]
        exact Nat.eq_sub_of_add_eq h1
      · exact (Finsupp.support_mono tsub_le_self).trans hsupp.le
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm hsupp
    obtain ⟨hs, -⟩ := Finset.mem_finsuppAntidiag.mp hm
    refine h ?_
    rw [← hs, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun v hv =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hsupp ▸ hv))

variable {R K} in
theorem finrank_facePiece_eq_sum [Nontrivial R] {A : Finset (Finset ι)}
    (hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K) (i : ℕ) :
    Module.finrank R (facePiece R K i) =
      ∑ σ ∈ A, if σ.card ≤ i then σ.card.multichoose (i - σ.card) else 0 := by
  classical
  rw [Module.finrank_eq_nat_card_basis (facePieceBasis R K i)]
  simp only [← card_filter_support_eq]
  rw [← Finset.card_biUnion, ← Nat.card_eq_finsetCard]
  · refine Nat.card_congr
      { toFun := fun m => ⟨m.1.1, ?_⟩
        invFun := fun m => ⟨⟨m.1, ?_⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · refine Finset.mem_biUnion.mpr ⟨m.1.1.support, (hA _).mpr m.1.2, Finset.mem_filter.mpr
        ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_, le_rfl⟩, rfl⟩⟩
      have := m.2
      rwa [Finsupp.degree_apply] at this
    · obtain ⟨σ, hσ, hm⟩ := Finset.mem_biUnion.mp m.2
      rw [(Finset.mem_filter.mp hm).2]
      exact (hA σ).mp hσ
    · obtain ⟨σ, hσ, hm⟩ := Finset.mem_biUnion.mp m.2
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
      have := (Finset.mem_finsuppAntidiag.mp h1).1
      rw [← h2] at this
      rwa [Finsupp.degree_apply]
  · intro σ _ τ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

variable {R K}

/-- The faces of a finite complex and the empty set, as a finite set. -/
theorem exists_augFaces_finset (hK : K.faces.Finite) :
    ∃ A : Finset (Finset ι), ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K := by
  classical
  exact ⟨insert ∅ hK.toFinset, fun σ => by
    rw [Finset.mem_insert, Set.Finite.mem_toFinset]; exact Iff.rfl⟩

/-- **The Hilbert function of the face ring.** For a finite complex the part of degree `i` of the
face ring has rank `∑_{j ≤ i} f̃_j · multichoose j (i - j)`, where `f̃_j` is the number of faces with
`j` vertices (`f̃_0 = 1`). -/
theorem finrank_facePiece [Nontrivial R] (hK : K.faces.Finite) (i : ℕ) :
    Module.finrank R (facePiece R K i) =
      ∑ j ∈ Finset.range (i + 1), K.augFaceCount j * j.multichoose (i - j) := by
  obtain ⟨A, hA⟩ := exists_augFaces_finset hK
  obtain ⟨d, hd⟩ : ∃ d, ∀ σ ∈ K, σ.card ≤ d :=
    ⟨A.sup Finset.card, fun σ hσ => Finset.le_sup (f := Finset.card) ((hA σ).mpr (Or.inr hσ))⟩
  have hd' : ∀ σ ∈ K, σ.card ≤ d + i := fun σ hσ => (hd σ hσ).trans (Nat.le_add_right _ _)
  rw [finrank_facePiece_eq_sum hA, sum_augFaces_eq_sum_range hA hd'
    fun j => if j ≤ i then j.multichoose (i - j) else 0]
  symm
  refine (Finset.sum_congr rfl fun j hj => ?_).trans
    (Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ d + i + 1)) fun j _ hj => ?_)
  · rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), smul_eq_mul]
  · rw [ite_eq_right (fun h => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le h))), smul_zero]

/-- The Hilbert function in positive degrees: the part of degree `i + 1` of the face ring has rank
`∑_{j ≤ i} f_j binom i j`, where `f_j` is the number of `j`-dimensional faces. -/
theorem finrank_facePiece_succ [Nontrivial R] (hK : K.faces.Finite) (i : ℕ) :
    Module.finrank R (facePiece R K (i + 1)) =
      ∑ j ∈ Finset.range (i + 1), K.faceCount j * i.choose j := by
  rw [finrank_facePiece hK, Finset.sum_range_succ']
  rw [Nat.sub_zero, Nat.multichoose_zero_succ, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [augFaceCount_succ, Nat.multichoose_eq, show j + 1 + (i + 1 - (j + 1)) - 1 = i by omega,
    show i + 1 - (j + 1) = i - j by omega, Nat.choose_symm hj']

/-! ### The Hilbert series -/

variable (R K) in
/-- The Hilbert series of the face ring: the generating function of the ranks of its homogeneous
parts. -/
noncomputable def hilbertSeries : PowerSeries ℤ :=
  PowerSeries.mk fun i => (Module.finrank R (facePiece R K i) : ℤ)

/-- The number of monomials with a support of `j` elements, as a power series. -/
theorem mk_multichoose_mul_one_sub_pow (j : ℕ) :
    (PowerSeries.mk fun i => ((if j ≤ i then j.multichoose (i - j) else 0 : ℕ) : ℤ)) *
      (1 - PowerSeries.X) ^ j = PowerSeries.X ^ j := by
  have h1 : (PowerSeries.mk fun i => ((if j ≤ i then j.multichoose (i - j) else 0 : ℕ) : ℤ)) =
      PowerSeries.X ^ j * (PowerSeries.invOneSubPow ℤ j).val := by
    ext i
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [PowerSeries.invOneSubPow_zero, Units.val_one, PowerSeries.coeff_one]
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
          simp
      · rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hj,
          PowerSeries.coeff_mk, Nat.multichoose_eq, show j + (i - j) - 1 = (i - j) + (j - 1) by omega,
          Nat.choose_symm_add, add_comm]
    · rfl
  rw [h1, mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.val_inv, mul_one]

/-- **The Hilbert series of the face ring and the h-vector.** If all faces of the finite complex `K`
have at most `d` vertices, the Hilbert series `H` of its face ring satisfies
`H · (1 - X) ^ d = h_0 + h_1 X + … + h_d X ^ d`. -/
theorem hilbertSeries_mul_one_sub_pow [Nontrivial R] (hK : K.faces.Finite) {d : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) :
    hilbertSeries R K * (1 - PowerSeries.X) ^ d = (K.hPolynomial d : PowerSeries ℤ) := by
  obtain ⟨A, hA⟩ := exists_augFaces_finset hK
  have h1 : hilbertSeries R K = ∑ σ ∈ A, PowerSeries.mk fun i =>
      ((if σ.card ≤ i then σ.card.multichoose (i - σ.card) else 0 : ℕ) : ℤ) := by
    ext i
    rw [hilbertSeries, PowerSeries.coeff_mk, map_sum, finrank_facePiece_eq_sum hA, Nat.cast_sum]
    simp only [PowerSeries.coeff_mk]
  rw [h1, hPolynomial_eq_sum_augFaces hA hd, Finset.sum_mul,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hle : σ.card ≤ d := ((hA σ).mp hσ).elim (fun h => by simp [h]) (hd σ)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
  rw [he, pow_add, ← mul_assoc, mk_multichoose_mul_one_sub_pow, Nat.add_sub_cancel_left]
  simp

end TopComb.FaceRing
