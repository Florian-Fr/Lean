module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TopComb.FaceRingLocalCohomology.FieldExtension
public import TopComb.FaceRingLocalCohomology.Finiteness
public import TopComb.FaceRingLocalCohomology.PartitionStrand
public import TopComb.GTheorem.MSequence

/-!
# Schenzel's formula

Let `K` be a pure complex of dimension `d` that is Buchsbaum over the field `k`, for example a
triangulated manifold, and let `Θ` be a linear system of parameters of the face ring `k[K]`, given
by `d + 1` linear forms. The dimensions of the homogeneous parts of `k[K] / Θ` do not depend on `Θ`.

* `TopComb.FaceRingLocalCohomology.finrank_gradedPiece_of_isBuchsbaum`: **Schenzel's formula**:
  `dim (k[K] / Θ)_s = h_s(K) + (d+1 choose s) · ∑_{p < s} (-1)^{s-p-1} dim H̃_{p-1}(K; k)`.
* `TopComb.FaceRingLocalCohomology.choose_mul_finrank_le_gradedPiece`: the lower bound
  `(d+1 choose s) · dim H̃_{s-1}(K; k)` for this dimension, for `s ≥ 1`.
* `TopComb.FaceRingLocalCohomology.schenzelNumber`: the right side of Schenzel's formula, the number
  `h'_s(K)`; `TopComb.FaceRingLocalCohomology.schenzelNumber_nonneg` and
  `TopComb.FaceRingLocalCohomology.exists_isMSequence_schenzelNumber`: these
  numbers are nonnegative and form an M-sequence.
* `TopComb.FaceRingLocalCohomology.choose_mul_sum_le_hNumber`: **lower bounds for the h-numbers** of
  a Buchsbaum complex:
  `h_s(K) ≥ (d+1 choose s) · ∑_{p ≤ s} (-1)^{s-p} dim H̃_{p-1}(K; k)` for `s ≥ 1`;
  `TopComb.FaceRingLocalCohomology.choose_mul_sum_le_hNumber_of_chartedSpace`: this holds for all
  triangulated manifolds.

The proof computes the Koszul homology of `k[K]` for `Θ` with the partition complex, whose terms are
products of face rings of stars of nonempty faces. These are Cohen–Macaulay.

## References

* P. Schenzel, *On the number of faces of simplicial complexes and the purity of Frobenius*, Math.
  Z. 178 (1981), 125–142.
* I. Novik, *Upper bound theorems for homology manifolds*, Israel J. Math. 108 (1998), 45–82.
* I. Novik and E. Swartz, *Socles of Buchsbaum modules, complexes and posets*, Adv. Math. 222
  (2009), 2059–2084.
* K. Adiprasito, G. Yashfe, *The partition complex: an invitation to combinatorial commutative
  algebra*, Surveys in Combinatorics 2021, 1–41.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain TopComb.FaceRing RingTheory.Sequence

namespace TopComb.FaceRingLocalCohomology

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : Type*} [Field k]
  {K : PreAbstractSimplicialComplex ι}

/-! ### Stars -/

/-- The star of `τ`: the nonempty sets whose union with `τ` is a face. This is the star in an
abstract complex; the star of a vertex in a geometric simplicial complex is
`DifferentialGeometry.Topology.PiecewiseLinear.starComplex`. -/
def starComplex (K : PreAbstractSimplicialComplex ι) (τ : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := {ρ | ρ.Nonempty ∧ ρ ∪ τ ∈ K}
  isRelLowerSet_faces := fun _ hρ => ⟨hρ.1, fun _ hη hne =>
    ⟨hne, (K.isRelLowerSet_faces hρ.2).2 (union_subset_union_left hη)
      (hne.mono subset_union_left)⟩⟩

omit [Fintype ι] in
theorem mem_starComplex {τ ρ : Finset ι} : ρ ∈ starComplex K τ ↔ ρ.Nonempty ∧ ρ ∪ τ ∈ K := Iff.rfl

omit [Fintype ι] in
theorem mem_augFaces_starComplex {τ : Finset ι} (hτ : τ ∈ K) {ρ : Finset ι} :
    ρ ∈ augFaces (starComplex K τ) ↔ ρ ∪ τ ∈ K := by
  constructor
  · rintro (rfl | h)
    · rwa [empty_union]
    · exact h.2
  · intro h
    rcases ρ.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr ⟨hne, h⟩

omit [Fintype ι] in
theorem starIdeal_eq {τ : Finset ι} (hτ : τ ∈ K) :
    starIdeal k K τ = stanleyReisnerIdeal k (starComplex K τ).faceIdeal := by
  rw [← starIdeal_empty]
  ext p
  rw [mem_starIdeal_iff, mem_starIdeal_iff]
  refine forall_congr' fun m => imp_congr_left ?_
  rw [union_empty, mem_augFaces_starComplex hτ]
  exact ⟨fun h => h.resolve_left ((K.isRelLowerSet_faces hτ).1.mono subset_union_right).ne_empty,
    Or.inr⟩

/-- The star of a nonempty face of a pure Buchsbaum complex is Cohen–Macaulay. -/
theorem isCohenMacaulay_starComplex (h : IsBuchsbaum k K) {d : ℕ} (hpure : K.IsPure d)
    (hne : K ≠ ⊥) {τ : Finset ι} (hτ : τ ∈ K) :
    IsCohenMacaulay k (starComplex K τ) ∧ (starComplex K τ).IsPure d ∧ starComplex K τ ≠ ⊥ := by
  have hτne := (K.isRelLowerSet_faces hτ).1
  have hpure' : (starComplex K τ).IsPure d := by
    refine isPure_iff.mpr fun ρ hρ => ?_
    obtain ⟨σ, hσ, hle, hc⟩ := isPure_iff.mp hpure _ hρ.2
    refine ⟨σ, ⟨hρ.1.mono (subset_union_left.trans hle), ?_⟩, subset_union_left.trans hle, hc⟩
    rwa [union_eq_left.mpr (subset_union_right.trans hle)]
  have hmem : τ ∈ starComplex K τ := ⟨hτne, by rwa [union_self]⟩
  have hne' : starComplex K τ ≠ ⊥ := fun h0 => notMem_bot (h0 ▸ hmem)
  refine ⟨(isCohenMacaulay_iff_of_isPure hpure' hne').mpr fun σ hσ => ?_, hpure', hne'⟩
  have hσK : σ ∪ τ ∈ K := (mem_augFaces_starComplex hτ).mp hσ
  by_cases hsub : τ ⊆ σ
  · -- The link in the star is the link in `K`.
    rw [union_eq_left.mpr hsub] at hσK
    have h1 : link (starComplex K τ) σ = link K σ := by
      refine PreAbstractSimplicialComplex.ext (Set.ext fun ρ => ?_)
      rcases ρ.eq_empty_or_nonempty with rfl | hρ
      · exact ⟨fun h => absurd ((link _ σ).isRelLowerSet_faces h).1 not_nonempty_empty,
          fun h => absurd ((link _ σ).isRelLowerSet_faces h).1 not_nonempty_empty⟩
      · change ρ ∈ link _ _ ↔ ρ ∈ link _ _
        rw [mem_link_iff_of_nonempty hρ, mem_link_iff_of_nonempty hρ, mem_starComplex,
          union_assoc, union_eq_left.mpr hsub]
        exact and_congr_right fun _ => and_iff_right (hρ.mono subset_union_left)
    rw [h1]
    exact (isBuchsbaum_iff_of_isPure hpure hne).mp h σ hσK
  · -- The link in the star is a cone.
    obtain ⟨v, hvτ, hvσ⟩ := not_subset.mp hsub
    refine isAcyclicBelow_iff.mpr fun j _ => acyc_of_cone k (v := v) (fun ρ hρ => ?_) j
    rw [mem_augFaces_link hσ] at hρ ⊢
    refine ⟨disjoint_insert_left.mpr ⟨hvσ, hρ.1⟩, (mem_augFaces_starComplex hτ).mpr ?_⟩
    have h1 := (mem_augFaces_starComplex hτ).mp hρ.2
    rwa [insert_union, insert_union, insert_eq_of_mem (mem_union_right _ hvτ)]

/-- A linear system of parameters of a Buchsbaum complex is a regular sequence on the terms of the
partition complex in positive degrees. -/
theorem isWeaklyRegular_partition (h : IsBuchsbaum k K) {d : ℕ} (hpure : K.IsPure d) (hne : K ≠ ⊥)
    {Θ : Matrix (Fin (d + 1)) ι k} (hΘ : ∀ σ ∈ K, SpansFace Θ σ) (n : ℕ) :
    IsWeaklyRegular ((Finset ι → MvPolynomial ι k) ⧸ vanishing k K ∅ (n + 1))
      ((List.finRange (d + 1)).map Θ.toMvPolynomial) := by
  refine isWeaklyRegular_quotient_vanishing fun τ hτ _ hc => ?_
  have hτK : τ ∈ K := hτ.resolve_left fun h0 => by
    rw [h0, card_empty] at hc
    omega
  obtain ⟨h1, h2, h3⟩ := isCohenMacaulay_starComplex h hpure hne hτK
  have h4 := isWeaklyRegular_paramMap_of_spansFace h1 h2 h3 (Θ := Θ)
    fun ρ hρ => (hΘ _ hρ.2).mono subset_union_left
  have hl : (List.finRange (d + 1)).map (fun i => paramMap (starComplex K τ) Θ (X i)) =
      (formList Θ).map
        (algebraMap (MvPolynomial ι k) ((starComplex K τ).StanleyReisnerRing k)) := by
    rw [formList, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    rw [paramMap_apply, aeval_X, stanleyReisnerMk_def]
    rfl
  rw [hl, isWeaklyRegular_map_algebraMap_iff] at h4
  rw [starIdeal_eq hτK]
  exact h4

/-! ### The face ring as the first term -/

omit [Fintype ι] in
theorem mem_coboundaries_zero_iff {f : Finset ι → MvPolynomial ι k} :
    f ∈ FaceRing.coboundaries k K ∅ 0 ↔ stanleyReisnerMk k K.faceIdeal (f ∅) = 0 := by
  rw [mk_eq_zero_iff, PreAbstractSimplicialComplex.stanleyReisnerIdeal_def, ← starIdeal_empty,
    mem_starIdeal_iff]
  constructor
  · intro hf m hm
    obtain ⟨_, ⟨q, rfl⟩, e, he, rfl⟩ := Submodule.mem_sup.mp hf
    rw [Pi.add_apply, cobdry_apply, sum_empty, zero_add]
    exact mem_vanishing_iff.mp he ∅ (disjoint_empty_left _) card_empty m
      (by rwa [empty_union])
  · intro hf
    refine vanishing_le_coboundaries 0 (mem_vanishing_iff.mpr fun ρ _ hρ m hm => ?_)
    obtain rfl := card_eq_zero.mp hρ
    exact hf m (by rwa [empty_union] at hm)

variable (k K) in
/-- The first term `Q^0` of the partition complex is the face ring. -/
def faceRingMap : ((Finset ι → MvPolynomial ι k) ⧸ FaceRing.coboundaries k K ∅ 0) →ₗ[k]
    K.StanleyReisnerRing k :=
  (Submodule.liftQ ((FaceRing.coboundaries k K ∅ 0).restrictScalars k)
    ((stanleyReisnerMk k K.faceIdeal).toLinearMap.comp (LinearMap.proj ∅))
      fun _ hf => mem_coboundaries_zero_iff.mp hf).comp
        (Submodule.Quotient.restrictScalarsEquiv k _).symm.toLinearMap

omit [Fintype ι] in
theorem faceRingMap_mk (f : Finset ι → MvPolynomial ι k) :
    faceRingMap k K (Submodule.Quotient.mk f) = stanleyReisnerMk k K.faceIdeal (f ∅) := rfl

omit [Fintype ι] in
theorem faceRingMap_injective : Function.Injective (faceRingMap k K) := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_coboundaries_zero_iff.mpr hm)

omit [Fintype ι] in
theorem map_piece_partitionGrading {D : ℕ} {x : Fin D → MvPolynomial ι k}
    (hx : ∀ i, (x i).IsHomogeneous 1) (p : ℕ) :
    ((partitionGrading k K hx 0).piece p).map (faceRingMap k K) = facePiece k K p := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact ⟨homogeneousComponent p (f ∅), homogeneousComponent_mem _ _, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨Submodule.Quotient.mk fun _ => q, ⟨Submodule.Quotient.mk fun _ => q, ?_⟩, rfl⟩
    refine congrArg Submodule.Quotient.mk (funext fun ρ => ?_)
    exact (homogeneousComponent_of_mem hq).trans (ite_eq_left rfl)

omit [Fintype ι] in
theorem finrank_piece_partitionGrading {D : ℕ} {x : Fin D → MvPolynomial ι k}
    (hx : ∀ i, (x i).IsHomogeneous 1) (p : ℕ) :
    Module.finrank k ((partitionGrading k K hx 0).piece p) =
      Module.finrank k (facePiece k K p) := by
  rw [← map_piece_partitionGrading hx]
  exact (Submodule.equivMapOfInjective _ faceRingMap_injective _).finrank_eq

/-- The last homology of a strand of the face ring is a part of the quotient by the linear forms. -/
theorem finrank_strand_zero_self {D : ℕ} (Θ : Matrix (Fin D) ι k)
    (hx : ∀ i, (Θ.toMvPolynomial i).IsHomogeneous 1) (s : ℕ) :
    Module.finrank k ((strand (partitionGrading k K hx 0) s).homology s) =
      Module.finrank k (gradedPiece K Θ s) := by
  have := finite_quotProj_piece (isGradedSubmodule_coboundaries (k := k) (K := K) 0)
    Θ.toMvPolynomial hx s
  have hpar : ∀ i, paramMap K Θ (X i) = stanleyReisnerMk k K.faceIdeal (Θ.toMvPolynomial i) :=
    fun i => by rw [paramMap_apply, aeval_X]
  rw [strand_homology_self _ s ((paramQuotientMk K Θ).toLinearMap.comp (faceRingMap k K))]
  · rw [Submodule.map_comp, map_piece_partitionGrading, facePiece, ← Submodule.map_comp]
    rfl
  · intro m
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [LinearMap.comp_apply, faceRingMap_mk]
    refine paramQuotientMk_eq_zero_iff.trans ?_
    rw [paramIdeal, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      choose q hq using fun i => stanleyReisnerMk_surjective k K.faceIdeal (c i)
      refine ⟨fun i => Submodule.Quotient.mk fun _ => q i, faceRingMap_injective ?_⟩
      rw [faceRingMap_mk, ← hc, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← Submodule.Quotient.mk_smul, faceRingMap_mk, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        map_mul, hq, hpar, mul_comm]
    · rintro ⟨n, hn⟩
      choose q hq using fun i => Submodule.Quotient.mk_surjective _ (n i)
      refine ⟨fun i => stanleyReisnerMk k K.faceIdeal (q i ∅), ?_⟩
      rw [← faceRingMap_mk (K := K) f, hn, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← hq, ← Submodule.Quotient.mk_smul, faceRingMap_mk, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, map_mul, hpar, mul_comm]

/-! ### Schenzel's formula -/

/-- The coefficients of `(1 - X) ^ D`. -/
theorem coeff_one_sub_pow (D n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X : PowerSeries ℤ) ^ D) = (-1) ^ n * D.choose n := by
  induction D generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    rcases n with _ | n <;> simp
  | succ D ih =>
    rw [pow_succ, mul_sub, mul_one, map_sub, ih]
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_mul_X, ih, Nat.choose_succ_succ]
      push_cast
      ring

omit [LinearOrder ι] in
/-- The h-numbers as alternating sums of the values of the Hilbert function. -/
theorem sum_choose_mul_finrank_facePiece {D : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ D) (s : ℕ) :
    ∑ p ∈ range (s + 1), (-1 : ℤ) ^ p * (D.choose (s - p) * Module.finrank k (facePiece k K p)) =
      (-1) ^ s * K.hNumber D s := by
  have h := congrArg (PowerSeries.coeff s) (hilbertSeries_mul_one_sub_pow (R := k)
    (Set.toFinite K.faces) hd)
  rw [Polynomial.coeff_coe, coeff_hPolynomial, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [← h, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hps : p ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hp)
  rw [coeff_one_sub_pow, hilbertSeries, PowerSeries.coeff_mk]
  have h2 : (-1 : ℤ) ^ s = (-1) ^ p * (-1) ^ (s - p) := by rw [← pow_add]; congr 1; omega
  have h3 : ((-1 : ℤ) ^ (s - p)) * (-1) ^ (s - p) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [h2]
  linear_combination (-(-1 : ℤ) ^ p * D.choose (s - p) * Module.finrank k (facePiece k K p)) * h3

variable (k K) in
/-- The number `h'_s(K)`: the sum of the h-number `h_s(K)`, for faces with at most `D` vertices, and
of `(D choose s) · ∑_{p < s} (-1)^{s-p-1} dim H̃_{p-1}(K; k)`. -/
def schenzelNumber (D s : ℕ) : ℤ :=
  K.hNumber D s + D.choose s * ∑ p ∈ range s,
    (-1) ^ (s - p - 1) * (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ)

/-- **Schenzel's formula** (P. Schenzel, 1981). Let `K` be a pure complex of dimension `d` that is
Buchsbaum over the field `k`, and let `Θ` be a linear system of parameters of `k[K]`, that is,
`d + 1` linear forms whose restrictions span the linear forms on each face. Then
`dim (k[K] / Θ)_s = h_s(K) + (d+1 choose s) · ∑_{p < s} (-1)^{s-p-1} dim H̃_{p-1}(K; k)`. -/
theorem finrank_gradedPiece_of_isBuchsbaum (h : IsBuchsbaum k K) {d : ℕ} (hpure : K.IsPure d)
    (hne : K ≠ ⊥) {Θ : Matrix (Fin (d + 1)) ι k} (hΘ : ∀ σ ∈ K, SpansFace Θ σ) (s : ℕ) :
    (Module.finrank k (gradedPiece K Θ s) : ℤ) = schenzelNumber k K (d + 1) s := by
  have hx : ∀ i, (Θ.toMvPolynomial i).IsHomogeneous 1 := Matrix.toMvPolynomial_isHomogeneous Θ
  have hreg := isWeaklyRegular_partition h hpure hne hΘ
  have key := sum_finrank_strand (partitionGrading k K hx 0)
    (fun p => finite_quotProj_piece (isGradedSubmodule_coboundaries 0) _ hx p) s
  simp only [finrank_piece_partitionGrading] at key
  rw [sum_choose_mul_finrank_facePiece fun σ hσ => hpure.card_le hσ, sum_range_succ,
    finrank_strand_zero_self] at key
  have h1 : ∑ p ∈ range s, (-1 : ℤ) ^ p *
      Module.finrank k ((strand (partitionGrading k K hx 0) s).homology p) =
        ∑ p ∈ range s, (-1 : ℤ) ^ p * ((d + 1).choose s *
          Module.finrank k (homologyOfCard k (augFaces K) p)) := by
    refine sum_congr rfl fun p hp => ?_
    rw [finrank_strand_partition hx hreg 0 (mem_range.mp hp), Nat.zero_add]
    push_cast
    rfl
  rw [h1] at key
  have h2 : ((-1 : ℤ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h3 : ((d + 1).choose s : ℤ) * ∑ p ∈ range s,
      (-1) ^ (s - p - 1) * (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ) =
        -(-1) ^ s * ∑ p ∈ range s, (-1 : ℤ) ^ p * ((d + 1).choose s *
          Module.finrank k (homologyOfCard k (augFaces K) p)) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have h4 : (-1 : ℤ) ^ s = -((-1) ^ (s - p - 1) * (-1) ^ p) := by
      have hps := mem_range.mp hp
      have h6 : s = s - p - 1 + p + 1 := by omega
      conv_lhs => rw [h6, pow_succ, mul_neg_one]
      rw [pow_add]
    have h5 : ((-1 : ℤ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [h4]
    linear_combination (-((d + 1).choose s : ℤ) * (-1) ^ (s - p - 1) *
      Module.finrank k (homologyOfCard k (augFaces K) p)) * h5
  rw [schenzelNumber, h3]
  linear_combination (-(-1 : ℤ) ^ s) * key +
    (K.hNumber (d + 1) s - Module.finrank k (gradedPiece K Θ s) : ℤ) * h2

/-- **A lower bound from the homology.** In the situation of Schenzel's formula, for `s ≥ 1` the
dimension of `(k[K] / Θ)_s` is at least `(d+1 choose s) · dim H̃_{s-1}(K; k)`. -/
theorem choose_mul_finrank_le_gradedPiece (h : IsBuchsbaum k K) {d : ℕ} (hpure : K.IsPure d)
    (hne : K ≠ ⊥) {Θ : Matrix (Fin (d + 1)) ι k} (hΘ : ∀ σ ∈ K, SpansFace Θ σ) {s : ℕ}
    (hs : 0 < s) : (d + 1).choose s * Module.finrank k (homologyOfCard k (augFaces K) s) ≤
      Module.finrank k (gradedPiece K Θ s) := by
  have hx : ∀ i, (Θ.toMvPolynomial i).IsHomogeneous 1 := Matrix.toMvPolynomial_isHomogeneous Θ
  have h1 := choose_mul_finrank_le hx (isWeaklyRegular_partition h hpure hne hΘ) 0 hs
  rwa [finrank_strand_zero_self, Nat.zero_add] at h1

/-! ### Consequences for face numbers -/

/-- The numbers `h'_s(K)` do not depend on the field in a tower of fields. -/
theorem schenzelNumber_ringHom {k' : Type*} [Field k'] (φ : k →+* k') (D s : ℕ) :
    schenzelNumber k' K D s = schenzelNumber k K D s := by
  simp only [schenzelNumber, finrank_homologyOfCard_ringHom φ (isLowerSet_augFaces K)]

/-- A field extension with a linear system of parameters, for a Buchsbaum complex. -/
theorem exists_schenzelNumber_eq (h : IsBuchsbaum k K) {d : ℕ} (hpure : K.IsPure d) :
    ∃ Θ : Matrix (Fin (d + 1)) ι (AlgebraicClosure k), (∀ σ ∈ K, SpansFace Θ σ) ∧
      IsBuchsbaum (AlgebraicClosure k) K ∧
        ∀ s, schenzelNumber (AlgebraicClosure k) K (d + 1) s = schenzelNumber k K (d + 1) s := by
  obtain ⟨Θ, hΘ⟩ := exists_spansFace_of_infinite (ι := ι) (AlgebraicClosure k) (d + 1)
  exact ⟨Θ, fun σ hσ => hΘ σ (hpure.card_le hσ), h.ringHom (algebraMap k (AlgebraicClosure k)),
    schenzelNumber_ringHom (algebraMap k (AlgebraicClosure k)) (d + 1)⟩

/-- The numbers `h'_s(K)` of a Buchsbaum complex are nonnegative. -/
theorem schenzelNumber_nonneg (h : IsBuchsbaum k K) {d : ℕ} (hpure : K.IsPure d)
    (hne : K ≠ ⊥) (s : ℕ) : 0 ≤ schenzelNumber k K (d + 1) s := by
  obtain ⟨Θ, hΘ, h', heq⟩ := exists_schenzelNumber_eq h hpure
  rw [← heq, ← finrank_gradedPiece_of_isBuchsbaum h' hpure hne hΘ]
  exact Int.natCast_nonneg _

/-- The numbers `h'_s(K)` form an M-sequence if there is a linear system of parameters. -/
theorem exists_isMSequence_schenzelNumber_of_spansFace (h : IsBuchsbaum k K) {d : ℕ}
    (hpure : K.IsPure d) (hne : K ≠ ⊥) {Θ : Matrix (Fin (d + 1)) ι k}
    (hΘ' : ∀ σ ∈ K, SpansFace Θ σ) :
    ∃ a : ℕ → ℕ, GTheorem.IsMSequence a ∧ ∀ s, (a s : ℤ) = schenzelNumber k K (d + 1) s := by
  let f : MvPolynomial ι k →ₐ[k] ParamQuotient K Θ :=
    (paramQuotientMk K Θ).comp (stanleyReisnerMk k K.faceIdeal)
  let I : Ideal (MvPolynomial ι k) := RingHom.ker f
  have hrank : ∀ s, Module.finrank k (gradedPiece K Θ s) =
      Module.finrank k ((homogeneousSubmodule ι k s).map (I.restrictScalars k).mkQ) := by
    intro s
    let g : (MvPolynomial ι k ⧸ I.restrictScalars k) →ₗ[k] ParamQuotient K Θ :=
      (I.restrictScalars k).liftQ f.toLinearMap fun p hp => hp
    have hg : Function.Injective g := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ y
      exact (Submodule.Quotient.mk_eq_zero _).mpr hy
    rw [(Submodule.equivMapOfInjective g hg _).finrank_eq, ← Submodule.map_comp]
    rfl
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 := finrank_gradedPiece_of_isBuchsbaum h hpure hne hΘ' 0
    have h2 : gradedPiece K Θ 0 = ⊥ := by
      refine eq_bot_iff.mpr ?_
      rintro _ ⟨p, -, rfl⟩
      exact (RingHom.mem_ker (f := f)).mp (htop ▸ Submodule.mem_top : p ∈ I)
    rw [h2, finrank_bot] at h1
    simp [schenzelNumber] at h1
  refine ⟨_, GTheorem.isMSequence_finrank hI, fun s => ?_⟩
  rw [← finrank_gradedPiece_of_isBuchsbaum h hpure hne hΘ', hrank]

/-- **The numbers `h'_s(K)` of a Buchsbaum complex form an M-sequence.** -/
theorem exists_isMSequence_schenzelNumber (h : IsBuchsbaum k K) {d : ℕ} (hpure : K.IsPure d)
    (hne : K ≠ ⊥) :
    ∃ a : ℕ → ℕ, GTheorem.IsMSequence a ∧ ∀ s, (a s : ℤ) = schenzelNumber k K (d + 1) s := by
  obtain ⟨Θ, hΘ, h', heq⟩ := exists_schenzelNumber_eq h hpure
  obtain ⟨a, ha, has⟩ := exists_isMSequence_schenzelNumber_of_spansFace h' hpure hne hΘ
  exact ⟨a, ha, fun s => (has s).trans (heq s)⟩

/-- **Lower bounds for the h-numbers of a Buchsbaum complex** over a field: for `s ≥ 1`,
`h_s(K) ≥ (d+1 choose s) · ∑_{p ≤ s} (-1)^{s-p} dim H̃_{p-1}(K; k)`. -/
theorem choose_mul_sum_le_hNumber (h : IsBuchsbaum k K) {d : ℕ} (hpure : K.IsPure d) (hne : K ≠ ⊥)
    {s : ℕ} (hs : 0 < s) :
    (d + 1).choose s * ∑ p ∈ range (s + 1),
      (-1) ^ (s - p) * (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ) ≤
        K.hNumber (d + 1) s := by
  obtain ⟨Θ, hΘ, h', heq⟩ := exists_schenzelNumber_eq h hpure
  have h1 := choose_mul_finrank_le_gradedPiece h' hpure hne hΘ hs
  have h2 := finrank_gradedPiece_of_isBuchsbaum h' hpure hne hΘ s
  rw [finrank_homologyOfCard_ringHom (algebraMap k (AlgebraicClosure k)) (isLowerSet_augFaces K)]
    at h1
  rw [heq] at h2
  have h3 : (((d + 1).choose s * Module.finrank k (homologyOfCard k (augFaces K) s) : ℕ) : ℤ) ≤
      Module.finrank (AlgebraicClosure k) (gradedPiece K Θ s) := by exact_mod_cast h1
  rw [h2, schenzelNumber, Nat.cast_mul] at h3
  have h4 : ∑ p ∈ range s, (-1 : ℤ) ^ (s - p) *
      (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ) =
        -∑ p ∈ range s, (-1 : ℤ) ^ (s - p - 1) *
          (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h5 : s - p = s - p - 1 + 1 := by
      have := mem_range.mp hp
      omega
    conv_lhs => rw [h5, pow_succ]
    ring
  rw [sum_range_succ, h4, Nat.sub_self, pow_zero, one_mul, mul_add, mul_neg]
  linarith

/-- **Lower bounds for the h-numbers of a triangulated manifold.** Let `K` be a triangulation of a
topological manifold, pure of dimension `d`, and let `k` be a field. For `s ≥ 1`,
`h_s(K) ≥ (d+1 choose s) · ∑_{p ≤ s} (-1)^{s-p} dim H̃_{p-1}(K; k)`. -/
theorem choose_mul_sum_le_hNumber_of_chartedSpace {ι : Type} [Fintype ι] [LinearOrder ι] {k : Type}
    [Field k] {K : PreAbstractSimplicialComplex ι} {X : Type} [TopologicalSpace X]
    {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [T1Space X] (e : Nerve.Poly K ≃ₜ X)
    (hpure : K.IsPure d) (hne : K ≠ ⊥) {s : ℕ} (hs : 0 < s) :
    (d + 1).choose s * ∑ p ∈ range (s + 1),
      (-1) ^ (s - p) * (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ) ≤
        K.hNumber (d + 1) s :=
  choose_mul_sum_le_hNumber (LocalHomology.isBuchsbaum_of_chartedSpace (R := k) d e) hpure hne hs

end TopComb.FaceRingLocalCohomology
