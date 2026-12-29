module

public import Mathlib.Algebra.MvPolynomial.Supported
public import TopComb.FaceRing.KoszulHomology
public import TopComb.FaceRingLocalCohomology.Depth
public import TopComb.MonomialIdeals.Squarefree
public import TopComb.Shelling.NonpartitionableComplexes

/-!
# Stanley decompositions of face rings

Let `S = k[x_v]` be a polynomial ring over a field and `M` a multigraded `S`-module. A Stanley
decomposition of `M` is a decomposition of the vector space `M` as a direct sum of free modules
`k[X_i] m_i` of rank one over polynomial rings in some of the variables, with homogeneous elements
`m_i`. The Stanley depth of `M` is the largest `n` such that there is a decomposition in which every
`X_i` has at least `n` elements. R. P. Stanley asked whether the Stanley depth is at least the
depth.

* `TopComb.MonomialIdeals.IsStanleyDecomposition`, `TopComb.MonomialIdeals.stanleyDepth`.
* `TopComb.MonomialIdeals.isPartitionableComplex_of_isStanleyDecomposition`,
  `TopComb.MonomialIdeals.isStanleyDecomposition_of_isFacePartition`: decompositions of the
  face ring `k[K]` and partitions of the complex `K`.
* `TopComb.MonomialIdeals.natCast_le_stanleyDepth_iff`: **the Stanley depth of the face ring of a
  complex whose faces have at most `d` vertices is at least `d` if and only if the complex is
  partitionable** (J. Herzog, A. S. Jahan, S. Yassemi).
* `TopComb.MonomialIdeals.stanleyDepth_lt_faceDepth`: **a Cohen–Macaulay complex that is not
  partitionable has a face ring whose Stanley depth is smaller than its depth**.
* `TopComb.MonomialIdeals.stanleyDepth_glued_lt`: the example of A. M. Duval, B. Goeckner,
  C. J. Klivans and J. L. Martin.

## References

* A. M. Duval, B. Goeckner, C. J. Klivans, J. L. Martin, *A non-partitionable Cohen–Macaulay
  simplicial complex*, Adv. Math. 299 (2016), 381–395, arXiv:1504.04279.
* J. Herzog, A. Soleyman Jahan, S. Yassemi, *Stanley decompositions and partitionable simplicial
  complexes*, J. Algebraic Combin. 27 (2008), 113–125.
* R. P. Stanley, *Linear Diophantine equations and local cohomology*, Invent. Math. 68 (1982),
  175–193.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing

namespace TopComb.MonomialIdeals

variable {ι k M : Type*} [Field k]

/-! ### Stanley decompositions -/

section Definitions

variable [AddCommGroup M] [Module (MvPolynomial ι k) M]

variable [Module k M] [IsScalarTower k (MvPolynomial ι k) M] in
/-- The linear map from the direct sum of the polynomial rings `k[X_i]` in the variables in `X_i` to
the module `M` that maps `(p_i)` to the sum of the elements `p_i m_i`. -/
def stanleyMap {r : ℕ} (X : Fin r → Finset ι) (m : Fin r → M) :
    ((i : Fin r) → supported k (X i : Set ι)) →ₗ[k] M where
  toFun p := ∑ i, (p i : MvPolynomial ι k) • m i
  map_add' p q := by simp [add_smul, sum_add_distrib]
  map_smul' c p := by simp [smul_sum]

variable [Module k M] [IsScalarTower k (MvPolynomial ι k) M]

theorem stanleyMap_apply {r : ℕ} (X : Fin r → Finset ι) (m : Fin r → M)
    (p : (i : Fin r) → supported k (X i : Set ι)) :
    stanleyMap X m p = ∑ i, (p i : MvPolynomial ι k) • m i := rfl

/-- **Stanley decompositions.** Let `𝓜 a` be the homogeneous parts of the multigraded module `M`.
The homogeneous elements `m_i` and the sets `X_i` of variables form a Stanley decomposition if `M`
is the direct sum of the subspaces `k[X_i] m_i` and these are free `k[X_i]`-modules of rank one:
every element of `M` is the sum of elements `p_i m_i` with unique polynomials `p_i` in the variables
in `X_i`. -/
structure IsStanleyDecomposition (𝓜 : (ι →₀ ℕ) → Submodule k M) {r : ℕ} (X : Fin r → Finset ι)
    (m : Fin r → M) : Prop where
  homogeneous : ∀ i, ∃ a, m i ∈ 𝓜 a
  bijective : Function.Bijective (stanleyMap (k := k) X m)

/-- **The Stanley depth** of a multigraded module: the supremum of the numbers `n` such that there
is a Stanley decomposition in which all sets of variables have at least `n` elements. -/
def stanleyDepth (𝓜 : (ι →₀ ℕ) → Submodule k M) : ℕ∞ :=
  sSup {n | ∃ (r : ℕ) (X : Fin r → Finset ι) (m : Fin r → M), IsStanleyDecomposition 𝓜 X m ∧
    ∀ i, n ≤ #(X i)}

theorem natCast_le_stanleyDepth_iff_exists {𝓜 : (ι →₀ ℕ) → Submodule k M} {n : ℕ}
    (hn : n ≠ 0) : (n : ℕ∞) ≤ stanleyDepth 𝓜 ↔ ∃ (r : ℕ) (X : Fin r → Finset ι) (m : Fin r → M),
      IsStanleyDecomposition 𝓜 X m ∧ ∀ i, n ≤ #(X i) := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h1 : (n : ℕ∞) < stanleyDepth 𝓜 := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) h
    obtain ⟨m, ⟨r, X, y, hX, hm⟩, h2⟩ := lt_sSup_iff.1 h1
    exact ⟨r, X, y, hX, fun i => Nat.cast_lt.1 (lt_of_lt_of_le h2 (hm i))⟩
  · rintro ⟨r, X, m, h, hn⟩
    exact le_sSup ⟨r, X, m, h, fun i => Nat.cast_le.2 (hn i)⟩

end Definitions

/-! ### Decompositions of face rings -/

variable {K : PreAbstractSimplicialComplex ι}

theorem mk_monomial_eq_zero {a : ι →₀ ℕ} (ha : a.support ∉ augFaces K) (c : k) :
    stanleyReisnerMk k K.faceIdeal (monomial a c) = 0 := by
  classical
  refine mk_eq_zero_iff_coeff.2 fun m hm => ?_
  rw [coeff_monomial, ite_eq_right]
  rintro rfl
  exact ha hm

theorem mk_eq_mkQ (p : MvPolynomial ι k) :
    stanleyReisnerMk k K.faceIdeal p = (stanleyReisnerIdeal k K.faceIdeal).mkQ p := by
  rw [stanleyReisnerMk_def]
  rfl

theorem smul_mk (p q : MvPolynomial ι k) : p • stanleyReisnerMk k K.faceIdeal q =
    stanleyReisnerMk k K.faceIdeal (p * q) := by
  rw [mk_eq_mkQ, mk_eq_mkQ, ← smul_eq_mul, map_smul]

/-- The coefficients of the images under the map of a decomposition with the elements
`c_i x^{a_i}`. -/
theorem faceCoeff_stanleyMap {r : ℕ} (X : Fin r → Finset ι) (a : Fin r → ι →₀ ℕ) (c : Fin r → k)
    (p : (i : Fin r) → supported k (X i : Set ι)) {b : ι →₀ ℕ} (hb : b.support ∈ augFaces K) :
    faceCoeff K b
        (stanleyMap X (fun i => stanleyReisnerMk k K.faceIdeal (monomial (a i) (c i))) p) =
      ∑ i, if a i ≤ b then (p i : MvPolynomial ι k).coeff (b - a i) * c i else 0 := by
  rw [stanleyMap_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mk, faceCoeff_mk hb, coeff_mul_monomial']

theorem support_subset_of_mem_supported {W : Set ι} {p : MvPolynomial ι k}
    (hp : p ∈ supported k W) {b : ι →₀ ℕ} (hb : p.coeff b ≠ 0) : (b.support : Set ι) ⊆ W :=
  fun _ hv => mem_supported.1 hp
    (mem_coe.2 ((mem_vars_iff_mem_support _).2 ⟨b, mem_support_iff.2 hb, hv⟩))

theorem monomial_mem_supported {W : Set ι} {b : ι →₀ ℕ} (hb : (b.support : Set ι) ⊆ W) (c : k) :
    monomial b c ∈ supported k W := by
  rw [mem_supported]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rwa [vars_monomial hc]

/-- The image of the family with one entry that is a monomial. -/
theorem stanleyMap_single {r : ℕ} (X : Fin r → Finset ι) (a : Fin r → ι →₀ ℕ) (c : Fin r → k)
    (i : Fin r) {b : ι →₀ ℕ} (hb : (b.support : Set ι) ⊆ X i) (e : k) :
    stanleyMap X (fun i => stanleyReisnerMk k K.faceIdeal (monomial (a i) (c i)))
      (Pi.single i ⟨monomial b e, monomial_mem_supported hb e⟩) =
      stanleyReisnerMk k K.faceIdeal (monomial (b + a i) (e * c i)) := by
  rw [stanleyMap_apply, sum_eq_single i]
  · rw [Pi.single_eq_same, smul_mk, monomial_mul_monomial]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    exact zero_smul _ _
  · simp

/-- **From Stanley decompositions to partitions.** Let all faces of `K` have at most `d` vertices.
If the face ring `k[K]` has a Stanley decomposition in which every set of variables has at least `d`
elements, then `K` is partitionable. The squarefree monomials in `k[X_i] m_i` correspond to the
intervals. -/
theorem isPartitionableComplex_of_isStanleyDecomposition {d r : ℕ} (hd : ∀ σ ∈ K, #σ ≤ d)
    {X : Fin r → Finset ι} {m : Fin r → K.StanleyReisnerRing k}
    (h : IsStanleyDecomposition (ringQuotPiece (stanleyReisnerIdeal k K.faceIdeal)) X m)
    (hX : ∀ i, d ≤ #(X i)) : IsPartitionableComplex K d := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  -- the elements are multiples of monomials
  have hm : ∀ i, ∃ (a : ι →₀ ℕ) (c : k),
      stanleyReisnerMk k K.faceIdeal (monomial a c) = m i := by
    intro i
    obtain ⟨a, p, hp, h1⟩ := h.homogeneous i
    exact ⟨a, p.coeff a, by rw [← eq_monomial_of_mem_ringPiece hp, mk_eq_mkQ]; exact h1⟩
  choose a c hac using hm
  obtain rfl : (fun i => stanleyReisnerMk k K.faceIdeal (monomial (a i) (c i))) = m := funext hac
  obtain ⟨-, hinj, hsurj⟩ := h
  -- the products with monomials are not zero
  have hne : ∀ i (b : ι →₀ ℕ), (b.support : Set ι) ⊆ X i → (b + a i).support ∈ augFaces K ∧
      c i ≠ 0 := by
    intro i b hb
    have h1 : stanleyReisnerMk k K.faceIdeal (monomial (b + a i) (1 * c i)) ≠ 0 := by
      rw [← stanleyMap_single X a c i hb 1, Ne, map_eq_zero_iff _ hinj]
      intro h0
      have h2 := congrArg Subtype.val (congrFun h0 i)
      rw [Pi.single_eq_same] at h2
      exact one_ne_zero (monomial_eq_zero.1 h2)
    refine ⟨by_contra fun h2 => h1 (mk_monomial_eq_zero h2 _), fun h2 => h1 ?_⟩
    rw [h2, mul_zero, monomial_zero, map_zero]
  -- every monomial of the face ring lies in one summand
  have hun : ∀ b : ι →₀ ℕ, b.support ∈ augFaces K → ∃! i, a i ≤ b ∧ (b - a i).support ⊆ X i := by
    intro b hb
    obtain ⟨p, hp⟩ := hsurj (stanleyReisnerMk k K.faceIdeal (monomial b 1))
    have h1 := congrArg (faceCoeff K b) hp
    rw [faceCoeff_stanleyMap _ _ _ _ hb, faceCoeff_mk hb, coeff_monomial, ite_eq_left rfl] at h1
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
    obtain ⟨h2, h3⟩ := ite_ne_right_iff.1 hi
    have hi' : a i ≤ b ∧ (b - a i).support ⊆ X i :=
      ⟨h2, coe_subset.1 (support_subset_of_mem_supported (p i).2 (left_ne_zero_of_mul h3))⟩
    refine ⟨i, hi', ?_⟩
    have key : ∀ j (hj : a j ≤ b ∧ (b - a j).support ⊆ X j),
        stanleyMap X (fun i => stanleyReisnerMk k K.faceIdeal (monomial (a i) (c i)))
          (Pi.single j ⟨monomial (b - a j) (c j)⁻¹,
            monomial_mem_supported (coe_subset.2 hj.2) _⟩) =
        stanleyReisnerMk k K.faceIdeal (monomial b 1) := by
      intro j hj
      rw [stanleyMap_single X a c j (coe_subset.2 hj.2), tsub_add_cancel_of_le hj.1,
        inv_mul_cancel₀ (hne j 0 (by simp)).2]
    intro j hj
    by_contra hji
    have h4 := congrArg Subtype.val (congrFun (hinj ((key j hj).trans (key i hi').symm)) j)
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hji] at h4
    exact inv_ne_zero (hne j 0 (by simp)).2 (monomial_eq_zero.1 h4)
  -- the intervals of the summands that contain squarefree monomials
  let J := {i // ∀ v, a i v ≤ 1}
  have hR : ∀ i, (a i).support ⊆ X i ∧ #(X i) = d ∧ X i ∈ augFaces K := by
    intro i
    have h1 := (hne i (faceExp (X i)) (by rw [support_faceExp])).1
    have h2 : (faceExp (X i) + a i).support = X i ∪ (a i).support := by
      rw [Finsupp.support_add_eq_union, support_faceExp]
    rw [h2] at h1
    have h3 : #(X i ∪ (a i).support) ≤ d := by
      rcases h1 with h0 | h1
      · rw [h0]
        simp
      · exact hd _ h1
    have h4 : X i = X i ∪ (a i).support :=
      eq_of_subset_of_card_le subset_union_left (h3.trans (hX i))
    refine ⟨union_eq_left.1 h4.symm, le_antisymm ?_ (hX i), h4 ▸ h1⟩
    rw [h4]
    exact h3
  have hP : IsFacePartition K d (fun j : J => X j.1) fun j => (a j.1).support := by
    refine ⟨fun j => (hR j.1).2.1, fun j => (hR j.1).2.2, fun j => (hR j.1).1, fun σ hσ => ?_⟩
    obtain ⟨i, ⟨h1, h2⟩, h3⟩ := hun (faceExp σ) (by rwa [support_faceExp])
    have hi : ∀ v, a i v ≤ 1 := fun v => (h1 v).trans (by rw [faceExp_apply]; split_ifs <;> simp)
    have h4 : ∀ j : J, ((a j.1).support ⊆ σ ∧ σ ⊆ X j.1) ↔
        (a j.1 ≤ faceExp σ ∧ (faceExp σ - a j.1).support ⊆ X j.1) := by
      intro j
      have h5 := eq_faceExp_support j.2
      have h6 : a j.1 ≤ faceExp σ ↔ (a j.1).support ⊆ σ := by
        conv_lhs => rw [h5]
        rw [faceExp_le_iff, support_faceExp]
      rw [h6]
      refine and_congr_right fun _ => ?_
      have h7 : (faceExp σ - a j.1).support = σ \ (a j.1).support := by
        conv_lhs => rw [h5]
        exact support_faceExp_tsub
      rw [h7]
      constructor
      · exact fun h => sdiff_subset.trans h
      · intro h v hv
        by_cases hva : v ∈ (a j.1).support
        · exact (hR j.1).1 hva
        · exact h (mem_sdiff.2 ⟨hv, hva⟩)
    refine ⟨⟨i, hi⟩, (h4 _).2 ⟨h1, h2⟩, fun j hj => Subtype.ext (h3 _ ((h4 j).1 hj))⟩
  let _ : Fintype J := Fintype.ofFinite J
  let e := (Fintype.equivFin J).symm
  refine ⟨_, _, _, fun j => hP.card_eq (e j), fun j => hP.mem (e j), fun j => hP.subset (e j),
    fun σ hσ => ?_⟩
  obtain ⟨j, hj, hj'⟩ := hP.existsUnique σ hσ
  exact ⟨e.symm j, by simpa using hj, fun i hi => (Equiv.eq_symm_apply e).2 (hj' _ hi)⟩

/-- **From partitions to Stanley decompositions.** Let the intervals `[R_i, F_i]` be a partition of
`K`. Then the face ring is the direct sum of the spaces `k[F_i] x^{R_i}`. -/
theorem isStanleyDecomposition_of_isFacePartition {d r : ℕ} {F R : Fin r → Finset ι}
    (h : IsFacePartition K d F R) :
    IsStanleyDecomposition (ringQuotPiece (stanleyReisnerIdeal k K.faceIdeal)) F
      fun i => stanleyReisnerMk k K.faceIdeal (monomial (faceExp (R i)) 1) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  -- every monomial lies in one summand
  have hun : ∀ b : ι →₀ ℕ, b.support ∈ augFaces K → ∃! i,
      faceExp (R i) ≤ b ∧ (b - faceExp (R i)).support ⊆ F i := by
    intro b hb
    refine (existsUnique_congr fun i => ?_).1 (h.existsUnique b.support hb)
    rw [faceExp_le_iff]
    refine and_congr_right fun hR => ⟨fun h1 => Finsupp.support_tsub.trans h1, fun h1 v hv => ?_⟩
    by_cases hvR : v ∈ R i
    · exact h.subset i hvR
    · refine h1 (Finsupp.mem_support_iff.2 ?_)
      rw [Finsupp.tsub_apply, faceExp_apply, ite_eq_right hvR, tsub_zero]
      exact Finsupp.mem_support_iff.1 hv
  refine ⟨fun i => ⟨faceExp (R i), _, monomial_mem_ringPiece _ _, (mk_eq_mkQ _).symm⟩, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    refine funext fun i => Subtype.ext (MvPolynomial.ext _ _ fun b => ?_)
    change (p i : MvPolynomial ι k).coeff b = 0
    by_contra hne
    have hb := coe_subset.1 (support_subset_of_mem_supported (p i).2 hne)
    have hsup : (faceExp (R i) + b).support ⊆ F i := by
      rw [Finsupp.support_add_eq_union, support_faceExp]
      exact union_subset (h.subset i) hb
    have hface : (faceExp (R i) + b).support ∈ augFaces K := h.mem_of_subset hsup
    have h1 := congrArg (faceCoeff K (faceExp (R i) + b)) hp
    rw [map_zero, faceCoeff_stanleyMap F (fun i => faceExp (R i)) (fun _ => 1) p hface,
      sum_eq_single i, ite_eq_left le_self_add, mul_one,
      add_tsub_cancel_left] at h1
    · exact hne h1
    · intro j _ hj
      by_contra h2
      obtain ⟨h3, h4⟩ := ite_ne_right_iff.1 h2
      refine hj ((hun _ hface).unique ⟨h3, coe_subset.1
        (support_subset_of_mem_supported (p j).2 (left_ne_zero_of_mul h4))⟩ ⟨?_, ?_⟩)
      · exact le_self_add
      · rwa [add_tsub_cancel_left]
    · simp
  · rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro x -
    obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective k K.faceIdeal x
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    by_cases hb : b.support ∈ augFaces K
    · obtain ⟨i, ⟨h1, h2⟩, -⟩ := hun b hb
      refine ⟨_, (stanleyMap_single F (fun i => faceExp (R i)) (fun _ => 1) i (coe_subset.2 h2)
        (p.coeff b)).trans ?_⟩
      rw [tsub_add_cancel_of_le h1, mul_one]
    · rw [mk_monomial_eq_zero hb]
      exact Submodule.zero_mem _

/-- **Stanley depth and partitions** (J. Herzog, A. S. Jahan, S. Yassemi). Let all faces of the
complex `K` have at most `d` vertices. The Stanley depth of the face ring `k[K]` is at least `d` if
and only if `K` is partitionable with facets with `d` vertices. -/
theorem natCast_le_stanleyDepth_iff {d : ℕ} (hd : ∀ σ ∈ K, #σ ≤ d) :
    (d : ℕ∞) ≤ stanleyDepth (ringQuotPiece (stanleyReisnerIdeal k K.faceIdeal)) ↔
      IsPartitionableComplex K d := by
  rcases eq_or_ne d 0 with rfl | hd'
  · refine iff_of_true (by simp) ⟨1, fun _ => ∅, fun _ => ∅, fun _ => rfl, fun _ => .inl rfl,
      fun _ => subset_rfl, fun σ hσ => ⟨0, ⟨empty_subset _, ?_⟩, fun _ _ => Subsingleton.elim _ _⟩⟩
    rcases hσ with rfl | hσ
    · exact subset_rfl
    · exact (card_eq_zero.1 (Nat.le_zero.1 (hd σ hσ))).le
  rw [natCast_le_stanleyDepth_iff_exists hd']
  constructor
  · rintro ⟨r, X, m, h, hX⟩
    exact isPartitionableComplex_of_isStanleyDecomposition hd h hX
  · rintro ⟨r, F, R, h⟩
    exact ⟨r, F, _, isStanleyDecomposition_of_isFacePartition h, fun i => (h.card_eq i).ge⟩

/-- **Cohen–Macaulay complexes that are not partitionable and the Stanley depth.** Let `K` be a
Cohen–Macaulay complex of dimension `d`. If `K` is not partitionable, then the Stanley depth of its
face ring is smaller than the depth of the face ring. -/
theorem stanleyDepth_lt_faceDepth {k : Type} [Field k] [Fintype ι] [DecidableEq ι] {d : ℕ}
    (hd : ∀ σ ∈ K, #σ ≤ d + 1) (hσ : ∃ σ ∈ K, #σ = d + 1) (hK : IsCohenMacaulay k K)
    (hP : ¬ IsPartitionableComplex K (d + 1)) :
    stanleyDepth (ringQuotPiece (stanleyReisnerIdeal k K.faceIdeal)) <
      FaceRingLocalCohomology.faceDepth k K := by
  rw [(FaceRingLocalCohomology.faceDepth_eq_iff_isCohenMacaulay hd hσ).2 hK, ← not_le,
    natCast_le_stanleyDepth_iff hd]
  exact hP

/-- **The Stanley depth can be smaller than the depth** (A. M. Duval, B. Goeckner, C. J. Klivans,
J. L. Martin, arXiv:1504.04279). For the complex `C₃` with the f-vector `(1, 16, 71, 98, 42)`, the
depth of the face ring over a field is four and its Stanley depth is at most three. -/
theorem stanleyDepth_glued_lt {k : Type} [Field k] :
    let C := gluedCopies (ofFacets relativeFacets) relativeVertices (Fin 3)
    FaceRingLocalCohomology.faceDepth k C = 4 ∧
      stanleyDepth (ringQuotPiece (stanleyReisnerIdeal k C.faceIdeal)) < 4 := by
  intro C
  have hC : IsConstructible C 4 := isConstructible_glued
  have hK : IsCohenMacaulay k C := isCohenMacaulay_glued
  have hd : ∀ σ ∈ C, #σ ≤ 3 + 1 := fun σ hσ => by
    obtain ⟨τ, -, h1, h2⟩ := hC.exists_card_eq σ hσ
    exact (card_le_card h1).trans h2.le
  have hσ : ∃ σ ∈ C, #σ = 3 + 1 := by
    have h1 : {1} ∈ ofFacets relativeFacets := mem_ofFacets_iff.2 ⟨by simp, 0, by decide⟩
    obtain ⟨τ, h2, -, h3⟩ := hC.exists_card_eq _ (mem_gluedCopies.2 ⟨0, _, h1, rfl⟩)
    exact ⟨τ, h2, h3⟩
  have h1 := (FaceRingLocalCohomology.faceDepth_eq_iff_isCohenMacaulay hd hσ).2 hK
  have h2 := stanleyDepth_lt_faceDepth hd hσ hK (not_isPartitionableComplex_glued (by simp) _)
  rw [h1] at h2
  exact ⟨h1, h2⟩

end TopComb.MonomialIdeals
