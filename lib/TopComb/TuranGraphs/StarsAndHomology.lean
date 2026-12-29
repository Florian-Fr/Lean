module

public import TopComb.AlgebraicShifting.Betti
public import TopComb.TuranGraphs.Domination

/-!
# Domination of stars and homology

Let `F` be a family of subsets with `k` elements of `{1, …, n}`, and let `K(F)` be the simplicial
complex whose faces are all nonempty sets with fewer than `k` elements and the sets in `F`. The
*star* with center `v` is the family of all sets with `k` elements that contain `v`. The following
results are Proposition 2.5 in G. Kalai and E. Nevo, *Turán, involution and shifting*
(arXiv:1802.03648).

* `TopComb.TuranGraphs.dominates_star_iff`: for `k ≥ 2`, **the family `F` dominates a star if and
  only if the reduced rational homology of `K(F)` in dimension `k - 2` vanishes**;
* `TopComb.TuranGraphs.star_dominates_iff`: for `k ≥ 1`, **a star dominates `F` if and only if the
  reduced rational homology of `K(F)` in dimension `k - 1` vanishes**.

Both follow from `TopComb.TuranGraphs.rank_compoundMatrix_star`: the submatrix of the compound
matrix of the matrix of variables with rows in the star and columns in `F` has the same rank as the
boundary operator on the chains of dimension `k - 1` of `K(F)`.
-/

@[expose] public section

open Finset Module Submodule TopComb.AlgebraicShifting TopComb.SetChain

namespace TopComb.TuranGraphs

variable {n k : ℕ}

/-! ### The compound matrix and the exterior algebra -/

/-- The coordinates of the products of vectors in the exterior algebra are the entries of the
compound matrix. -/
theorem repr_basis_eq_compoundMatrix {L M : Type*} [Field L] [AddCommGroup M] [Module L M]
    (e f : Basis (Fin n) L M) (S T : {S : Finset (Fin n) // #S = k}) :
    e.ExteriorAlgebra.repr (f.ExteriorAlgebra S.1) T.1 =
      compoundMatrix (Matrix.of fun i j => e.repr (f i) j) k S T := by
  let s : Set.powersetCard (Fin n) k := ⟨S.1, S.2⟩
  let t : Set.powersetCard (Fin n) k := ⟨T.1, T.2⟩
  have h1 : f.ExteriorAlgebra S.1 = ∑ u, (e.exteriorPower k).repr (f.exteriorPower k s) u •
      e.ExteriorAlgebra u.1 := by
    have h2 := congrArg (Submodule.subtype _) ((e.exteriorPower k).sum_repr (f.exteriorPower k s))
    rw [map_sum] at h2
    refine (ExteriorAlgebra.basis_eq_coe_basis f s).trans (h2.symm.trans ?_)
    refine sum_congr rfl fun u _ => ?_
    rw [map_smul]
    exact congrArg _ (ExteriorAlgebra.basis_eq_coe_basis e u).symm
  rw [h1, map_sum, Finsupp.finsetSum_apply, sum_eq_single t]
  · rw [map_smul, Finsupp.smul_apply, Basis.repr_self]
    change _ • Finsupp.single T.1 (1 : L) T.1 = _
    rw [Finsupp.single_eq_same, smul_eq_mul, mul_one, exteriorPower.basis_repr_apply,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti]
    rfl
  · intro u _ hu
    rw [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_of_ne', smul_zero]
    exact fun h => hu (Subtype.ext h)
  · exact fun h => (h (mem_univ _)).elim

/-- Permuting the rows of a matrix permutes the rows of the compound matrix up to signs. -/
theorem exists_compoundMatrix_permute {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (τ : Equiv.Perm (Fin n)) (S : {S : Finset (Fin n) // #S = k}) :
    ∃ ε : ℤˣ, ∀ T, compoundMatrix (A.submatrix τ id) k S T =
      ε • compoundMatrix A k ⟨S.1.map τ.toEmbedding, (card_map _).trans S.2⟩ T := by
  have hS' : #(S.1.map τ.toEmbedding) = k := (card_map _).trans S.2
  let π : Fin k ≃ Fin k := (S.1.orderIsoOfFin S.2).toEquiv.trans
    ((τ.subtypeEquiv fun x => (by simp : x ∈ S.1 ↔ τ x ∈ S.1.map τ.toEmbedding)).trans
      ((S.1.map τ.toEmbedding).orderIsoOfFin hS').toEquiv.symm)
  have hπ : ∀ i, (S.1.map τ.toEmbedding).orderEmbOfFin hS' (π i) = τ (S.1.orderEmbOfFin S.2 i) := by
    intro i
    rw [← coe_orderIsoOfFin_apply, ← coe_orderIsoOfFin_apply]
    simp [π]
  refine ⟨Equiv.Perm.sign π, fun T => ?_⟩
  have h1 := Matrix.det_permute π (A.submatrix ((S.1.map τ.toEmbedding).orderEmbOfFin hS')
    (T.1.orderEmbOfFin T.2))
  rw [compoundMatrix, Matrix.of_apply, compoundMatrix, Matrix.of_apply, Units.smul_def,
    zsmul_eq_mul, ← h1]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, hπ]

/-! ### The rank for a star -/

/-- The star with center `v`: the sets with `k` elements that contain `v`. -/
def star (k : ℕ) (v : Fin n) : Finset {S : Finset (Fin n) // #S = k} := univ.filter fun S => v ∈ S.1

theorem mem_star {v : Fin n} {S : {S : Finset (Fin n) // #S = k}} : S ∈ star k v ↔ v ∈ S.1 := by
  rw [star, mem_filter, and_iff_right (mem_univ _)]

/-- The star has `(n - 1).choose (k - 1)` elements. -/
theorem card_star (v : Fin n) : #(star (k + 1) v) = (n - 1).choose k := by
  have h1 : #((univ.erase v).powersetCard k) = (n - 1).choose k := by
    rw [card_powersetCard, card_erase_of_mem (mem_univ v), card_fin]
  rw [← h1]
  refine card_bij' (fun S _ => S.1.erase v) (fun T hT => ⟨insert v T, ?_⟩) (fun S hS => ?_)
    (fun T hT => ?_) (fun S hS => ?_) fun T hT => ?_
  · rw [mem_powersetCard] at hT
    rw [card_insert_of_notMem fun h => (mem_erase.mp (hT.1 h)).1 rfl, hT.2]
  · rw [mem_powersetCard, card_erase_of_mem (mem_star.mp hS), S.2]
    exact ⟨erase_subset_erase _ (subset_univ _), rfl⟩
  · exact mem_star.mpr (mem_insert_self _ _)
  · exact Subtype.ext (insert_erase (mem_star.mp hS))
  · rw [mem_powersetCard] at hT
    exact erase_insert fun h => (mem_erase.mp (hT.1 h)).1 rfl

/-- The simplicial complex `K(F)`: its faces are all nonempty sets with fewer than `k` elements and
the sets in `F`. -/
def familyComplex (F : Finset {S : Finset (Fin n) // #S = k}) :
    PreAbstractSimplicialComplex (Fin n) where
  faces := {S | S.Nonempty ∧ (#S < k ∨ ∃ h : #S = k, ⟨S, h⟩ ∈ F)}
  isRelLowerSet_faces := fun S ⟨hS, h⟩ => ⟨hS, fun T hT hne => ⟨hne, by
    rcases (card_le_card hT).lt_or_eq with h1 | h1
    · rcases h with h | ⟨h, -⟩ <;> exact .inl (by omega)
    · rw [eq_of_subset_of_card_le hT h1.ge]
      exact h⟩⟩

theorem mem_faces_familyComplex_of_lt {F : Finset {S : Finset (Fin n) // #S = k}} {j : ℕ}
    (hj : j < k) {S : Finset (Fin n)} : S ∈ faces (augFaces (familyComplex F)) j ↔ #S = j := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact empty_mem_augFaces
  · exact .inr ⟨hS, .inl (by omega)⟩

theorem faces_familyComplex_self (hk : 0 < k) (F : Finset {S : Finset (Fin n) // #S = k}) :
    faces (augFaces (familyComplex F)) k =
      Subtype.val '' (F : Set {S : Finset (Fin n) // #S = k}) := by
  ext S
  constructor
  · rintro ⟨rfl | ⟨-, h | ⟨h, hS⟩⟩, h1⟩
    · rw [card_empty] at h1
      omega
    · omega
    · exact ⟨_, hS, rfl⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨.inr ⟨card_pos.mp (by rw [S.2]; exact hk), .inr ⟨S.2, hS⟩⟩, S.2⟩

theorem faces_familyComplex_of_gt {F : Finset {S : Finset (Fin n) // #S = k}} {j : ℕ} (hj : k < j) :
    faces (augFaces (familyComplex F)) j = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro S ⟨rfl | ⟨-, h | ⟨h, -⟩⟩, h1⟩
  · rw [card_empty] at h1
    omega
  · omega
  · omega

/-- The rank for a star does not depend on the center. -/
theorem rank_star_le (F : Finset {S : Finset (Fin n) // #S = k}) (v w : Fin n) :
    ((compoundMatrix (genericMatrix ℚ (Fin n)) k).submatrix (fun S : star k v => S.1)
      fun T : F => T.1).rank ≤
    ((compoundMatrix (genericMatrix ℚ (Fin n)) k).submatrix (fun S : star k w => S.1)
      fun T : F => T.1).rank := by
  let τ := Equiv.swap v w
  rw [← rank_map_eq_of_field _ (rowPermutation (k := ℚ) τ), ← Matrix.submatrix_map,
    compoundMatrix_map]
  have h1 : (genericMatrix ℚ (Fin n)).map (rowPermutation (k := ℚ) τ) =
      (genericMatrix ℚ (Fin n)).submatrix τ id := by
    ext i j
    exact rowPermutation_genericMatrix τ i j
  rw [h1, Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  refine Submodule.finrank_mono (span_le.mpr ?_)
  rintro - ⟨S, rfl⟩
  obtain ⟨ε, hε⟩ := exists_compoundMatrix_permute (genericMatrix ℚ (Fin n)) τ S.1
  have hS : (⟨S.1.1.map τ.toEmbedding, (card_map _).trans S.1.2⟩ :
      {S : Finset (Fin n) // #S = k}) ∈ star k w := by
    rw [mem_star]
    exact mem_map.mpr ⟨v, mem_star.mp S.2, Equiv.swap_apply_left v w⟩
  have h2 : ((compoundMatrix ((genericMatrix ℚ (Fin n)).submatrix τ id) k).submatrix
      (fun S : star k v => S.1) fun T : F => T.1).row S = ε • ((compoundMatrix (genericMatrix ℚ
        (Fin n)) k).submatrix (fun S : star k w => S.1) fun T : F => T.1).row ⟨_, hS⟩ :=
    funext fun T => hε T.1
  rw [h2]
  rw [SetLike.mem_coe, Units.smul_def]
  refine zsmul_mem (subset_span ?_) _
  exact ⟨_, rfl⟩

/-- **The rank for a star is the rank of the boundary operator.** -/
theorem rank_compoundMatrix_star (F : Finset {S : Finset (Fin n) // #S = k + 1})
    {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : faces (augFaces K) (k + 1) = Subtype.val '' (F : Set {S : Finset (Fin n) // #S = k + 1}))
    (v : Fin n) :
    ((compoundMatrix (genericMatrix ℚ (Fin n)) (k + 1)).submatrix (fun S : star (k + 1) v => S.1)
      fun T : F => T.1).rank =
    finrank ℚ ((Finsupp.supported ℚ ℚ (faces (augFaces K) (k + 1))).map (bd ℚ)) := by
  obtain ⟨w, hw⟩ : ∃ w : Fin n, IsBot w := by
    have : Nonempty (Fin n) := ⟨v⟩
    exact Finite.exists_min id
  rw [le_antisymm (rank_star_le F v w) (rank_star_le F w v)]
  let L := GenericField ℚ (Fin n)
  let e : Basis (Fin n) L (Fin n → L) := Pi.basisFun L (Fin n)
  let f := genericBasis ℚ (Fin n)
  have hfin : Module.Finite L (ExteriorAlgebra L (Fin n → L)) :=
    Module.Finite.of_basis e.ExteriorAlgebra
  have hcoord : ∀ S T : {S : Finset (Fin n) // #S = k + 1}, e.ExteriorAlgebra.repr
      (f.ExteriorAlgebra S.1) T.1 = compoundMatrix (genericMatrix ℚ (Fin n)) (k + 1) S T := by
    intro S T
    rw [repr_basis_eq_compoundMatrix]
    have h : (Matrix.of fun i j => e.repr (f i) j) = genericMatrix ℚ (Fin n) := by
      ext i j
      rw [Matrix.of_apply, Pi.basisFun_repr, genericBasis_apply]
    rw [h]
  let J : Set (Finset (Fin n)) := {S | #S = k + 1 ∧ w ∈ S}
  have h1 := finrank_map_bd_eq_ncard (e := e) (f := f) (K := K)
    ((algebraMap (MvPolynomial (Fin n × Fin n) ℚ) L).comp MvPolynomial.C) hw (fun i => by
      rw [Pi.basisFun_repr, genericBasis_apply, genericMatrix_apply]
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero _)) k
  have h2 := finrank_map_mkQ_span_lex (e := e) (f := f) (K := K) (d := k + 1) (J := J)
    (fun _ h => h.1) (by
      rintro S ⟨-, hS⟩ T hT ⟨a, haT, haS, ha⟩
      refine ⟨hT, ?_⟩
      rcases (hw a).lt_or_eq with h | rfl
      · exact (ha w h).mpr hS
      · exact haT)
  have h3 : augFaces (exteriorShift e f K) ∩ J =
      {S | S ∈ faces (augFaces (exteriorShift e f K)) (k + 1) ∧ w ∈ S} := by
    ext S
    exact (and_assoc (b := #S = k + 1)).symm
  rw [h1, ← h3, ← h2]
  let U := span L (f.ExteriorAlgebra '' J)
  let g : ExteriorAlgebra L (Fin n → L) →ₗ[L] F → L :=
    LinearMap.pi fun T => Finsupp.lapply T.1.1 ∘ₗ e.ExteriorAlgebra.repr.toLinearMap
  have hg : ∀ x T, g x T = e.ExteriorAlgebra.repr x T.1.1 := fun _ _ => rfl
  have hU : U ≤ span L (e.ExteriorAlgebra '' {S | #S = k + 1}) := by
    rw [span_basis_card_eq, ← span_basis_card_eq f]
    exact span_mono (Set.image_mono fun S hS => hS.1)
  have hker : U ⊓ LinearMap.ker g = U ⊓ LinearMap.ker (exteriorFaceIdeal e K).mkQ := by
    ext x
    rw [Submodule.mem_inf, Submodule.mem_inf, and_congr_right_iff]
    intro hx
    have h4 := (e.ExteriorAlgebra.mem_span_image).mp (hU hx)
    rw [LinearMap.mem_ker, ker_mkQ, exteriorFaceIdeal, Basis.mem_span_image]
    constructor
    · intro h S hS hSK
      have h5 : S ∈ faces (augFaces K) (k + 1) := ⟨hSK, h4 hS⟩
      rw [hK] at h5
      obtain ⟨T, hT, rfl⟩ := h5
      exact Finsupp.mem_support_iff.mp hS (congrFun h ⟨T, hT⟩)
    · intro h
      ext T
      rw [hg]
      by_contra h5
      have h6 : T.1.1 ∈ faces (augFaces K) (k + 1) := hK ▸ ⟨T.1, T.2, rfl⟩
      exact h (Finsupp.mem_support_iff.mpr h5) h6.1
  have h4 := finrank_map_add_finrank_inf_ker U g
  have h5 := finrank_map_add_finrank_inf_ker U (exteriorFaceIdeal e K).mkQ
  rw [hker] at h4
  have h6 : U.map g = span L (Set.range ((compoundMatrix (genericMatrix ℚ (Fin n))
      (k + 1)).submatrix (fun S : star (k + 1) w => S.1) fun T : F => T.1).row) := by
    rw [Submodule.map_span, ← Set.image_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact ⟨⟨⟨S, hS.1⟩, mem_star.mpr hS.2⟩, funext fun T => (hcoord ⟨S, hS.1⟩ T.1).symm⟩
    · rintro ⟨S, rfl⟩
      exact ⟨S.1.1, ⟨S.1.2, mem_star.mp S.2⟩, funext fun T => hcoord S.1 T.1⟩
  rw [Matrix.rank_eq_finrank_span_row, ← h6]
  change finrank L (U.map g) = finrank L (U.map (exteriorFaceIdeal e K).mkQ)
  omega

/-! ### Proposition 2.5 -/

/-- The rank of the boundary operator on the chains of dimension `k` of a full simplex. -/
theorem finrank_map_bd_of_forall {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : ∀ S : Finset (Fin n), S ∈ faces (augFaces K) (k + 1) ↔ #S = k + 1) (v : Fin n) :
    finrank ℚ ((Finsupp.supported ℚ ℚ (faces (augFaces K) (k + 1))).map (bd ℚ)) =
      (n - 1).choose k := by
  rw [← rank_compoundMatrix_star univ (by
    ext S
    rw [hK]
    exact ⟨fun h => ⟨⟨S, h⟩, mem_univ _, rfl⟩, fun ⟨T, _, h⟩ => h ▸ T.2⟩) v]
  exact (dominates_of_subset (subset_univ (star (k + 1) v))).trans (card_star v)

/-- **G. Kalai, E. Nevo, *Turán, involution and shifting* (arXiv:1802.03648), Proposition 2.5(i).**
A family `F` of sets with `k + 2` elements dominates a star if and only if the reduced rational
homology of `K(F)` in dimension `k` vanishes. -/
theorem dominates_star_iff (F : Finset {S : Finset (Fin n) // #S = k + 2}) (v : Fin n) :
    Dominates F (star (k + 2) v) ↔
      Subsingleton (RedHom ℚ (augFaces (familyComplex F)) k) := by
  have h1 := finrank_redHom_add_add (K := familyComplex F) ℚ k
  have h2 := finrank_map_bd_of_forall (k := k) (K := familyComplex F)
    (fun S => mem_faces_familyComplex_of_lt (by omega)) v
  have h3 := rank_compoundMatrix_star F (faces_familyComplex_self (by omega) F) v
  have h4 : (faces (augFaces (familyComplex F)) (k + 1)).ncard = n.choose (k + 1) := by
    have h5 : faces (augFaces (familyComplex F)) (k + 1) =
        ((univ : Finset (Fin n)).powersetCard (k + 1) : Set (Finset (Fin n))) := by
      ext S
      rw [mem_faces_familyComplex_of_lt (by omega), mem_coe, mem_powersetCard,
        and_iff_right (subset_univ S)]
    rw [h5, Set.ncard_coe_finset, card_powersetCard, card_fin]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := v.isLt; omega⟩
  obtain ⟨r, hr⟩ : ∃ r, r = finrank ℚ
    ((Finsupp.supported ℚ ℚ (faces (augFaces (familyComplex F)) (k + 2))).map (bd ℚ)) := ⟨_, rfl⟩
  rw [h4, h2, ← hr] at h1
  have h6 : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) := Nat.choose_succ_succ' m k
  have h7 : (m + 1 - 1).choose k = m.choose k := rfl
  have h8 : Dominates F (star (k + 2) v) ↔ r = m.choose (k + 1) := by
    rw [Dominates, card_star, h3, hr]
    rfl
  rw [h8, ← finrank_zero_iff (R := ℚ)]
  omega

/-- **G. Kalai, E. Nevo, *Turán, involution and shifting* (arXiv:1802.03648), Proposition 2.5(ii).**
A star dominates a family `F` of sets with `k + 1` elements if and only if the reduced rational
homology of `K(F)` in dimension `k` vanishes. -/
theorem star_dominates_iff (F : Finset {S : Finset (Fin n) // #S = k + 1}) (v : Fin n) :
    Dominates (star (k + 1) v) F ↔ Subsingleton (RedHom ℚ (augFaces (familyComplex F)) k) := by
  have h1 := finrank_redHom_add_add (K := familyComplex F) ℚ k
  have h3 := rank_compoundMatrix_star F (faces_familyComplex_self (by omega) F) v
  have h4 : (faces (augFaces (familyComplex F)) (k + 1)).ncard = #F := by
    rw [faces_familyComplex_self (by omega), Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_coe_finset]
  let ω : GenericField ℚ (Fin n) →+* GenericField ℚ (Fin n) :=
    (IsFractionRing.ringEquivOfRingEquiv (K := GenericField ℚ (Fin n))
      (L := GenericField ℚ (Fin n))
      (MvPolynomial.renameEquiv ℚ (Equiv.prodComm (Fin n) (Fin n))).toRingEquiv).toRingHom
  have hω : (genericMatrix ℚ (Fin n)).map ω = (genericMatrix ℚ (Fin n)).transpose := by
    ext i j
    rw [Matrix.map_apply, Matrix.transpose_apply, genericMatrix_apply, genericMatrix_apply]
    refine (IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _).trans (congrArg _ ?_)
    exact (MvPolynomial.renameEquiv_apply ℚ _ _).trans (MvPolynomial.rename_X _ _)
  have h5 : ((compoundMatrix (genericMatrix ℚ (Fin n)) (k + 1)).submatrix (fun S : F => S.1)
      fun T : star (k + 1) v => T.1).rank = ((compoundMatrix (genericMatrix ℚ (Fin n))
        (k + 1)).submatrix (fun S : star (k + 1) v => S.1) fun T : F => T.1).rank := by
    rw [← rank_map_eq_of_field ((compoundMatrix (genericMatrix ℚ (Fin n)) (k + 1)).submatrix
      (fun S : star (k + 1) v => S.1) fun T : F => T.1) ω, ← Matrix.submatrix_map,
      compoundMatrix_map, hω, ← Matrix.rank_transpose]
    congr 1
    ext S T
    exact (Matrix.det_transpose _).symm
  rw [faces_familyComplex_of_gt (j := k + 2) (by omega), Finsupp.supported_empty,
    Submodule.map_bot, finrank_bot, h4, ← h3, add_zero] at h1
  rw [← finrank_zero_iff (R := ℚ), Dominates, h5]
  omega

end TopComb.TuranGraphs
