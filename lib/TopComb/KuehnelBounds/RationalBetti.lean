module

public import TopComb.FaceRingLocalCohomology.FieldExtension
public import TopComb.ManifoldFaceNumbers.HomologyManifold
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Betti numbers in characteristic zero and in positive characteristic

The boundary operators of a finite simplicial complex are given by integer matrices. The rank of an
integer matrix over a field of characteristic zero is at least its rank over every other field.

* `TopComb.KuehnelBounds.rank_map_intCast_le`: the comparison of the ranks.
* `TopComb.KuehnelBounds.finrank_homologyOfCard_le_of_charZero`: **the reduced Betti numbers over a
  field of characteristic zero are at most the reduced Betti numbers over every field**.
* `TopComb.KuehnelBounds.isGorensteinStar_of_charZero`,
  `TopComb.KuehnelBounds.isHomologyManifold_of_charZero`: a complex that is Gorenstein*, or a closed
  homology manifold, over some field has the same property over all fields of characteristic zero.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.SetChain
  TopComb.FaceRing TopComb.FaceRingLocalCohomology TopComb.MonomialIdeals
  TopComb.ManifoldFaceNumbers

namespace TopComb.KuehnelBounds

/-! ### Ranks of integer matrices -/

section Rank

variable {m n : Type*} [Finite m] [Fintype n]

/-- The rank of an integer matrix over a field is at most its rank over the integers. -/
theorem rank_map_intCast_le_rank (A : Matrix m n ℤ) (k : Type*) [Field k] :
    (A.map (Int.cast : ℤ → k)).rank ≤ A.rank := by
  have := Fintype.ofFinite m
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  set R := Submodule.span ℤ (Set.range A.col) with hR
  let b := Module.finBasis ℤ R
  let c : (m → ℤ) →ₗ[ℤ] (m → k) := LinearMap.compLeft (Int.castAddHom k).toIntLinearMap m
  have hc : ∀ x i, c x i = (x i : k) := fun _ _ => rfl
  have hle : Submodule.span k (Set.range (A.map (Int.cast : ℤ → k)).col) ≤
      Submodule.span k (Set.range fun i => c (b i)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have h1 : A.col j ∈ R := Submodule.subset_span ⟨j, rfl⟩
    have h2 := congrArg (fun x : R => c x) (b.sum_repr ⟨_, h1⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h2
    have h3 : (A.map (Int.cast : ℤ → k)).col j = c (A.col j) := rfl
    rw [SetLike.mem_coe, h3, ← h2]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul k]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine (Submodule.finrank_mono hle).trans ((finrank_range_le_card _).trans ?_)
  rw [Fintype.card_fin]

/-- The rank of an integer matrix over a field of characteristic zero is its rank over the
integers. -/
theorem rank_map_intCast_of_charZero (A : Matrix m n ℤ) (F : Type*) [Field F] [CharZero F] :
    (A.map (Int.cast : ℤ → F)).rank = A.rank := by
  have := Fintype.ofFinite m
  refine (rank_map_intCast_le_rank A F).antisymm ?_
  have hF : (A.map (Int.cast : ℤ → F)).rank = (A.map (Int.cast : ℤ → ℚ)).rank := by
    rw [← Matrix.rank_map (A.map (Int.cast : ℤ → ℚ)) (algebraMap ℚ F), Matrix.map_map]
    congr 2
    ext z
    simp
  rw [hF, Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  set R := Submodule.span ℤ (Set.range A.col) with hR
  let b := Module.finBasis ℤ R
  let c : (m → ℤ) →ₗ[ℤ] (m → ℚ) := LinearMap.compLeft (Int.castAddHom ℚ).toIntLinearMap m
  have hcinj : LinearMap.ker c = ⊥ := LinearMap.ker_eq_bot.mpr fun x y h => funext fun i =>
    Int.cast_injective (α := ℚ) (congrFun h i)
  have hli : LinearIndependent ℚ fun i => c (b i) := by
    refine (LinearIndependent.iff_fractionRing ℤ ℚ).mp ?_
    exact (b.linearIndependent.map' R.subtype R.ker_subtype).map' c hcinj
  have hle : Submodule.span ℚ (Set.range fun i => c (b i)) ≤
      Submodule.span ℚ (Set.range (A.map (Int.cast : ℤ → ℚ)).col) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h1 : R ≤ ((Submodule.span ℚ (Set.range (A.map (Int.cast : ℤ → ℚ)).col)).restrictScalars
        ℤ).comap c := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span (s := Set.range (A.map (Int.cast : ℤ → ℚ)).col) ⟨j, rfl⟩
    exact h1 (b i).2
  have h2 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h2
  rw [← h2]
  exact Submodule.finrank_mono hle

/-- **The rank of an integer matrix over a field of characteristic zero is at least its rank over
every field.** -/
theorem rank_map_intCast_le (A : Matrix m n ℤ) (k F : Type*) [Field k] [Field F] [CharZero F] :
    (A.map (Int.cast : ℤ → k)).rank ≤ (A.map (Int.cast : ℤ → F)).rank :=
  (rank_map_intCast_le_rank A k).trans_eq (rank_map_intCast_of_charZero A F).symm

end Rank

/-! ### Betti numbers -/

section Betti

variable {ι : Type*} [LinearOrder ι] [Finite ι] (k F : Type*) [Field k] [Field F] [CharZero F]

/-- The matrix of the boundary operator with integer coefficients. -/
def intBoundaryMatrix (T : Set (Finset ι)) : Matrix (Finset ι) T ℤ :=
  .of fun t s => ∑ v ∈ s.1, if s.1.erase v = t then sgn ℤ s.1 v else 0

omit [Finite ι] in
theorem boundaryMatrix_eq_map (T : Set (Finset ι)) :
    boundaryMatrix k T = (intBoundaryMatrix T).map (Int.cast : ℤ → k) := by
  ext t s
  simp only [boundaryMatrix, intBoundaryMatrix, Matrix.of_apply, Matrix.map_apply, bdFace_apply,
    Int.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp [sgn]

/-- **Betti numbers in characteristic zero.** The reduced Betti numbers of a finite complex over a
field of characteristic zero are at most the reduced Betti numbers over every other field. -/
theorem finrank_homologyOfCard_le_of_charZero {S : Set (Finset ι)} (hS : IsLowerSet S) (j : ℕ) :
    Module.finrank F (homologyOfCard F S j) ≤ Module.finrank k (homologyOfCard k S j) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ T : Set (Finset ι), Module.finrank k ((Finsupp.supported k k T).map (bd k)) ≤
      Module.finrank F ((Finsupp.supported F F T).map (bd F)) := fun T => by
    have := Fintype.ofFinite T
    rw [finrank_boundaries_eq_rank, finrank_boundaries_eq_rank, boundaryMatrix_eq_map,
      boundaryMatrix_eq_map]
    exact rank_map_intCast_le _ k F
  have h1 := finrank_homologyOfCard_add (k := k) hS j
  have h2 := finrank_homologyOfCard_add (k := F) hS j
  have h3 := key (faces S j)
  have h4 := key (faces S (j + 1))
  omega

end Betti

/-! ### Homology spheres and homology manifolds -/

section Manifolds

variable {ι : Type*} [Finite ι] {k : Type*} [Field k] (F : Type*) [Field F] [CharZero F]
  {K : PreAbstractSimplicialComplex ι}

/-- If the reduced homology over some field vanishes below a degree, then it vanishes there over
all fields of characteristic zero. -/
theorem isAcyclicBelow_of_charZero {m : ℕ} (h : IsAcyclicBelow k K m) : IsAcyclicBelow F K m := by
  intro o j hj
  rw [← finrank_homologyOfCard_eq_zero_iff]
  have h1 := finrank_homologyOfCard_le_of_charZero k F (isLowerSet_augFaces K) j
  rw [finrank_homologyOfCard_eq_zero_iff.mpr (h o j hj)] at h1
  exact Nat.le_zero.mp h1

variable [DecidableEq ι] {d : ℕ}

/-- A complex that is Gorenstein* over some field is Gorenstein* over all fields of characteristic
zero. -/
theorem isGorensteinStar_of_charZero (h : IsGorensteinStar k K d) : IsGorensteinStar F K d := by
  rw [isGorensteinStar_iff_eulerChar] at h ⊢
  exact ⟨h.1, fun σ hσ => ⟨isAcyclicBelow_of_charZero F (h.2 σ hσ).1, (h.2 σ hσ).2⟩⟩

/-- A closed homology manifold over some field is a closed homology manifold over all fields of
characteristic zero. -/
theorem isHomologyManifold_of_charZero (h : IsHomologyManifold k K d) :
    IsHomologyManifold F K d :=
  ⟨h.1, fun σ hσ => ⟨isAcyclicBelow_of_charZero F (h.2 σ hσ).1, (h.2 σ hσ).2⟩⟩

end Manifolds

end TopComb.KuehnelBounds
