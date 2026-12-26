module

public import TopComb.KuehnelBounds.CompleteSkeleton

/-!
# Subcomplexes of triangulated manifolds

Let `T` be a subcomplex of a closed homology manifold `L` of dimension `d` over a field of
characteristic two, and let `f_i` be the number of the faces of `T` of dimension `i`.

* `TopComb.KuehnelBounds.faceCount_le_middle`: **if `d = 2 m`, then
  `f_m ≤ (m + 2) f_{m-1} + (2m+1 choose m) dim H̃_m(L; k)`**.
* `TopComb.KuehnelBounds.augFaceCount_succ_le_add`: for `2 i < d + 1`,
  `f_i ≤ (d + 2 - i) f_{i-1} + h''_{i+1} - h''_i + (d+1 choose i+1) dim H̃_i(L; k)`, where the
  numbers `h''` are those of `L`.
* `TopComb.KuehnelBounds.faceCount_le_middle_of_chartedSpace`: the first inequality for the
  triangulations of a closed topological manifold.

The number `dim A_{i+1}` for the face ring of `T` modulo the generic linear system of parameters of
`L` and the generic linear form is at most the corresponding number for `L`. In the case `d = 2 m`,
`i = m` the latter is `(2m+1 choose m+1) dim H̃_m(L; k)`, by the socle estimates of I. Novik and E.
Swartz and the Dehn–Sommerville equations. On the other hand it is at least
`f_i - (d + 2 - i) f_{i-1}`.

## References

* K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454, Corollary
  4.8 and Remark 4.9. The remark has the rational Betti number in the error term; here the
  coefficients have characteristic two.
* I. Novik, E. Swartz, *Socles of Buchsbaum modules, complexes and posets*, arXiv:0711.0783.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.FaceRingLocalCohomology
  TopComb.GTheorem TopComb.ManifoldFaceNumbers TopComb.SubcomplexBounds Module

namespace TopComb.KuehnelBounds

/-! ### Reductions of subcomplexes -/

section Reduction

variable {ι F : Type*} [Fintype ι] [LinearOrder ι] [Field F] {K T : PreAbstractSimplicialComplex ι}

omit [Fintype ι] [LinearOrder ι] in
/-- Forms that span the linear forms on a face still do so if a form is added. -/
theorem spansFace_snoc {n : ℕ} {Θ : Matrix (Fin n) ι F} {σ : Finset ι} (h : SpansFace Θ σ)
    (c : ι → F) : SpansFace (Matrix.of (Fin.snoc (α := fun _ => ι → F) Θ c)) σ := by
  classical
  obtain ⟨N, hN⟩ := spansFace_iff.mp h
  refine spansFace_iff.mpr ⟨.of fun u => Fin.snoc (α := fun _ => F) (N u) 0, ?_⟩
  rw [← hN]
  ext u v
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mul_apply]
  simp only [Matrix.of_apply, Fin.snoc_last, zero_mul, add_zero, Matrix.submatrix_apply, id_eq,
    Fin.snoc_castSucc (α := fun _ => F)]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (fun b : ι → F => N u j * b v) (Fin.snoc_castSucc (α := fun _ => ι → F) _ _ _)

/-- **Subcomplexes and the quotient by linear forms.** Let `T` be a subcomplex of `K`. Divide the
face rings by linear forms that span the linear forms on the faces of `T` with at most `s` vertices,
and by one more linear form. The number of faces of `T` with `s + 1` vertices is at most
`n + 1 - s` times the number of faces with `s` vertices plus the dimension of the part of degree
`s + 1` of the quotient of the face ring of `K`. -/
theorem augFaceCount_succ_le_finrank_sup_span {n s : ℕ} (hTK : T ≤ K) (Θ : Matrix (Fin n) ι F)
    (c : ι → F) (hΘ : ∀ σ ∈ T, σ.card ≤ s → SpansFace Θ σ) :
    T.augFaceCount (s + 1) ≤
      finrank F ((homogeneousSubmodule ι F (s + 1)).map
        ((truncatedKernel K Θ ∅ ⊔ Ideal.span {genericForm c}).restrictScalars F).mkQ) +
          (n + 1 - s) * T.augFaceCount s := by
  set Θ' : Matrix (Fin (n + 1)) ι F := Matrix.of (Fin.snoc (α := fun _ => ι → F) Θ c)
  refine (augFaceCount_succ_le_finrank_gradedPiece (K := T) (Θ := Θ')
    fun σ hσ hs => spansFace_snoc (hΘ σ hσ hs) c).trans (Nat.add_le_add_right ?_ _)
  have h1 : ∀ j, Θ' j.castSucc = Θ j := fun j => Fin.snoc_castSucc (α := fun _ => ι → F) _ _ _
  have h2 : Θ' (Fin.last n) = c := Fin.snoc_last (α := fun _ => ι → F) _ _
  have hzero : ∀ j, reduction T Θ' (linForm ι F (Θ' j)) = 0 := fun j =>
    reduction_linForm_eq_zero T (Submodule.subset_span ⟨j, rfl⟩)
  have hc : reduction T Θ' (genericForm c) = 0 := by
    have := hzero (Fin.last n)
    rwa [h2, linForm_apply, show ∑ v, c v • MvPolynomial.X v = genericForm c from
      Finset.sum_congr rfl fun v _ => smul_eq_C_mul _ _] at this
  have hfin : FiniteDimensional F (homogeneousSubmodule ι F (s + 1)) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  have key := (finrank_range_le_of_ker_le
    (((truncatedKernel K Θ ∅ ⊔ Ideal.span {genericForm c}).restrictScalars F).mkQ.domRestrict
      (homogeneousSubmodule ι F (s + 1)))
    ((reduction T Θ').toLinearMap.domRestrict (homogeneousSubmodule ι F (s + 1))) ?_).1
  · rwa [LinearMap.range_domRestrict, LinearMap.range_domRestrict, ← gradedPiece_eq_map] at key
  · rintro ⟨p, hp⟩ hpk
    have hmem : p ∈ truncatedKernel K Θ ∅ ⊔ Ideal.span {genericForm c} :=
      (Submodule.Quotient.mk_eq_zero _).mp hpk
    change reduction T Θ' p = 0
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have h3 := congrArg (homogeneousComponent (s + 1)) hxy
    rw [map_add, mul_comm q, homogeneousComponent_succ_mul isHomogeneous_genericForm,
      homogeneousComponent_of_mem hp, ite_eq_left rfl] at h3
    rw [← h3, map_add, map_mul, hc, zero_mul, add_zero]
    refine mem_of_reduction_eq_zero (K := K) (Θ := Θ)
      (W := LinearMap.ker (reduction T Θ').toLinearMap) (fun m _ hmK => ?_) (fun m _ j => ?_)
      (homogeneousComponent_isHomogeneous _ _) ((hx (s + 1)).2 (Set.notMem_empty _))
    · refine reduction_monomial_eq_zero Θ' fun hmT => hmK ?_
      exact hmT.imp id fun h => hTK h
    · change reduction T Θ' _ = 0
      rw [map_mul, ← h1, hzero, zero_mul]

end Reduction

/-! ### Homology manifolds -/

section Manifolds

variable {ι : Type*} [LinearOrder ι] [Finite ι] {k : Type*} [Field k] [CharP k 2]
  {L T : PreAbstractSimplicialComplex ι}

/-- **Subcomplexes of homology manifolds.** Let `T` be a subcomplex of a closed homology manifold
`L` of dimension `d` over a field of characteristic two, `2 i < d + 1`, and let `f̃_j` be the number
of the faces of `T` with `j` vertices. Then
`f̃_{i+1} ≤ (d + 2 - i) f̃_i + h''_{i+1} - h''_i + (d+1 choose i+1) dim H̃_i(L; k)`, where the
numbers `h''` are those of `L`. -/
theorem augFaceCount_succ_le_add {d : ℕ} (hd : d ≠ 0) (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥)
    (hT : T ≤ L) {i : ℕ} (hi : 2 * i < d + 1) :
    (T.augFaceCount (i + 1) : ℤ) ≤ (d + 2 - i : ℕ) * T.augFaceCount i +
      (novikSwartzNumber k L (d + 1) (i + 1) - novikSwartzNumber k L (d + 1) i +
        (d + 1).choose (i + 1) *
          (finrank k (homologyOfCard k (augFaces L) (i + 1)) : ℤ)) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  simp only [Nat.succ_eq_add_one] at hL hi ⊢
  have hL' := hL.ringHom (algebraMap k (GenericField k ι (e + 1 + 1)))
  have hΘ : ∀ g : Fin (e + 1 + 1) → ι, Function.Injective g →
      (facetMatrix (genericMatrix k ι (e + 1 + 1)) g).det ≠ 0 :=
    fun _ hg => det_genericMatrix_ne_zero hg
  have hspan : ∀ σ ∈ T, σ.card ≤ i → SpansFace (genericMatrix k ι (e + 1 + 1)) σ := fun σ hσ _ =>
    spansFace_of_isPure hL'.isPure hΘ σ (hT hσ)
  have h1 := finrank_sup_span_genericForm hL hne ∅ hi
  rw [ite_eq_right (Set.notMem_empty _)] at h1
  have h2 := Nat.cast_le (α := ℤ).mpr (augFaceCount_succ_le_finrank_sup_span hT
    (genericMatrix k ι (e + 1 + 1)) (genericRow k ι (e + 1 + 1)) hspan)
  rw [Nat.cast_add, Nat.cast_mul, h1] at h2
  exact h2.trans_eq (add_comm _ _)

/-- **Subcomplexes of homology manifolds of even dimension.** Let `T` be a subcomplex of a closed
homology manifold `L` of dimension `2 m ≥ 2` over a field of characteristic two. The face numbers of
`T` satisfy `f_m ≤ (m + 2) f_{m-1} + (2m+1 choose m) dim H̃_m(L; k)`.

This is the first inequality of Remark 4.9 of K. Adiprasito, arXiv:1812.10454, with coefficients of
characteristic two. -/
theorem faceCount_le_middle {m : ℕ} (hm : m ≠ 0) (hL : IsHomologyManifold k L (2 * m)) (hne : L ≠ ⊥)
    (hT : T ≤ L) : T.faceCount m ≤ (m + 2) * T.faceCount (m - 1) +
      (2 * m + 1).choose m * finrank k (homologyOfCard k (augFaces L) (m + 1)) := by
  have h1 := augFaceCount_succ_le_add (by omega) hL hne hT (show 2 * m < 2 * m + 1 by omega)
  rw [novikSwartzNumber_middle hm hL hne, show 2 * m + 2 - m = m + 2 by omega,
    augFaceCount_succ, show T.augFaceCount m = T.faceCount (m - 1) by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      exact augFaceCount_succ _ _,
    show (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m by
      rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1), show 2 * m + 1 - m = m + 1 by omega]] at h1
  exact_mod_cast h1

end Manifolds

/-! ### Closed topological manifolds -/

section Topological

open CategoryTheory AlgebraicTopology

variable {ι : Type} [Finite ι] [LinearOrder ι] {K T : PreAbstractSimplicialComplex ι} {m : ℕ}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M]

/-- **Subcomplexes of triangulated manifolds.** Let `T` be a subcomplex of a triangulation of a
closed topological manifold `M` of dimension `2 m ≥ 2` and let `F` be a field of characteristic two.
The face numbers of `T` satisfy `f_m ≤ (m + 2) f_{m-1} + (2m+1 choose m) dim H_m(M; F)`. -/
theorem faceCount_le_middle_of_chartedSpace (F : Type) [Field F] [CharP F 2] (hm : m ≠ 0)
    (hne : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ M) (hT : T ≤ K) :
    T.faceCount m ≤ (m + 2) * T.faceCount (m - 1) + (2 * m + 1).choose m *
      finrank F (((singularHomologyFunctor (ModuleCat.{0} F) m).obj (ModuleCat.of F F)).obj
        (TopCat.of M)) := by
  rw [finrank_singularHomology_poly F hne e, ite_eq_right hm, add_zero]
  exact faceCount_le_middle hm (isHomologyManifold_of_chartedSpace_ringHom F e) hne hT

end Topological

end TopComb.KuehnelBounds
