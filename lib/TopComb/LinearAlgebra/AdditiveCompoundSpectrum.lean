module

public import TopComb.LinearAlgebra.AdditiveCompound
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.LinearAlgebra.Charpoly.Quotient
import Mathlib.Combinatorics.Colex

/-!
# The spectrum of additive compound matrices

Let `M` be a square matrix over a field with the eigenvalues `λ₁, …, λ_n`, repeated by their
algebraic multiplicities. The eigenvalues of the `k`-th additive compound of `M` are the sums
`λ_{i₁} + ⋯ + λ_{i_k}` with `i₁ < ⋯ < i_k`.

* `exists_basis_isUpperTriangular`: an operator whose characteristic polynomial splits has an upper
  triangular matrix in some basis;
* `charpoly_additiveCompound`: **the characteristic polynomial of the additive compound**: if
  `M.charpoly = ∏ i, (X - C (a i))`, then the characteristic polynomial of the `k`-th additive
  compound is the product of `X - C (∑ i ∈ s, a i)` over the sets `s` of `k` indices;
* `roots_charpoly_additiveCompound`: the same in terms of the multisets of roots.

This is Theorem 2.4 of A. Lew, *Laplacian eigenvalues of independence complexes via additive
compound matrices* (arXiv:2307.14496); see Theorem 2.1 of M. Fiedler, *Additive compound matrices
and an inequality for eigenvalues of symmetric stochastic matrices* (1974). In a basis in which `M`
is upper triangular the additive compound is upper triangular for the colexicographic order on the
subsets, and the diagonal entries are the sums of the diagonal entries of `M`.
-/

@[expose] public section

noncomputable section

open Finset Module Polynomial

namespace TopComb.AdditiveCompound

/-! ### Triangular matrices -/

section Triangular

variable {K : Type*} [Field K]

/-- An operator whose characteristic polynomial splits has an upper triangular matrix in some
basis. -/
theorem exists_basis_isUpperTriangular (n : ℕ) : ∀ {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : End K V), finrank K V = n → f.charpoly.Splits →
    ∃ b : Basis (Fin n) K V, (LinearMap.toMatrix b b f).IsUpperTriangular := by
  induction n with
  | zero =>
    intro V _ _ _ f h _
    exact ⟨Module.finBasisOfFinrankEq K V h, fun i => i.elim0⟩
  | succ n ih =>
    intro V _ _ _ f h hf
    have hdeg : f.charpoly.degree ≠ 0 := by
      rw [degree_eq_natDegree (LinearMap.charpoly_monic f).ne_zero, LinearMap.charpoly_natDegree, h]
      exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨μ, hμ⟩ := hf.exists_eval_eq_zero hdeg
    obtain ⟨v, hv⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly f μ).2 hμ).exists_hasEigenvector
    set W := Submodule.span K {v}
    have hW : W ≤ W.comap f := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      change f v ∈ W
      rw [hv.apply_eq_smul]
      exact W.smul_mem μ (Submodule.mem_span_singleton_self v)
    have h1 : finrank K (V ⧸ W) = n := by
      have h2 := W.finrank_quotient_add_finrank
      rw [h, finrank_span_singleton hv.2] at h2
      omega
    have h2 : (W.mapQ W f hW).charpoly.Splits :=
      hf.of_dvd (LinearMap.charpoly_monic f).ne_zero (Dvd.intro_left _
        (LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W f hW).symm)
    obtain ⟨c, hc⟩ := ih (W.mapQ W f hW) h1 h2
    let bW : Basis (Fin 1) K W := Module.finBasisOfFinrankEq K W (finrank_span_singleton hv.2)
    refine ⟨(bW.sumQuot c).reindex (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))), ?_⟩
    intro i j hij
    obtain ⟨i, rfl⟩ := (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))).surjective i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))).surjective j
    simp only [LinearMap.toMatrix_apply, Basis.reindex_apply, Equiv.symm_apply_apply,
      Basis.repr_reindex_apply]
    have hij' : (finSumFinEquiv j : ℕ) < finSumFinEquiv i := hij
    rcases i with i | i
    · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hij'
      omega
    · rcases j with j | j
      · refine Basis.sumQuot_repr_inr_of_mem bW c _ ?_ i
        have h3 : f (bW j : V) ∈ W := hW (bW j).2
        have h4 := Basis.sumQuot_inl bW c j
        exact (congrArg (fun x => f x ∈ W) h4).mpr h3
      · rw [Basis.sumQuot_repr_inr]
        have h3 : W.mkQ (f (bW.sumQuot c (Sum.inr j))) = W.mapQ W f hW (c j) := by
          rw [← Basis.sumQuot_inr bW c j]; rfl
        rw [h3]
        have h4 : j < i := by
          simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hij'
          exact Fin.lt_def.2 (by omega)
        have h5 := hc h4
        rwa [LinearMap.toMatrix_apply] at h5

theorem charpoly_of_blockTriangular_injective {m α R : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder α] [CommRing R] {M : Matrix m m R} {b : m → α} (hb : Function.Injective b)
    (hM : M.BlockTriangular b) : M.charpoly = ∏ i, (X - C (M i i)) := by
  let _ : LinearOrder m := LinearOrder.lift' b hb
  have h1 : M.IsUpperTriangular := fun _ _ h => hM h
  convert! Matrix.charpoly_of_isUpperTriangular M h1

/-- The additive compound of an upper triangular matrix is upper triangular for the colexicographic
order on the subsets, so its characteristic polynomial is the product of the factors of the diagonal
entries. -/
theorem charpoly_additiveCompound_of_isUpperTriangular {I R : Type*} [LinearOrder I] [Fintype I]
    [CommRing R] {M : Matrix I I R} (hM : M.IsUpperTriangular) (k : ℕ) :
    (additiveCompound k M).charpoly =
      ∏ s : Set.powersetCard I k, (X - C (∑ i ∈ s.1, M i i)) := by
  have h1 : (additiveCompound k M).BlockTriangular fun s => toColex s.1 := by
    intro σ τ hστ
    have hlt : toColex τ.1 < toColex σ.1 := hστ
    rcases trichotomy σ τ with rfl | ⟨ρ, i, j, hi, hj, hij, hσ, hτ⟩ | ⟨h, h1⟩
    · exact absurd hlt (lt_irrefl _)
    · rw [additiveCompound_apply_of_sdiff M (i := i) (j := j)
        (by rw [hσ, hτ, sdiff_insert_insert hi hij])
        (by rw [hσ, hτ, sdiff_insert_insert hj hij.symm]), hM, mul_zero]
      change j < i
      by_contra h
      have hij' : i < j := lt_of_le_of_ne (not_lt.1 h) hij
      refine lt_asymm hlt ?_
      rw [hσ, hτ, Finset.Colex.toColex_lt_toColex]
      refine ⟨fun h => ?_, fun a ha ha' => ⟨j, by simp, by simp [hj, hij.symm], ?_⟩⟩
      · have := Finset.ext_iff.1 h i
        simp [hi, hij] at this
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hij'.le
        · exact absurd (Finset.mem_insert_of_mem ha) ha'
    · exact additiveCompound_apply_of_card_sdiff_ne M h h1
  rw [charpoly_of_blockTriangular_injective
    (fun s t h => Subtype.ext (toColex_inj.1 h)) h1]
  simp only [additiveCompound_apply_self]

end Triangular

/-! ### Sums over subsets -/

/-- The sums of a function over the sets with `k` elements, as a multiset: they are the sums of the
submultisets with `k` elements of the multiset of values. -/
theorem map_sum_powersetCard {ι A : Type*} [Fintype ι] [AddCommMonoid A] (a : ι → A) (k : ℕ) :
    (univ : Finset (Set.powersetCard ι k)).val.map (fun s => ∑ i ∈ s.1, a i) =
      (((univ : Finset ι).val.map a).powersetCard k).map Multiset.sum := by
  classical
  rw [Multiset.powersetCard_map, Multiset.map_map, ← Finset.map_val_val_powersetCard,
    Multiset.map_map]
  have h1 : (univ : Finset (Set.powersetCard ι k)).val.map Subtype.val =
      ((univ : Finset ι).powersetCard k).val := by
    refine (Finset.map_val ⟨Subtype.val, Subtype.val_injective⟩ univ).symm.trans ?_
    congr 1
    ext s
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun ⟨t, h⟩ => h ▸ t.2, fun h => ⟨⟨s, h⟩, rfl⟩⟩
  rw [← h1, Multiset.map_map]
  rfl

theorem prod_powersetCard {ι A B : Type*} [Fintype ι] [AddCommMonoid A] [CommMonoid B] (a : ι → A)
    (g : A → B) (k : ℕ) :
    ∏ s : Set.powersetCard ι k, g (∑ i ∈ s.1, a i) =
      ((((univ : Finset ι).val.map a).powersetCard k).map fun t => g t.sum).prod := by
  have h1 := congrArg (fun m => (m.map g).prod) (map_sum_powersetCard a k)
  simp only [Multiset.map_map] at h1
  exact h1

theorem roots_prod_X_sub_C {K ι : Type*} [Field K] [Fintype ι] (a : ι → K) :
    (∏ i, (X - C (a i))).roots = univ.val.map a := by
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _)]
  simp

/-! ### The characteristic polynomial -/

section Field

variable {K I ι : Type*} [Field K] [LinearOrder I] [Fintype I] [Fintype ι]

/-- **The eigenvalues of the additive compound**: if `a i` are the eigenvalues of the matrix `M`
over a field, repeated by their algebraic multiplicities, then the eigenvalues of the `k`-th
additive compound are the sums `∑_{i ∈ s} a i` over the sets `s` of `k` indices. Theorem 2.4 of
arXiv:2307.14496. -/
theorem charpoly_additiveCompound (k : ℕ) {M : Matrix I I K} {a : ι → K}
    (hM : M.charpoly = ∏ i, (X - C (a i))) :
    (additiveCompound k M).charpoly =
      ∏ s : Set.powersetCard ι k, (X - C (∑ i ∈ s.1, a i)) := by
  let f : End K (I → K) := Matrix.toLin (Pi.basisFun K I) (Pi.basisFun K I) M
  have hf : LinearMap.toMatrix (Pi.basisFun K I) (Pi.basisFun K I) f = M :=
    LinearMap.toMatrix_toLin _ _ _
  have h1 : f.charpoly = M.charpoly := by rw [← LinearMap.charpoly_toMatrix f (Pi.basisFun K I), hf]
  have h2 : f.charpoly.Splits := by
    rw [h1, hM]
    exact Splits.prod fun i _ => Splits.X_sub_C _
  obtain ⟨b, hb⟩ := exists_basis_isUpperTriangular (finrank K (I → K)) f rfl h2
  set T := LinearMap.toMatrix b b f
  have h3 : (additiveCompound k M).charpoly = (additiveCompound k T).charpoly := by
    rw [← hf, ← toMatrix_lieMap, ← toMatrix_lieMap, LinearMap.charpoly_toMatrix,
      LinearMap.charpoly_toMatrix]
  have h4 : ∏ i, (X - C (a i)) = ∏ i, (X - C (T i i)) := by
    rw [← hM, ← h1, ← LinearMap.charpoly_toMatrix f b, Matrix.charpoly_of_isUpperTriangular _ hb]
  have h5 : (univ : Finset ι).val.map a = (univ : Finset _).val.map fun i => T i i := by
    rw [← roots_prod_X_sub_C, ← roots_prod_X_sub_C, h4]
  rw [h3, charpoly_additiveCompound_of_isUpperTriangular hb,
    prod_powersetCard (fun i => T i i) (fun x => X - C x), ← h5,
    ← prod_powersetCard a fun x => X - C x]

/-- The roots of the characteristic polynomial of the additive compound of a matrix whose
characteristic polynomial splits are the sums of `k` roots of the characteristic polynomial. -/
theorem roots_charpoly_additiveCompound (k : ℕ) {M : Matrix I I K} (hM : M.charpoly.Splits) :
    (additiveCompound k M).charpoly.roots =
      (M.charpoly.roots.powersetCard k).map Multiset.sum := by
  obtain ⟨l, hl⟩ := Quot.exists_rep M.charpoly.roots
  have h1 : (univ : Finset (Fin l.length)).val.map l.get = M.charpoly.roots := by
    rw [← hl, Fin.univ_val_map, List.ofFn_get]; rfl
  have h2 : M.charpoly = ∏ i, (X - C (l.get i)) := by
    rw [hM.eq_prod_roots_of_monic M.charpoly_monic, ← h1, Multiset.map_map]
    rfl
  rw [charpoly_additiveCompound k h2, roots_prod_X_sub_C, ← h1, ← map_sum_powersetCard]

end Field

end TopComb.AdditiveCompound
