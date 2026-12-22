module

public import ZeroSumRamsey.Example52
public import ZeroSumRamsey.Simplicial
public import TopComb.Index.PFoldDeletedJoin

/-!
# Chessboard complexes as deleted joins, and EGZ from Theorem 5.6

* `remark_5_1`, `remark_5_1_homeomorph` (the remark after Definition 5.1 of arXiv:2310.17065):
  `Δ_{m,n} ≅ [m]^{*n}_Δ`. A set `σ` of squares of the board `R × C` is a face of the chessboard
  complex exactly when, read through `(r, c) ↦ ⟨r, c⟩` (the point `r` of `R` in the copy `c`),
  it is a face of the deleted join of copies of the complex `[R]` of the points of `R`
  (`(⊥ : AbstractSimplicialComplex R)`, the faces are the singletons), with the paper's face
  condition of Section 2.1, `TopComb.PFoldDeletedJoin.IsDeletedFace` (the empty face included);
  hence the geometric realizations are homeomorphic.
* `chessboard_swap`: `Δ_{m,n} ≅ Δ_{n,m}`, exchanging rows and columns; with it
  `example_5_2_deletedJoin` (Example 5.2): `Δ_{2,3} ≅ [2]^{*3}_Δ ≅ [3]^{*2}_Δ`.
* `egz_of_forall_surjOn` (the remark before Theorem 5.6): if every `ℤ/n`-equivariant simplicial
  map `Δ_{n,2n−1} → Δ_{n−1}` is surjective, the chessboard proof of EGZ gives the EGZ theorem for
  `n`; with Theorem 5.6, `forall_surjOn_iff_egz`: the two statements can be deduced from each
  other.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

/-! ### The remark after Definition 5.1 -/

/-- The vertex bijection `⟨r, c⟩ ↦ (r, c)` from the deleted join of copies of `[R]`, indexed by
the columns `C`, to the board `R × C`. -/
abbrev deletedJoinBoardEquiv (R C : Type*) : (Σ _ : R, C) ≃ R × C :=
  Equiv.sigmaEquivProd R C

/-- The faces of the deleted join `[R]^{*C}_Δ` of copies of the complex of points of `R`, the
empty face included, on the board `R × C`. -/
def pointsDeletedJoin (R C : Type*) : Set (Finset (Σ _ : R, C)) :=
  {σ | PFoldDeletedJoin.IsDeletedFace (⊥ : AbstractSimplicialComplex R) σ}

/-- **The remark after Definition 5.1** of arXiv:2310.17065, `Δ_{m,n} ≅ [m]^{*n}_Δ`: a set of
squares of the board `R × C` is a face of the chessboard complex exactly when the corresponding
set of vertices `⟨r, c⟩` (the point `r` of `R` in the copy `c`) is a face of the deleted join of
`C` copies of the complex of the points of `R`, in the sense of Section 2.1: each slice is empty
or a face of `[R]`, and the slices are pairwise disjoint. -/
theorem remark_5_1 {R C : Type*} (σ : Finset (Σ _ : R, C)) :
    σ ∈ pointsDeletedJoin R C ↔
      σ.map (deletedJoinBoardEquiv R C).toEmbedding ∈ chessboard R C := by
  classical
  simp only [pointsDeletedJoin, Set.mem_ofPred_eq, PFoldDeletedJoin.IsDeletedFace,
    mem_chessboard, mem_map_equiv]
  constructor
  · rintro ⟨hinj, hsl⟩ x hx y hy hxy
    refine ⟨fun h => hxy ?_, fun h => hxy ?_⟩
    · have := hinj (mem_coe.2 hx) (mem_coe.2 hy) h
      exact (deletedJoinBoardEquiv R C).symm.injective this
    · obtain ⟨r, c⟩ := x
      obtain ⟨r', c'⟩ := y
      simp only at h
      subst h
      have hs := hsl c ⟨r, PFoldDeletedJoin.mem_slice.2 hx⟩
      obtain ⟨v, hv⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.1 hs
      have h1 : r ∈ PFoldDeletedJoin.slice σ c := PFoldDeletedJoin.mem_slice.2 hx
      have h2 : r' ∈ PFoldDeletedJoin.slice σ c := PFoldDeletedJoin.mem_slice.2 hy
      rw [hv, mem_singleton] at h1 h2
      rw [h1, h2]
  · intro h
    refine ⟨fun x hx y hy hxy => ?_, fun c hc => ?_⟩
    · by_contra hne
      exact (h (deletedJoinBoardEquiv R C x) (by simpa using hx) (deletedJoinBoardEquiv R C y)
        (by simpa using hy) (fun e => hne ((deletedJoinBoardEquiv R C).injective e))).1 hxy
    · obtain ⟨r, hr⟩ := hc
      refine TauCeti.AbstractSimplicialComplex.mem_bot.2 ⟨r, ?_⟩
      ext r'
      rw [PFoldDeletedJoin.mem_slice, mem_singleton]
      refine ⟨fun hr' => ?_, fun e => e ▸ PFoldDeletedJoin.mem_slice.1 hr⟩
      by_contra hne
      exact (h (r', c) (by simpa using hr') (r, c)
        (by simpa using PFoldDeletedJoin.mem_slice.1 hr)
        (fun e => hne (congrArg Prod.fst e))).2 rfl

/-- **The remark after Definition 5.1** of arXiv:2310.17065, geometric form: the geometric
realizations of `[R]^{*C}_Δ` and of the chessboard complex on `R × C` are homeomorphic, through
the vertex bijection `⟨r, c⟩ ↦ (r, c)`. -/
def remark_5_1_homeomorph (R C : Type*) [Fintype R] [Fintype C] :
    Realization (pointsDeletedJoin R C) ≃ₜ chessboardSpace R C :=
  realizationHomeomorph (deletedJoinBoardEquiv R C) remark_5_1

/-- Exchanging rows and columns, `Δ_{m,n} ≅ Δ_{n,m}`. -/
theorem chessboard_swap {R C : Type*} (σ : Finset (R × C)) :
    σ ∈ chessboard R C ↔ σ.map (Equiv.prodComm R C).toEmbedding ∈ chessboard C R := by
  simp only [mem_chessboard, mem_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply]
  constructor
  · intro h x hx y hy hxy
    have := h x.swap hx y.swap hy (fun e => hxy (by simpa using congrArg Prod.swap e))
    exact ⟨this.2, this.1⟩
  · intro h x hx y hy hxy
    have := h x.swap (by simpa using hx) y.swap (by simpa using hy)
      (fun e => hxy (by simpa using congrArg Prod.swap e))
    exact ⟨this.2, this.1⟩

/-- **Example 5.2** of arXiv:2310.17065, `Δ_{2,3} ≅ [2]^{*3}_Δ ≅ [3]^{*2}_Δ`: the faces of
`Δ_{2,3}` correspond to those of the deleted join of three copies of `[2]` (the copies are the
columns) and to those of the deleted join of two copies of `[3]` (the copies are the rows). -/
theorem example_5_2_deletedJoin (σ : Finset (Fin 2 × Fin 3)) :
    (σ ∈ chessboard (Fin 2) (Fin 3) ↔
      σ.map (deletedJoinBoardEquiv (Fin 2) (Fin 3)).symm.toEmbedding ∈
        pointsDeletedJoin (Fin 2) (Fin 3)) ∧
    (σ ∈ chessboard (Fin 2) (Fin 3) ↔
      σ.map ((Equiv.prodComm _ _).trans (deletedJoinBoardEquiv (Fin 3) (Fin 2)).symm).toEmbedding ∈
        pointsDeletedJoin (Fin 3) (Fin 2)) := by
  refine ⟨?_, ?_⟩
  · rw [remark_5_1, map_map]
    simp
  · rw [remark_5_1, map_map, chessboard_swap]
    congr! 1

/-! ### The remark before Theorem 5.6 -/

/-- **The remark before Theorem 5.6** of arXiv:2310.17065: if every `ℤ/n`-equivariant simplicial
map `Δ_{n,2n−1} → Δ_{n−1}` is surjective, then the chessboard proof gives the
Erdős–Ginzburg–Ziv theorem for `n`: every sequence `a_1, …, a_{2n−1}` in `ℤ/n` has a subsequence
of length `n` with sum zero. The simplicial maps are given by their vertex maps
`φ : ℤ/n × [2n − 1] → ℤ/n`, as in `theorem_5_6`. -/
theorem egz_of_forall_surjOn {n : ℕ} [NeZero n]
    (h : ∀ φ : ZMod n × Fin (2 * n - 1) → ZMod n, (∀ g i j, φ (i + g, j) = φ (i, j) + g) →
      Set.SurjOn (vertexLinearExt φ) (chessboardSpace (ZMod n) (Fin (2 * n - 1)))
        (simplex (ZMod n)))
    (a : Fin (2 * n - 1) → ZMod n) :
    ∃ s : Finset (Fin (2 * n - 1)), #s = n ∧ ∑ j ∈ s, a j = 0 := by
  classical
  have hpos : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  obtain ⟨x, hx, hfx⟩ := h (fun v => a v.2 + v.1) (fun g i j => by simp only; abel)
    (simplexBarycenter_mem_simplex (A := ZMod n))
  obtain ⟨π, hπ⟩ := exists_embedding_of_mem_chessboardSpace hx
    (by simp only [ZMod.card, Fintype.card_fin]; omega)
  refine egz_of_bijective_add a π
    (bijective_of_sum_smul_single_eq_barycenter _ (fun i => x (i, π i)) ?_)
  rw [← hfx, vertexLinearExt_eq_sum, hπ]

/-- **The remark before Theorem 5.6** of arXiv:2310.17065 with Theorem 5.6: for `n ≥ 1`, the
surjectivity of every `ℤ/n`-equivariant simplicial map `Δ_{n,2n−1} → Δ_{n−1}` and the
Erdős–Ginzburg–Ziv theorem for `n` can be deduced from each other (the converse direction is the
proof of Theorem 5.6, with M. Hall's theorem, from the given EGZ statement). -/
theorem forall_surjOn_iff_egz {n : ℕ} [NeZero n] :
    (∀ φ : ZMod n × Fin (2 * n - 1) → ZMod n, (∀ g i j, φ (i + g, j) = φ (i, j) + g) →
      Set.SurjOn (vertexLinearExt φ) (chessboardSpace (ZMod n) (Fin (2 * n - 1)))
        (simplex (ZMod n))) ↔
    ∀ a : Fin (2 * n - 1) → ZMod n, ∃ s : Finset (Fin (2 * n - 1)), #s = n ∧ ∑ j ∈ s, a j = 0 := by
  classical
  refine ⟨fun h => egz_of_forall_surjOn h, fun hegz φ heq => ?_⟩
  obtain ⟨t, ht, hsum⟩ := hegz fun j => φ (0, j)
  obtain ⟨π, hπ⟩ := HallZeroSum.exists_equiv_bijective_add (ι := t) (G := ZMod n)
    (by rw [Fintype.card_coe, ht, ZMod.card]) (fun j => φ (0, j.1))
    (by rw [Finset.sum_coe_sort t (fun j => φ (0, j))]; exact hsum)
  exact surjOn_vertexLinearExt_of_bijective φ heq
    (π := π.toEmbedding.trans (Function.Embedding.subtype _)) hπ

end ZeroSumRamsey

end
