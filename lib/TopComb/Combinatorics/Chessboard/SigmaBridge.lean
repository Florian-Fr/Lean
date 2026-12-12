module

public import TopComb.Combinatorics.Chessboard.SymmetricShelling
public import TopComb.Combinatorics.Chessboard.Relabel
public import TopComb.Spaces.Chessboard

/-!
# Shellability of the indexed-join model of symmetric chessboards

The product-square model `symmetricPre` and the indexed-join complex `sigmaCx` have
the same faces after the canonical product-to-sigma relabeling. Column counts agree because
the first projection is injective within each fixed column.

This transfers the balanced shellability theorem to `sigmaCx`, the model used for the
Tverberg applications: Jojić--Vrećica--Živaljević, arXiv:1502.05290, Theorem 4.2, and Frick,
arXiv:1702.05466, Theorem 3.2.
-/

@[expose] public section

open Finset

namespace TopComb.Chessboard

/-- The product and constant-family sigma descriptions of the same chessboard squares. -/
def boardEquivSigma (m n : ℕ) : (Fin m × Fin n) ≃ (Σ _ : Fin m, Fin n) :=
  (Equiv.sigmaEquivProd (Fin m) (Fin n)).symm

@[simp]
theorem boardEquivSigma_apply {m n : ℕ} (v : Fin m) (i : Fin n) :
    boardEquivSigma m n (v, i) = ⟨v, i⟩ := rfl

@[simp]
theorem boardEquivSigma_symm_apply {m n : ℕ} (w : Σ _ : Fin m, Fin n) :
    (boardEquivSigma m n).symm w = (w.1, w.2) := rfl

@[simp]
theorem mem_image_boardEquivSigma_symm {m n : ℕ}
    {σ : Finset (Σ _ : Fin m, Fin n)} {v : Fin m} {i : Fin n} :
    (v, i) ∈ σ.image (boardEquivSigma m n).symm ↔ (⟨v, i⟩ : Σ _ : Fin m, Fin n) ∈ σ := by
  constructor
  · intro h
    obtain ⟨⟨v', i'⟩, hw, heq⟩ := mem_image.mp h
    change (v', i') = (v, i) at heq
    cases heq
    exact hw
  · intro h
    exact mem_image.mpr ⟨⟨v, i⟩, h, rfl⟩

/-- Distinct ground labels are preserved by the product-to-sigma relabeling. -/
theorem injOn_fst_image_boardEquivSigma_iff {m n : ℕ}
    (σ : Finset (Σ _ : Fin m, Fin n)) :
    Set.InjOn Prod.fst (σ.image (boardEquivSigma m n).symm : Set (Fin m × Fin n)) ↔
      Set.InjOn Sigma.fst (σ : Set (Σ _ : Fin m, Fin n)) := by
  constructor
  · intro h x hx y hy hxy
    apply (boardEquivSigma m n).symm.injective
    exact h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hxy
  · intro h x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    exact congrArg (boardEquivSigma m n).symm (h hv hw hxy)

/-- The rook-model column size equals the indexed-join model's column count. -/
theorem card_column_image_eq_colCount {r N : ℕ}
    (σ : Finset (Σ _ : Fin (N + 1), Fin r)) (i : Fin r) :
    (column (σ.image (boardEquivSigma (N + 1) r).symm) i).card = colCount σ i := by
  unfold colCount
  refine card_bij (fun v _ => (⟨v, i⟩ : Σ _ : Fin (N + 1), Fin r)) ?_ ?_ ?_
  · intro v hv
    exact mem_filter.mpr ⟨mem_image_boardEquivSigma_symm.mp (mem_column.mp hv), rfl⟩
  · intro v _ w _ h
    exact congrArg Sigma.fst h
  · rintro ⟨v, j⟩ hw
    obtain ⟨hσ, hji⟩ := mem_filter.mp hw
    change j = i at hji
    subst j
    exact ⟨v, mem_column.mpr (mem_image_boardEquivSigma_symm.mpr hσ), rfl⟩

/-- Exact agreement of the indexed-join and rook-model symmetric chessboard faces. -/
theorem mem_sigmaCx_iff_image_mem_symmetricPre {r N : ℕ} {e : Fin r → ℕ}
    (σ : Finset (Σ _ : Fin (N + 1), Fin r)) :
    σ ∈ sigmaCx r N e ↔
      σ.image (boardEquivSigma (N + 1) r).symm ∈
        symmetricPre univ (fun i => e i + 1) := by
  rw [mem_sigmaCx, mem_symmetricPre]
  constructor
  · rintro ⟨hjoin, π, hfit⟩
    obtain ⟨hne, hinj⟩ := TauCeti.mem_indexedJoin_iff.mp hjoin
    refine ⟨hne.image _, π, ?_, ?_, ?_⟩
    · exact fun _ _ => mem_univ _
    · exact (injOn_fst_image_boardEquivSigma_iff σ).mpr hinj
    · intro i
      rw [card_column_image_eq_colCount]
      exact hfit i
  · rintro ⟨hne, π, hlegal⟩
    refine ⟨TauCeti.mem_indexedJoin_iff.mpr
      ⟨hne.of_image, (injOn_fst_image_boardEquivSigma_iff σ).mp hlegal.2.1⟩, π, ?_⟩
    intro i
    rw [← card_column_image_eq_colCount]
    exact hlegal.2.2 i

end TopComb.Chessboard

namespace TopComb

/-- Balanced symmetric multiple chessboard complexes in the indexed-join model are shellable.
This is Theorem 4.2 of arXiv:1502.05290, stated as Theorem 3.2 of arXiv:1702.05466. -/
theorem isShellable_sigmaCx {r N : ℕ} (e : Fin r → ℕ)
    (hk : ∀ i j, e i ≤ e j + 1) (hbound : (∑ i, (e i + 1)) + r - 1 ≤ N + 1) :
    (sigmaCx r N e).IsShellable ((∑ i, (e i + 1)) - 1) := by
  rw [AbstractSimplicialComplex.isShellable_def]
  apply isShellable_of_equiv_image (Chessboard.boardEquivSigma (N + 1) r)
    (K := Chessboard.symmetricPre univ (fun i => e i + 1))
  · apply Chessboard.isShellable_symmetricPre
    · intro i j
      have h := hk i j
      omega
    · simpa only [card_univ, Fintype.card_fin] using
        (show (∑ i, (e i + 1)) + r ≤ (N + 1) + 1 by omega)
  · exact Chessboard.mem_sigmaCx_iff_image_mem_symmetricPre

end TopComb
