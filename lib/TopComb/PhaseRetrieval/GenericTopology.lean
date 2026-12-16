module

public import TopComb.PhaseRetrieval.GenericConverse
public import TopComb.Por.GenericLinear

/-!
# Genericity of real rank-one phase retrieval

The families of vectors in `ℝ^r` for which every `r` selected vectors are linearly independent
form an open dense set. Each selected determinant is nonzero on an open dense set of parameters,
and there are finitely many selections. For at least `2r − 1` vectors, these families give
rank-one measurements that do phase retrieval.

This is the genericity assertion of R. Balan, P. G. Casazza and D. Edidin, *On signal
reconstruction without phase*, Appl. Comput. Harmon. Anal. 20 (2006), cited in the proof of
Corollary 5.1 of arXiv:2609.26723.
-/

@[expose] public section

namespace TopComb.PhaseRetrieval

open Matrix

private theorem isOpen_dense_selectedDet {m r : ℕ} (e : Fin r ↪ Fin m) :
    IsOpen {w : Fin m → Fin r → ℝ | Matrix.det (fun i j => w (e i) j) ≠ 0} ∧
      Dense {w : Fin m → Fin r → ℝ |
        Matrix.det (fun i j => w (e i) j) ≠ 0} := by
  classical
  apply GenericLinear.dense_det_ne_zero (fun w : Fin m → Fin r → ℝ => fun i j => w (e i) j)
  · exact continuous_pi fun _ => continuous_pi fun _ => by fun_prop
  · intro a b τ i j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  · let w : Fin m → Fin r → ℝ :=
      Function.extend e (fun i j => (1 : Matrix (Fin r) (Fin r) ℝ) i j) 0
    refine ⟨w, ?_⟩
    have hM : Matrix.of (fun i j => w (e i) j) = (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i j
      exact congrFun (e.injective.extend_apply
        (fun i j => (1 : Matrix (Fin r) (Fin r) ℝ) i j) 0 i) j
    change (Matrix.of fun i j => w (e i) j).det ≠ 0
    rw [hM, Matrix.det_one]
    exact one_ne_zero

private theorem fullSpark_set_eq_iInter (m r : ℕ) :
    {w : Fin m → Fin r → ℝ | FullSpark w} =
      ⋂ e : Fin r ↪ Fin m,
        {w : Fin m → Fin r → ℝ |
          Matrix.det (fun i j => w (e i) j) ≠ 0} := by
  ext w
  simp only [FullSpark, Set.mem_ofPred_eq, Set.mem_iInter]

/-- The full-spark families form an open set (Balan–Casazza–Edidin, cited in the proof of
Corollary 5.1 of arXiv:2609.26723). -/
theorem isOpen_fullSpark (m r : ℕ) : IsOpen {w : Fin m → Fin r → ℝ | FullSpark w} := by
  rw [fullSpark_set_eq_iInter]
  exact isOpen_iInter_of_finite fun e => (isOpen_dense_selectedDet e).1

/-- The full-spark families are dense (Balan–Casazza–Edidin, cited in the proof of Corollary 5.1
of arXiv:2609.26723). The statement also holds for `m < r`, when the condition is vacuous. -/
theorem dense_fullSpark (m r : ℕ) : Dense {w : Fin m → Fin r → ℝ | FullSpark w} := by
  rw [fullSpark_set_eq_iInter]
  exact dense_iInter_of_isOpen (fun e => (isOpen_dense_selectedDet e).1)
    (fun e => (isOpen_dense_selectedDet e).2)

/-- General-position families of `m` vectors in `ℝ^r` form an open dense set
(Balan–Casazza–Edidin, cited in the proof of Corollary 5.1 of arXiv:2609.26723). -/
theorem isOpen_dense_fullSpark (m r : ℕ) :
    IsOpen {w : Fin m → Fin r → ℝ | FullSpark w} ∧
      Dense {w : Fin m → Fin r → ℝ | FullSpark w} :=
  ⟨isOpen_fullSpark m r, dense_fullSpark m r⟩

/-- Rank-one phase-retrieving families are dense when `m ≥ 2r − 1`
(Balan–Casazza–Edidin, Theorem 2.2, cited in the proof of Corollary 5.1 of arXiv:2609.26723). -/
theorem dense_doesPR_rankOne {m r : ℕ} (hm : 2 * r - 1 ≤ m) :
    Dense {w : Fin m → Fin r → ℝ | DoesPR fun i => vecMulVec (w i) (w i)} := by
  apply (dense_fullSpark m r).mono
  intro w hw
  exact hw.doesPR hm

/-- An open dense set of families of `m` real rank-one measurements does phase retrieval for
`m ≥ 2r − 1` (Balan–Casazza–Edidin, Theorem 2.2, cited in the proof of Corollary 5.1 of
arXiv:2609.26723). -/
theorem exists_open_dense_doesPR_rankOne {m r : ℕ} (hm : 2 * r - 1 ≤ m) :
    ∃ U : Set (Fin m → Fin r → ℝ), IsOpen U ∧ Dense U ∧
      ∀ w ∈ U, DoesPR fun i => vecMulVec (w i) (w i) :=
  ⟨_, isOpen_fullSpark m r, dense_fullSpark m r, fun _ hw => hw.doesPR hm⟩

/-- The phase-retrieving families of `2r − 1` rank-one measurements form an open set
(Balan–Casazza–Edidin, Corollary 2.7(1), cited in the proof of Corollary 5.1 of
arXiv:2609.26723). -/
theorem isOpen_doesPR_rankOne (r : ℕ) :
    IsOpen {w : Fin (2 * r - 1) → Fin r → ℝ | DoesPR fun i => vecMulVec (w i) (w i)} := by
  simpa only [doesPR_rankOne_iff_fullSpark] using isOpen_fullSpark (2 * r - 1) r

/-- The phase-retrieving families of `2r − 1` rank-one measurements form an open dense set
(Balan–Casazza–Edidin, Theorem 2.2 and Corollary 2.7(1), cited in the proof of Corollary 5.1
of arXiv:2609.26723). -/
theorem isOpen_dense_doesPR_rankOne (r : ℕ) :
    IsOpen {w : Fin (2 * r - 1) → Fin r → ℝ | DoesPR fun i => vecMulVec (w i) (w i)} ∧
      Dense {w : Fin (2 * r - 1) → Fin r → ℝ | DoesPR fun i => vecMulVec (w i) (w i)} :=
  ⟨isOpen_doesPR_rankOne r, dense_doesPR_rankOne le_rfl⟩

end TopComb.PhaseRetrieval
