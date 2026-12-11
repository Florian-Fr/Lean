module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Stiefel sets, frame moves, and lifting along families of frames

Linear-frame bookkeeping (frames are matrices, `GL⁺` is "positive determinant", no
Gram–Schmidt). This file is the continuous engine of LF1 (Stiefel extension,
`TopComb.MW.LinearFrame.Extension`) and LF3 (`TopComb.MW.LinearFrame.GLStab`), proved for
continuous maps first; PL approximation then makes them PL.

* `TopComb.MW.LinearFrame.Stief n m`: `n × m` real matrices with injective `mulVec` (linearly
  independent columns); `TopComb.MW.LinearFrame.GLPos n`: `n × n` matrices of positive determinant.
  Both are open (`isOpen_stief`, via `mem_stief_iff_det`: `A ∈ Stief ↔ det (Aᵀ A) ≠ 0`).
* `TopComb.MW.LinearFrame.linv A = det (AᵀA)⁻¹ • adj (AᵀA) Aᵀ`, a left inverse of `A ∈ Stief`,
  continuous on `Stief` (no matrix inverse, no Gram–Schmidt).
* `TopComb.MW.LinearFrame.frameMove A B = 1 + (B − A) · linv A`: a square matrix with
  `frameMove A B * A = B` and `frameMove A A = 1` (`frameMove_mul`, `frameMove_self`).
* `TopComb.MW.LinearFrame.exists_frameMove_det_pos` (**uniform step**): over a compact subset `K` of
  `Stief`, there is `δ > 0` with `det (frameMove A B) > 0` whenever `A ∈ K`, `dist A B < δ`
  (Lebesgue number lemma).
* `TopComb.MW.LinearFrame.exists_lift` (**lifting**): a continuous family `c t x ∈ Stief`, `t ∈ [0,1]`,
  `x` in a compact metric `S`, is moved by a continuous `G : S → GL⁺` with
  `G x * c 0 x = c 1 x`, and `G x = 1` wherever `c · x` is constant. `G` is a finite product of
  frame moves along a fine subdivision of `[0,1]`. This is the covering homotopy property of
  `GL_n → Stief(n, m)` in the form used by LF1 (trivialization over a ball) and LF3 (moving the
  last column).
-/

namespace TopComb.MW.LinearFrame

open Matrix Set Metric

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {n m : ℕ}

/-! ### Stiefel sets -/

/-- The **Stiefel set**: `n × m` real matrices with linearly independent columns (injective
`mulVec`). -/
def Stief (n m : ℕ) : Set (Matrix (Fin n) (Fin m) ℝ) := {A | Function.Injective A.mulVec}

/-- `GL⁺_n`: real `n × n` matrices of positive determinant. -/
def GLPos (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) := {A | 0 < A.det}

/-- A matrix has independent columns iff its Gram matrix `AᵀA` is invertible. -/
theorem mem_stief_iff_det {A : Matrix (Fin n) (Fin m) ℝ} : A ∈ Stief n m ↔ (Aᵀ * A).det ≠ 0 := by
  constructor
  · intro hA h0
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv
    have hdot : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0 := by
      have : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = 0 := by rw [hAv, dotProduct_zero]
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
      rwa [dotProduct_comm] at this
    have h1 : A *ᵥ v = 0 := dotProduct_self_eq_zero.1 hdot
    exact hA (h1.trans (mulVec_zero A).symm)
  · intro hdet v w hvw
    have h : (Aᵀ * A) *ᵥ v = (Aᵀ * A) *ᵥ w := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hvw]
    have hu : IsUnit (Aᵀ * A) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    exact (Matrix.mulVec_injective_iff_isUnit.2 hu) h

theorem continuous_gramDet : Continuous fun A : Matrix (Fin n) (Fin m) ℝ => (Aᵀ * A).det :=
  (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det

/-- The Stiefel set is open. -/
theorem isOpen_stief : IsOpen (Stief n m) := by
  have : Stief n m = (fun A : Matrix (Fin n) (Fin m) ℝ => (Aᵀ * A).det) ⁻¹' {0}ᶜ := by
    ext A
    simp [mem_stief_iff_det]
  rw [this]
  exact isOpen_compl_singleton.preimage continuous_gramDet

/-- `GL⁺_n` is open. -/
theorem isOpen_glPos : IsOpen (GLPos n) :=
  isOpen_lt continuous_const continuous_id.matrix_det

/-- An invertible matrix times a matrix with independent columns has independent columns. -/
theorem mul_mem_stief {G : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hG : G.det ≠ 0) (hA : A ∈ Stief n m) : G * A ∈ Stief n m := by
  have hGi : Function.Injective G.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hG))
  intro v w h
  simp only [← mulVec_mulVec] at h
  exact hA (hGi h)

/-- Products of matrix-valued maps continuous on a set are continuous on it. -/
theorem _root_.ContinuousOn.matMul {X : Type*} [TopologicalSpace X] {s : Set X} {a b c : ℕ}
    {A : X → Matrix (Fin a) (Fin b) ℝ} {B : X → Matrix (Fin b) (Fin c) ℝ}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) : ContinuousOn (fun x => A x * B x) s :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hA.prodMk hB)

/-! ### The left inverse and the frame move -/

/-- A left inverse of `A ∈ Stief`, `det (AᵀA)⁻¹ • adj (AᵀA) Aᵀ`. -/
noncomputable def linv (A : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  ((Aᵀ * A).det)⁻¹ • ((Aᵀ * A).adjugate * Aᵀ)

theorem linv_mul {A : Matrix (Fin n) (Fin m) ℝ} (hA : A ∈ Stief n m) : linv A * A = 1 := by
  have h := mem_stief_iff_det.1 hA
  rw [linv, Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ h,
    one_smul]

theorem continuousOn_linv : ContinuousOn (linv (n := n) (m := m)) (Stief n m) := by
  have h1 : ContinuousOn (fun A : Matrix (Fin n) (Fin m) ℝ => ((Aᵀ * A).det)⁻¹) (Stief n m) :=
    continuous_gramDet.continuousOn.inv₀ fun A hA => mem_stief_iff_det.1 hA
  have h2 : Continuous fun A : Matrix (Fin n) (Fin m) ℝ => (Aᵀ * A).adjugate * Aᵀ :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_adjugate.matrix_mul
      continuous_id.matrix_transpose
  exact h1.smul h2.continuousOn

/-- The **frame move** `1 + (B − A) · linv A`: it sends the frame `A` to the frame `B`. -/
noncomputable def frameMove (A B : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (B - A) * linv A

theorem frameMove_mul {A : Matrix (Fin n) (Fin m) ℝ} (hA : A ∈ Stief n m)
    (B : Matrix (Fin n) (Fin m) ℝ) : frameMove A B * A = B := by
  rw [frameMove, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, linv_mul hA, Matrix.mul_one]
  abel

@[simp] theorem frameMove_self (A : Matrix (Fin n) (Fin m) ℝ) : frameMove A A = 1 := by
  simp [frameMove]

theorem continuousOn_frameMove :
    ContinuousOn (fun p : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ => frameMove p.1 p.2)
      (Stief n m ×ˢ univ) := by
  refine continuousOn_const.add (ContinuousOn.matMul ?_ ?_)
  · exact (continuous_snd.sub continuous_fst).continuousOn
  · exact continuousOn_linv.comp continuous_fst.continuousOn fun p hp => hp.1

/-- **Uniform step.** Over a compact subset `K` of the Stiefel set there is `δ > 0` such that
the frame move from `A ∈ K` to any `B` with `dist A B < δ` has positive determinant. -/
theorem exists_frameMove_det_pos {K : Set (Matrix (Fin n) (Fin m) ℝ)} (hK : IsCompact K)
    (hKS : K ⊆ Stief n m) :
    ∃ δ > 0, ∀ A ∈ K, ∀ B, dist A B < δ → 0 < (frameMove A B).det := by
  set W : Set (Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
    (Stief n m ×ˢ univ) ∩ (fun p => frameMove p.1 p.2) ⁻¹' (GLPos n) with hW
  have hWo : IsOpen W := by
    have := (continuousOn_frameMove (n := n) (m := m)).isOpen_inter_preimage
      (isOpen_stief.prod isOpen_univ) isOpen_glPos
    simpa [hW] using this
  -- for each `A ∈ K`, a ball around `(A, A)` inside `W`
  have hball : ∀ A : K, ∃ ε > 0, ball ((A : Matrix _ _ ℝ), (A : Matrix _ _ ℝ)) ε ⊆ W := by
    intro A
    refine Metric.isOpen_iff.1 hWo _ ⟨⟨hKS A.2, mem_univ _⟩, ?_⟩
    simp [GLPos]
  choose ε hε hεW using hball
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric hK (c := fun A : K => ball (A : Matrix _ _ ℝ) (ε A))
    (fun _ => isOpen_ball) (fun A hA => mem_iUnion.2 ⟨⟨A, hA⟩, mem_ball_self (hε _)⟩)
  refine ⟨δ, hδ, fun A hA B hAB => ?_⟩
  obtain ⟨i, hi⟩ := hcov A hA
  have h1 : A ∈ ball (i : Matrix _ _ ℝ) (ε i) := hi (mem_ball_self hδ)
  have h2 : B ∈ ball (i : Matrix _ _ ℝ) (ε i) := hi (by rw [mem_ball, dist_comm]; exact hAB)
  have : (A, B) ∈ W := hεW i (by rw [← ball_prod_same]; exact ⟨h1, h2⟩)
  exact this.2

/-! ### Lifting along a family of frames -/

section Lift

variable {X : Type*} [PseudoMetricSpace X]

/-- The partial products of frame moves along the subdivision `t_k = k / N`. -/
noncomputable def liftProd (c : ℝ → X → Matrix (Fin n) (Fin m) ℝ) (N : ℕ) :
    ℕ → X → Matrix (Fin n) (Fin n) ℝ
  | 0 => fun _ => 1
  | k + 1 => fun x => frameMove (c (k / N) x) (c ((k + 1 : ℕ) / N) x) * liftProd c N k x

theorem div_mem_Icc {k N : ℕ} (hk : k ≤ N) : (k / N : ℝ) ∈ Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · refine ⟨by positivity, (div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hk)⟩

/-- **Lifting.** A continuous family of frames `c t x ∈ Stief n m` (`t ∈ [0,1]`, `x ∈ S`, `S`
compact) is transported by a continuous `G : S → GL⁺_n`: `G x * c 0 x = c 1 x`; moreover
`G x = 1` wherever `t ↦ c t x` is constant. -/
theorem exists_lift {S : Set X} (hS : IsCompact S) (c : ℝ → X → Matrix (Fin n) (Fin m) ℝ)
    (hc : ContinuousOn (fun p : ℝ × X => c p.1 p.2) (Icc 0 1 ×ˢ S))
    (hcS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, c t x ∈ Stief n m) :
    ∃ G : X → Matrix (Fin n) (Fin n) ℝ, ContinuousOn G S ∧ (∀ x ∈ S, 0 < (G x).det) ∧
      (∀ x ∈ S, G x * c 0 x = c 1 x) ∧
      (∀ x ∈ S, (∀ t ∈ Icc (0 : ℝ) 1, c t x = c 0 x) → G x = 1) := by
  have hcpt : IsCompact (Icc (0 : ℝ) 1 ×ˢ S) := isCompact_Icc.prod hS
  set K := (fun p : ℝ × X => c p.1 p.2) '' (Icc 0 1 ×ˢ S) with hKdef
  have hK : IsCompact K := hcpt.image_of_continuousOn hc
  have hKS : K ⊆ Stief n m := by
    rintro _ ⟨p, hp, rfl⟩
    exact hcS _ hp.1 _ hp.2
  obtain ⟨δ, hδ, hstep⟩ := exists_frameMove_det_pos hK hKS
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    (hcpt.uniformContinuousOn_of_continuous hc) δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN1 : (1 : ℝ) / N < η := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hη] at hN
    linarith
  -- consecutive frames are `δ`-close
  have hclose : ∀ k < N, ∀ x ∈ S, dist (c (k / N) x) (c ((k + 1 : ℕ) / N) x) < δ := by
    intro k hk x hx
    refine huc (k / N, x) ⟨div_mem_Icc hk.le, hx⟩ (((k + 1 : ℕ) : ℝ) / N, x)
      ⟨div_mem_Icc hk, hx⟩ ?_
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    have : (k / N : ℝ) - ((k + 1 : ℕ) : ℝ) / N = -(1 / N) := by
      push_cast
      ring
    rw [this, abs_neg, abs_of_pos (div_pos one_pos hNpos)]
    exact max_lt hN1 hη
  -- the invariant of the partial products
  have hinv : ∀ k ≤ N, ContinuousOn (liftProd c N k) S ∧
      (∀ x ∈ S, 0 < (liftProd c N k x).det) ∧
      (∀ x ∈ S, liftProd c N k x * c 0 x = c (k / N) x) ∧
      (∀ x ∈ S, (∀ t ∈ Icc (0 : ℝ) 1, c t x = c 0 x) → liftProd c N k x = 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨continuousOn_const, fun x _ => by simp [liftProd], fun x _ => by simp [liftProd],
        fun x _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      have hcont_t : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (c t) S := fun t ht =>
        hc.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨ht, hx⟩
      refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun x hx hconst => ?_⟩
      · refine ContinuousOn.matMul ?_ h1
        refine continuousOn_frameMove.comp
          ((hcont_t _ (div_mem_Icc (by omega))).prodMk (hcont_t _ (div_mem_Icc hk))) ?_
        intro x hx
        exact ⟨hcS _ (div_mem_Icc (by omega)) x hx, mem_univ _⟩
      · simp only [liftProd]
        rw [Matrix.det_mul]
        have hmem : c (k / N) x ∈ K := ⟨((k : ℝ) / N, x), ⟨div_mem_Icc (by omega), hx⟩, rfl⟩
        exact mul_pos (hstep _ hmem _ (hclose k (by omega) x hx)) (h2 x hx)
      · simp only [liftProd]
        rw [Matrix.mul_assoc, h3 x hx, frameMove_mul (hcS _ (div_mem_Icc (by omega)) x hx)]
      · simp only [liftProd]
        rw [h4 x hx hconst, hconst _ (div_mem_Icc (by omega)), hconst _ (div_mem_Icc hk),
          frameMove_self, Matrix.mul_one]
  obtain ⟨h1, h2, h3, h4⟩ := hinv N le_rfl
  refine ⟨liftProd c N N, h1, h2, fun x hx => ?_, h4⟩
  rw [h3 x hx, div_self hNpos.ne']

end Lift

end TopComb.MW.LinearFrame
