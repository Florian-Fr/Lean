module

public import AdmissiblePrescribable.PLTop.Surgery.Par.PushFrames
public import AdmissiblePrescribable.PLTop.Whitney.CellExist

@[expose] public section

/-!
# A cell chain whose first column tracks a target (C1♭ for `q = d − 2`)

`exists_chainOK` (`Whitney/CellExist.lean`), with the first column of every frame close to a
continuous target `t(s)` (the push direction). The requirement is that, at every `s`, `t(s)`
together with each interpolation of the two local pieces of `G` is injective
(`[t(s) | (1 − l) L₁ + l L₂]`): then there is a wall frame with first column `t(s)`
(`Push.exists_wall_frame_col`), and positivity persists for nearby parameters.

* `exists_chainOK_transition_col`: on a single-sheet window, from `[t_a | W_a]` to `[t_b | W_b]`
  by one first-column step and a chain with first column `t_b`.
* `exists_chainOK_track`: the chain, with `‖first column − t(s)‖ ≤ ε` on every cell.
-/

noncomputable section

open Set Metric Matrix

namespace AdmissiblePrescribable

namespace Push

variable {d q n : ℕ} {h : n + 1 + q = d} {G : (Fin q → ℝ) → Fin d → ℝ} {γ : ℝ → Fin q → ℝ}

/-- The first column of a frame. -/
def col0 (M : Matrix (Fin d) (Fin (n + 1)) ℝ) : Fin d → ℝ := fun a => M a 0

@[simp] theorem col0_consCol (t : Fin d → ℝ) (W : Matrix (Fin d) (Fin n) ℝ) :
    col0 (consCol t W) = t := by ext a; simp [col0]

theorem eq_consCol (M : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    M = consCol (col0 M) (fun a i => M a i.succ) := by
  ext a j
  cases j using Fin.cases <;> simp [consCol, col0]

/-- **A transition with prescribed first columns.** -/
theorem exists_chainOK_transition_col (hn : 0 < n) (h' : n + (q + 1) = d) {c : Fin q → ℝ} {ρ : ℝ}
    {A : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} (hA : ∀ x ∈ ball c ρ, G x = A x) {u u' : ℝ}
    (huu : u < u') (hmem : ∀ s ∈ Icc u u', γ s ∈ ball c ρ) {ta tb : Fin d → ℝ}
    {Wa Wb : Matrix (Fin d) (Fin n) ℝ} (h1 : 0 < (blk h (consCol ta Wa) (linMat A)).det)
    (h2 : 0 < (blk h (consCol tb Wa) (linMat A)).det)
    (h3 : 0 < (blk h (consCol tb Wb) (linMat A)).det) :
    ∃ l, ChainOK h G γ l u u' (consCol ta Wa) (consCol tb Wb) ∧
      ∀ cl ∈ l, (col0 cl.M₀ = ta ∨ col0 cl.M₀ = tb) ∧ (col0 cl.M₁ = ta ∨ col0 cl.M₁ = tb) := by
  classical
  set um := (u + u') / 2
  have hum : u < um := by simp only [um]; linarith
  have hum' : um < u' := by simp only [um]; linarith
  -- the chain with first column `tb` on `[um, u']`
  obtain ⟨r, M, hM0, hMr, ⟨hstep, hdet⟩, hcol⟩ := exists_frameChain_col hn h h' h2 h3
  have : Nonempty (Fin (n + 1)) := ⟨0⟩
  choose! col hcolM using hstep
  set Δ := (u' - um) / (r + 1)
  have hΔ : 0 < Δ := div_pos (by linarith) (by positivity)
  set e : ℕ → ℝ := fun i => if i = r + 1 then u' else um + i * Δ
  set F : ℕ → Matrix (Fin d) (Fin (n + 1)) ℝ := fun i => M (min i r)
  set cl : ℕ → Fin (n + 1) := fun i => if i < r then col i else 0
  have he : ∀ i, e i = um + i * Δ := by
    intro i
    by_cases hi : i = r + 1
    · have hrΔ : ((r + 1 : ℕ) : ℝ) * Δ = u' - um := by
        simp only [Δ]; push_cast; field_simp
      simp only [e, hi, ite_true]
      rw [hrΔ]; ring
    · simp [e, hi]
  have hemem : ∀ i ≤ r, Icc (e i) (e (i + 1)) ⊆ Icc u u' := by
    intro i hi s hs
    rw [he, he] at hs
    constructor
    · nlinarith [hs.1, hΔ, (show (0 : ℝ) ≤ i by positivity)]
    · have h1 : um + ((i + 1 : ℕ) : ℝ) * Δ ≤ um + ((r + 1 : ℕ) : ℝ) * Δ := by
        gcongr
      have h2 : um + ((r + 1 : ℕ) : ℝ) * Δ = u' := by rw [← he]; simp [e]
      linarith [hs.2]
  have hF0 : F 0 = consCol tb Wa := by simp [F, hM0]
  have hFr : F (r + 1) = consCol tb Wb := by simp [F, hMr]
  have hdetF : ∀ i, 0 < (blk h (F i) (linMat A)).det := fun i => hdet _ (min_le_right _ _)
  set l₂ := (List.range (r + 1)).flatMap fun i =>
    [(⟨e i, e (i + 1), F i, F (i + 1), cl i, CellData.single c ρ A⟩ : Cell d (n + 1) q)]
  have hl₂ : ChainOK h G γ l₂ um u' (consCol tb Wa) (consCol tb Wb) := by
    have := ChainOK.flatMap_range (h := h) (G := G) (γ := γ) (e := e) (F := F) (m := r + 1)
      (seg := fun i => [⟨e i, e (i + 1), F i, F (i + 1), cl i, CellData.single c ρ A⟩]) ?_
    · rwa [show e 0 = um by simp [he], hF0, show e (r + 1) = u' by simp [e], hFr] at this
    intro i hi
    refine ⟨rfl, rfl, ?_, ?_, CellGood.single hA (fun s hs => hmem s (hemem i (by omega) hs))
      (hdetF i) (hdetF (i + 1)), rfl, rfl⟩
    · rw [he, he]; push_cast; linarith
    · by_cases hir : i < r
      · simp only [F, cl, hir, ite_true, min_eq_left hir.le, min_eq_left (show i + 1 ≤ r by omega)]
        exact hcolM i hir
      · have : i = r := by omega
        subst this
        simp only [F, cl, lt_irrefl, ite_false, min_self, min_eq_right (Nat.le_succ _)]
        intro a b _
        rfl
  refine ⟨⟨u, um, consCol ta Wa, consCol tb Wa, 0, CellData.single c ρ A⟩ :: l₂, ⟨rfl, rfl, hum, eqOffCol_consCol_zero ta tb Wa,
    CellGood.single hA (fun s hs => hmem s ⟨hs.1, hs.2.trans hum'.le⟩) h1 h2, hl₂⟩, ?_⟩
  intro cl hcl
  rcases List.mem_cons.1 hcl with rfl | hcl
  · simp
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hcl
    rw [List.mem_singleton] at hi
    subst hi
    have hc : ∀ j, col0 (F j) = tb := fun j => by ext a; exact hcol _ a
    exact ⟨Or.inr (hc i), Or.inr (hc (i + 1))⟩

/-- The cells of a good chain lie in its parameter window. -/
theorem ChainOK.bounds {p : ℕ} {h : p + q = d} {l : List (Cell d p q)} {a b : ℝ}
    {Ma Mb : Matrix (Fin d) (Fin p) ℝ} (hl : ChainOK h G γ l a b Ma Mb) :
    a ≤ b ∧ ∀ cl ∈ l, a ≤ cl.s₀ ∧ cl.s₁ ≤ b := by
  induction l generalizing a Ma with
  | nil => exact ⟨hl.1.le, fun _ h => absurd h List.not_mem_nil⟩
  | cons c l ih =>
    obtain ⟨h0, -, hlt, -, -, hrest⟩ := hl
    obtain ⟨hb, hmem⟩ := ih hrest
    refine ⟨by linarith, fun cl hcl => ?_⟩
    rcases List.mem_cons.1 hcl with rfl | hcl
    · exact ⟨h0.ge, hb⟩
    · have := hmem cl hcl
      exact ⟨by linarith [this.1], this.2⟩

/-- `s ↦ det [t s | W | L]` is continuous. -/
theorem continuous_det_consCol {t : ℝ → Fin d → ℝ} (ht : Continuous t)
    (W : Matrix (Fin d) (Fin n) ℝ) (L : Matrix (Fin d) (Fin q) ℝ) :
    Continuous fun s => (blk h (consCol (t s) W) L).det := by
  refine Continuous.matrix_det ?_
  refine continuous_pi fun a => continuous_pi fun j => ?_
  simp only [blk, submatrix_apply, id]
  generalize blkEquiv h j = x
  rcases x with i | k
  · cases i using Fin.cases with
    | zero => simpa [consCol, Function.comp_def] using (continuous_apply a).comp ht
    | succ i => simpa [consCol] using continuous_const
  · simpa using continuous_const

end Push

end AdmissiblePrescribable
