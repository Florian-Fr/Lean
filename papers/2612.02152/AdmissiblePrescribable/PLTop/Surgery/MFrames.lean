module

public import AdmissiblePrescribable.PLTop.Surgery.FrameCompl

@[expose] public section

/-!
# The `M`-frames at `X` and `Y` (C1♭)

For transverse sheets `A : ℝ^p → ℝ^d`, `B : ℝ^q → ℝ^d` (injective, `range A ⊔ range B = ⊤`,
`p + q = k + d`), `exists_M_frames` gives `α : ℝ^k → ℝ^p`, `β : ℝ^k → ℝ^q` with `A α = B β`,
`α` injective, and every pair `A x = B y` of the form `(α m, β m)`: a basis of the pull-back
`{(x, y) | A x = B y}`, which has dimension `k`.
-/

noncomputable section

open Set Matrix Module

namespace AdmissiblePrescribable

variable {p q d k : ℕ}

/-- **The `M`-frames.** -/
theorem exists_M_frames (A : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) (B : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ)
    (hB : Function.Injective B)
    (hAB : LinearMap.range A ⊔ LinearMap.range B = ⊤) (hpq : p + q = k + d) :
    ∃ (α : Matrix (Fin p) (Fin k) ℝ) (β : Matrix (Fin q) (Fin k) ℝ),
      Function.Injective α.mulVec ∧ (∀ m, A (α *ᵥ m) = B (β *ᵥ m)) ∧
      ∀ x y, A x = B y → ∃ m, x = α *ᵥ m ∧ y = β *ᵥ m := by
  classical
  -- the pull-back as a kernel
  set L : ((Fin p → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] Fin d → ℝ :=
    A.comp (LinearMap.fst ℝ _ _) - B.comp (LinearMap.snd ℝ _ _)
  have hL : LinearMap.range L = ⊤ := by
    rw [eq_top_iff, ← hAB, sup_le_iff]
    constructor
    · rintro _ ⟨x, rfl⟩; exact ⟨(x, 0), by simp [L]⟩
    · rintro _ ⟨y, rfl⟩; exact ⟨(0, -y), by simp [L]⟩
  have hdim : finrank ℝ (LinearMap.ker L) = k := by
    have := LinearMap.finrank_range_add_finrank_ker L
    rw [hL, finrank_top, finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun] at this
    omega
  set b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker L) hdim
  set α : Matrix (Fin p) (Fin k) ℝ := Matrix.of fun a i => ((b i : (Fin p → ℝ) × (Fin q → ℝ))).1 a
  set β : Matrix (Fin q) (Fin k) ℝ := Matrix.of fun a i => ((b i : (Fin p → ℝ) × (Fin q → ℝ))).2 a
  have hsum : ∀ m : Fin k → ℝ, ((∑ i, m i • b i : LinearMap.ker L) : (Fin p → ℝ) × (Fin q → ℝ)) = (α *ᵥ m, β *ᵥ m) := by
    intro m
    ext a <;> simp [α, β, mulVec, dotProduct, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, mul_comm]
  have hker : ∀ m : Fin k → ℝ, A (α *ᵥ m) = B (β *ᵥ m) := fun m => by
    have h := (∑ i, m i • b i : LinearMap.ker L).2
    rw [LinearMap.mem_ker, hsum] at h
    simpa [L, sub_eq_zero] using h
  refine ⟨α, β, fun m m' hmm => ?_, hker, fun x y hxy => ?_⟩
  · -- injectivity
    have h0 : α *ᵥ (m - m') = 0 := by rw [mulVec_sub, hmm, sub_self]
    have hy : β *ᵥ (m - m') = 0 := by
      apply hB
      rw [← hker, h0, map_zero, map_zero]
    have hz : (∑ i, (m - m') i • b i : LinearMap.ker L) = 0 := by
      apply Subtype.ext
      rw [hsum, h0, hy]; rfl
    have := (Fintype.linearIndependent_iff.1 b.linearIndependent) _ hz
    exact sub_eq_zero.1 (funext this)
  · -- every pair
    have hmem : ((x, y) : (Fin p → ℝ) × (Fin q → ℝ)) ∈ LinearMap.ker L := by
      simp [L, hxy]
    refine ⟨fun i => b.repr ⟨(x, y), hmem⟩ i, ?_⟩
    have h := b.sum_repr ⟨(x, y), hmem⟩
    have h2 := congrArg (fun z : LinearMap.ker L => (z : (Fin p → ℝ) × (Fin q → ℝ))) h
    simp only at h2
    rw [hsum] at h2
    exact ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩


variable {n r : ℕ}

/-- The fibre frame `[s e | H]` (`s = -1` at `X`, `s = 1` at `Y`). -/
def ncol (s : ℝ) (e : Fin p → ℝ) (H : Matrix (Fin p) (Fin r) ℝ) : Matrix (Fin p) (Fin (r + 1)) ℝ :=
  Matrix.of fun a j => (Fin.cons (s * e a) (fun i => H a i) : Fin (r + 1) → ℝ) j

theorem ncol_mulVec (s : ℝ) (e : Fin p → ℝ) (H : Matrix (Fin p) (Fin r) ℝ) (z : Fin (r + 1) → ℝ) :
    ncol s e H *ᵥ z = (s * z 0) • e + H *ᵥ Fin.tail z := by
  ext a
  simp [ncol, mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail, mul_comm, mul_left_comm]
  ring

theorem ncol_negCol (s : ℝ) (e : Fin p → ℝ) (H : Matrix (Fin p) (Fin r) ℝ) (i : Fin r) :
    ncol s e (H * negCol i) = ncol s e H * negCol i.succ := by
  ext a j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [ncol, negCol, Matrix.mul_diagonal, Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · by_cases hj : j = i
    · subst hj; simp [ncol, negCol, Matrix.mul_diagonal]
    · simp [ncol, negCol, Matrix.mul_diagonal, hj]

/-- **The fibre frame is complementary to `G` when the box frame is a basis.** -/
theorem det_fib_ne_zero (hn : n + 1 = p) (hkr : k + r = n) (hd : r + 1 + q = d)
    {AF : Matrix (Fin d) (Fin p) ℝ} {AG : Matrix (Fin d) (Fin q) ℝ}
    (hAG : Function.Injective AG.mulVec) {α : Matrix (Fin p) (Fin k) ℝ}
    (hpb : ∀ x y, AF *ᵥ x = AG *ᵥ y → ∃ m, x = α *ᵥ m) {e : Fin p → ℝ}
    {H : Matrix (Fin p) (Fin r) ℝ} (hbox : (blk hn (catC hkr α H) (colOf e)).det ≠ 0) {s : ℝ}
    (hs : s ≠ 0) : (blk hd (AF * ncol s e H) AG).det ≠ 0 := by
  have hbu : IsUnit (blk hn (catC hkr α H) (colOf e)) :=
    (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hbox)
  have hbinj := mulVec_injective_iff_isUnit.2 hbu
  have hinj : Function.Injective (blk hd (AF * ncol s e H) AG).mulVec := by
    intro x y hxy
    have h0 : blk hd (AF * ncol s e H) AG *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    rw [eq_elim_blkEquiv hd (x - y), blk_mulVec, ← mulVec_mulVec] at h0
    set z := fun i => (x - y) ((blkEquiv hd).symm (Sum.inl i))
    set w := fun i => (x - y) ((blkEquiv hd).symm (Sum.inr i))
    obtain ⟨m, hm⟩ := hpb (ncol s e H *ᵥ z) (-w) (by
      rw [mulVec_neg, ← sub_eq_zero, sub_neg_eq_add]; exact h0)
    -- `[α | H | e] (-m, tail z, s z₀) = 0`
    have hzero : blk hn (catC hkr α H) (colOf e) *ᵥ
        Shear.ι hn (s * z 0) (Sum.elim (-m) (Fin.tail z) ∘ blkEquiv hkr) = 0 := by
      rw [blk_catC_mulVec, mulVec_neg, ← hm, ncol_mulVec]; abel
    have hv := hbinj (hzero.trans (mulVec_zero _).symm)
    have hz0 : s * z 0 = 0 := by
      have := congrFun hv (Shear.i₀ hn); rwa [Shear.ι_i₀] at this
    have htail : Fin.tail z = 0 := funext fun i => by
      have := congrFun hv ((blkEquiv hn).symm (Sum.inl ((blkEquiv hkr).symm (Sum.inr i))))
      simpa [Shear.ι] using this
    have hz : z = 0 := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i
      · exact (mul_eq_zero.1 hz0).resolve_left hs
      · exact congrFun htail j
    have hw : w = 0 := by
      have : AG *ᵥ w = 0 := by rw [hz, mulVec_zero, mulVec_zero, zero_add] at h0; exact h0
      exact hAG (this.trans (mulVec_zero _).symm)
    have : x - y = 0 := by
      ext c
      obtain ⟨c, rfl⟩ := (blkEquiv hd).symm.surjective c
      rcases c with i | i
      · exact congrFun hz i
      · exact congrFun hw i
    exact sub_eq_zero.1 this
  exact isUnit_iff_ne_zero.1 ((isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 hinj))


theorem det_fib_negCol (hd : r + 1 + q = d) (AF : Matrix (Fin d) (Fin p) ℝ)
    (AG : Matrix (Fin d) (Fin q) ℝ) (s : ℝ) (e : Fin p → ℝ) (H : Matrix (Fin p) (Fin r) ℝ)
    (i : Fin r) :
    (blk hd (AF * ncol s e (H * negCol i)) AG).det = -(blk hd (AF * ncol s e H) AG).det := by
  have := det_blk_mul_add hd (AF * ncol s e H) AG (negCol i.succ) 0
  rw [Matrix.mul_zero, add_zero, det_negCol, mul_neg_one, Matrix.mul_assoc, ← ncol_negCol] at this
  exact this

/-- **The flips.** Some complement `H` and a column flip of the `M`-frames make both the box
frame `[α' | H | e]` and the fibre frame `[AF (s e) | AF H | AG]` positive. -/
theorem exists_flipped_frames (hn : n + 1 = p) (hkr : k + r = n) (hd : r + 1 + q = d) (hk : 0 < k)
    (hr : 0 < r) {AF : Matrix (Fin d) (Fin p) ℝ} {AG : Matrix (Fin d) (Fin q) ℝ}
    (hAG : Function.Injective AG.mulVec) {α : Matrix (Fin p) (Fin k) ℝ} {β : Matrix (Fin q) (Fin k) ℝ}
    (hα : Function.Injective α.mulVec) (hαβ : ∀ m, AF *ᵥ (α *ᵥ m) = AG *ᵥ (β *ᵥ m))
    (hpb : ∀ x y, AF *ᵥ x = AG *ᵥ y → ∃ m, x = α *ᵥ m) {e : Fin p → ℝ}
    (he : ∀ y, AF *ᵥ e ≠ AG *ᵥ y) {s : ℝ} (hs : s ≠ 0) :
    ∃ (X : Matrix (Fin k) (Fin k) ℝ) (H : Matrix (Fin p) (Fin r) ℝ), X * X = 1 ∧
      0 < (blk hn (catC hkr (α * X) H) (colOf e)).det ∧ 0 < (blk hd (AF * ncol s e H) AG).det := by
  -- `[α | e]` is independent
  have hind : ∀ (z : Fin k → ℝ) (c : ℝ), α *ᵥ z + c • e = 0 → z = 0 ∧ c = 0 := by
    intro z c h
    have hc : c = 0 := by
      by_contra hc
      apply he (-(c⁻¹ • (β *ᵥ z)))
      have : e = -(c⁻¹ • (α *ᵥ z)) := by
        rw [eq_neg_iff_add_eq_zero, add_comm, ← smul_eq_zero_iff_right hc, smul_add, smul_smul,
          mul_inv_cancel₀ hc, one_smul]; exact h
      rw [this, mulVec_neg, mulVec_smul, hαβ, mulVec_neg, mulVec_smul]
    subst hc
    exact ⟨hα (by simpa using h), rfl⟩
  obtain ⟨H₀, hH₀⟩ := exists_compl_det_pos hkr hn hr hind
  have hneg1 : negCol (⟨0, hk⟩ : Fin k) * negCol ⟨0, hk⟩ = 1 := by
    rw [negCol, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext j
    by_cases hj : j = ⟨0, hk⟩
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  -- first make the fibre frame positive
  obtain ⟨H, hbox, hfib⟩ : ∃ H : Matrix (Fin p) (Fin r) ℝ,
      (blk hn (catC hkr α H) (colOf e)).det ≠ 0 ∧ 0 < (blk hd (AF * ncol s e H) AG).det := by
    have hf := det_fib_ne_zero hn hkr hd hAG hpb hH₀.ne' hs
    rcases lt_or_gt_of_ne hf with h | h
    · refine ⟨H₀ * negCol ⟨0, hr⟩, ?_, ?_⟩
      · rw [det_negR]; exact neg_ne_zero.2 hH₀.ne'
      · rw [det_fib_negCol]; linarith
    · exact ⟨H₀, hH₀.ne', h⟩
  -- then the box frame, by an `M`-column
  rcases lt_or_gt_of_ne hbox with h | h
  · refine ⟨negCol ⟨0, hk⟩, H, hneg1, ?_, hfib⟩
    rw [det_negB]; linarith
  · exact ⟨1, H, by simp, by simpa using h, hfib⟩

end AdmissiblePrescribable
