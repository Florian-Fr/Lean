module

public import TopComb.TransformationGroups.OverHigherDisksDiagonal

/-!
# Self-equivalences of `S^{4n-1}` over `D³` as maps `D³ → M₂(ℂ)`

For Exercise V.9 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 295. A self-equivalence `f` over `D³` of `S^{4n-1}` with the diagonal action of `U(n)`
is determined by the map `M : D³ → M₂(ℂ)` with `f(R(x) ⊕ 0) = M(x) ⊕ 0`
(`TopComb.exists_frameMap`), which is a frame map (`TopComb.IsFrameMap`):
`Mᴴ M = ½ (1 + x·σ)`, and `M(x)` is a multiple of `½ (1 + x·σ)` for `|x| = 1`. Conversely a
homotopy of frame maps gives a homotopy of self-equivalences (`TopComb.frameHomotopy`,
`TopComb.homotopicWith_of_frameMap`): the image `B` of `A` is the unique point with
`Aᴴ B = R(x) M(x)` over the same `x`.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix Module Topology unitInterval

namespace TopComb

/-- The disk `D³`. -/
local notation "𝔻³" => closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- **Frame maps**: the condition on `M(x) ∈ M₂(ℂ)` at `x ∈ D³`, `Mᴴ M = ½ (1 + x·σ)`, and `M` is a
multiple of `½ (1 + x·σ)` for `|x| = 1`. -/
def IsFrameAt (x : EuclideanSpace ℝ (Fin 3)) (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Mᴴ * M = density x ∧ (‖x‖ = 1 → ∃ c : ℂ, M = c • density x)

theorem density_mul_self {x : EuclideanSpace ℝ (Fin 3)} (h : ‖x‖ = 1) :
    density x * density x = density x := by
  have := densityRoot_mul_self h.le
  rwa [densityRoot_of_norm_eq_one h] at this

theorem isUnit_det_densityRoot {x : EuclideanSpace ℝ (Fin 3)} (h : ‖x‖ < 1) :
    IsUnit (densityRoot x).det := by
  rw [det_densityRoot h.le, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
  have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  positivity

theorem isFrameAt_densityRoot (x : 𝔻³) : IsFrameAt x.1 (densityRoot x.1) :=
  ⟨DiagonalSphere.conjTranspose_densityRoot_mul x, fun h =>
    ⟨1, by rw [one_smul, densityRoot_of_norm_eq_one h]⟩⟩

/-- For a frame `M` at `x` there is `Y` with `R² Y = R M` and `Yᴴ R M = R²`: `Y = R⁻¹ M` for
`|x| < 1` and `Y = M` for `|x| = 1`. -/
theorem IsFrameAt.exists_factor {x : 𝔻³} {M : Matrix (Fin 2) (Fin 2) ℂ} (h : IsFrameAt x.1 M) :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℂ, density x.1 * Y = densityRoot x.1 * M ∧
      Yᴴ * (densityRoot x.1 * M) = density x.1 := by
  have hx := mem_closedBall_zero_iff.1 x.2
  rcases hx.lt_or_eq with hx1 | hx1
  · have hu := isUnit_det_densityRoot hx1
    refine ⟨(densityRoot x.1)⁻¹ * M, ?_, ?_⟩
    · rw [← densityRoot_mul_self hx, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
    · rw [conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_densityRoot,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu, h.1]
  · obtain ⟨c, hc⟩ := h.2 hx1
    have hP : density x.1 * M = M := by
      rw [hc, Matrix.mul_smul, density_mul_self hx1]
    rw [densityRoot_of_norm_eq_one hx1]
    exact ⟨M, rfl, by rw [hP, h.1]⟩

open scoped ComplexOrder in
/-- **The image of `A` under the self-equivalence with frame map `M`** is the unique `B` over the
same point `x` with `Aᴴ B = R(x) M(x)`. -/
theorem existsUnique_frameImage {n : ℕ} (A : DiagonalSphere n) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsFrameAt A.base.1 M) :
    ∃! B : DiagonalSphere n, B.base = A.base ∧ A.1ᴴ * B.1 = densityRoot A.base.1 * M := by
  obtain ⟨Y, h1, h2⟩ := h.exists_factor
  have h3 : Yᴴ * density A.base.1 * Y = density A.base.1 := by
    rw [Matrix.mul_assoc, h1, h2]
  have h4 : (A.1 * Y)ᴴ * (A.1 * Y) = density A.base.1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.1ᴴ, A.density_base,
      ← Matrix.mul_assoc, h3]
  let B₀ : DiagonalSphere n := ⟨A.1 * Y, (DiagonalSphere.mem_iff _).2 (by
    rw [h4, trace_density])⟩
  have hB₀ : B₀.1 = A.1 * Y := rfl
  refine ⟨B₀, ⟨DiagonalSphere.base_eq_iff.2 h4, ?_⟩, fun B hB => ?_⟩
  · rw [hB₀, ← Matrix.mul_assoc, A.density_base, h1]
  · apply Subtype.ext
    rw [hB₀, ← sub_eq_zero, ← conjTranspose_mul_self_eq_zero, conjTranspose_sub, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, h4, B.density_base, hB.1]
    have h5 : (A.1 * Y)ᴴ * B.1 = density A.base.1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, hB.2, h2]
    have h6 : B.1ᴴ * (A.1 * Y) = density A.base.1 := by
      rw [← conjTranspose_density, ← h5, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [h5, h6, sub_self]

section Homotopy

variable {n : ℕ} {T : Type*} [TopologicalSpace T] (M : C(T × 𝔻³, Matrix (Fin 2) (Fin 2) ℂ))

/-- The images `B` of `A` under the self-equivalences with frame maps `M(t, ·)` depend continuously
on `(t, A)`. -/
theorem exists_frameHomotopy (hM : ∀ t (x : 𝔻³), IsFrameAt x.1 (M (t, x))) :
    ∃ F : C(T × DiagonalSphere n, DiagonalSphere n), ∀ p B, F p = B ↔
      B.base = p.2.base ∧ p.2.1ᴴ * B.1 = densityRoot p.2.base.1 * M (p.1, p.2.base) := by
  have hex : ∀ p : T × DiagonalSphere n, ∃ B₀ : DiagonalSphere n, ∀ B, B₀ = B ↔
      B.base = p.2.base ∧ p.2.1ᴴ * B.1 = densityRoot p.2.base.1 * M (p.1, p.2.base) := fun p => by
    obtain ⟨B₀, h1, h2⟩ :=
      existsUnique_frameImage p.2 (M := M (p.1, p.2.base)) (hM p.1 p.2.base)
    exact ⟨B₀, fun B => ⟨fun h => h ▸ h1, fun h => (h2 B h).symm⟩⟩
  choose F hF using hex
  have h : F.graph = {q | q.2.base = q.1.2.base} ∩
        {q | q.1.2.1ᴴ * q.2.1 = densityRoot q.1.2.base.1 * M (q.1.1, q.1.2.base)} := by
    ext q
    exact hF q.1 q.2
  have hb := DiagonalSphere.continuous_base (n := n)
  have hc : Continuous fun q : (T × DiagonalSphere n) × DiagonalSphere n => q.1.2 :=
    continuous_snd.comp continuous_fst
  refine ⟨⟨F, continuous_of_isClosed_graph ?_⟩, hF⟩
  rw [h]
  refine (isClosed_eq (hb.comp continuous_snd) (hb.comp hc)).inter (isClosed_eq ?_ ?_)
  · exact (continuous_subtype_val.comp hc).matrix_conjTranspose.matrix_mul
      (continuous_subtype_val.comp continuous_snd)
  · exact (continuous_densityRoot.comp (continuous_subtype_val.comp (hb.comp hc))).matrix_mul
      (M.continuous.comp ((continuous_fst.comp continuous_fst).prodMk (hb.comp hc)))

/-- **The homotopy of self-equivalences given by a homotopy of frame maps** `M(t, ·)`. -/
def frameHomotopy (hM : ∀ t (x : 𝔻³), IsFrameAt x.1 (M (t, x))) :
    C(T × DiagonalSphere n, DiagonalSphere n) :=
  (exists_frameHomotopy M hM).choose

theorem frameHomotopy_eq (hM : ∀ t (x : 𝔻³), IsFrameAt x.1 (M (t, x))) (t : T)
    (A B : DiagonalSphere n)
    (h1 : B.base = A.base) (h2 : A.1ᴴ * B.1 = densityRoot A.base.1 * M (t, A.base)) :
    frameHomotopy M hM (t, A) = B :=
  ((exists_frameHomotopy M hM).choose_spec (t, A) B).2 ⟨h1, h2⟩

theorem frameHomotopy_spec (hM : ∀ t (x : 𝔻³), IsFrameAt x.1 (M (t, x))) (t : T)
    (A : DiagonalSphere n) :
    (frameHomotopy M hM (t, A)).base = A.base ∧
      A.1ᴴ * (frameHomotopy M hM (t, A)).1 = densityRoot A.base.1 * M (t, A.base) :=
  ((exists_frameHomotopy M hM).choose_spec (t, A) (frameHomotopy M hM (t, A))).1 rfl

theorem frameHomotopy_smul (hM : ∀ t (x : 𝔻³), IsFrameAt x.1 (M (t, x))) (t : T)
    (g : unitaryGroup (Fin n) ℂ) (A : DiagonalSphere n) :
    frameHomotopy M hM (t, g • A) = g • frameHomotopy M hM (t, A) := by
  obtain ⟨h1, h2⟩ := frameHomotopy_spec M hM t A
  apply frameHomotopy_eq
  · rw [DiagonalSphere.base_smul, DiagonalSphere.base_smul, h1]
  · rw [DiagonalSphere.base_smul, DiagonalSphere.coe_smul, DiagonalSphere.coe_smul,
      conjTranspose_mul_self_smul, h2]

theorem frameHomotopy_sect (hn : 2 ≤ n) (hM : ∀ t (x : 𝔻³), IsFrameAt x.1 (M (t, x))) (t : T)
    (x : 𝔻³) :
    frameHomotopy M hM (t, DiagonalSphere.sect hn x) =
      DiagonalSphere.ofFrame hn (M (t, x)) x.1 (hM t x).1 := by
  apply frameHomotopy_eq
  · rw [DiagonalSphere.base_sect, DiagonalSphere.base_eq_iff, DiagonalSphere.coe_ofFrame,
      DiagonalSphere.conjTranspose_twoFrame_mul_mul hn, (hM t x).1]
  · rw [DiagonalSphere.base_sect, DiagonalSphere.coe_ofFrame, DiagonalSphere.coe_sect,
      DiagonalSphere.conjTranspose_twoFrame_mul_mul hn, conjTranspose_densityRoot]

end Homotopy

section SelfEquivalence

variable {n : ℕ} (hn : 2 ≤ n)

theorem isSelfEquivalence_diagonal_iff (f : C(DiagonalSphere n, DiagonalSphere n)) :
    (diagonalSpaceOver hn).IsSelfEquivalence f ↔
      (∀ (g : unitaryGroup (Fin n) ℂ) A, f (g • A) = g • f A) ∧ ∀ A, (f A).base = A.base :=
  (diagonalSpaceOver hn).isSelfEquivalence_iff f

/-- Equivariant maps are determined by the values on the section `x ↦ R(x) ⊕ 0`. -/
theorem eq_of_sect_eq {f f' : DiagonalSphere n → DiagonalSphere n}
    (hf : ∀ (g : unitaryGroup (Fin n) ℂ) A, f (g • A) = g • f A)
    (hf' : ∀ (g : unitaryGroup (Fin n) ℂ) A, f' (g • A) = g • f' A)
    (h : ∀ x, f (DiagonalSphere.sect hn x) = f' (DiagonalSphere.sect hn x))
    (A : DiagonalSphere n) : f A = f' A := by
  obtain ⟨g, hg⟩ := DiagonalSphere.exists_eq_smul_sect hn A
  rw [hg, hf, hf', h]

include hn in
/-- `1 - 2 E Q Eᴴ` is unitary for a hermitian projection `Q` and `Eᴴ E = 1`. -/
theorem exists_unitary_reflection {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Qᴴ = Q)
    (hQ2 : Q * Q = Q) :
    ∃ g : unitaryGroup (Fin n) ℂ, g.1 = 1 - (2 : ℂ) • (DiagonalSphere.twoFrame n * Q *
      (DiagonalSphere.twoFrame n)ᴴ) := by
  set E := DiagonalSphere.twoFrame n with hE
  have h1 : (E * Q * Eᴴ) * (E * Q * Eᴴ) = E * Q * Eᴴ := by
    rw [Matrix.mul_assoc (E * Q), ← Matrix.mul_assoc Eᴴ, ← Matrix.mul_assoc Eᴴ,
      DiagonalSphere.conjTranspose_twoFrame_mul hn, Matrix.one_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc E, hQ2]
  have h2 : (E * Q * Eᴴ)ᴴ = E * Q * Eᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hQ, Matrix.mul_assoc]
  refine ⟨⟨1 - (2 : ℂ) • (E * Q * Eᴴ), ?_⟩, rfl⟩
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_smul, h2,
    conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_smul, h1]
  simp only [Matrix.one_mul, Matrix.mul_one, star_ofNat]
  module

/-- `P M P = tr(P M) P` for `2 × 2` matrices with `det P = 0`. -/
theorem mul_mul_eq_trace_smul {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.det = 0)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : P * M * P = (P * M).trace • P := by
  rw [Matrix.det_fin_two] at hP
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
  · linear_combination (-(M 1 1)) * hP
  · linear_combination (M 0 1) * hP
  · linear_combination (M 1 0) * hP
  · linear_combination (-(M 0 0)) * hP

open scoped ComplexOrder in
/-- **The frame map of a self-equivalence.** For a self-equivalence `f` of `S^{4n-1}` over `D³`
there is a map `M : D³ → M₂(ℂ)`, a frame at each point, with `f(R(x) ⊕ 0) = M(x) ⊕ 0`. -/
theorem exists_frameMap {f : C(DiagonalSphere n, DiagonalSphere n)}
    (hf : (diagonalSpaceOver hn).IsSelfEquivalence f) :
    ∃ M : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ), (∀ x, IsFrameAt x.1 (M x)) ∧
      ∀ x, (f (DiagonalSphere.sect hn x)).1 = DiagonalSphere.twoFrame n * M x := by
  obtain ⟨hf1, hf2⟩ := (isSelfEquivalence_diagonal_iff hn f).1 hf
  set E := DiagonalSphere.twoFrame n with hE
  have hEE : Eᴴ * E = 1 := DiagonalSphere.conjTranspose_twoFrame_mul hn
  have hfix : ∀ (g : unitaryGroup (Fin n) ℂ) (x : 𝔻³),
      g.1 * (E * densityRoot x.1) = E * densityRoot x.1 →
      g.1 * (f (DiagonalSphere.sect hn x)).1 = (f (DiagonalSphere.sect hn x)).1 := fun g x h => by
    have h1 : g • DiagonalSphere.sect hn x = DiagonalSphere.sect hn x := Subtype.ext h
    rw [← DiagonalSphere.coe_smul, ← hf1, h1]
  let M : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨fun x => Eᴴ * (f (DiagonalSphere.sect hn x)).1, continuous_const.matrix_mul
      (continuous_subtype_val.comp (f.continuous.comp (DiagonalSphere.sect hn).continuous))⟩
  have hMx : ∀ x, M x = Eᴴ * (f (DiagonalSphere.sect hn x)).1 := fun _ => rfl
  have hM : ∀ x, (f (DiagonalSphere.sect hn x)).1 = E * M x := fun x => by
    obtain ⟨g, hg⟩ := exists_unitary_reflection hn (Q := 1) conjTranspose_one (Matrix.one_mul 1)
    have hg' : (-g).1 = (2 : ℂ) • (E * Eᴴ) - 1 := by
      change -g.1 = _
      rw [hg, Matrix.mul_one, neg_sub]
    have h1 := hfix (-g) x (by
      rw [hg', Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hEE,
        Matrix.one_mul, Matrix.one_mul]
      module)
    rw [hg', Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, ← hMx] at h1
    have h2 : (2 : ℂ) • (E * M x) = (2 : ℂ) • (f (DiagonalSphere.sect hn x)).1 := by
      rw [two_smul ℂ (f _).1]
      exact sub_eq_iff_eq_add.1 h1
    exact (smul_right_injective _ two_ne_zero h2).symm
  have hgram : ∀ x, (M x)ᴴ * M x = density x.1 := fun x => by
    rw [← DiagonalSphere.conjTranspose_twoFrame_mul_mul hn, ← hE, ← hM,
      DiagonalSphere.density_base, hf2, DiagonalSphere.base_sect]
  refine ⟨M, fun x => ⟨hgram x, fun hx => ?_⟩, hM⟩
  set P := density x.1 with hP
  have hPP : P * P = P := density_mul_self hx
  have hPs : Pᴴ = P := conjTranspose_density _
  obtain ⟨g, hg⟩ := exists_unitary_reflection hn (Q := 1 - P)
    (by rw [conjTranspose_sub, conjTranspose_one, hPs])
    (by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, hPP, sub_self, sub_zero])
  have hgE : ∀ L : Matrix (Fin 2) (Fin 2) ℂ,
      g.1 * (E * L) = E * L - (2 : ℂ) • (E * ((1 - P) * L)) := fun L => by
    rw [hg, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Eᴴ, hEE, Matrix.one_mul, Matrix.mul_assoc]
  have h1 := hfix g x (by
    rw [hgE, densityRoot_of_norm_eq_one hx, ← hP, Matrix.sub_mul, hPP, Matrix.one_mul, sub_self,
      Matrix.mul_zero, smul_zero, sub_zero])
  rw [hM, hgE, sub_eq_self, smul_eq_zero_iff_right two_ne_zero] at h1
  have h2 : P * M x = M x := by
    have h3 := congrArg (Eᴴ * ·) h1
    simp only [← Matrix.mul_assoc, hEE, Matrix.one_mul, Matrix.mul_zero] at h3
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h3
    exact h3.symm
  have h4 : M x * P = M x := by
    rw [← sub_eq_zero, ← conjTranspose_mul_self_eq_zero, conjTranspose_sub, conjTranspose_mul, hPs,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (M x)ᴴ, hgram, ← hP, hPP, hPP, sub_self]
  have hdet : P.det = 0 := by
    rw [hP, det_density, hx]
    simp
  exact ⟨(P * M x).trace, by rw [← mul_mul_eq_trace_smul hdet, h2, h4]⟩

/-- **A homotopy of frame maps gives a homotopy of self-equivalences.** -/
theorem homotopicWith_of_frameMap {f f' : C(DiagonalSphere n, DiagonalSphere n)}
    (hf : (diagonalSpaceOver hn).IsSelfEquivalence f)
    (hf' : (diagonalSpaceOver hn).IsSelfEquivalence f')
    (M : C(I × 𝔻³, Matrix (Fin 2) (Fin 2) ℂ)) (hM : ∀ t (x : 𝔻³), IsFrameAt x.1 (M (t, x)))
    (h0 : ∀ x, (f (DiagonalSphere.sect hn x)).1 = DiagonalSphere.twoFrame n * M (0, x))
    (h1 : ∀ x, (f' (DiagonalSphere.sect hn x)).1 = DiagonalSphere.twoFrame n * M (1, x)) :
    ContinuousMap.HomotopicWith f f' (diagonalSpaceOver hn).IsSelfEquivalence := by
  have hf1 := (isSelfEquivalence_diagonal_iff hn f).1 hf
  have hf1' := (isSelfEquivalence_diagonal_iff hn f').1 hf'
  refine ⟨⟨⟨frameHomotopy M hM, fun A => ?_, fun A => ?_⟩, fun t => ?_⟩⟩
  · refine eq_of_sect_eq hn (f := fun A => frameHomotopy M hM (0, A)) (frameHomotopy_smul M hM 0)
      hf1.1 (fun x => ?_) A
    rw [frameHomotopy_sect M hn]
    exact Subtype.ext (h0 x).symm
  · refine eq_of_sect_eq hn (f := fun A => frameHomotopy M hM (1, A)) (frameHomotopy_smul M hM 1)
      hf1'.1 (fun x => ?_) A
    rw [frameHomotopy_sect M hn]
    exact Subtype.ext (h1 x).symm
  · exact (isSelfEquivalence_diagonal_iff hn _).2 ⟨frameHomotopy_smul M hM t, fun A =>
      (frameHomotopy_spec M hM t A).1⟩

end SelfEquivalence

end TopComb
