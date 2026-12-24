module

public import TopComb.TransformationGroups.SigmaSpaceBasic
public import TopComb.TransformationGroups.OrthogonalSpaceFixed

/-!
# Isotropy groups and orbit space of `Σ_k^{2n-1}`

Section I.7 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 54–55. Let `n ≥ 2` and `G = O(n)`.

* The isotropy group of `(x, y) ∈ S^{n-1} × Dⁿ` is the subgroup leaving the span of `x` and `y`
  fixed: it is conjugate to `O(n - 1)` (`TopComb.orthogonalStabilizer n 1`) when `x` and `y` are
  dependent and to `O(n - 2)` (`TopComb.orthogonalStabilizer n 2`) otherwise
  (`TopComb.SigmaPiece.orbitTypeOf_eq`). The isotropy groups of `Σ_k^{2n-1}` are those of
  `S^{n-1} × Dⁿ` (`TopComb.SigmaSpace.hasOrthogonalIsotropy`).
* Let `e₀, e₁` be the first two basis vectors and `D²₊ = {z ∈ ℂ | |z| ≤ 1, 0 ≤ Im z}`
  (`TopComb.halfDisk`). The points `(e₀, a e₀ + b e₁)`, `a + b i ∈ D²₊`, form a cross section
  (`TopComb.sigmaCrossSection`): a point `(x, y)` lies in the orbit of the point of `D²₊` with
  `a = x · y` and `b = √(|y|² - (x · y)²)` (`TopComb.SigmaPiece.halfDiskCoord`). So
  `(S^{n-1} × Dⁿ)/O(n) ≅ D²₊` (`TopComb.sigmaPieceSpaceOver`), and the torus
  `S^{n-1} × S^{n-1}` corresponds to the arc `|z| = 1`.
* `φ^k` preserves `x · y`, so `Σ_k^{2n-1}/O(n)` is the union of two copies of `D²₊` along their
  arcs. It is identified with the disk `D² = {|z| ≤ 1} ⊆ ℂ` by sending a point `a + b i` of the
  first copy to `a - √(1 - |a + b i|²) i` and of the second copy to `a + √(1 - |a + b i|²) i`
  (`TopComb.halfDiskLower`, `TopComb.halfDiskUpper`): the first copy goes to the lower half disk,
  the second to the upper half disk, and the arcs to the diameter `[-1, 1]`. The points of type
  `O(n - 1)` lie over the boundary circle and those of type `O(n - 2)` over the interior
  (`TopComb.sigmaSpaceOver`, an `O(n)`-space over `D²` in the sense of Section V.10).
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix Complex

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ}

/-! ### The invariants of a point of `S^{n-1} × Dⁿ` -/

namespace SigmaPiece

theorem abs_inner_le (p : SigmaPiece n) : |⟪p.fst, p.snd⟫| ≤ ‖p.snd‖ := by
  simpa [p.norm_fst] using abs_real_inner_le_norm p.fst p.snd

theorem inner_sq_le (p : SigmaPiece n) : ⟪p.fst, p.snd⟫ ^ 2 ≤ ‖p.snd‖ ^ 2 :=
  sq_le_sq.2 (by simpa [abs_norm] using p.abs_inner_le)

/-- **The cross-section coordinate** of `(x, y)`: the point
`x · y + √(|y|² - (x · y)²) i ∈ D²₊` (Bredon, p. 55). -/
def halfDiskCoord (p : SigmaPiece n) : ℂ :=
  ⟨⟪p.fst, p.snd⟫, √(‖p.snd‖ ^ 2 - ⟪p.fst, p.snd⟫ ^ 2)⟩

@[simp] theorem halfDiskCoord_re (p : SigmaPiece n) : p.halfDiskCoord.re = ⟪p.fst, p.snd⟫ :=
  rfl

@[simp] theorem halfDiskCoord_im (p : SigmaPiece n) :
    p.halfDiskCoord.im = √(‖p.snd‖ ^ 2 - ⟪p.fst, p.snd⟫ ^ 2) :=
  rfl

theorem normSq_halfDiskCoord (p : SigmaPiece n) : normSq p.halfDiskCoord = ‖p.snd‖ ^ 2 := by
  rw [normSq_apply, halfDiskCoord_re, halfDiskCoord_im, ← sq, ← sq,
    Real.sq_sqrt (sub_nonneg.2 p.inner_sq_le)]
  ring

theorem norm_halfDiskCoord (p : SigmaPiece n) : ‖p.halfDiskCoord‖ = ‖p.snd‖ := by
  rw [Complex.norm_def, normSq_halfDiskCoord, Real.sqrt_sq (norm_nonneg _)]

theorem continuous_halfDiskCoord : Continuous (halfDiskCoord : SigmaPiece n → ℂ) := by
  have h1 : Continuous fun p : SigmaPiece n => ⟪p.fst, p.snd⟫ :=
    continuous_fst.inner continuous_snd
  refine Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk ?_)
  exact ((continuous_norm.comp continuous_snd).pow 2 |>.sub (h1.pow 2)).sqrt

theorem halfDiskCoord_smul (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    (A • p).halfDiskCoord = p.halfDiskCoord := by
  simp only [halfDiskCoord, smul_fst, smul_snd, inner_orthogonalGroup_smul,
    norm_orthogonalGroup_smul]

/-- **Points with the same cross-section coordinate lie in one orbit.** -/
theorem exists_smul_eq {p q : SigmaPiece n} (h : p.halfDiskCoord = q.halfDiskCoord) :
    ∃ A : orthogonalGroup (Fin n) ℝ, A • p = q := by
  have hr : ‖q.snd‖ = ‖p.snd‖ := by rw [← norm_halfDiskCoord, ← h, norm_halfDiskCoord]
  have hc : ⟪q.fst, q.snd⟫ = ⟪p.fst, p.snd⟫ := by
    rw [← halfDiskCoord_re, ← h, halfDiskCoord_re]
  obtain ⟨L, hL₁, hL₂⟩ := exists_linearIsometryEquiv_of_norm_inner_eq
    (q.norm_fst.trans p.norm_fst.symm) hr hc
  obtain ⟨A, hA⟩ := exists_orthogonalGroup_smul_eq L
  exact ⟨A, ext (by rw [smul_fst, hA, hL₁]) (by rw [smul_snd, hA, hL₂])⟩

/-- A point lies on the torus exactly when its coordinate lies on the arc `|z| = 1`. -/
theorem mem_sigmaTorus_iff (p : SigmaPiece n) :
    p ∈ sigmaTorus n ↔ ‖p.halfDiskCoord‖ = 1 := by
  rw [norm_halfDiskCoord]
  rfl

end SigmaPiece

/-- **The half disk `D²₊ = {z ∈ ℂ | |z| ≤ 1, 0 ≤ Im z}`** (Bredon, p. 54). -/
def halfDisk : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}

theorem isClosed_halfDisk : IsClosed halfDisk :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_im)

theorem SigmaPiece.halfDiskCoord_mem (p : SigmaPiece n) : p.halfDiskCoord ∈ halfDisk :=
  ⟨p.norm_halfDiskCoord.trans_le p.norm_snd_le, Real.sqrt_nonneg _⟩

/-! ### The cross section `{e₀} × D²₊` -/

section CrossSection

variable (hn : 2 ≤ n)

/-- The first basis vector `e₀` of `ℝⁿ`. -/
abbrev sigmaE0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1

/-- The second basis vector `e₁` of `ℝⁿ`. -/
abbrev sigmaE1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, by omega⟩ 1

theorem norm_sigmaE0 : ‖sigmaE0 hn‖ = 1 :=
  EuclideanSpace.orthonormal_single.1 _

theorem norm_sigmaE1 : ‖sigmaE1 hn‖ = 1 :=
  EuclideanSpace.orthonormal_single.1 _

theorem inner_sigmaE0_sigmaE1 : ⟪sigmaE0 hn, sigmaE1 hn⟫ = 0 :=
  EuclideanSpace.orthonormal_single.2 (by simp [Fin.ext_iff])

theorem norm_sq_sigmaE (a b : ℝ) : ‖a • sigmaE0 hn + b • sigmaE1 hn‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_sq_smul_add_smul, norm_sigmaE0, norm_sigmaE1, inner_sigmaE0_sigmaE1]
  ring

theorem inner_sigmaE (a b : ℝ) : ⟪sigmaE0 hn, a • sigmaE0 hn + b • sigmaE1 hn⟫ = a := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sigmaE0_sigmaE1,
    real_inner_self_eq_norm_sq, norm_sigmaE0]
  ring

/-- **The cross section** `{e₀} × D²₊` (Bredon, p. 54): the point `(e₀, a e₀ + b e₁)` for
`z = a + b i`. -/
def sigmaCrossSection (z : ℂ) (hz : ‖z‖ ≤ 1) : SigmaPiece n :=
  SigmaPiece.mk (sigmaE0 hn) (z.re • sigmaE0 hn + z.im • sigmaE1 hn) (norm_sigmaE0 hn) (by
    rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_sigmaE, sq, sq, ← normSq_apply,
      ← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) hz)

theorem halfDiskCoord_sigmaCrossSection {z : ℂ} (hz : z ∈ halfDisk) :
    (sigmaCrossSection hn z hz.1).halfDiskCoord = z := by
  apply Complex.ext
  · exact inner_sigmaE hn _ _
  · change √(‖z.re • sigmaE0 hn + z.im • sigmaE1 hn‖ ^ 2 -
      ⟪sigmaE0 hn, z.re • sigmaE0 hn + z.im • sigmaE1 hn⟫ ^ 2) = z.im
    rw [norm_sq_sigmaE, inner_sigmaE, add_sub_cancel_left, Real.sqrt_sq hz.2]

/-- **Every point of `S^{n-1} × Dⁿ` is carried into the cross section `{e₀} × D²₊`** by an
element of `O(n)`. -/
theorem exists_smul_eq_sigmaCrossSection (p : SigmaPiece n) :
    ∃ A : orthogonalGroup (Fin n) ℝ,
      A • p = sigmaCrossSection hn p.halfDiskCoord p.halfDiskCoord_mem.1 :=
  SigmaPiece.exists_smul_eq (halfDiskCoord_sigmaCrossSection hn p.halfDiskCoord_mem).symm

end CrossSection

/-! ### Isotropy groups -/

section Isotropy

variable (hn : 2 ≤ n)

theorem mem_orthogonalStabilizer_one_iff {A : orthogonalGroup (Fin n) ℝ} :
    A ∈ orthogonalStabilizer n 1 ↔ A • sigmaE0 hn = sigmaE0 hn := by
  simp only [orthogonalStabilizer, Subgroup.mem_iInf, mem_stabilizer_iff]
  refine ⟨fun h => h _ (by simp), fun h i hi => ?_⟩
  have : i = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.1 hi)
  rw [this]
  exact h

theorem mem_orthogonalStabilizer_two_iff {A : orthogonalGroup (Fin n) ℝ} :
    A ∈ orthogonalStabilizer n 2 ↔ A • sigmaE0 hn = sigmaE0 hn ∧ A • sigmaE1 hn = sigmaE1 hn := by
  simp only [orthogonalStabilizer, Subgroup.mem_iInf, mem_stabilizer_iff]
  refine ⟨fun h => ⟨h _ (by simp), h _ (by simp)⟩, fun h i hi => ?_⟩
  rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1) with hi | hi
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]
    exact h.1
  · rw [show i = ⟨1, by omega⟩ from Fin.ext hi]
    exact h.2

/-- The isotropy group of a point of the cross section. -/
theorem stabilizer_sigmaCrossSection {z : ℂ} (hz : ‖z‖ ≤ 1) :
    stabilizer (orthogonalGroup (Fin n) ℝ) (sigmaCrossSection hn z hz) =
      if z.im = 0 then orthogonalStabilizer n 1 else orthogonalStabilizer n 2 := by
  ext A
  rw [mem_stabilizer_iff]
  have key : A • sigmaCrossSection hn z hz = sigmaCrossSection hn z hz ↔
      A • sigmaE0 hn = sigmaE0 hn ∧ z.im • A • sigmaE1 hn = z.im • sigmaE1 hn := by
    constructor
    · intro h
      have h1 := congrArg SigmaPiece.fst h
      have h2 := congrArg SigmaPiece.snd h
      simp only [SigmaPiece.smul_fst, SigmaPiece.smul_snd, sigmaCrossSection,
        SigmaPiece.mk_fst, SigmaPiece.mk_snd, smul_add, smul_comm A] at h1 h2
      rw [h1] at h2
      exact ⟨h1, add_left_cancel h2⟩
    · rintro ⟨h1, h2⟩
      refine SigmaPiece.ext ?_ ?_
      · exact h1
      · change A • (z.re • sigmaE0 hn + z.im • sigmaE1 hn) = _
        rw [smul_add, smul_comm A, smul_comm A, h1, h2]
        rfl
  rw [key]
  split_ifs with h
  · rw [mem_orthogonalStabilizer_one_iff hn, h, zero_smul, zero_smul, eq_self_iff_true, and_true]
  · rw [mem_orthogonalStabilizer_two_iff hn, smul_right_injective _ h |>.eq_iff]

/-- **The isotropy groups of `S^{n-1} × Dⁿ`** (Bredon, p. 54): the isotropy group of `(x, y)` is
conjugate to `O(n - 1)` when `x` and `y` are dependent (the coordinate lies on the diameter
`Im z = 0`) and to `O(n - 2)` otherwise. -/
theorem SigmaPiece.orbitTypeOf_eq (hn : 2 ≤ n) (p : SigmaPiece n) :
    orbitTypeOf (orthogonalGroup (Fin n) ℝ) p =
      if p.halfDiskCoord.im = 0 then OrbitType.mk (orthogonalStabilizer n 1)
      else OrbitType.mk (orthogonalStabilizer n 2) := by
  obtain ⟨A, hA⟩ := exists_smul_eq_sigmaCrossSection hn p
  rw [← orbitTypeOf_smul _ A, hA, orbitTypeOf, stabilizer_sigmaCrossSection]
  split_ifs <;> rfl

/-- The coordinate has `Im z = 0` exactly when its norm is `|x · y|`. -/
theorem SigmaPiece.halfDiskCoord_im_eq_zero_iff (p : SigmaPiece n) :
    p.halfDiskCoord.im = 0 ↔ ⟪p.fst, p.snd⟫ ^ 2 = ‖p.snd‖ ^ 2 := by
  rw [halfDiskCoord_im, Real.sqrt_eq_zero (sub_nonneg.2 p.inner_sq_le), sub_eq_zero, eq_comm]

end Isotropy

/-! ### The orbit space of `S^{n-1} × Dⁿ` -/

open Classical in
variable (n) in
/-- The orbit structure of `D²₊`: type `O(n - 1)` on the diameter `Im z = 0`, type `O(n - 2)`
elsewhere. -/
def halfDiskOrbitStructure (z : halfDisk) : OrbitType (orthogonalGroup (Fin n) ℝ) :=
  if (z : ℂ).im = 0 then OrbitType.mk (orthogonalStabilizer n 1)
  else OrbitType.mk (orthogonalStabilizer n 2)

/-- A continuous bijection from an orbit space of a compact space onto a Hausdorff space,
induced by an invariant map whose fibers are orbits, is a homeomorphism. -/
def orbitHomeomorphOfFibers {G W Z : Type*} [Group G] [MulAction G W] [TopologicalSpace W]
    [CompactSpace W] [TopologicalSpace Z] [T2Space Z] (f : C(W, Z))
    (hinv : ∀ (g : G) w, f (g • w) = f w) (hfib : ∀ w w', f w = f w' → ∃ g : G, g • w = w')
    (hsurj : Function.Surjective f) : orbitRel.Quotient G W ≃ₜ Z := by
  let F : orbitRel.Quotient G W → Z := Quotient.lift f fun a b hab => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
    exact hinv g b
  have hF : Continuous F := f.continuous.quotient_lift _
  have hb : Function.Bijective F := by
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · induction x using Quotient.inductionOn with | h w => ?_
      induction y using Quotient.inductionOn with | h w' => ?_
      obtain ⟨g, hg⟩ := hfib w w' hxy
      exact Quotient.sound (mem_orbit_iff.2 ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩)
    · obtain ⟨w, rfl⟩ := hsurj z
      exact ⟨Quotient.mk _ w, rfl⟩
  haveI : CompactSpace (orbitRel.Quotient G W) :=
    Quotient.mk_surjective.compactSpace continuous_quotient_mk'
  exact (Equiv.ofBijective F hb).toHomeomorphOfContinuousClosed hF hF.isClosedMap

theorem orbitHomeomorphOfFibers_mk {G W Z : Type*} [Group G] [MulAction G W]
    [TopologicalSpace W] [CompactSpace W] [TopologicalSpace Z] [T2Space Z] (f : C(W, Z))
    (hinv : ∀ (g : G) w, f (g • w) = f w) (hfib : ∀ w w', f w = f w' → ∃ g : G, g • w = w')
    (hsurj : Function.Surjective f) (w : W) :
    orbitHomeomorphOfFibers f hinv hfib hsurj (Quotient.mk _ w) = f w :=
  rfl

/-- The cross-section coordinate as a map to `D²₊`. -/
def SigmaPiece.halfDiskMap : C(SigmaPiece n, halfDisk) :=
  ⟨fun p => ⟨p.halfDiskCoord, p.halfDiskCoord_mem⟩,
    SigmaPiece.continuous_halfDiskCoord.subtype_mk _⟩

/-- **`(S^{n-1} × Dⁿ)/O(n) ≅ D²₊`** (Bredon, p. 55): `S^{n-1} × Dⁿ` is an `O(n)`-space over the
half disk `D²₊`, with orbit types `O(n - 1)` over the diameter and `O(n - 2)` elsewhere; the
projection is the cross-section coordinate. -/
def sigmaPieceSpaceOver (hn : 2 ≤ n) :
    SpaceOver (halfDiskOrbitStructure n) (SigmaPiece n) where
  homeo := orbitHomeomorphOfFibers SigmaPiece.halfDiskMap
    (fun A p => Subtype.ext (p.halfDiskCoord_smul A))
    (fun p q h => SigmaPiece.exists_smul_eq (congrArg Subtype.val h))
    fun z => ⟨sigmaCrossSection hn z z.2.1, Subtype.ext (halfDiskCoord_sigmaCrossSection hn z.2)⟩
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with | h p => ?_
    rw [orbitStructure_mk, SigmaPiece.orbitTypeOf_eq hn]
    rfl

theorem sigmaPieceSpaceOver_proj (hn : 2 ≤ n) (p : SigmaPiece n) :
    ((sigmaPieceSpaceOver hn).proj p : ℂ) = p.halfDiskCoord :=
  rfl

/-! ### The orbit space of `Σ_k^{2n-1}` -/

/-- The embedding of `D²₊` onto the lower half disk: `a + b i ↦ a - √(1 - |a + b i|²) i`. -/
def halfDiskLower (z : ℂ) : ℂ := ⟨z.re, -√(1 - ‖z‖ ^ 2)⟩

/-- The embedding of `D²₊` onto the upper half disk: `a + b i ↦ a + √(1 - |a + b i|²) i`. -/
def halfDiskUpper (z : ℂ) : ℂ := ⟨z.re, √(1 - ‖z‖ ^ 2)⟩

theorem continuous_halfDiskLower : Continuous halfDiskLower :=
  Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk
    ((continuous_const.sub (continuous_norm.pow 2)).sqrt.neg))

theorem continuous_halfDiskUpper : Continuous halfDiskUpper :=
  Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk
    (continuous_const.sub (continuous_norm.pow 2)).sqrt)

/-- On the arc `|z| = 1` the two embeddings agree. -/
theorem halfDiskLower_eq_halfDiskUpper {z : ℂ} (hz : ‖z‖ = 1) :
    halfDiskLower z = halfDiskUpper z := by
  simp [halfDiskLower, halfDiskUpper, hz]

theorem normSq_halfDiskLower {z : ℂ} (hz : ‖z‖ ≤ 1) :
    normSq (halfDiskLower z) = 1 - z.im ^ 2 := by
  have h : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, normSq_apply]
  have h1 := Real.mul_self_sqrt (sub_nonneg.2 (pow_le_one₀ (n := 2) (norm_nonneg _) hz))
  rw [normSq_apply]
  change z.re * z.re + (-√(1 - ‖z‖ ^ 2)) * (-√(1 - ‖z‖ ^ 2)) = _
  rw [neg_mul_neg, h1, h]
  ring

theorem normSq_halfDiskUpper {z : ℂ} (hz : ‖z‖ ≤ 1) :
    normSq (halfDiskUpper z) = 1 - z.im ^ 2 := by
  have h : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, normSq_apply]
  have h1 := Real.mul_self_sqrt (sub_nonneg.2 (pow_le_one₀ (n := 2) (norm_nonneg _) hz))
  rw [normSq_apply]
  change z.re * z.re + √(1 - ‖z‖ ^ 2) * √(1 - ‖z‖ ^ 2) = _
  rw [h1, h]
  ring

end TopComb
