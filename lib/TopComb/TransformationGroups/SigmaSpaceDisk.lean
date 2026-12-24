module

public import TopComb.TransformationGroups.SigmaSpaceOrbit

/-!
# `Σ_k^{2n-1}` as an `O(n)`-space over `D²`

Section I.7 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 55: for `n ≥ 2`, `Σ_k^{2n-1}/O(n) ≈ D²`, the union of two copies of the orbit space
`D²₊` of `S^{n-1} × Dⁿ` along the arc corresponding to `S^{n-1} × S^{n-1}`.

* `TopComb.SigmaSpace.diskMap`: the projection `Σ_k^{2n-1} → D² = {z ∈ ℂ | |z| ≤ 1}`, given on
  the first copy by `TopComb.halfDiskLower` and on the second by `TopComb.halfDiskUpper` applied
  to the cross-section coordinate. It is invariant and its fibers are the orbits.
* `TopComb.SigmaSpace.orbitTypeOf_eq`: the isotropy groups of `Σ_k^{2n-1}` are those of
  `S^{n-1} × Dⁿ`, conjugate to `O(n - 1)` over the boundary circle of `D²` and to `O(n - 2)` over
  the interior; `TopComb.SigmaSpace.hasOrthogonalIsotropy`.
* `TopComb.sigmaSpaceOver`: `Σ_k^{2n-1}` is an `O(n)`-space over `D²` with the orbit structure
  `TopComb.diskOrbitStructure` (type `O(n - 1)` on `S¹`, `O(n - 2)` on the interior).
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix Complex

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ}

/-! ### The two half disks in `D²` -/

theorem halfDiskLower_re (z : ℂ) : (halfDiskLower z).re = z.re := rfl

theorem halfDiskLower_im (z : ℂ) : (halfDiskLower z).im = -√(1 - ‖z‖ ^ 2) := rfl

theorem halfDiskUpper_re (z : ℂ) : (halfDiskUpper z).re = z.re := rfl

theorem halfDiskUpper_im (z : ℂ) : (halfDiskUpper z).im = √(1 - ‖z‖ ^ 2) := rfl

theorem norm_halfDiskLower_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖halfDiskLower z‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_halfDiskLower hz]
  nlinarith [sq_nonneg z.im]

theorem norm_halfDiskUpper_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖halfDiskUpper z‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_halfDiskUpper hz]
  nlinarith [sq_nonneg z.im]

theorem norm_halfDiskLower_eq_one_iff {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖halfDiskLower z‖ = 1 ↔ z.im = 0 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, normSq_halfDiskLower hz,
    sub_eq_self, pow_eq_zero_iff two_ne_zero]

theorem norm_halfDiskUpper_eq_one_iff {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖halfDiskUpper z‖ = 1 ↔ z.im = 0 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, normSq_halfDiskUpper hz,
    sub_eq_self, pow_eq_zero_iff two_ne_zero]

/-- A point of `D²₊` is determined by its real part and its norm. -/
theorem eq_of_re_eq_of_norm_eq {z w : ℂ} (hz : z ∈ halfDisk) (hw : w ∈ halfDisk)
    (hre : z.re = w.re) (hn : ‖z‖ = ‖w‖) : z = w := by
  have h : z.im ^ 2 = w.im ^ 2 := by
    have := congrArg (· ^ 2) hn
    simp only [Complex.sq_norm, normSq_apply, hre] at this
    nlinarith
  exact Complex.ext hre ((sq_eq_sq₀ hz.2 hw.2).1 h)

theorem norm_eq_of_sqrt_eq {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : √(1 - ‖z‖ ^ 2) = √(1 - ‖w‖ ^ 2)) : ‖z‖ = ‖w‖ := by
  rw [Real.sqrt_inj (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hz))
    (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hw))] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

/-- `TopComb.halfDiskLower` is injective on `D²₊`. -/
theorem injOn_halfDiskLower : InjOn halfDiskLower halfDisk := fun z hz w hw h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  exact eq_of_re_eq_of_norm_eq hz hw h1 (norm_eq_of_sqrt_eq hz.1 hw.1 (neg_inj.1 h2))

/-- `TopComb.halfDiskUpper` is injective on `D²₊`. -/
theorem injOn_halfDiskUpper : InjOn halfDiskUpper halfDisk := fun z hz w hw h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  exact eq_of_re_eq_of_norm_eq hz hw h1 (norm_eq_of_sqrt_eq hz.1 hw.1 h2)

/-- The point of `D²₊` over a point `z` of `D²`: `Re z + √(1 - |z|²) i`. -/
def halfDiskOfDisk (z : ℂ) : ℂ := ⟨z.re, √(1 - ‖z‖ ^ 2)⟩

theorem halfDiskOfDisk_mem {z : ℂ} (hz : ‖z‖ ≤ 1) : halfDiskOfDisk z ∈ halfDisk := by
  refine ⟨?_, Real.sqrt_nonneg _⟩
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_apply]
  change z.re * z.re + √(1 - ‖z‖ ^ 2) * √(1 - ‖z‖ ^ 2) ≤ 1
  rw [Real.mul_self_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hz)), Complex.sq_norm,
    normSq_apply]
  nlinarith [mul_self_nonneg z.im]

theorem norm_sq_halfDiskOfDisk {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖halfDiskOfDisk z‖ ^ 2 = 1 - z.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  change z.re * z.re + √(1 - ‖z‖ ^ 2) * √(1 - ‖z‖ ^ 2) = _
  rw [Real.mul_self_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hz)), Complex.sq_norm,
    normSq_apply]
  ring

theorem halfDiskLower_halfDiskOfDisk {z : ℂ} (hz : ‖z‖ ≤ 1) (him : z.im ≤ 0) :
    halfDiskLower (halfDiskOfDisk z) = z := by
  refine Complex.ext rfl ?_
  rw [halfDiskLower_im, norm_sq_halfDiskOfDisk hz, sub_sub_cancel, Real.sqrt_sq_eq_abs,
    abs_of_nonpos him, neg_neg]

theorem halfDiskUpper_halfDiskOfDisk {z : ℂ} (hz : ‖z‖ ≤ 1) (him : 0 ≤ z.im) :
    halfDiskUpper (halfDiskOfDisk z) = z := by
  refine Complex.ext rfl ?_
  rw [halfDiskUpper_im, norm_sq_halfDiskOfDisk hz, sub_sub_cancel, Real.sqrt_sq him]

/-! ### The projection `Σ_k^{2n-1} → D²` -/

/-- `φ^k` preserves the cross-section coordinate. -/
theorem halfDiskCoord_sigmaPhi_zpow (k : ℤ) (a : SigmaTorus n) :
    ((sigmaPhi n ^ k) a).val.halfDiskCoord = a.val.halfDiskCoord := by
  have hi := inner_sigmaPhi_zpow k a
  have h1 := ((sigmaPhi n ^ k) a).norm_snd
  have h2 := a.norm_snd
  simp only [SigmaTorus.fst, SigmaTorus.snd] at hi h1 h2
  unfold SigmaPiece.halfDiskCoord
  rw [hi, h1, h2]

namespace SigmaSpace

variable {k : ℤ}

/-- The map of the first copy of `S^{n-1} × Dⁿ` to the lower half of `D²`. -/
def lowerMap : C(SigmaPiece n, ℂ) :=
  ⟨fun p => halfDiskLower p.halfDiskCoord,
    continuous_halfDiskLower.comp SigmaPiece.continuous_halfDiskCoord⟩

/-- The map of the second copy of `S^{n-1} × Dⁿ` to the upper half of `D²`. -/
def upperMap : C(SigmaPiece n, ℂ) :=
  ⟨fun p => halfDiskUpper p.halfDiskCoord,
    continuous_halfDiskUpper.comp SigmaPiece.continuous_halfDiskCoord⟩

variable (n k) in
/-- **The projection `Σ_k^{2n-1} → D² ⊆ ℂ`** (Bredon, p. 55): a point `(x, y)` with
cross-section coordinate `w` goes to `Re w - √(1 - |w|²) i` in the first copy and to
`Re w + √(1 - |w|²) i` in the second copy. -/
def diskCoord : C(SigmaSpace n k, ℂ) :=
  desc lowerMap upperMap fun a => by
    change halfDiskLower a.val.halfDiskCoord = halfDiskUpper ((sigmaPhi n ^ k) a).val.halfDiskCoord
    rw [halfDiskCoord_sigmaPhi_zpow]
    exact halfDiskLower_eq_halfDiskUpper
      ((SigmaPiece.norm_halfDiskCoord _).trans a.norm_snd)

@[simp] theorem diskCoord_inl (p : SigmaPiece n) :
    diskCoord n k (inl p) = halfDiskLower p.halfDiskCoord :=
  rfl

@[simp] theorem diskCoord_inr (p : SigmaPiece n) :
    diskCoord n k (inr p) = halfDiskUpper p.halfDiskCoord :=
  rfl

theorem norm_diskCoord_le (z : SigmaSpace n k) : ‖diskCoord n k z‖ ≤ 1 := by
  rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact norm_halfDiskLower_le p.halfDiskCoord_mem.1
  · exact norm_halfDiskUpper_le p.halfDiskCoord_mem.1

variable (n k) in
/-- The projection `Σ_k^{2n-1} → D²`. -/
def diskMap : C(SigmaSpace n k, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨diskCoord n k z, mem_closedBall_zero_iff.2 (norm_diskCoord_le z)⟩,
    (diskCoord n k).continuous.subtype_mk _⟩

theorem diskCoord_smul (A : orthogonalGroup (Fin n) ℝ) (z : SigmaSpace n k) :
    diskCoord n k (A • z) = diskCoord n k z := by
  rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [smul_inl, diskCoord_inl, diskCoord_inl, SigmaPiece.halfDiskCoord_smul]
  · rw [smul_inr, diskCoord_inr, diskCoord_inr, SigmaPiece.halfDiskCoord_smul]

theorem halfDiskCoord_lt_of_not_mem {p : SigmaPiece n} (hp : p ∉ sigmaTorus n) :
    ‖p.halfDiskCoord‖ < 1 :=
  lt_of_le_of_ne p.halfDiskCoord_mem.1 fun h => hp ((p.mem_sigmaTorus_iff).2 h)

/-- **The fibers of the projection are the orbits.** -/
theorem exists_smul_eq_of_diskCoord_eq {z z' : SigmaSpace n k}
    (h : diskCoord n k z = diskCoord n k z') :
    ∃ A : orthogonalGroup (Fin n) ℝ, A • z = z' := by
  have lower_neg : ∀ {p : SigmaPiece n}, p ∉ sigmaTorus n →
      (halfDiskLower p.halfDiskCoord).im < 0 := fun hp => by
    rw [halfDiskLower_im, neg_lt_zero, Real.sqrt_pos, sub_pos]
    exact pow_lt_one₀ (norm_nonneg _) (halfDiskCoord_lt_of_not_mem hp) two_ne_zero
  have upper_nonneg : ∀ p : SigmaPiece n, 0 ≤ (halfDiskUpper p.halfDiskCoord).im := fun _ =>
    Real.sqrt_nonneg _
  rcases inl_or_inr_compl z with ⟨p, hp, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases inl_or_inr_compl z' with ⟨q, hq, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨A, hA⟩ := SigmaPiece.exists_smul_eq
      (injOn_halfDiskLower p.halfDiskCoord_mem q.halfDiskCoord_mem h)
    exact ⟨A, by rw [smul_inl, hA]⟩
  · exact absurd (congrArg Complex.im h) ((lower_neg hp).trans_le (upper_nonneg q)).ne
  · exact absurd (congrArg Complex.im h).symm ((lower_neg hq).trans_le (upper_nonneg p)).ne
  · obtain ⟨A, hA⟩ := SigmaPiece.exists_smul_eq
      (injOn_halfDiskUpper p.halfDiskCoord_mem q.halfDiskCoord_mem h)
    exact ⟨A, by rw [smul_inr, hA]⟩

/-- **The projection is onto `D²`.** -/
theorem exists_diskCoord_eq (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ w : SigmaSpace n k, diskCoord n k w = z := by
  have hm := halfDiskOfDisk_mem hz
  have hc := halfDiskCoord_sigmaCrossSection hn hm
  rcases le_total z.im 0 with h | h
  · refine ⟨inl (sigmaCrossSection hn _ hm.1), ?_⟩
    rw [diskCoord_inl, hc, halfDiskLower_halfDiskOfDisk hz h]
  · refine ⟨inr (sigmaCrossSection hn _ hm.1), ?_⟩
    rw [diskCoord_inr, hc, halfDiskUpper_halfDiskOfDisk hz h]

/-- The isotropy group of `inr q` is that of `q`. -/
theorem stabilizer_inr (q : SigmaPiece n) :
    stabilizer (orthogonalGroup (Fin n) ℝ) (inr q : SigmaSpace n k) =
      stabilizer (orthogonalGroup (Fin n) ℝ) q := by
  ext A
  rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_inr, inr_injective.eq_iff]

/-- The isotropy group of `inl p`, `p` off the torus, is that of `p`. -/
theorem stabilizer_inl {p : SigmaPiece n} (hp : p ∉ sigmaTorus n) :
    stabilizer (orthogonalGroup (Fin n) ℝ) (inl p : SigmaSpace n k) =
      stabilizer (orthogonalGroup (Fin n) ℝ) p := by
  ext A
  have hAp : A • p ∉ sigmaTorus n := fun h => hp (by
    have := smul_mem_sigmaTorus A⁻¹ h
    rwa [inv_smul_smul] at this)
  rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_inl, inl_eq_inl_iff hAp]

variable (n) in
open Classical in
/-- **The orbit structure of `D²`** for `Σ_k^{2n-1}`: type `O(n - 1)` on the boundary circle and
`O(n - 2)` on the interior. -/
def _root_.TopComb.diskOrbitStructure (z : closedBall (0 : ℂ) 1) :
    OrbitType (orthogonalGroup (Fin n) ℝ) :=
  if ‖(z : ℂ)‖ = 1 then OrbitType.mk (orthogonalStabilizer n 1)
  else OrbitType.mk (orthogonalStabilizer n 2)

/-- **The isotropy groups of `Σ_k^{2n-1}`** (Bredon, p. 54): conjugate to `O(n - 1)` over the
boundary circle of `D²` and to `O(n - 2)` over its interior. -/
theorem orbitTypeOf_eq (hn : 2 ≤ n) (z : SigmaSpace n k) :
    orbitTypeOf (orthogonalGroup (Fin n) ℝ) z = diskOrbitStructure n (diskMap n k z) := by
  rcases inl_or_inr_compl z with ⟨p, hp, rfl⟩ | ⟨p, rfl⟩
  · rw [orbitTypeOf, stabilizer_inl hp, ← orbitTypeOf, SigmaPiece.orbitTypeOf_eq hn]
    simp only [diskOrbitStructure, diskMap, ContinuousMap.coe_mk, diskCoord_inl,
      norm_halfDiskLower_eq_one_iff p.halfDiskCoord_mem.1]
  · rw [orbitTypeOf, stabilizer_inr, ← orbitTypeOf, SigmaPiece.orbitTypeOf_eq hn]
    simp only [diskOrbitStructure, diskMap, ContinuousMap.coe_mk, diskCoord_inr,
      norm_halfDiskUpper_eq_one_iff p.halfDiskCoord_mem.1]

/-- **The isotropy groups of `Σ_k^{2n-1}` are conjugate to `O(n - 1)` or `O(n - 2)`.** -/
theorem hasOrthogonalIsotropy (hn : 2 ≤ n) : HasOrthogonalIsotropy n (SigmaSpace n k) := by
  intro z
  rw [orbitTypeOf_eq hn, diskOrbitStructure]
  split_ifs
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

end SigmaSpace

open SigmaSpace in
/-- **`Σ_k^{2n-1}` is an `O(n)`-space over `D²`** (Bredon, p. 55): `Σ_k^{2n-1}/O(n) ≈ D²`, with
orbit type `O(n - 1)` over the boundary circle and `O(n - 2)` over the interior; the projection
is `TopComb.SigmaSpace.diskMap`. -/
def sigmaSpaceOver (hn : 2 ≤ n) (k : ℤ) :
    SpaceOver (diskOrbitStructure n) (SigmaSpace n k) where
  homeo := orbitHomeomorphOfFibers (diskMap n k)
    (fun A z => Subtype.ext (diskCoord_smul A z))
    (fun z z' h => exists_smul_eq_of_diskCoord_eq (congrArg Subtype.val h))
    fun z => by
      obtain ⟨w, hw⟩ := exists_diskCoord_eq (k := k) hn (mem_closedBall_zero_iff.1 z.2)
      exact ⟨w, Subtype.ext hw⟩
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with | h z => ?_
    rw [orbitStructure_mk, orbitTypeOf_eq hn]
    rfl

theorem sigmaSpaceOver_proj (hn : 2 ≤ n) (k : ℤ) (z : SigmaSpace n k) :
    (sigmaSpaceOver hn k).proj z = SigmaSpace.diskMap n k z :=
  rfl

end TopComb
