module

public import TopComb.TransformationGroups.SigmaSpaceSymmetry
public import TopComb.TransformationGroups.SigmaSpaceFixed
public import TopComb.TransformationGroups.SigmaSpaceSpheres

/-!
# Some examples of `O(n)`-spaces: Section I.7

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Section I.7 (pp. 49–55), on the `O(n)`-spaces `Σ_k^{2n-1}`.

Encodings. `O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ`, acting on `ℝⁿ = EuclideanSpace ℝ (Fin n)`
by matrix multiplication. `S^{n-1} × Dⁿ` is `TopComb.SigmaPiece n` (`p.fst ∈ S^{n-1}`,
`p.snd ∈ Dⁿ`), with the diagonal action, and `S^{n-1} × S^{n-1}` is `TopComb.SigmaTorus n`.
`θ_x(y) = 2(x · y)x - y` is `TopComb.sigmaTheta x y`, `φ(x, y) = (θ_x(y), x)` is
`TopComb.sigmaPhi n`, and `φ^k` is the `k`-th power in the group of self-homeomorphisms.
`Σ_k^{2n-1}` is `TopComb.SigmaSpace n k`, the adjunction space of `S^{n-1} × Dⁿ` (the first copy,
`TopComb.SigmaSpace.inl`) and `S^{n-1} × Dⁿ` (the second copy, `TopComb.SigmaSpace.inr`) along
`φ^k : S^{n-1} × S^{n-1} → S^{n-1} × Dⁿ`, with the induced action
(`TopComb.SigmaSpace.inl_torus`). An equivalence of `O(n)`-spaces is an `EquivariantHomeomorph`.
`S^{n-1} × Sⁿ ⊆ ℝⁿ × (ℝ × ℝⁿ)` is `TopComb.SphereProd n`, `S^{2n-1} ⊆ ℝⁿ × ℝⁿ` is
`TopComb.RoundSphere n`. `O(n - r)` is `TopComb.orthogonalStabilizer n r`, the subgroup fixing the
first `r` basis vectors, and `Dʳ ⊆ Dⁿ` is spanned by the first `r` coordinates. The orbit space is
`orbitRel.Quotient`; "`W/O(n) = X` with orbit types `σ`" is `TopComb.SpaceOver σ W`, a
homeomorphism of `W/O(n)` with `X` carrying the orbit type of each orbit to its value under `σ`;
orbit types are PaperLib's `OrbitType`. `D²` is `closedBall (0 : ℂ) 1`, `D²₊` is
`TopComb.halfDisk`, and the cross section `(*) × D²₊` is
`TopComb.sigmaCrossSection hn z hz = (e₀, (Re z) e₀ + (Im z) e₁)`.

* The equivariance of `φ^k` (p. 50): `remark_I_7_phi`.
* `Σ_0^{2n-1} ≈ S^{n-1} × Sⁿ` (p. 50): `remark_I_7_sigma_zero`.
* `Σ_{-k}^{2n-1} ≈ Σ_k^{2n-1}` (p. 50): `remark_I_7_sigma_neg`.
* `Σ_1^{2n-1} ≈ S^{2n-1}` (p. 51): `remark_I_7_sigma_one`.
* `F(H, Dⁿ) = Dʳ ⇒ F(H, Σ_k^{2n-1}) = Σ_k^{2r-1}` (p. 53): `remark_I_7_fixed`, with the cases
  `F(O(n - 2), Σ_k^{2n-1}) = Σ_k^3` and `F(O(n - 1), Σ_k^{2n-1}) = Σ_k^1` (p. 55):
  `remark_I_7_fixed_orthogonal`.
* The isotropy groups (p. 54): `remark_I_7_isotropy`.
* The cross section `(*) × D²₊` and `(S^{n-1} × Dⁿ)/O(n) = D²₊` (pp. 54–55):
  `remark_I_7_crossSection`.
* `Σ_k^{2n-1}/O(n) ≈ D²`, the union of two disks along an arc (p. 55): `remark_I_7_orbitSpace`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix TopComb

open scoped RealInnerProductSpace

namespace CompactTransformationGroups

/-- **The equivariant homeomorphism `φ`** (Bredon, *Introduction to Compact Transformation
Groups*, Section I.7, p. 50). For `x ∈ S^{n-1}` put `θ_x(y) = 2(x · y)x - y`, so that
`θ_x(x) = x`. Every power `φ^k`, `k ∈ ℤ`, of the homeomorphism `φ(x, y) = (θ_x(y), x)` of
`S^{n-1} × S^{n-1}` is equivariant. -/
theorem remark_I_7_phi {n : ℕ} :
    (∀ x y : EuclideanSpace ℝ (Fin n), sigmaTheta x y = (2 * ⟪x, y⟫) • x - y) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → sigmaTheta x x = x) ∧
    (∀ a : SigmaTorus n, (sigmaPhi n a).fst = sigmaTheta a.fst a.snd ∧
      (sigmaPhi n a).snd = a.fst) ∧
    ∀ (k : ℤ) (A : orthogonalGroup (Fin n) ℝ) (a : SigmaTorus n),
      (sigmaPhi n ^ k) (A • a) = A • (sigmaPhi n ^ k) a :=
  ⟨sigmaTheta_def, fun _ hx => sigmaTheta_self hx, fun _ => ⟨rfl, rfl⟩, sigmaPhi_zpow_smul⟩

/-- **`Σ_0^{2n-1} ≈ S^{n-1} × Sⁿ`** (Bredon, *Introduction to Compact Transformation Groups*,
Section I.7, p. 50). Since `φ⁰` is the identity, `Σ_0^{2n-1}` is equivalent to `S^{n-1} × Sⁿ` with
the diagonal `O(n)`-action, `O(n)` acting on `Sⁿ` via the standard inclusion `O(n) ⊆ O(n + 1)`. -/
theorem remark_I_7_sigma_zero {n : ℕ} :
    (∀ (A : orthogonalGroup (Fin n) ℝ) (q : SphereProd n),
      (A • q).val = (A • q.val.1, (q.val.2.1, A • q.val.2.2))) ∧
    Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n 0) (SphereProd n)) :=
  ⟨fun _ _ => rfl, ⟨SigmaSpace.zeroEquiv⟩⟩

/-- **`Σ_{-k}^{2n-1} ≈ Σ_k^{2n-1}`** (Bredon, *Introduction to Compact Transformation Groups*,
Section I.7, p. 50): the map exchanging the two copies of `S^{n-1} × Dⁿ` is an equivalence of
`O(n)`-spaces. -/
theorem remark_I_7_sigma_neg {n : ℕ} (k : ℤ) :
    ∃ e : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n (-k)) (SigmaSpace n k),
      (∀ p, e (SigmaSpace.inl p) = SigmaSpace.inr p) ∧
        ∀ p, e (SigmaSpace.inr p) = SigmaSpace.inl p :=
  ⟨(SigmaSpace.swapEquiv k).symm, fun _ => rfl, fun _ => rfl⟩

/-- **`Σ_1^{2n-1} ≈ S^{2n-1}`** (Bredon, *Introduction to Compact Transformation Groups*,
Section I.7, p. 51). `Σ_1^{2n-1}` is equivalent to `S^{2n-1} ⊆ ℝ²ⁿ = ℝⁿ × ℝⁿ`, where `O(n)` acts
diagonally. -/
theorem remark_I_7_sigma_one {n : ℕ} :
    (∀ (A : orthogonalGroup (Fin n) ℝ) (q : RoundSphere n),
      (A • q).val = (A • q.val.1, A • q.val.2)) ∧
    Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n 1) (RoundSphere n)) :=
  ⟨fun _ _ => rfl, ⟨SigmaSpace.oneEquiv⟩⟩

/-- The fixed vectors of a subgroup of `O(n)` are determined by the fixed vectors in `Dⁿ`. -/
theorem forall_smul_eq_iff_of_disk {n r : ℕ} (H : Subgroup (orthogonalGroup (Fin n) ℝ))
    (hH : {w : EuclideanSpace ℝ (Fin n) | ‖w‖ ≤ 1 ∧ ∀ A ∈ H, A • w = w} =
      {w | ‖w‖ ≤ 1 ∧ ∀ i : Fin n, r ≤ (i : ℕ) → w i = 0}) (w : EuclideanSpace ℝ (Fin n)) :
    (∀ A ∈ H, A • w = w) ↔ ∀ i : Fin n, r ≤ (i : ℕ) → w i = 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨fun _ _ _ => rfl, fun _ A _ => smul_zero A⟩
  have hc : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hcw : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
  have key := congrArg (fun s => ‖w‖⁻¹ • w ∈ s) hH
  simp only [mem_ofPred_eq, eq_iff_iff, hcw, true_and] at key
  constructor
  · intro h i hi
    have := key.1 (fun A hA => by rw [smul_comm, h A hA]) i hi
    simpa [hc.ne'] using this
  · intro h A hA
    have h' := key.2 fun i hi => by simp [h i hi]
    have := congrArg (fun v => ‖w‖ • v) (h' A hA)
    simpa [smul_comm A, smul_smul, mul_inv_cancel₀ hc.ne'] using this

/-- **Fixed point sets of `Σ_k^{2n-1}`** (Bredon, *Introduction to Compact Transformation Groups*,
Section I.7, p. 53). Let `Dʳ ⊆ Dⁿ` be spanned by the first `r` coordinates. The map `φ^k` of
`S^{n-1} × S^{n-1}` extends the map `φ^k` of `S^{r-1} × S^{r-1}`, and for a subgroup `H` of `O(n)`
with fixed set `Dʳ` on `Dⁿ`, the fixed set of `H` on `Σ_k^{2n-1}` is `Σ_k^{2r-1}`, included through
`TopComb.SigmaSpace.extendMap`. -/
theorem remark_I_7_fixed {n r : ℕ} (hr : r ≤ n) (k : ℤ) :
    (∀ a : SigmaTorus r, SigmaTorus.extend hr ((sigmaPhi r ^ k) a) =
      (sigmaPhi n ^ k) (SigmaTorus.extend hr a)) ∧
    ∀ H : Subgroup (orthogonalGroup (Fin n) ℝ),
      {w : EuclideanSpace ℝ (Fin n) | ‖w‖ ≤ 1 ∧ ∀ A ∈ H, A • w = w} =
        {w | ‖w‖ ≤ 1 ∧ ∀ i : Fin n, r ≤ (i : ℕ) → w i = 0} →
      Function.Injective (SigmaSpace.extendMap (n := n) hr k) ∧
        range (SigmaSpace.extendMap (n := n) hr k) = fixedPoints H (SigmaSpace n k) ∧
        Nonempty (SigmaSpace r k ≃ₜ fixedPoints H (SigmaSpace n k)) :=
  ⟨SigmaTorus.extend_sigmaPhi_zpow hr k, fun H hH =>
    ⟨SigmaSpace.extendMap_injective hr k,
      SigmaSpace.range_extendMap hr k H (forall_smul_eq_iff_of_disk H hH),
      ⟨SigmaSpace.fixedHomeomorph hr k H (forall_smul_eq_iff_of_disk H hH)⟩⟩⟩

/-- **`F(O(n - 2), Σ_k^{2n-1}) = Σ_k^3` and `F(O(n - 1), Σ_k^{2n-1}) = Σ_k^1`** (Bredon,
*Introduction to Compact Transformation Groups*, Section I.7, p. 55), for `n ≥ 2`. -/
theorem remark_I_7_fixed_orthogonal {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    Nonempty (SigmaSpace 2 k ≃ₜ fixedPoints (orthogonalStabilizer n 2) (SigmaSpace n k)) ∧
      Nonempty (SigmaSpace 1 k ≃ₜ fixedPoints (orthogonalStabilizer n 1) (SigmaSpace n k)) :=
  ⟨⟨SigmaSpace.fixedOrthogonalHomeomorph hn k⟩,
    ⟨SigmaSpace.fixedOrthogonalHomeomorph (by omega) k⟩⟩

/-- For a unit vector `x`, `(x · y)² = |y|²` iff `x` and `y` are dependent. -/
theorem inner_sq_eq_norm_sq_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin n)) : ⟪x, y⟫ ^ 2 = ‖y‖ ^ 2 ↔ ∃ c : ℝ, y = c • x := by
  constructor
  · intro h
    refine ⟨⟪x, y⟫, ?_⟩
    have h0 : ‖y - ⟪x, y⟫ • x‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, hx, Real.norm_eq_abs,
        sq_abs, real_inner_comm x y, ← h]
      ring
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))
  · rintro ⟨c, rfl⟩
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hx, norm_smul, hx, Real.norm_eq_abs,
      one_pow, mul_one, mul_one, sq_abs]

/-- **The isotropy groups of `Σ_k^{2n-1}`** (Bredon, *Introduction to Compact Transformation
Groups*, Section I.7, p. 54), `n ≥ 2`. `O(n)` has the same isotropy groups on `Σ_k^{2n-1}` as on
`S^{n-1} × Dⁿ`: that of a point of `Σ_k^{2n-1}` is the isotropy group of a point of one of the two
copies, and every isotropy group of `S^{n-1} × Dⁿ` occurs, on the second copy. The isotropy group
of `(x, y)` is `O(n)_x ∩ O(n)_y`, of type `O(n - 1)` for `y ∈ ℝx` and `O(n - 2)` otherwise. -/
theorem remark_I_7_isotropy {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    (∀ z : SigmaSpace n k, ∃ p : SigmaPiece n,
      (z = SigmaSpace.inl p ∨ z = SigmaSpace.inr p) ∧
        stabilizer (orthogonalGroup (Fin n) ℝ) z = stabilizer (orthogonalGroup (Fin n) ℝ) p) ∧
    (∀ p : SigmaPiece n, stabilizer (orthogonalGroup (Fin n) ℝ)
      (SigmaSpace.inr p : SigmaSpace n k) = stabilizer (orthogonalGroup (Fin n) ℝ) p) ∧
    (∀ p : SigmaPiece n, stabilizer (orthogonalGroup (Fin n) ℝ) p =
      stabilizer (orthogonalGroup (Fin n) ℝ) p.fst ⊓ stabilizer (orthogonalGroup (Fin n) ℝ) p.snd) ∧
    ∀ p : SigmaPiece n,
      ((∃ c : ℝ, p.snd = c • p.fst) →
        orbitTypeOf (orthogonalGroup (Fin n) ℝ) p = OrbitType.mk (orthogonalStabilizer n 1)) ∧
      ((¬ ∃ c : ℝ, p.snd = c • p.fst) →
        orbitTypeOf (orthogonalGroup (Fin n) ℝ) p = OrbitType.mk (orthogonalStabilizer n 2)) := by
  refine ⟨fun z => ?_, SigmaSpace.stabilizer_inr, fun p => ?_, fun p => ?_⟩
  · rcases SigmaSpace.inl_or_inr_compl z with ⟨p, hp, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨p, .inl rfl, SigmaSpace.stabilizer_inl hp⟩
    · exact ⟨p, .inr rfl, SigmaSpace.stabilizer_inr p⟩
  · ext A
    simp only [Subgroup.mem_inf, mem_stabilizer_iff]
    constructor
    · intro h
      exact ⟨congrArg SigmaPiece.fst h, congrArg SigmaPiece.snd h⟩
    · rintro ⟨h1, h2⟩
      exact SigmaPiece.ext h1 h2
  · rw [SigmaPiece.orbitTypeOf_eq hn, ← inner_sq_eq_norm_sq_iff p.norm_fst,
      ← SigmaPiece.halfDiskCoord_im_eq_zero_iff]
    exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

/-- **The cross section `(*) × D²₊`** (Bredon, *Introduction to Compact Transformation Groups*,
Section I.7, pp. 54–55), `n ≥ 2`: every orbit of `S^{n-1} × Dⁿ` has exactly one point in
`(*) × D²₊`, the orbit space of `S^{n-1} × Dⁿ` is `D²₊`, with the orbit of `(x, y)` over
`(x · y, √(|y|² - (x · y)²))`, and the orbits in `S^{n-1} × S^{n-1}` lie over `D²₊ ∩ S¹`. -/
theorem remark_I_7_crossSection {n : ℕ} (hn : 2 ≤ n) :
    (∀ p : SigmaPiece n, ∃ (z : ℂ) (hz : z ∈ halfDisk) (A : orthogonalGroup (Fin n) ℝ),
      A • p = sigmaCrossSection hn z hz.1) ∧
    (∀ (z w : ℂ) (hz : z ∈ halfDisk) (hw : w ∈ halfDisk) (A : orthogonalGroup (Fin n) ℝ),
      A • sigmaCrossSection hn z hz.1 = sigmaCrossSection hn w hw.1 → z = w) ∧
    ∃ s : SpaceOver (halfDiskOrbitStructure n) (SigmaPiece n),
      (∀ p, (s.proj p : ℂ) = ⟨⟪p.fst, p.snd⟫, √(‖p.snd‖ ^ 2 - ⟪p.fst, p.snd⟫ ^ 2)⟩) ∧
      ∀ p, p ∈ sigmaTorus n ↔ ‖(s.proj p : ℂ)‖ = 1 := by
  refine ⟨fun p => ⟨_, p.halfDiskCoord_mem, exists_smul_eq_sigmaCrossSection hn p⟩,
    fun z w hz hw A h => ?_, sigmaPieceSpaceOver hn, fun p => rfl,
    fun p => SigmaPiece.mem_sigmaTorus_iff p⟩
  have := congrArg SigmaPiece.halfDiskCoord h
  rwa [SigmaPiece.halfDiskCoord_smul, halfDiskCoord_sigmaCrossSection hn hz,
    halfDiskCoord_sigmaCrossSection hn hw] at this

/-- **`Σ_k^{2n-1}/O(n) ≈ D²`** (Bredon, *Introduction to Compact Transformation Groups*,
Section I.7, p. 55), `n ≥ 2`. The first copy of `S^{n-1} × Dⁿ` goes onto the lower half of `D²` and
the second onto the upper half, through `D²₊ ≈ D²_±`, `a + b i ↦ a ∓ √(1 - a² - b²) i`, and
the orbit type is `O(n)/O(n - 1)` over `S¹ = ∂D²` and `O(n)/O(n - 2)` over the interior. -/
theorem remark_I_7_orbitSpace {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    ∃ s : SpaceOver (diskOrbitStructure n) (SigmaSpace n k),
      (∀ z, diskOrbitStructure n z = if ‖(z : ℂ)‖ = 1 then OrbitType.mk (orthogonalStabilizer n 1)
        else OrbitType.mk (orthogonalStabilizer n 2)) ∧
      (∀ p, (s.proj (SigmaSpace.inl p) : ℂ) = halfDiskLower p.halfDiskCoord) ∧
      (∀ p, (s.proj (SigmaSpace.inr p) : ℂ) = halfDiskUpper p.halfDiskCoord) ∧
      ∀ z : ℂ, halfDiskLower z = ⟨z.re, -√(1 - ‖z‖ ^ 2)⟩ ∧
        halfDiskUpper z = ⟨z.re, √(1 - ‖z‖ ^ 2)⟩ :=
  ⟨sigmaSpaceOver hn k, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

end CompactTransformationGroups
