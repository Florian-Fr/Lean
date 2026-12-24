module

public import TopComb.TransformationGroups.SigmaSelfEquivalenceChart

/-!
# Self-equivalences of `Σ_k^{2n-1}` and orientation

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.5
(p. 266), `n ≥ 2`, `k ≠ 0`. `Σ_k^{2n-1}` is a closed connected orientable manifold of dimension
`2n - 1`. A homeomorphism preserves or reverses orientation if it acts on the top Čech cohomology
group `Ȟ^{2n-1}(Σ_k^{2n-1}; ℤ) ≅ ℤ` by `1` or by `-1` (`TopComb.Cech.ActsBy`).

* `TopComb.actsBy_sigmaNeg`: `(x, y) ↦ (-x, -y)` preserves orientation. It is homotopic to a
  self-equivalence that is the identity on an open set.
* `TopComb.actsBy_sigmaReflection`: the self-equivalence `ψ` with the interchange of the two copies
  acts by `(-1)ⁿ`: up to homotopy it is `(x, u) ↦ (x, -u)` on an open subset `S^{n-1} × ℝⁿ`.
* `TopComb.actsBy_one_of_isSelfEquivalence`: the self-equivalences over `D²` preserve orientation.
* `TopComb.actsBy_one_of_degree_one`, `TopComb.actsBy_of_degree_neg_one`: a self-equivalence acts
  by `1` if it covers a homeomorphism of `D²` that preserves orientation, and by `(-1)ⁿ` otherwise.
* `TopComb.exists_orientationReversing_iff`: **there is a self-equivalence of `Σ_k^{2n-1}` that
  reverses orientation if and only if `n` is odd.**
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix Topology Module

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n) (k : ℤ)

/-! ### `(x, y) ↦ (-x, -y)` preserves orientation -/

/-- The angle `π max(0, 1 - 2 Im z)`: equal to `π` over the diameter and to `0` for
`Im z ≥ 1/2`. -/
def bumpAngle : SigmaAngle where
  lower z := Real.pi * max 0 (1 - 2 * z.im)
  upper z := Real.pi * max 0 (1 - 2 * z.im)
  continuous_lower := continuous_const.mul
    (continuous_const.max (continuous_const.sub (continuous_const.mul Complex.continuous_im)))
  continuous_upper := continuous_const.mul
    (continuous_const.max (continuous_const.sub (continuous_const.mul Complex.continuous_im)))
  sin_lower z _ him := by
    rw [him, mul_zero, sub_zero, max_eq_right zero_le_one, mul_one, Real.sin_pi]
  sin_upper z _ him := by
    rw [him, mul_zero, sub_zero, max_eq_right zero_le_one, mul_one, Real.sin_pi]
  arc _ _ _ := rfl

theorem bumpAngle_lower_of_le {z : ℂ} (hz : 1 / 2 ≤ z.im) : bumpAngle.lower z = 0 := by
  change Real.pi * max 0 (1 - 2 * z.im) = 0
  rw [max_eq_left (by linarith), mul_zero]

theorem bumpAngle_of_im_eq_zero {z : ℂ} (hz : z.im = 0) :
    (SigmaAngle.const 1).lower z = bumpAngle.lower z := by
  change ((1 : ℤ) : ℝ) * Real.pi = Real.pi * max 0 (1 - 2 * z.im)
  rw [hz, mul_zero, sub_zero, max_eq_right zero_le_one, mul_one, Int.cast_one, one_mul]

/-- A self-equivalence over `D²` as a homeomorphism. -/
theorem exists_equivariantHomeomorph_rotMap (Θ : SigmaAngle) :
    ∃ θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n k),
      ⇑θ = ⇑(Θ.rotMap hn k) := (Θ.isSelfEquivalence_rotMap hn k).1

/-- **A self-equivalence of `Σ_k^{2n-1}` homotopic to `(x, y) ↦ (-x, -y)` preserves orientation**
(Bredon, *Introduction to Compact Transformation Groups*, Example V.7.5 (p. 266)). -/
theorem actsBy_sigmaNeg {σ : SigmaSpace n k ≃ₜ SigmaSpace n k} (hσ : ⇑σ = ⇑(sigmaNeg hn k)) :
    Cech.ActsBy (2 * n - 1) 1 σ := by
  have := SigmaSpace.secondCountableTopology k hn
  have := SigmaSpace.preconnectedSpace k hn
  obtain ⟨θ, hθ⟩ := exists_equivariantHomeomorph_rotMap hn k bumpAngle
  obtain ⟨F⟩ := SigmaAngle.homotopicWith_rotMap hn k (Θ := SigmaAngle.const 1) (Θ' := bumpAngle)
    (fun z _ him => bumpAngle_of_im_eq_zero him) (fun z _ him => bumpAngle_of_im_eq_zero him)
  have e0 : (σ : C(SigmaSpace n k, SigmaSpace n k)) = (SigmaAngle.const 1).rotMap hn k :=
    ContinuousMap.ext (congrFun hσ)
  have e1 : (θ.toHomeomorph : C(SigmaSpace n k, SigmaSpace n k)) = bumpAngle.rotMap hn k :=
    ContinuousMap.ext (congrFun hθ)
  refine Cech.ActsBy.of_homotopic (τ := θ.toHomeomorph) (F.toHomotopy.cast e0.symm e1.symm) ?_
  -- The open set of the points `(x, y)` of the first copy with `Im z > 1/2` and `|y| < 1`.
  let C : Set (SigmaSpace n k) :=
    SigmaSpace.inl '' {p | p.halfDiskCoord.im ≤ 1 / 2} ∪ range SigmaSpace.inr
  have hC : IsClosed C := by
    refine IsClosed.union ?_ (isCompact_range SigmaSpace.continuous_inr).isClosed
    exact ((isClosed_le (Complex.continuous_im.comp SigmaPiece.continuous_halfDiskCoord)
      continuous_const).isCompact.image SigmaSpace.continuous_inl).isClosed
  have hz : (⟨0, 3 / 4⟩ : ℂ) ∈ halfDisk := ⟨by
    rw [Complex.norm_eq_sqrt_sq_add_sq, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by norm_num)]
    norm_num, by norm_num⟩
  have hcp := halfDiskCoord_sigmaCrossSection hn hz
  have hne : (Cᶜ).Nonempty := by
    refine ⟨SigmaSpace.inl (sigmaCrossSection hn _ hz.1), ?_⟩
    rintro (⟨p, hp, hpq⟩ | ⟨q, hq⟩)
    · rw [mem_ofPred_eq, SigmaSpace.inl_injective hpq, hcp] at hp
      norm_num at hp
    · have h1 := (SigmaSpace.mem_sigmaTorus_of_inl_eq_inr hq.symm).1
      rw [SigmaPiece.mem_sigmaTorus_iff, hcp, Complex.norm_eq_sqrt_sq_add_sq,
        zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by norm_num)] at h1
      norm_num at h1
  have : Nonempty (Cᶜ : Set (SigmaSpace n k)) := hne.to_subtype
  refine Cech.ActsBy.of_isOpenEmbedding (SigmaSpace.isLocallyEuclidean k hn) θ.toHomeomorph
    hC.isOpen_compl.isOpenEmbedding_subtypeVal (Homeomorph.refl _) (fun a => ?_)
    (Cech.actsBy_one_iff.2 (Cech.actsTrivially_refl _))
  obtain ⟨a, ha⟩ := a
  change a = θ a
  rw [hθ]
  rcases SigmaSpace.inl_or_inr a with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have him : 1 / 2 < p.halfDiskCoord.im := not_le.1 fun h => ha (.inl ⟨p, h, rfl⟩)
    have h0 := bumpAngle_lower_of_le him.le
    rw [SigmaAngle.rotMap_inl, rotPieceFun_eq_self] <;> rw [h0]
    · exact Real.cos_zero
    · exact Real.sin_zero
  · exact (ha (.inr ⟨p, rfl⟩)).elim

/-! ### The reflection acts by `(-1)ⁿ` -/

/-- **`(x, u) ↦ (x, -u)` acts on the top group of `S^{n-1} × ℝⁿ` by `(-1)ⁿ`.** -/
theorem actsBy_prod_neg {m : ℕ} (hm : 1 ≤ m) :
    Cech.ActsBy (m + (m + 1)) ((-1) ^ (m + 1))
      ((Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).prodCongr
        (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin (m + 1)))).toHomeomorph) := by
  have := SigmaSpace.connectedSpace_sphere (n := m + 1) (by omega)
  let Φ : (EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) →
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × EuclideanSpace ℝ (Fin (m + 1)) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × EuclideanSpace ℝ (Fin (m + 1))) :=
    fun φ => (Homeomorph.refl _).prodCongr φ.toHomeomorph
  have hΦ : Cech.IsometryLift (V := EuclideanSpace ℝ (Fin (m + 1))) Prod.snd Φ :=
    { continuous := continuous_snd
      surjective := Prod.snd_surjective
      mul := fun _ _ _ => rfl
      apply := fun _ _ => rfl
      fix := fun _ _ h => Prod.ext rfl h }
  obtain ⟨a, ha, haΦ⟩ := hΦ.actsBy_det
    ((SigmaSpace.isLocallyEuclidean_sphere m).prod (m + 1)) (LinearIsometryEquiv.neg ℝ)
  have hdet : LinearMap.det ((LinearIsometryEquiv.neg ℝ
      (E := EuclideanSpace ℝ (Fin (m + 1)))).toLinearEquiv :
        EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) =
      (-1) ^ (m + 1) := by
    have h : ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin (m + 1)))).toLinearEquiv :
        EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) =
        (-1 : ℝ) • LinearMap.id := by
      ext v
      simp
    rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  rw [hdet] at ha
  have ha' : a = (-1) ^ (m + 1) := by exact_mod_cast ha
  rw [← ha']
  exact haΦ

include hn in
/-- **The self-equivalence over a reflection acts by `(-1)ⁿ`**: `ψ` with the interchange of the two
copies of `S^{n-1} × Dⁿ` preserves orientation if and only if `n` is even (Bredon, *Introduction to
Compact Transformation Groups*, Example V.7.5 (p. 266)). -/
theorem actsBy_sigmaReflection :
    Cech.ActsBy (2 * n - 1) ((-1) ^ n) (sigmaReflection n k).toHomeomorph := by
  have := SigmaSpace.secondCountableTopology k hn
  have := SigmaSpace.preconnectedSpace k hn
  have hsph := SigmaSpace.connectedSpace_sphere hn
  have hL := SigmaSpace.isLocallyEuclidean k hn
  obtain ⟨θ, hθ⟩ := exists_equivariantHomeomorph_rotMap hn k (collarAngle k)
  obtain ⟨F⟩ := SigmaAngle.homotopicWith_rotMap hn k (Θ := SigmaAngle.const 0)
    (Θ' := collarAngle k)
    (fun z hz him => by
      rw [collarAngle_lower, him, Real.arcsin_zero, mul_zero, neg_zero]
      change ((0 : ℤ) : ℝ) * Real.pi = 0
      rw [Int.cast_zero, zero_mul])
    (fun z hz him => by
      change ((0 : ℤ) : ℝ) * Real.pi = -(k * Real.arcsin z.im)
      rw [him, Real.arcsin_zero, mul_zero, neg_zero, Int.cast_zero, zero_mul])
  have h0 : (SigmaAngle.const 0).rotMap hn k = ContinuousMap.id _ := by
    have hc : Real.cos (((0 : ℤ) : ℝ) * Real.pi) = 1 := by
      rw [Int.cast_zero, zero_mul, Real.cos_zero]
    have hs : Real.sin (((0 : ℤ) : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi 0
    refine ContinuousMap.ext fun z => ?_
    rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact (SigmaAngle.rotMap_inl hn _ k p).trans
        (congrArg _ (rotPieceFun_eq_self (SigmaAngle.const 0).sin_lower hc hs))
    · exact (SigmaAngle.rotMap_inr hn _ k p).trans
        (congrArg _ (rotPieceFun_eq_self (SigmaAngle.const 0).sin_upper hc hs))
  let E : C(SigmaSpace n k, SigmaSpace n k) :=
    ⟨sigmaReflection n k, (sigmaReflection n k).continuous⟩
  let τ : SigmaSpace n k ≃ₜ SigmaSpace n k :=
    (sigmaReflection n k).toHomeomorph.trans θ.toHomeomorph
  have hτ : ∀ z, τ z = (collarAngle k).rotMap hn k (sigmaReflection n k z) := fun z =>
    congrFun hθ _
  have e0 : ((SigmaAngle.const 0).rotMap hn k).comp E =
      ((sigmaReflection n k).toHomeomorph : C(SigmaSpace n k, SigmaSpace n k)) := by
    rw [h0]
    rfl
  have e1 : ((collarAngle k).rotMap hn k).comp E = (τ : C(SigmaSpace n k, SigmaSpace n k)) :=
    ContinuousMap.ext fun z => (hτ z).symm
  refine Cech.ActsBy.of_homotopic (τ := τ)
    ((F.toHomotopy.comp (ContinuousMap.Homotopy.refl E)).cast e0 e1) ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = m + (m + 1) by omega] at hL ⊢
  refine Cech.ActsBy.of_isOpenEmbedding hL τ (isOpenEmbedding_linearChart hn k) _ (fun q => ?_)
    (actsBy_prod_neg (m := m) (by omega))
  rw [hτ, rotMap_sigmaReflection_linearChart hn k q]
  rfl

include hn in
/-- **`Σ_k^{2n-1}` is connected and nonempty.** -/
theorem SigmaSpace.connectedSpace : ConnectedSpace (SigmaSpace n k) :=
  { SigmaSpace.preconnectedSpace k hn with
    toNonempty := ⟨SigmaSpace.inr (sigmaBasePiece hn)⟩ }

include hn in
/-- **`ψ` with the interchange of the two copies preserves orientation if and only if `n` is even**
(Bredon, *Introduction to Compact Transformation Groups*, Example V.7.5 (p. 266)). -/
theorem actsBy_one_sigmaReflection_iff :
    Cech.ActsBy (2 * n - 1) 1 (sigmaReflection n k).toHomeomorph ↔ Even n := by
  have := SigmaSpace.secondCountableTopology k hn
  have := SigmaSpace.connectedSpace hn k
  have h := actsBy_sigmaReflection hn k
  constructor
  · intro h1
    have h2 := h1.unique (SigmaSpace.isLocallyEuclidean k hn) (SigmaSpace.isOrientable k hn) h
    rcases Nat.even_or_odd n with he | ho
    · exact he
    · rw [ho.neg_one_pow] at h2
      norm_num at h2
  · intro he
    rwa [he.neg_one_pow] at h

/-! ### All self-equivalences -/

variable {k}

/-- **A self-equivalence of `Σ_k^{2n-1}`, `k ≠ 0`, over an orientation-preserving homeomorphism of
`D²` preserves orientation** (Bredon, *Introduction to Compact Transformation Groups*, Example V.7.5
(p. 266)). -/
theorem actsBy_one_of_degree_one (hk : k ≠ 0)
    (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n k))
    (hθ : (diskBoundary ((sigmaSpaceOver hn k).inducedHomeomorph θ) :
      C(Circle, Circle)).circleDegree = 1) :
    Cech.ActsBy (2 * n - 1) 1 θ.toHomeomorph := by
  rcases homotopicWith_id_or_neg_of_degree_one hn hk θ hθ with ⟨⟨F⟩⟩ | ⟨⟨F⟩⟩
  · exact Cech.ActsBy.of_homotopic (τ := Homeomorph.refl _) F.toHomotopy
      (Cech.actsBy_one_iff.2 (Cech.actsTrivially_refl _))
  · obtain ⟨⟨ν, hν⟩, -⟩ := isSelfEquivalence_sigmaNeg hn k
    exact Cech.ActsBy.of_homotopic (τ := ν.toHomeomorph)
      (F.toHomotopy.cast rfl (ContinuousMap.ext (congrFun hν)).symm) (actsBy_sigmaNeg hn k hν)

/-- **The self-equivalences of `Σ_k^{2n-1}` over `D²`, `k ≠ 0`, preserve orientation** (Bredon,
*Introduction to Compact Transformation Groups*, Example V.7.5 (p. 266)). -/
theorem actsBy_one_of_isSelfEquivalence (hk : k ≠ 0)
    (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n k))
    (hθ : (sigmaSpaceOver hn k).IsSelfEquivalence ⟨θ, θ.continuous⟩) :
    Cech.ActsBy (2 * n - 1) 1 θ.toHomeomorph := by
  rcases sigmaSpace_homotopicWith_id_or_neg hn hk hθ with ⟨⟨F⟩⟩ | ⟨⟨F⟩⟩
  · exact Cech.ActsBy.of_homotopic (τ := Homeomorph.refl _) F.toHomotopy
      (Cech.actsBy_one_iff.2 (Cech.actsTrivially_refl _))
  · obtain ⟨⟨ν, hν⟩, -⟩ := isSelfEquivalence_sigmaNeg hn k
    exact Cech.ActsBy.of_homotopic (τ := ν.toHomeomorph)
      (F.toHomotopy.cast rfl (ContinuousMap.ext (congrFun hν)).symm) (actsBy_sigmaNeg hn k hν)

/-- **A self-equivalence of `Σ_k^{2n-1}`, `k ≠ 0`, over a homeomorphism of `D²` that reverses
orientation acts by `(-1)ⁿ`** (Bredon, *Introduction to Compact Transformation Groups*,
Example V.7.5 (p. 266)). -/
theorem actsBy_of_degree_neg_one (hk : k ≠ 0)
    (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n k))
    (hθ : (diskBoundary ((sigmaSpaceOver hn k).inducedHomeomorph θ) :
      C(Circle, Circle)).circleDegree = -1) :
    Cech.ActsBy (2 * n - 1) ((-1) ^ n) θ.toHomeomorph := by
  have h1 := (circleDegree_inducedHomeomorph_or hn θ).resolve_left (by rw [hθ]; decide)
  have h := (actsBy_one_of_degree_one hn hk _ h1).trans (actsBy_sigmaReflection hn k)
  rw [one_mul] at h
  have e : (θ.trans (sigmaReflection n k)).toHomeomorph.trans (sigmaReflection n k).toHomeomorph =
      θ.toHomeomorph := Homeomorph.ext fun z => sigmaReflection_sigmaReflection k (θ z)
  rwa [e] at h

include hn in
/-- **Orientation-reversing self-equivalences of `Σ_k^{2n-1}`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.7.5 (p. 266)): for `k ≠ 0` and `n ≥ 2` there is a self-equivalence
of the `O(n)`-space `Σ_k^{2n-1}` that reverses orientation if and only if `n` is odd. -/
theorem exists_orientationReversing_iff (hk : k ≠ 0) :
    (∃ θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n k),
      Cech.ActsBy (2 * n - 1) (-1) θ.toHomeomorph) ↔ Odd n := by
  have := SigmaSpace.secondCountableTopology k hn
  have := SigmaSpace.connectedSpace hn k
  constructor
  · rintro ⟨θ, hθ⟩
    have huniq := fun {b : ℤ} => hθ.unique (b := b) (SigmaSpace.isLocallyEuclidean k hn)
      (SigmaSpace.isOrientable k hn)
    rcases circleDegree_homeomorph (diskBoundary ((sigmaSpaceOver hn k).inducedHomeomorph θ))
      with h | h
    · have := huniq (actsBy_one_of_degree_one hn hk θ h)
      norm_num at this
    · have := huniq (actsBy_of_degree_neg_one hn hk θ h)
      rcases Nat.even_or_odd n with he | ho
      · rw [he.neg_one_pow] at this
        norm_num at this
      · exact ho
  · intro ho
    refine ⟨sigmaReflection n k, ?_⟩
    have := actsBy_sigmaReflection hn k
    rwa [ho.neg_one_pow] at this

end TopComb
