module

public import TopComb.TransformationGroups.SigmaSelfEquivalenceRotation

/-!
# The self-equivalences of `Σ_k^{2n-1}` over `D²`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.5
(p. 266): for `k ≠ 0` there is, up to homotopy, exactly one nontrivial self-equivalence of
`Σ_k^{2n-1}` over `D²`, the map `(x, y) ↦ (-x, -y)` on both copies of `S^{n-1} × Dⁿ`. Here `n ≥ 2`,
and homotopies are homotopies through self-equivalences over `D²`, as in the definition of
`π₀Homeo_X^G(W)` (p. 262).

* `TopComb.SigmaAngle`: a pair of angle functions for the two copies of `S^{n-1} × Dⁿ` that agree
  on the arc `D²₊ ∩ S¹`. Rotations of the frames commute with `φ^k`, so such a pair defines a
  self-equivalence `TopComb.SigmaAngle.rotMap` of `Σ_k^{2n-1}` over `D²` for every `k`; angles that
  agree over the diameter give homotopic self-equivalences.
* `TopComb.sigmaNeg`: the self-equivalence `(x, y) ↦ (-x, -y)`.
* `TopComb.exists_eq_rotMap`: for `k ≠ 0` every self-equivalence over `D²` is some `rotMap`.
* `TopComb.sigmaSpace_homotopicWith_id_or_neg`, `TopComb.sigmaSpace_not_homotopicWith_neg`,
  `TopComb.card_selfEquivalenceClasses_sigmaSpace`: the set `π₀Homeo_{D²}^{O(n)}(Σ_k^{2n-1})` has
  exactly two elements, the classes of the identity and of `(x, y) ↦ (-x, -y)`.

For `k ≠ 0` the condition `β φ^k = φ^k α` on the two pieces `α, β` of a self-equivalence excludes
paths in `O(2) \ SO(2)`, since `φ^k` makes `-k` half turns.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix unitInterval Topology Filter

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ}

/-! ### Pairs of angles -/

/-- **A pair of angle functions on `D²₊`**, in `πℤ` over the diameter, that agree on the arc. -/
structure SigmaAngle where
  /-- The angle on the first copy of `S^{n-1} × Dⁿ`. -/
  lower : ℂ → ℝ
  /-- The angle on the second copy of `S^{n-1} × Dⁿ`. -/
  upper : ℂ → ℝ
  continuous_lower : Continuous lower
  continuous_upper : Continuous upper
  sin_lower : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (lower z) = 0
  sin_upper : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (upper z) = 0
  arc : ∀ z ∈ halfDisk, ‖z‖ = 1 → lower z = upper z

namespace SigmaAngle

variable (hn : 2 ≤ n) (Θ : SigmaAngle)

include hn in
/-- Rotations by angles that agree on the arc commute with `φ^k`. -/
theorem rotPieceFun_sigmaPhi (k : ℤ) (a : SigmaTorus n) :
    rotPieceFun Θ.sin_upper ((sigmaPhi n ^ k) a).val =
      ((sigmaPhi n ^ k) (pieceGroup.torusHomeomorph
        (rotPiece hn Θ.continuous_lower.continuousOn Θ.sin_lower) a)).val := by
  have key : pieceGroup.restrict (rotPiece hn Θ.continuous_upper.continuousOn Θ.sin_upper) *
      sigmaPhiPow n k = sigmaPhiPow n k *
      pieceGroup.restrict (rotPiece hn Θ.continuous_lower.continuousOn Θ.sin_lower) := by
    refine halfTurnGroup_ext_torusSection hn fun t => ?_
    have h1 := (isHalfTurnFrame_sigmaPhiPow hn k).mul hn
      (isHalfTurnFrame_restrict_rotPiece hn Θ.continuous_upper.continuousOn Θ.sin_upper) t
    have h2 := (isHalfTurnFrame_restrict_rotPiece hn Θ.continuous_lower.continuousOn
      Θ.sin_lower).mul hn (isHalfTurnFrame_sigmaPhiPow hn k) t
    refine h1.trans (Eq.trans ?_ h2.symm)
    have harc := Θ.arc _ (arc_mem_halfDisk t.2)
      (by rw [Complex.norm_eq_sqrt_sq_add_sq, Real.cos_sq_add_sin_sq, Real.sqrt_one])
    congr 2
    simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk, boolSign,
      Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_smul, harc]
    ring
  have h := congrArg (fun χ : halfTurnGroup n => ((χ : SigmaTorus n ≃ₜ SigmaTorus n) a).val) key
  exact h

variable {Z : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z]

include hn in
/-- A continuous family of pairs of angles defines a continuous family of maps of `Σ_k^{2n-1}`. -/
theorem exists_rotFamily (k : ℤ) (Θ : Z → SigmaAngle)
    (hl : Continuous fun q : Z × ℂ => (Θ q.1).lower q.2)
    (hu : Continuous fun q : Z × ℂ => (Θ q.1).upper q.2) :
    ∃ F : C(Z × SigmaSpace n k, SigmaSpace n k),
      (∀ s p, F (s, SigmaSpace.inl p) = SigmaSpace.inl (rotPieceFun (Θ s).sin_lower p)) ∧
      ∀ s p, F (s, SigmaSpace.inr p) = SigmaSpace.inr (rotPieceFun (Θ s).sin_upper p) := by
  have cs : Continuous fun q : SigmaPiece n × Z => (q.2, q.1) :=
    continuous_snd.prodMk continuous_fst
  have c1 := (continuous_rotPieceFun_family (n := n) (Θ := fun s => (Θ s).lower)
    (fun s => (Θ s).sin_lower) hl).comp cs
  have c2 := (continuous_rotPieceFun_family (n := n) (Θ := fun s => (Θ s).upper)
    (fun s => (Θ s).sin_upper) hu).comp cs
  let P : C(SigmaPiece n × Z, SigmaSpace n k) :=
    ⟨fun q => SigmaSpace.inl (rotPieceFun (Θ q.2).sin_lower q.1), SigmaSpace.continuous_inl.comp c1⟩
  let Q : C(SigmaPiece n × Z, SigmaSpace n k) :=
    ⟨fun q => SigmaSpace.inr (rotPieceFun (Θ q.2).sin_upper q.1), SigmaSpace.continuous_inr.comp c2⟩
  let D : C(SigmaSpace n k, C(Z, SigmaSpace n k)) :=
    SigmaSpace.desc P.curry Q.curry fun a => ContinuousMap.ext fun s => by
      change SigmaSpace.inl (rotPieceFun (Θ s).sin_lower a.val) =
        SigmaSpace.inr (rotPieceFun (Θ s).sin_upper ((sigmaPhi n ^ k) a).val)
      rw [rotPieceFun_sigmaPhi hn, ← SigmaSpace.inl_torus, pieceGroup.torusHomeomorph_val]
      rfl
  exact ⟨D.uncurry.comp ⟨Prod.swap, continuous_swap⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The self-map of `Σ_k^{2n-1}` that rotates the frames** by the angles `Θ`. -/
def rotMap (k : ℤ) : C(SigmaSpace n k, SigmaSpace n k) :=
  SigmaSpace.desc
    ⟨fun p => SigmaSpace.inl (rotPieceFun Θ.sin_lower p), SigmaSpace.continuous_inl.comp
      (continuous_rotPieceFun Θ.sin_lower Θ.continuous_lower.continuousOn)⟩
    ⟨fun p => SigmaSpace.inr (rotPieceFun Θ.sin_upper p), SigmaSpace.continuous_inr.comp
      (continuous_rotPieceFun Θ.sin_upper Θ.continuous_upper.continuousOn)⟩
    fun a => by
      change SigmaSpace.inl (rotPieceFun Θ.sin_lower a.val) =
        SigmaSpace.inr (rotPieceFun Θ.sin_upper ((sigmaPhi n ^ k) a).val)
      rw [rotPieceFun_sigmaPhi hn, ← SigmaSpace.inl_torus, pieceGroup.torusHomeomorph_val]
      rfl

theorem rotMap_inl (k : ℤ) (p : SigmaPiece n) :
    Θ.rotMap hn k (SigmaSpace.inl p) = SigmaSpace.inl (rotPieceFun Θ.sin_lower p) := rfl

theorem rotMap_inr (k : ℤ) (p : SigmaPiece n) :
    Θ.rotMap hn k (SigmaSpace.inr p) = SigmaSpace.inr (rotPieceFun Θ.sin_upper p) := rfl

theorem rotMap_smul (k : ℤ) (A : orthogonalGroup (Fin n) ℝ) (z : SigmaSpace n k) :
    Θ.rotMap hn k (A • z) = A • Θ.rotMap hn k z := by
  rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [SigmaSpace.smul_inl, rotMap_inl, rotMap_inl, rotPieceFun_smul, SigmaSpace.smul_inl]
  · rw [SigmaSpace.smul_inr, rotMap_inr, rotMap_inr, rotPieceFun_smul, SigmaSpace.smul_inr]

theorem diskCoord_rotMap (k : ℤ) (z : SigmaSpace n k) :
    SigmaSpace.diskCoord n k (Θ.rotMap hn k z) = SigmaSpace.diskCoord n k z := by
  rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [rotMap_inl, SigmaSpace.diskCoord_inl, SigmaSpace.diskCoord_inl, halfDiskCoord_rotPieceFun]
  · rw [rotMap_inr, SigmaSpace.diskCoord_inr, SigmaSpace.diskCoord_inr, halfDiskCoord_rotPieceFun]

/-- **`rotMap` is a self-equivalence over `D²`.** -/
theorem isSelfEquivalence_rotMap (k : ℤ) :
    (sigmaSpaceOver hn k).IsSelfEquivalence (Θ.rotMap hn k) :=
  ((sigmaSpaceOver hn k).isSelfEquivalence_iff _).2
    ⟨Θ.rotMap_smul hn k, fun z => Subtype.ext (Θ.diskCoord_rotMap hn k z)⟩

/-- **Angles that agree over the diameter give homotopic self-equivalences.** -/
theorem homotopicWith_rotMap (k : ℤ) {Θ Θ' : SigmaAngle}
    (hl : ∀ z ∈ halfDisk, z.im = 0 → Θ.lower z = Θ'.lower z)
    (hu : ∀ z ∈ halfDisk, z.im = 0 → Θ.upper z = Θ'.upper z) :
    ContinuousMap.HomotopicWith (Θ.rotMap hn k) (Θ'.rotMap hn k)
      (sigmaSpaceOver hn k).IsSelfEquivalence := by
  let L : I → SigmaAngle := fun t =>
    { lower := fun z => (1 - (t : ℝ)) * Θ.lower z + t * Θ'.lower z
      upper := fun z => (1 - (t : ℝ)) * Θ.upper z + t * Θ'.upper z
      continuous_lower := (continuous_const.mul Θ.continuous_lower).add
        (continuous_const.mul Θ'.continuous_lower)
      continuous_upper := (continuous_const.mul Θ.continuous_upper).add
        (continuous_const.mul Θ'.continuous_upper)
      sin_lower := fun z hz him => by
        rw [← hl z hz him, ← add_mul, sub_add_cancel, one_mul]
        exact Θ.sin_lower z hz him
      sin_upper := fun z hz him => by
        rw [← hu z hz him, ← add_mul, sub_add_cancel, one_mul]
        exact Θ.sin_upper z hz him
      arc := fun z hz h1 => by rw [Θ.arc z hz h1, Θ'.arc z hz h1] }
  have cs : Continuous fun q : I × ℂ => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  obtain ⟨F, hFl, hFu⟩ := exists_rotFamily hn k L
    (((continuous_const.sub cs).mul (Θ.continuous_lower.comp continuous_snd)).add
      (cs.mul (Θ'.continuous_lower.comp continuous_snd)))
    (((continuous_const.sub cs).mul (Θ.continuous_upper.comp continuous_snd)).add
      (cs.mul (Θ'.continuous_upper.comp continuous_snd)))
  have hF : ∀ t z, F (t, z) = (L t).rotMap hn k z := fun t z => by
    rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [hFl, rotMap_inl]
    · rw [hFu, rotMap_inr]
  have hcongr : ∀ {Θ₁ Θ₂ : SigmaAngle}, Θ₁.lower = Θ₂.lower → Θ₁.upper = Θ₂.upper → ∀ z,
      Θ₁.rotMap hn k z = Θ₂.rotMap hn k z := fun {Θ₁ Θ₂} h1 h2 z => by
    rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [rotMap_inl, rotMap_inl, rotPieceFun_congr Θ₁.sin_lower Θ₂.sin_lower] <;> rw [h1]
    · rw [rotMap_inr, rotMap_inr, rotPieceFun_congr Θ₁.sin_upper Θ₂.sin_upper] <;> rw [h2]
  refine ⟨{ toFun := F, map_zero_left := fun z => ?_, map_one_left := fun z => ?_,
            prop' := fun t => ?_ }⟩
  · refine (hF 0 z).trans (hcongr ?_ ?_ z) <;> funext w <;>
      simp only [L, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
  · refine (hF 1 z).trans (hcongr ?_ ?_ z) <;> funext w <;>
      simp only [L, Icc.coe_one, sub_self, one_mul, zero_mul, zero_add]
  · convert (L t).isSelfEquivalence_rotMap hn k using 1
    exact ContinuousMap.ext (hF t)

/-- The constant angle `mπ`. -/
def const (m : ℤ) : SigmaAngle where
  lower _ := m * Real.pi
  upper _ := m * Real.pi
  continuous_lower := continuous_const
  continuous_upper := continuous_const
  sin_lower _ _ _ := Real.sin_int_mul_pi m
  sin_upper _ _ _ := Real.sin_int_mul_pi m
  arc _ _ _ := rfl

end SigmaAngle

/-! ### The self-equivalence `(x, y) ↦ (-x, -y)` -/

/-- The map `(x, y) ↦ (-x, -y)` of `S^{n-1} × Dⁿ`. -/
def SigmaPiece.neg (p : SigmaPiece n) : SigmaPiece n :=
  SigmaPiece.mk (-p.fst) (-p.snd) ((norm_neg _).trans p.norm_fst)
    ((norm_neg _).trans_le p.norm_snd_le)

theorem SigmaPiece.neg_fst (p : SigmaPiece n) : p.neg.fst = -p.fst := rfl

theorem SigmaPiece.neg_snd (p : SigmaPiece n) : p.neg.snd = -p.snd := rfl

theorem rotPieceFun_eq_self {Θ : ℂ → ℝ} (hΘ : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (Θ z) = 0)
    {p : SigmaPiece n} (hc : Real.cos (Θ p.halfDiskCoord) = 1)
    (hs : Real.sin (Θ p.halfDiskCoord) = 0) : rotPieceFun hΘ p = p := by
  have h1 : rotPieceFst Θ p = p.fst := by
    rw [rotPieceFst, hc, hs, one_smul, zero_smul, add_zero]
  refine SigmaPiece.ext h1 ?_
  change rotPieceSnd Θ p = p.snd
  rw [rotPieceSnd, h1, hc, hs, one_smul, mul_zero, zero_smul, sub_zero, SigmaPiece.perp,
    add_sub_cancel]

theorem rotPieceFun_eq_neg {Θ : ℂ → ℝ} (hΘ : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (Θ z) = 0)
    {p : SigmaPiece n} (hc : Real.cos (Θ p.halfDiskCoord) = -1)
    (hs : Real.sin (Θ p.halfDiskCoord) = 0) : rotPieceFun hΘ p = p.neg := by
  have h1 : rotPieceFst Θ p = -p.fst := by
    rw [rotPieceFst, hc, hs, neg_one_smul, zero_smul, add_zero]
  refine SigmaPiece.ext h1 ?_
  change rotPieceSnd Θ p = -p.snd
  rw [rotPieceSnd, h1, hc, hs, neg_one_smul, mul_zero, zero_smul, sub_zero, SigmaPiece.perp]
  module

variable (hn : 2 ≤ n)

/-- **The self-equivalence `(x, y) ↦ (-x, -y)`** on both copies of `S^{n-1} × Dⁿ` in `Σ_k^{2n-1}`
(Bredon, *Introduction to Compact Transformation Groups*, Example V.7.5 (p. 266)), the rotation of
the frames by the angle `π`. -/
def sigmaNeg (k : ℤ) : C(SigmaSpace n k, SigmaSpace n k) := (SigmaAngle.const 1).rotMap hn k

theorem sigmaNeg_inl (k : ℤ) (p : SigmaPiece n) :
    sigmaNeg hn k (SigmaSpace.inl p) = SigmaSpace.inl p.neg := by
  rw [sigmaNeg, SigmaAngle.rotMap_inl, rotPieceFun_eq_neg]
  · change Real.cos (((1 : ℤ) : ℝ) * Real.pi) = -1
    rw [Int.cast_one, one_mul, Real.cos_pi]
  · exact Real.sin_int_mul_pi 1

theorem sigmaNeg_inr (k : ℤ) (p : SigmaPiece n) :
    sigmaNeg hn k (SigmaSpace.inr p) = SigmaSpace.inr p.neg := by
  rw [sigmaNeg, SigmaAngle.rotMap_inr, rotPieceFun_eq_neg]
  · change Real.cos (((1 : ℤ) : ℝ) * Real.pi) = -1
    rw [Int.cast_one, one_mul, Real.cos_pi]
  · exact Real.sin_int_mul_pi 1

theorem isSelfEquivalence_sigmaNeg (k : ℤ) :
    (sigmaSpaceOver hn k).IsSelfEquivalence (sigmaNeg hn k) :=
  SigmaAngle.isSelfEquivalence_rotMap hn _ k

theorem sigmaNeg_smul (k : ℤ) (A : orthogonalGroup (Fin n) ℝ) (z : SigmaSpace n k) :
    sigmaNeg hn k (A • z) = A • sigmaNeg hn k z := SigmaAngle.rotMap_smul hn _ k A z

theorem sigmaNeg_sigmaNeg (k : ℤ) (z : SigmaSpace n k) :
    sigmaNeg hn k (sigmaNeg hn k z) = z := by
  have h : ∀ p : SigmaPiece n, p.neg.neg = p := fun p => SigmaPiece.ext
    (by rw [SigmaPiece.neg_fst, SigmaPiece.neg_fst, neg_neg])
    (by rw [SigmaPiece.neg_snd, SigmaPiece.neg_snd, neg_neg])
  rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [sigmaNeg_inl, sigmaNeg_inl, h]
  · rw [sigmaNeg_inr, sigmaNeg_inr, h]

/-- **`(x, y) ↦ (-x, -y)` on orbits is right translation** by the rotation by the angle `π`, the
element `-1` of `O(2)`: `g s ↦ g R(π) s` for the points `s` of the cross section (Bredon,
*Introduction to Compact Transformation Groups*, Example V.7.5 (p. 266)). -/
theorem sigmaNeg_smul_crossSection (k : ℤ) (g : orthogonalGroup (Fin n) ℝ) {z : ℂ}
    (hz : z ∈ halfDisk) :
    sigmaNeg hn k (g • SigmaSpace.inl (sigmaCrossSection hn z hz.1)) =
        (g * planeRotation hn Real.pi) • SigmaSpace.inl (sigmaCrossSection hn z hz.1) ∧
      sigmaNeg hn k (g • SigmaSpace.inr (sigmaCrossSection hn z hz.1)) =
        (g * planeRotation hn Real.pi) • SigmaSpace.inr (sigmaCrossSection hn z hz.1) := by
  have h1 : ((1 : ℤ) : ℝ) * Real.pi = Real.pi := by rw [Int.cast_one, one_mul]
  constructor
  · rw [sigmaNeg_smul, sigmaNeg, SigmaAngle.rotMap_inl, rotPieceFun_sigmaCrossSection hn _ hz,
      mul_smul, SigmaSpace.smul_inl (planeRotation hn Real.pi)]
    change g • SigmaSpace.inl (planeRotation hn (((1 : ℤ) : ℝ) * Real.pi) • _) = _
    rw [h1]
  · rw [sigmaNeg_smul, sigmaNeg, SigmaAngle.rotMap_inr, rotPieceFun_sigmaCrossSection hn _ hz,
      mul_smul, SigmaSpace.smul_inr (planeRotation hn Real.pi)]
    change g • SigmaSpace.inr (planeRotation hn (((1 : ℤ) : ℝ) * Real.pi) • _) = _
    rw [h1]

/-- A constant angle gives the identity or `(x, y) ↦ (-x, -y)`. -/
theorem rotMap_const (k m : ℤ) :
    (SigmaAngle.const m).rotMap hn k = ContinuousMap.id (SigmaSpace n k) ∨
      (SigmaAngle.const m).rotMap hn k = sigmaNeg hn k := by
  have hc := Real.cos_int_mul_pi m
  have hs := Real.sin_int_mul_pi m
  rcases Int.even_or_odd m with hm | hm
  · rw [hm.neg_one_zpow] at hc
    refine .inl (ContinuousMap.ext fun z => ?_)
    rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact (SigmaAngle.rotMap_inl hn _ k p).trans
        (congrArg _ (rotPieceFun_eq_self (SigmaAngle.const m).sin_lower hc hs))
    · exact (SigmaAngle.rotMap_inr hn _ k p).trans
        (congrArg _ (rotPieceFun_eq_self (SigmaAngle.const m).sin_upper hc hs))
  · rw [hm.neg_one_zpow] at hc
    refine .inr (ContinuousMap.ext fun z => ?_)
    rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ((SigmaAngle.rotMap_inl hn _ k p).trans (congrArg _
        (rotPieceFun_eq_neg (SigmaAngle.const m).sin_lower hc hs))).trans
          (sigmaNeg_inl hn k p).symm
    · exact ((SigmaAngle.rotMap_inr hn _ k p).trans (congrArg _
        (rotPieceFun_eq_neg (SigmaAngle.const m).sin_upper hc hs))).trans
          (sigmaNeg_inr hn k p).symm

/-! ### Every self-equivalence over `D²` is a rotation of the frames -/

/-- A continuous function on a preconnected set with values in `cℤ` is constant. -/
theorem eq_of_continuousOn_int_mul {S : Set ℂ} (hS : IsPreconnected S) {f : ℂ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hf : ContinuousOn f S) (h : ∀ z ∈ S, ∃ m : ℤ, f z = m * c) {z w : ℂ}
    (hz : z ∈ S) (hw : w ∈ S) : f z = f w := by
  have h1 : IsPreconnected ((fun z => f z / c) '' S) := hS.image _ (hf.div_const c)
  have h2 : (fun z => f z / c) '' S ⊆ range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨m, hm⟩ := h z hz
    exact ⟨m, by simp only [hm, mul_div_cancel_right₀ _ hc]⟩
  have h3 : IsTotallyDisconnected (range ((↑) : ℤ → ℝ)) :=
    (countable_range _).isTotallyDisconnected
  have := h3 _ h2 h1 (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)
  exact (div_left_inj₀ hc).1 this

/-- The arc `D²₊ ∩ S¹` is parametrized by `t ↦ e^{iπt}`. -/
theorem arc_eq_range : {z ∈ halfDisk | ‖z‖ = 1} =
    range fun t : I => (⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t)⟩ : ℂ) := by
  ext z
  constructor
  · rintro ⟨hz, h1⟩
    have h2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [h1, Complex.normSq_apply] at this
      linarith
    have hre : -1 ≤ z.re ∧ z.re ≤ 1 := ⟨by nlinarith [sq_nonneg z.im], by
      nlinarith [sq_nonneg z.im]⟩
    refine ⟨⟨Real.arccos z.re / Real.pi, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      div_le_one_of_le₀ (Real.arccos_le_pi _) Real.pi_pos.le⟩, ?_⟩
    change (⟨Real.cos (Real.pi * (Real.arccos z.re / Real.pi)),
      Real.sin (Real.pi * (Real.arccos z.re / Real.pi))⟩ : ℂ) = z
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos hre.1 hre.2, Real.sin_arccos]
    refine Complex.ext rfl ?_
    change √(1 - z.re ^ 2) = z.im
    rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq hz.2]
  · rintro ⟨t, rfl⟩
    exact ⟨arc_mem_halfDisk t.2, by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]⟩

theorem isPreconnected_arc : IsPreconnected {z ∈ halfDisk | ‖z‖ = 1} := by
  rw [arc_eq_range]
  exact isPreconnected_range (Complex.equivRealProdCLM.symm.continuous.comp
    ((Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)).prodMk
      (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))))

/-- The sign of the frame of a self-equivalence over `I` is determined. -/
theorem IsHalfTurnFrame.sign_eq {χ : halfTurnGroup n} {θ θ' : C(I, ℝ)} {d d' : Bool}
    (h : IsHalfTurnFrame hn χ θ d) (h' : IsHalfTurnFrame hn χ θ' d') : d = d' := by
  let t : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht : Real.pi * (t : ℝ) = Real.pi / 2 := by
    change Real.pi * (1 / 2) = _
    ring
  have hs : (torusSection hn (Real.pi * t)).snd = sigmaE1 hn := by
    rw [torusSection_snd, ht, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul,
      zero_add]
  have e := congrArg SigmaTorus.snd ((h t).symm.trans (h' t))
  rw [SigmaTorus.smul_snd, SigmaTorus.smul_snd, hs, frameElt_smul_sigmaE1,
    frameElt_smul_sigmaE1] at e
  have hexp := h.exp_eq hn h' t
  rw [Circle.ext_iff, Complex.ext_iff, Circle.coe_exp, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_im] at hexp
  rw [← hexp.1, ← hexp.2] at e
  have e0 := congrArg (fun v => ⟪sigmaE0 hn, v⟫) e
  have e1 := congrArg (fun v => ⟪sigmaE1 hn, v⟫) e
  simp only [inner_add_right, real_inner_smul_right, inner_sigmaE0_self, inner_sigmaE1_self,
    inner_sigmaE0_sigmaE1, inner_sigmaE1_sigmaE0] at e0 e1
  have h1 := Real.sin_sq_add_cos_sq (θ t)
  cases d <;> cases d' <;> first | rfl | exfalso
  all_goals
    simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one] at e0 e1
    nlinarith [sq_nonneg (Real.sin (θ t)), sq_nonneg (Real.cos (θ t))]

/-- **For `k ≠ 0` every self-equivalence of `Σ_k^{2n-1}` over `D²` is a rotation of the frames.** -/
theorem exists_eq_rotMap {k : ℤ} (hk : k ≠ 0) {f : C(SigmaSpace n k, SigmaSpace n k)}
    (hf : (sigmaSpaceOver hn k).IsSelfEquivalence f) :
    ∃ Θ : SigmaAngle, f = Θ.rotMap hn k := by
  obtain ⟨⟨θ, hθf⟩, hp⟩ := hf
  let θ' : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (HalfTurnSpace (sigmaPhiPow n k))
    (HalfTurnSpace (sigmaPhiPow n k)) := θ
  have hθ : ∀ z, HalfTurnSpace.diskCoord (sigmaPhiPow n k) (θ' z) =
      HalfTurnSpace.diskCoord (sigmaPhiPow n k) z := fun z => by
    have h1 := congrArg Subtype.val (hp z)
    rw [← hθf] at h1
    exact h1
  set α := HalfTurnSpace.lowerPiece θ' hθ with hα
  set β := HalfTurnSpace.upperPiece θ' hθ with hβ
  have hfl : ∀ p : SigmaPiece n, f (SigmaSpace.inl p) =
      SigmaSpace.inl ((α : SigmaPiece n ≃ₜ SigmaPiece n) p) := fun p => by
    rw [← hθf]
    exact (HalfTurnSpace.inl_lowerFun θ' hθ p).symm
  have hfu : ∀ p : SigmaPiece n, f (SigmaSpace.inr p) =
      SigmaSpace.inr ((β : SigmaPiece n ≃ₜ SigmaPiece n) p) := fun p => by
    rw [← hθf]
    exact (HalfTurnSpace.inr_upperFun θ' hθ p).symm
  have key : pieceGroup.restrict β * sigmaPhiPow n k = sigmaPhiPow n k * pieceGroup.restrict α :=
    HalfTurnSpace.restrict_upperPiece_mul θ' hθ
  obtain ⟨θα, dα, hfα⟩ := exists_isHalfTurnFrame hn (pieceGroup.restrict α)
  obtain ⟨θβ, dβ, hfβ⟩ := exists_isHalfTurnFrame hn (pieceGroup.restrict β)
  -- The signs of the frames are positive, since `φ^k` makes `-k ≠ 0` half turns.
  have h1 := halfTurnCount_mul hn (isHalfTurnFrame_sigmaPhiPow hn k) (pieceGroup.restrict β)
  have h2 := halfTurnCount_mul hn hfα (sigmaPhiPow n k)
  rw [halfTurnCount_restrict, halfTurnCount_sigmaPhiPow] at h1 h2
  rw [key, h2] at h1
  have hdα : dα = false := by
    cases dα
    · rfl
    · simp only [boolSign, ↓reduceIte, Bool.false_eq_true] at h1
      omega
  subst hdα
  have hm1 := (isHalfTurnFrame_sigmaPhiPow hn k).mul hn hfβ
  rw [key] at hm1
  have hdβ : dβ = false := by
    have := hm1.sign_eq hn (hfα.mul hn (isHalfTurnFrame_sigmaPhiPow hn k))
    simpa using this
  subst hdβ
  obtain ⟨Λ, hΛ, hαΛ⟩ := exists_eq_rotPiece hn α hfα
  obtain ⟨Υ, hΥ, hβΥ⟩ := exists_eq_rotPiece hn β hfβ
  -- On the arc the two angles differ by a constant in `2πℤ`.
  have hdiff : ∀ z ∈ {z ∈ halfDisk | ‖z‖ = 1}, ∃ m : ℤ, Λ z - Υ z = m * (2 * Real.pi) := by
    intro z hz
    rw [arc_eq_range] at hz
    obtain ⟨t, rfl⟩ := hz
    have hm3 := (isHalfTurnFrame_sigmaPhiPow hn k).mul hn
      (isHalfTurnFrame_restrict_rotPiece hn Υ.continuous.continuousOn hΥ)
    rw [← hβΥ, key, hαΛ] at hm3
    have hm4 := (isHalfTurnFrame_restrict_rotPiece hn Λ.continuous.continuousOn hΛ).mul hn
      (isHalfTurnFrame_sigmaPhiPow hn k)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hm4.exp_eq hn hm3 t)
    refine ⟨m, ?_⟩
    simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk, boolSign, Bool.false_eq_true,
      ↓reduceIte, Int.cast_one, one_smul] at hm
    linarith
  have h1arc : (1 : ℂ) ∈ {z ∈ halfDisk | ‖z‖ = 1} := ⟨⟨by simp, by simp⟩, by simp⟩
  obtain ⟨m, hm⟩ := hdiff 1 h1arc
  have hconst : ∀ z ∈ halfDisk, ‖z‖ = 1 → Λ z = Υ z + m * (2 * Real.pi) := fun z hz h1 => by
    have := eq_of_continuousOn_int_mul isPreconnected_arc (f := fun z => Λ z - Υ z)
      (c := 2 * Real.pi) (by positivity) (Λ.continuous.sub Υ.continuous).continuousOn hdiff
      ⟨hz, h1⟩ h1arc
    rw [hm] at this
    linarith
  let Θ : SigmaAngle :=
    { lower := Λ
      upper := fun z => Υ z + m * (2 * Real.pi)
      continuous_lower := Λ.continuous
      continuous_upper := Υ.continuous.add continuous_const
      sin_lower := hΛ
      sin_upper := fun z hz him => by rw [Real.sin_add_int_mul_two_pi, hΥ z hz him]
      arc := hconst }
  refine ⟨Θ, ContinuousMap.ext fun z => ?_⟩
  rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [hfl, hαΛ]
    rfl
  · rw [hfu, hβΥ, SigmaAngle.rotMap_inr, rotPiece_apply]
    exact congrArg _ (rotPieceFun_congr hΥ Θ.sin_upper (Real.cos_add_int_mul_two_pi _ m).symm
      (Real.sin_add_int_mul_two_pi _ m).symm)

/-! ### The classification over `D²` -/

theorem isPreconnected_diameter : IsPreconnected {z ∈ halfDisk | z.im = 0} := by
  have : {z ∈ halfDisk | z.im = 0} = ((↑) : ℝ → ℂ) '' Icc (-1) 1 := by
    ext z
    constructor
    · rintro ⟨hz, him⟩
      refine ⟨z.re, abs_le.1 ((Complex.abs_re_le_norm z).trans hz.1), Complex.ext rfl ?_⟩
      rw [Complex.ofReal_im, him]
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨by rw [Complex.norm_real]; exact abs_le.2 hr, (Complex.ofReal_im r).ge⟩,
        Complex.ofReal_im r⟩
  rw [this]
  exact isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn

/-- **The self-equivalences of `Σ_k^{2n-1}` over `D²` for `k ≠ 0`, up to homotopy** (Bredon,
*Introduction to Compact Transformation Groups*, Example V.7.5 (p. 266)): each is homotopic,
through self-equivalences over `D²`, to the identity or to `(x, y) ↦ (-x, -y)`. -/
theorem sigmaSpace_homotopicWith_id_or_neg {k : ℤ} (hk : k ≠ 0)
    {f : C(SigmaSpace n k, SigmaSpace n k)} (hf : (sigmaSpaceOver hn k).IsSelfEquivalence f) :
    ContinuousMap.HomotopicWith f (ContinuousMap.id _) (sigmaSpaceOver hn k).IsSelfEquivalence ∨
      ContinuousMap.HomotopicWith f (sigmaNeg hn k)
        (sigmaSpaceOver hn k).IsSelfEquivalence := by
  obtain ⟨Θ, rfl⟩ := exists_eq_rotMap hn hk hf
  have h1 : (1 : ℂ) ∈ {z ∈ halfDisk | z.im = 0} := ⟨⟨by simp, by simp⟩, by simp⟩
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 (Θ.sin_lower 1 h1.1 h1.2)
  have hl : ∀ z ∈ halfDisk, z.im = 0 → Θ.lower z = (SigmaAngle.const m).lower z :=
    fun z hz him => by
      refine (eq_of_continuousOn_int_mul isPreconnected_diameter Real.pi_ne_zero
        Θ.continuous_lower.continuousOn (fun z hz => ?_) ⟨hz, him⟩ h1).trans hm.symm
      obtain ⟨l, hl⟩ := Real.sin_eq_zero_iff.1 (Θ.sin_lower z hz.1 hz.2)
      exact ⟨l, hl.symm⟩
  have hu : ∀ z ∈ halfDisk, z.im = 0 → Θ.upper z = (SigmaAngle.const m).upper z :=
    fun z hz him => by
      refine (eq_of_continuousOn_int_mul isPreconnected_diameter Real.pi_ne_zero
        Θ.continuous_upper.continuousOn (fun z hz => ?_) ⟨hz, him⟩ h1).trans
          ((Θ.arc 1 h1.1 (by simp)).symm.trans hm.symm)
      obtain ⟨l, hl⟩ := Real.sin_eq_zero_iff.1 (Θ.sin_upper z hz.1 hz.2)
      exact ⟨l, hl.symm⟩
  have key := SigmaAngle.homotopicWith_rotMap hn k hl hu
  rcases rotMap_const hn k m with h | h
  · exact .inl (h ▸ key)
  · exact .inr (h ▸ key)

/-- The point `(e₀, e₀)` of the second copy of `S^{n-1} × Dⁿ`, over the boundary point `1`. -/
def sigmaBasePiece : SigmaPiece n :=
  SigmaPiece.mk (sigmaE0 hn) (sigmaE0 hn) (norm_sigmaE0 hn) (norm_sigmaE0 hn).le

/-- A self-equivalence over `D²` maps `(e₀, e₀)` to itself or to `(-e₀, -e₀)`. -/
theorem apply_sigmaBasePiece {k : ℤ} {f : C(SigmaSpace n k, SigmaSpace n k)}
    (hf : (sigmaSpaceOver hn k).IsSelfEquivalence f) :
    f (SigmaSpace.inr (sigmaBasePiece hn)) = SigmaSpace.inr (sigmaBasePiece hn) ∨
      f (SigmaSpace.inr (sigmaBasePiece hn)) = SigmaSpace.inr (sigmaBasePiece hn).neg := by
  obtain ⟨⟨θ, hθ⟩, hp⟩ := hf
  have hs : ∀ (A : orthogonalGroup (Fin n) ℝ) w, f (A • w) = A • f w := fun A w => by
    rw [← hθ, θ.map_smul]
  have hcoord : ∀ w, SigmaSpace.diskCoord n k (f w) = SigmaSpace.diskCoord n k w :=
    fun w => congrArg Subtype.val (hp w)
  obtain ⟨q, hq⟩ : ∃ q, SigmaSpace.inr q = f (SigmaSpace.inr (sigmaBasePiece hn)) :=
    HalfTurnSpace.exists_inr_of_im_nonneg (ψ := sigmaPhiPow n k) (by
      change 0 ≤ (SigmaSpace.diskCoord n k (f _)).im
      rw [hcoord, SigmaSpace.diskCoord_inr, halfDiskUpper_im]
      exact Real.sqrt_nonneg _)
  have hqc : q.halfDiskCoord = (sigmaBasePiece hn).halfDiskCoord := by
    have h := hcoord (SigmaSpace.inr (sigmaBasePiece hn))
    rw [← hq, SigmaSpace.diskCoord_inr, SigmaSpace.diskCoord_inr] at h
    exact injOn_halfDiskUpper (SigmaPiece.halfDiskCoord_mem _) (SigmaPiece.halfDiskCoord_mem _) h
  have hin : ⟪q.fst, q.snd⟫ = 1 := by
    have h := congrArg Complex.re hqc
    rw [SigmaPiece.halfDiskCoord_re, SigmaPiece.halfDiskCoord_re] at h
    rw [h]
    exact inner_sigmaE0_self hn
  have hfix : ∀ A ∈ orthogonalStabilizer n 1, A • q = q := fun A hA => by
    refine SigmaSpace.inr_injective (n := n) (k := k) ?_
    rw [← SigmaSpace.smul_inr, hq, ← hs, SigmaSpace.smul_inr]
    have hA0 : A • sigmaE0 hn = sigmaE0 hn := by
      have h0 := smul_sigmaCrossSection_of_mem_one hn hA (z := 1) (by simp) (by simp)
      exact congrArg SigmaPiece.fst h0
    exact congrArg (fun p => f (SigmaSpace.inr p)) (SigmaPiece.ext hA0 hA0)
  have h1 := eq_of_forall_orthogonalStabilizer_one hn (v := q.fst) fun A hA => by
    rw [← SigmaPiece.smul_fst, hfix A hA]
  have h2 := eq_of_forall_orthogonalStabilizer_one hn (v := q.snd) fun A hA => by
    rw [← SigmaPiece.smul_snd, hfix A hA]
  set a := ⟪sigmaE0 hn, q.fst⟫
  set b := ⟪sigmaE0 hn, q.snd⟫
  have hab : a * b = 1 := by
    rw [h1, h2, real_inner_smul_left, real_inner_smul_right, inner_sigmaE0_self, mul_one] at hin
    exact hin
  have ha2 : a ^ 2 = 1 := by
    have h := q.norm_fst
    rw [h1, norm_smul, norm_sigmaE0, mul_one, Real.norm_eq_abs] at h
    rw [← sq_abs, h, one_pow]
  rw [← hq]
  rcases sq_eq_one_iff.1 ha2 with ha | ha
  · refine .inl (congrArg _ (SigmaPiece.ext ?_ ?_))
    · rw [h1, ha, one_smul]
      rfl
    · rw [h2, show b = 1 by rw [ha, one_mul] at hab; exact hab, one_smul]
      rfl
  · refine .inr (congrArg _ (SigmaPiece.ext ?_ ?_))
    · rw [h1, ha, neg_one_smul]
      rfl
    · rw [h2, show b = -1 by rw [ha] at hab; linarith, neg_one_smul]
      rfl

/-- **The self-equivalence `(x, y) ↦ (-x, -y)` is nontrivial**: it is not homotopic to the
identity through self-equivalences over `D²` (Bredon, *Introduction to Compact Transformation
Groups*, Example V.7.5 (p. 266)). -/
theorem sigmaSpace_not_homotopicWith_neg (k : ℤ) :
    ¬ ContinuousMap.HomotopicWith (ContinuousMap.id (SigmaSpace n k)) (sigmaNeg hn k)
      (sigmaSpaceOver hn k).IsSelfEquivalence := by
  rintro ⟨F⟩
  set w : SigmaSpace n k := SigmaSpace.inr (sigmaBasePiece hn) with hw
  set w' : SigmaSpace n k := SigmaSpace.inr (sigmaBasePiece hn).neg with hw'
  have hF : ∀ t, F (t, w) ∈ ({w, w'} : Set (SigmaSpace n k)) := fun t =>
    apply_sigmaBasePiece hn (F.prop' t)
  have hc : Continuous fun t : I => F (t, w) :=
    F.continuous.comp (continuous_id.prodMk continuous_const)
  have hd : IsTotallyDisconnected ({w, w'} : Set (SigmaSpace n k)) :=
    (Set.toFinite {w, w'}).countable.isTotallyDisconnected
  have h01 : F (0, w) = F (1, w) := hd _ (range_subset_iff.2 hF) (isPreconnected_range hc)
    (mem_range_self 0) (mem_range_self 1)
  rw [F.apply_zero, F.apply_one, hw, sigmaNeg_inr] at h01
  have h := congrArg SigmaPiece.fst (SigmaSpace.inr_injective h01)
  rw [SigmaPiece.neg_fst] at h
  have h0 := congrArg (fun v => ⟪sigmaE0 hn, v⟫) h
  change ⟪sigmaE0 hn, sigmaE0 hn⟫ = ⟪sigmaE0 hn, -sigmaE0 hn⟫ at h0
  rw [inner_neg_right, inner_sigmaE0_self] at h0
  norm_num at h0

/-- **`π₀Homeo_{D²}^{O(n)}(Σ_k^{2n-1})` has two elements for `k ≠ 0`**, the classes of the identity
and of `(x, y) ↦ (-x, -y)`: up to homotopy there is exactly one nontrivial self-equivalence over
`D²` (Bredon, *Introduction to Compact Transformation Groups*, Example V.7.5 (p. 266)). -/
theorem card_selfEquivalenceClasses_sigmaSpace {k : ℤ} (hk : k ≠ 0) :
    Nat.card (sigmaSpaceOver hn k).SelfEquivalenceClasses = 2 := by
  have hid : (sigmaSpaceOver hn k).IsSelfEquivalence (ContinuousMap.id _) :=
    ⟨⟨EquivariantHomeomorph.refl _ _, rfl⟩, fun _ => rfl⟩
  rw [Nat.card_eq_two_iff]
  refine ⟨Quotient.mk _ ⟨_, hid⟩, Quotient.mk _ ⟨_, isSelfEquivalence_sigmaNeg hn k⟩, fun h =>
    sigmaSpace_not_homotopicWith_neg hn k (Quotient.exact h), eq_univ_of_forall fun c => ?_⟩
  induction c using Quotient.inductionOn with | h f => ?_
  rcases sigmaSpace_homotopicWith_id_or_neg hn hk f.2 with h | h
  · exact .inl (Quotient.sound h)
  · exact .inr (Quotient.sound h)

end TopComb
