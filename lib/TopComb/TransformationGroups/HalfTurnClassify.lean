module

public import TopComb.TransformationGroups.HalfTurnPieces
public import TopComb.TransformationGroups.SigmaSpaceSymmetry
public import TopComb.TransformationGroups.SpaceOverGluingHomotopy

/-!
# The spaces `W(φ)` over `D²` up to equivalence

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.4
(pp. 264–265). The `O(n)`-space `W(φ)` over `D²` is glued from two copies of `S^{n-1} × Dⁿ` over
the two halves of `D²` along a self-equivalence `φ` of the torus `S^{n-1} × S^{n-1}` over `I`.
Its class is the number of half turns of `φ` up to sign:

* `TopComb.halfTurnSpaceOver_equivalent_sigmaSpaceOver`: `W(φ)` is equivalent over `D²` to
  `Σ_k^{2n-1}` for `k = |halfTurnCount φ|`;
* `TopComb.halfTurnSpaceOver_equivalent_iff`: `W(φ) ≅ W(ψ)` over `D²` if and only if `φ` and `ψ`
  make the same number of half turns up to sign;
* `TopComb.sigmaSpaceOver_equivalent_iff`: `Σ_k^{2n-1} ≅ Σ_l^{2n-1}` over `D²` if and only if
  `|k| = |l|`.

An equivalence `W(χ) ≅ W(ψ)` over `D²` maps each copy of `S^{n-1} × Dⁿ` onto the corresponding
copy (`TopComb.HalfTurnSpace.upperPiece`, `TopComb.HalfTurnSpace.lowerPiece`), and the two pieces
`β`, `α` satisfy `β χ = ψ α` on the torus. The restriction of a self-equivalence over `D²₊` makes
no half turns (`TopComb.halfTurnCount_restrict`), which gives the invariant. Conversely, the
reflection `(x, y) ↦ (x, θ_x y)` and the rotations in the frames of the points carry `φ` to `φ^k`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix unitInterval

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ}

namespace HalfTurnSpace

variable {χ ψ : halfTurnGroup n}

theorem inl_injective : Function.Injective (inl : SigmaPiece n → HalfTurnSpace ψ) := by
  intro p q h
  by_cases hp : p ∈ sigmaTorus n
  · by_cases hq : q ∈ sigmaTorus n
    · have h' := h
      rw [show p = (SigmaTorus.ofMem p hp).val from rfl,
        show q = (SigmaTorus.ofMem q hq).val from rfl, inl_torus, inl_torus] at h'
      have := ((ψ : SigmaTorus n ≃ₜ SigmaTorus n).injective
        (SigmaTorus.val_injective (inr_injective h')))
      exact congrArg SigmaTorus.val this
    · exact ((inl_eq_inl_iff hq).1 h.symm).symm
  · exact (inl_eq_inl_iff hp).1 h

theorem isClosedEmbedding_inl : Topology.IsClosedEmbedding (inl : SigmaPiece n → HalfTurnSpace ψ) :=
  continuous_inl.isClosedEmbedding inl_injective

theorem isClosedEmbedding_inr : Topology.IsClosedEmbedding (inr : SigmaPiece n → HalfTurnSpace ψ) :=
  continuous_inr.isClosedEmbedding inr_injective

/-- Points over the closed upper half of `D²` lie in the second copy. -/
theorem exists_inr_of_im_nonneg {z : HalfTurnSpace ψ} (h : 0 ≤ (diskCoord ψ z).im) :
    ∃ q, inr q = z := by
  rcases inl_or_inr_compl z with ⟨p, hp, rfl⟩ | hq
  · exfalso
    have hlt : ‖p.halfDiskCoord‖ < 1 := by
      rw [SigmaPiece.norm_halfDiskCoord]
      exact lt_of_le_of_ne p.norm_snd_le hp
    rw [diskCoord_inl, halfDiskLower_im] at h
    have : 0 < √(1 - ‖p.halfDiskCoord‖ ^ 2) :=
      Real.sqrt_pos.2 (by nlinarith [norm_nonneg p.halfDiskCoord])
    linarith
  · exact hq

/-- Points over the closed lower half of `D²` lie in the first copy. -/
theorem exists_inl_of_im_nonpos {z : HalfTurnSpace ψ} (h : (diskCoord ψ z).im ≤ 0) :
    ∃ p, inl p = z := by
  rcases inl_or_inr z with hp | ⟨q, rfl⟩
  · exact hp
  · rw [diskCoord_inr, halfDiskUpper_im] at h
    have h0 : √(1 - ‖q.halfDiskCoord‖ ^ 2) = 0 := le_antisymm h (Real.sqrt_nonneg _)
    have hq : q ∈ sigmaTorus n := by
      rw [SigmaPiece.mem_sigmaTorus_iff]
      have h1 := Real.sqrt_eq_zero'.1 h0
      have h2 := q.halfDiskCoord_mem.1
      nlinarith [norm_nonneg q.halfDiskCoord]
    let b := (ψ : SigmaTorus n ≃ₜ SigmaTorus n).symm (SigmaTorus.ofMem q hq)
    refine ⟨b.val, ?_⟩
    rw [inl_torus, Homeomorph.apply_symm_apply]
    rfl

section Pieces

variable (F : HalfTurnSpace χ → HalfTurnSpace ψ) (hF : ∀ z, diskCoord ψ (F z) = diskCoord χ z)
include hF

theorem exists_inr_apply_inr (p : SigmaPiece n) : ∃ q, inr q = F (inr p) :=
  exists_inr_of_im_nonneg (by rw [hF, diskCoord_inr, halfDiskUpper_im]; exact Real.sqrt_nonneg _)

theorem exists_inl_apply_inl (p : SigmaPiece n) : ∃ q, inl q = F (inl p) :=
  exists_inl_of_im_nonpos (by
    rw [hF, diskCoord_inl, halfDiskLower_im]
    exact neg_nonpos.2 (Real.sqrt_nonneg _))

/-- The map of the second copies of `S^{n-1} × Dⁿ` induced by a map over `D²`. -/
def upperFun (p : SigmaPiece n) : SigmaPiece n := (exists_inr_apply_inr F hF p).choose

/-- The map of the first copies of `S^{n-1} × Dⁿ` induced by a map over `D²`. -/
def lowerFun (p : SigmaPiece n) : SigmaPiece n := (exists_inl_apply_inl F hF p).choose

theorem inr_upperFun (p : SigmaPiece n) : inr (upperFun F hF p) = F (inr p) :=
  (exists_inr_apply_inr F hF p).choose_spec

theorem inl_lowerFun (p : SigmaPiece n) : inl (lowerFun F hF p) = F (inl p) :=
  (exists_inl_apply_inl F hF p).choose_spec

theorem continuous_upperFun (hc : Continuous F) : Continuous (upperFun F hF) := by
  rw [isClosedEmbedding_inr.isEmbedding.continuous_iff]
  have : (inr ∘ upperFun F hF : SigmaPiece n → HalfTurnSpace ψ) = F ∘ inr :=
    funext (inr_upperFun F hF)
  rw [this]
  exact hc.comp continuous_inr

theorem continuous_lowerFun (hc : Continuous F) : Continuous (lowerFun F hF) := by
  rw [isClosedEmbedding_inl.isEmbedding.continuous_iff]
  have : (inl ∘ lowerFun F hF : SigmaPiece n → HalfTurnSpace ψ) = F ∘ inl :=
    funext (inl_lowerFun F hF)
  rw [this]
  exact hc.comp continuous_inl

theorem halfDiskCoord_upperFun (p : SigmaPiece n) :
    (upperFun F hF p).halfDiskCoord = p.halfDiskCoord := by
  have h := congrArg (diskCoord ψ) (inr_upperFun F hF p)
  rw [hF, diskCoord_inr, diskCoord_inr] at h
  exact injOn_halfDiskUpper (SigmaPiece.halfDiskCoord_mem _) (SigmaPiece.halfDiskCoord_mem _) h

theorem halfDiskCoord_lowerFun (p : SigmaPiece n) :
    (lowerFun F hF p).halfDiskCoord = p.halfDiskCoord := by
  have h := congrArg (diskCoord ψ) (inl_lowerFun F hF p)
  rw [hF, diskCoord_inl, diskCoord_inl] at h
  exact injOn_halfDiskLower (SigmaPiece.halfDiskCoord_mem _) (SigmaPiece.halfDiskCoord_mem _) h

theorem upperFun_smul (hs : ∀ (A : orthogonalGroup (Fin n) ℝ) z, F (A • z) = A • F z)
    (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    upperFun F hF (A • p) = A • upperFun F hF p := by
  refine inr_injective (φ := ψ) ?_
  rw [inr_upperFun, ← smul_inr, hs, ← smul_inr, inr_upperFun]

theorem lowerFun_smul (hs : ∀ (A : orthogonalGroup (Fin n) ℝ) z, F (A • z) = A • F z)
    (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    lowerFun F hF (A • p) = A • lowerFun F hF p := by
  refine inl_injective (ψ := ψ) ?_
  rw [inl_lowerFun, ← smul_inl, hs, ← smul_inl, inl_lowerFun]

end Pieces

variable (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (HalfTurnSpace χ)
  (HalfTurnSpace ψ)) (hθ : ∀ z, diskCoord ψ (θ z) = diskCoord χ z)

include hθ in
theorem diskCoord_symm (z : HalfTurnSpace ψ) : diskCoord χ (θ.symm z) = diskCoord ψ z := by
  rw [← hθ, θ.apply_symm_apply]

/-- **An equivalence over `D²` on the second copies**, a self-equivalence over `D²₊`. -/
def upperPiece : pieceGroup n :=
  ⟨{ toFun := upperFun θ hθ
     invFun := upperFun θ.symm (diskCoord_symm θ hθ)
     left_inv := fun p => inr_injective (φ := χ) (by
       rw [inr_upperFun, inr_upperFun]
       exact θ.symm_apply_apply _)
     right_inv := fun p => inr_injective (φ := ψ) (by
       rw [inr_upperFun, inr_upperFun]
       exact θ.apply_symm_apply _)
     continuous_toFun := continuous_upperFun θ hθ θ.continuous
     continuous_invFun := continuous_upperFun θ.symm (diskCoord_symm θ hθ) θ.symm.continuous },
    mem_pieceGroup.2 ⟨upperFun_smul θ hθ θ.map_smul, halfDiskCoord_upperFun θ hθ⟩⟩

/-- **An equivalence over `D²` on the first copies**, a self-equivalence over `D²₊`. -/
def lowerPiece : pieceGroup n :=
  ⟨{ toFun := lowerFun θ hθ
     invFun := lowerFun θ.symm (diskCoord_symm θ hθ)
     left_inv := fun p => inl_injective (ψ := χ) (by
       rw [inl_lowerFun, inl_lowerFun]
       exact θ.symm_apply_apply _)
     right_inv := fun p => inl_injective (ψ := ψ) (by
       rw [inl_lowerFun, inl_lowerFun]
       exact θ.apply_symm_apply _)
     continuous_toFun := continuous_lowerFun θ hθ θ.continuous
     continuous_invFun := continuous_lowerFun θ.symm (diskCoord_symm θ hθ) θ.symm.continuous },
    mem_pieceGroup.2 ⟨lowerFun_smul θ hθ θ.map_smul, halfDiskCoord_lowerFun θ hθ⟩⟩

/-- **The pieces of an equivalence over `D²` intertwine the gluings**: `β χ = ψ α` on the torus. -/
theorem restrict_upperPiece_mul :
    pieceGroup.restrict (upperPiece θ hθ) * χ = ψ * pieceGroup.restrict (lowerPiece θ hθ) := by
  refine Subtype.ext (Homeomorph.ext fun a => SigmaTorus.val_injective (inr_injective (φ := ψ) ?_))
  change inr (upperFun θ hθ ((χ : SigmaTorus n ≃ₜ SigmaTorus n) a).val) =
    inr ((ψ : SigmaTorus n ≃ₜ SigmaTorus n)
      (((pieceGroup.restrict (lowerPiece θ hθ) : halfTurnGroup n) :
        SigmaTorus n ≃ₜ SigmaTorus n) a)).val
  rw [inr_upperFun, ← inl_torus, ← inl_torus, pieceGroup.restrict_apply_val]
  exact (inl_lowerFun θ hθ a.val).symm

end HalfTurnSpace

variable (hn : 2 ≤ n)

/-! ### The invariant -/

/-- **The number of half turns up to sign is an invariant of `W(φ)` over `D²`.** -/
theorem abs_halfTurnCount_eq_of_equivalent {χ ψ : halfTurnGroup n}
    (h : (halfTurnSpaceOver hn χ).Equivalent (halfTurnSpaceOver hn ψ)) :
    |halfTurnCount hn χ| = |halfTurnCount hn ψ| := by
  obtain ⟨θ, hθ⟩ := h
  have hθ' : ∀ z, HalfTurnSpace.diskCoord ψ (θ z) = HalfTurnSpace.diskCoord χ z :=
    fun z => congrArg Subtype.val (hθ z)
  have key := HalfTurnSpace.restrict_upperPiece_mul θ hθ'
  obtain ⟨θχ, dχ, hχ⟩ := exists_isHalfTurnFrame hn χ
  obtain ⟨θl, dl, hl⟩ :=
    exists_isHalfTurnFrame hn (pieceGroup.restrict (HalfTurnSpace.lowerPiece θ hθ'))
  have h1 := halfTurnCount_mul hn hχ (pieceGroup.restrict (HalfTurnSpace.upperPiece θ hθ'))
  have h2 := halfTurnCount_mul hn hl ψ
  rw [key, h2, halfTurnCount_restrict, halfTurnCount_restrict, mul_zero, add_zero, zero_add] at h1
  rw [← h1, abs_mul]
  cases dl <;> simp [boolSign]

/-! ### Normal forms -/

/-- **Every `W(φ)` is equivalent to `W(φ^k)` for `k = -halfTurnCount φ`**: a reflection and a
rotation of the frames of `S^{n-1} × Dⁿ` over `D²₊` carry `φ` to `φ^k`. -/
theorem exists_piece_mul_eq_sigmaPhiPow (χ : halfTurnGroup n) :
    ∃ β : pieceGroup n, pieceGroup.restrict β * χ = sigmaPhiPow n (-halfTurnCount hn χ) := by
  obtain ⟨θ, d, hχ⟩ := exists_isHalfTurnFrame hn χ
  -- First make the frame orientation-preserving.
  obtain ⟨γ, hγ⟩ : ∃ γ : pieceGroup n, IsHalfTurnFrame hn (pieceGroup.restrict γ * χ) θ false := by
    cases d
    · exact ⟨1, by rwa [map_one, one_mul]⟩
    · refine ⟨flipPiece, ?_⟩
      have := hχ.mul hn (isHalfTurnFrame_restrict_flipPiece hn)
      have e : θ + ((boolSign true : ℤ) : ℝ) • ContinuousMap.const I (0 : ℝ) = θ := by
        ext t
        simp
      rw [e] at this
      exact this
  set k := halfTurnCount hn χ with hk
  have hcount : θ 1 - θ 0 = k * Real.pi := hχ.sub_eq hn
  -- The rotation along `ζ(t) = kπt - θ(t)`.
  let ζ : C(I, ℝ) := ⟨fun t => k * (Real.pi * t) - θ t, by fun_prop⟩
  have h01 : ζ 1 = ζ 0 := by
    simp only [ζ, ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, mul_one, mul_zero, zero_sub]
    linarith
  have hsin0 : Real.sin (θ 0) = 0 := hχ.sin_eq_zero hn (by simp)
  have hΘ : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (arcExtend ζ z) = 0 := fun z _ him => by
    rw [arcExtend_diameter h01 him]
    simp [ζ, hsin0]
  let R := rotPiece hn (continuous_arcExtend ζ).continuousOn hΘ
  refine ⟨R * γ, halfTurnGroup_ext_torusSection hn fun t => ?_⟩
  have hR := hγ.mul hn
    (isHalfTurnFrame_restrict_rotPiece hn (continuous_arcExtend ζ).continuousOn hΘ)
  rw [map_mul, mul_assoc, hR t, isHalfTurnFrame_sigmaPhiPow hn _ t]
  congr 2
  simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk, arcExtend_arc, boolSign,
    Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_smul, ζ, Int.cast_neg]
  ring

theorem halfTurnSpaceOver_equivalent_sigmaPhiPow (χ : halfTurnGroup n) :
    (halfTurnSpaceOver hn χ).Equivalent
      (halfTurnSpaceOver hn (sigmaPhiPow n (-halfTurnCount hn χ))) := by
  obtain ⟨β, hβ⟩ := exists_piece_mul_eq_sigmaPhiPow hn χ
  have := halfTurnSpaceOver_equivalent_mul hn χ 1 β
  rwa [map_one, mul_one, hβ] at this

theorem sigmaSpaceOver_equivalent_neg (k : ℤ) :
    (sigmaSpaceOver hn k).Equivalent (sigmaSpaceOver hn (-k)) := by
  have := sigmaSpaceOver_neg_equivalent hn (-k)
  rw [neg_neg] at this
  exact this

theorem sigmaSpaceOver_equivalent_of_abs_eq {k l : ℤ} (h : |k| = |l|) :
    (sigmaSpaceOver hn k).Equivalent (sigmaSpaceOver hn l) := by
  rcases abs_eq_abs.1 h with rfl | rfl
  · exact ⟨EquivariantHomeomorph.refl _ _, fun _ => rfl⟩
  · exact sigmaSpaceOver_neg_equivalent hn l

/-- **`W(φ)` is equivalent over `D²` to `Σ_k^{2n-1}`** for `k` the number of half turns of `φ` up
to sign (Bredon, *Introduction to Compact Transformation Groups*, Example V.7.4 (p. 265)). -/
theorem halfTurnSpaceOver_equivalent_sigmaSpaceOver (χ : halfTurnGroup n) :
    (halfTurnSpaceOver hn χ).Equivalent
      (sigmaSpaceOver hn ((halfTurnCount hn χ).natAbs : ℤ)) :=
  (halfTurnSpaceOver_equivalent_sigmaPhiPow hn χ).trans
    ((sigmaSpaceOver_equivalent_halfTurnSpaceOver hn _).symm.trans
      (sigmaSpaceOver_equivalent_of_abs_eq hn (by rw [Int.natCast_natAbs, abs_abs, abs_neg])))

/-- **Classification of the spaces `W(φ)` over `D²`**: `W(χ) ≅ W(ψ)` over `D²` if and only if `χ`
and `ψ` make the same number of half turns up to sign (Bredon, *Introduction to Compact
Transformation Groups*, Example V.7.4 (pp. 264–265)). -/
theorem halfTurnSpaceOver_equivalent_iff (χ ψ : halfTurnGroup n) :
    (halfTurnSpaceOver hn χ).Equivalent (halfTurnSpaceOver hn ψ) ↔
      |halfTurnCount hn χ| = |halfTurnCount hn ψ| := by
  refine ⟨abs_halfTurnCount_eq_of_equivalent hn, fun h => ?_⟩
  refine (halfTurnSpaceOver_equivalent_sigmaSpaceOver hn χ).trans ?_
  have hna : (halfTurnCount hn χ).natAbs = (halfTurnCount hn ψ).natAbs := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h
    exact_mod_cast h
  rw [hna]
  exact (halfTurnSpaceOver_equivalent_sigmaSpaceOver hn ψ).symm

/-- **The spaces `Σ_k^{2n-1}` over `D²`**: `Σ_k ≅ Σ_l` over `D²` if and only if `|k| = |l|`
(Bredon, *Introduction to Compact Transformation Groups*, Example V.7.4 (p. 265)). -/
theorem sigmaSpaceOver_equivalent_iff (k l : ℤ) :
    (sigmaSpaceOver hn k).Equivalent (sigmaSpaceOver hn l) ↔ |k| = |l| := by
  refine ⟨fun h => ?_, sigmaSpaceOver_equivalent_of_abs_eq hn⟩
  have h' := ((sigmaSpaceOver_equivalent_halfTurnSpaceOver hn k).symm.trans h).trans
    (sigmaSpaceOver_equivalent_halfTurnSpaceOver hn l)
  have := abs_halfTurnCount_eq_of_equivalent hn h'
  rwa [halfTurnCount_sigmaPhiPow, halfTurnCount_sigmaPhiPow, abs_neg, abs_neg] at this

end TopComb
