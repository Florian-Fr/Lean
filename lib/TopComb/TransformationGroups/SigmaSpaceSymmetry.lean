module

public import TopComb.TransformationGroups.SigmaSpaceDisk

/-!
# `Σ_{-k}^{2n-1} ≅ Σ_k^{2n-1}`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972): Section I.7
(p. 50) and the second remark after Example V.7.4 (p. 265).

* `TopComb.SigmaSpace.swapEquiv`: interchanging the two copies of `S^{n-1} × Dⁿ` is an
  equivalence of `O(n)`-spaces `Σ_k^{2n-1} ≅ Σ_{-k}^{2n-1}` (p. 50). It is not an equivalence
  over `D²`: it exchanges the two half disks.
* `TopComb.sigmaPsi`: the self-homeomorphism `ψ(x, y) = (x, θ_x(y))` of `S^{n-1} × Dⁿ`, an
  equivariant involution preserving the cross-section coordinate. On the torus, `φ = Tψ` with
  `T(x, y) = (y, x)`, so `ψ φ ψ = φ⁻¹` and `φ^k ψ = ψ φ^{-k}`
  (`TopComb.sigmaPsiTorus_mul_sigmaPhi_zpow`).
* `TopComb.SigmaSpace.psiEquiv`, `TopComb.sigmaSpaceOver_neg_equivalent`: `ψ` on both copies is
  an equivalence over `D²` of `Σ_{-k}^{2n-1}` with `Σ_k^{2n-1}` (p. 265).
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ}

theorem sigmaPhi_zpow_zpow_apply (k l : ℤ) (h : l = -k) (a : SigmaTorus n) :
    (sigmaPhi n ^ l) ((sigmaPhi n ^ k) a) = a := by
  rw [← Homeomorph.mul_apply, ← _root_.zpow_add, h, neg_add_cancel, zpow_zero, Homeomorph.one_apply]

namespace SigmaSpace

/-- The map interchanging the two copies of `S^{n-1} × Dⁿ`, from `Σ_k^{2n-1}` to
`Σ_l^{2n-1}` for `l = -k`. -/
def swapMap (k l : ℤ) (h : l = -k) : C(SigmaSpace n k, SigmaSpace n l) :=
  desc ⟨inr, continuous_inr⟩ ⟨inl, continuous_inl⟩ fun a => by
    change (inr a.val : SigmaSpace n l) = inl ((sigmaPhi n ^ k) a).val
    rw [inl_torus, sigmaPhi_zpow_zpow_apply k l h]

@[simp] theorem swapMap_inl (k l : ℤ) (h : l = -k) (p : SigmaPiece n) :
    swapMap k l h (inl p) = inr p :=
  rfl

@[simp] theorem swapMap_inr (k l : ℤ) (h : l = -k) (p : SigmaPiece n) :
    swapMap k l h (inr p) = inl p :=
  rfl

theorem swapMap_swapMap (k l : ℤ) (h : l = -k) (h' : k = -l) (z : SigmaSpace n k) :
    swapMap l k h' (swapMap k l h z) = z := by
  rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rfl

theorem swapMap_smul (k l : ℤ) (h : l = -k) (A : orthogonalGroup (Fin n) ℝ)
    (z : SigmaSpace n k) : swapMap k l h (A • z) = A • swapMap k l h z := by
  rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rfl

/-- **`Σ_k^{2n-1} ≅ Σ_{-k}^{2n-1}` as `O(n)`-spaces** (Bredon, p. 50): interchange of the two
copies of `S^{n-1} × Dⁿ`. -/
def swapEquiv (k : ℤ) :
    EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) (SigmaSpace n (-k)) where
  toFun := swapMap k (-k) rfl
  invFun := swapMap (-k) k (neg_neg k).symm
  left_inv := swapMap_swapMap k (-k) rfl (neg_neg k).symm
  right_inv := swapMap_swapMap (-k) k (neg_neg k).symm rfl
  continuous_toFun := (swapMap _ _ _).continuous
  continuous_invFun := (swapMap _ _ _).continuous
  map_smul' := swapMap_smul k (-k) rfl

/-- The swap exchanges the two half disks: it acts on `D²` by complex conjugation. -/
theorem diskCoord_swapEquiv (k : ℤ) (z : SigmaSpace n k) :
    diskCoord n (-k) (swapEquiv k z) = (starRingEnd ℂ) (diskCoord n k z) := by
  rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact Complex.ext rfl (neg_neg _).symm
  · exact Complex.ext rfl rfl

end SigmaSpace

/-! ### The involution `ψ` -/

variable (n) in
/-- **The involution `ψ(x, y) = (x, θ_x(y))`** of `S^{n-1} × Dⁿ` (Bredon, p. 265). -/
def sigmaPsi : SigmaPiece n ≃ₜ SigmaPiece n where
  toFun p := SigmaPiece.mk p.fst (sigmaTheta p.fst p.snd) p.norm_fst
    ((norm_sigmaTheta p.norm_fst _).trans_le p.norm_snd_le)
  invFun p := SigmaPiece.mk p.fst (sigmaTheta p.fst p.snd) p.norm_fst
    ((norm_sigmaTheta p.norm_fst _).trans_le p.norm_snd_le)
  left_inv p := SigmaPiece.ext rfl (sigmaTheta_sigmaTheta p.norm_fst _)
  right_inv p := SigmaPiece.ext rfl (sigmaTheta_sigmaTheta p.norm_fst _)
  continuous_toFun := SigmaPiece.continuous_mk SigmaPiece.continuous_fst
    (continuous_sigmaTheta.comp (SigmaPiece.continuous_fst.prodMk SigmaPiece.continuous_snd))
    _ _
  continuous_invFun := SigmaPiece.continuous_mk SigmaPiece.continuous_fst
    (continuous_sigmaTheta.comp (SigmaPiece.continuous_fst.prodMk SigmaPiece.continuous_snd))
    _ _

@[simp] theorem sigmaPsi_fst (p : SigmaPiece n) : (sigmaPsi n p).fst = p.fst := rfl

@[simp] theorem sigmaPsi_snd (p : SigmaPiece n) :
    (sigmaPsi n p).snd = sigmaTheta p.fst p.snd := rfl

theorem sigmaPsi_smul (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    sigmaPsi n (A • p) = A • sigmaPsi n p :=
  SigmaPiece.ext
    (by rw [SigmaPiece.smul_fst, sigmaPsi_fst, sigmaPsi_fst, SigmaPiece.smul_fst])
    (by rw [SigmaPiece.smul_snd, sigmaPsi_snd, sigmaPsi_snd, SigmaPiece.smul_fst,
      SigmaPiece.smul_snd, smul_sigmaTheta])

theorem halfDiskCoord_sigmaPsi (p : SigmaPiece n) :
    (sigmaPsi n p).halfDiskCoord = p.halfDiskCoord := by
  unfold SigmaPiece.halfDiskCoord
  rw [sigmaPsi_fst, sigmaPsi_snd, inner_sigmaTheta p.norm_fst, norm_sigmaTheta p.norm_fst]

theorem sigmaPsi_mem_sigmaTorus_iff (p : SigmaPiece n) :
    sigmaPsi n p ∈ sigmaTorus n ↔ p ∈ sigmaTorus n := by
  change ‖sigmaTheta p.fst p.snd‖ = 1 ↔ ‖p.snd‖ = 1
  rw [norm_sigmaTheta p.norm_fst]

variable (n) in
/-- The restriction of `ψ` to the torus `S^{n-1} × S^{n-1}`. -/
def sigmaPsiTorus : SigmaTorus n ≃ₜ SigmaTorus n where
  toFun a := SigmaTorus.ofMem (sigmaPsi n a.val) ((sigmaPsi_mem_sigmaTorus_iff _).2 a.val_mem)
  invFun a := SigmaTorus.ofMem (sigmaPsi n a.val) ((sigmaPsi_mem_sigmaTorus_iff _).2 a.val_mem)
  left_inv a := SigmaTorus.val_injective ((sigmaPsi n).left_inv a.val)
  right_inv a := SigmaTorus.val_injective ((sigmaPsi n).left_inv a.val)
  continuous_toFun := ((sigmaPsi n).continuous.comp SigmaTorus.continuous_val).subtype_mk
    (p := fun q => q ∈ sigmaTorus n) _
  continuous_invFun := ((sigmaPsi n).continuous.comp SigmaTorus.continuous_val).subtype_mk
    (p := fun q => q ∈ sigmaTorus n) _

@[simp] theorem sigmaPsiTorus_val (a : SigmaTorus n) :
    (sigmaPsiTorus n a).val = sigmaPsi n a.val :=
  rfl

theorem sigmaPsiTorus_inv : (sigmaPsiTorus n)⁻¹ = sigmaPsiTorus n :=
  rfl

/-- **`ψ φ ψ = φ⁻¹`** on `S^{n-1} × S^{n-1}` (Bredon, p. 265: `φ = Tψ`, `T² = ψ² = 1`). -/
theorem sigmaPsiTorus_conj_sigmaPhi :
    MulAut.conj (sigmaPsiTorus n) (sigmaPhi n) = (sigmaPhi n)⁻¹ := by
  ext1 a
  rw [MulAut.conj_apply, sigmaPsiTorus_inv]
  refine SigmaTorus.ext ?_ ?_
  · change sigmaTheta a.fst (sigmaTheta a.fst a.snd) = a.snd
    exact sigmaTheta_sigmaTheta a.norm_fst _
  · change sigmaTheta (sigmaTheta a.fst (sigmaTheta a.fst a.snd)) a.fst = sigmaTheta a.snd a.fst
    rw [sigmaTheta_sigmaTheta a.norm_fst]

/-- **`ψ φ^j ψ = φ^{-j}`.** -/
theorem sigmaPsiTorus_conj_sigmaPhi_zpow (j : ℤ) :
    MulAut.conj (sigmaPsiTorus n) (sigmaPhi n ^ j) = sigmaPhi n ^ (-j) := by
  rw [map_zpow, sigmaPsiTorus_conj_sigmaPhi, _root_.inv_zpow']

/-- **`ψ φ^{-k} = φ^k ψ`** (Bredon, p. 265). -/
theorem sigmaPsiTorus_mul_sigmaPhi_zpow (k : ℤ) :
    sigmaPsiTorus n * sigmaPhi n ^ (-k) = sigmaPhi n ^ k * sigmaPsiTorus n := by
  have h := sigmaPsiTorus_conj_sigmaPhi_zpow (n := n) (-k)
  rw [MulAut.conj_apply, neg_neg, sigmaPsiTorus_inv] at h
  have hψ : sigmaPsiTorus n * sigmaPsiTorus n = 1 := by
    nth_rewrite 2 [← sigmaPsiTorus_inv]
    exact mul_inv_cancel _
  rw [← h, mul_assoc _ _ (sigmaPsiTorus n), hψ, mul_one]

namespace SigmaSpace

/-- **`ψ` on both copies: an equivalence `Σ_{-k}^{2n-1} ≅ Σ_k^{2n-1}` over `D²`** (Bredon,
p. 265). -/
def psiEquiv (k : ℤ) :
    EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n (-k)) (SigmaSpace n k) where
  toHomeomorph := AdjunctionSpace.mapHomeomorph (sigmaPsi n) (sigmaPsi n)
    sigmaPsi_mem_sigmaTorus_iff fun a => by
      change sigmaPsi n ((sigmaPhi n ^ (-k)) (SigmaTorus.ofMem a.1 a.2)).val =
        ((sigmaPhi n ^ k) (sigmaPsiTorus n (SigmaTorus.ofMem a.1 a.2))).val
      rw [← sigmaPsiTorus_val, ← Homeomorph.mul_apply, sigmaPsiTorus_mul_sigmaPhi_zpow,
        Homeomorph.mul_apply]
  map_smul' A z := by
    rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact congrArg (inl : SigmaPiece n → SigmaSpace n k) (sigmaPsi_smul A p)
    · exact congrArg (inr : SigmaPiece n → SigmaSpace n k) (sigmaPsi_smul A p)

@[simp] theorem psiEquiv_inl (k : ℤ) (p : SigmaPiece n) :
    psiEquiv k (inl p) = inl (sigmaPsi n p) :=
  rfl

@[simp] theorem psiEquiv_inr (k : ℤ) (p : SigmaPiece n) :
    psiEquiv k (inr p) = inr (sigmaPsi n p) :=
  rfl

theorem diskCoord_psiEquiv (k : ℤ) (z : SigmaSpace n (-k)) :
    diskCoord n k (psiEquiv k z) = diskCoord n (-k) z := by
  rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [psiEquiv_inl, diskCoord_inl, diskCoord_inl, halfDiskCoord_sigmaPsi]
  · rw [psiEquiv_inr, diskCoord_inr, diskCoord_inr, halfDiskCoord_sigmaPsi]

end SigmaSpace

/-- **`Σ_{-k}^{2n-1}` and `Σ_k^{2n-1}` are equivalent over `D²`** (Bredon, second remark after
Example V.7.4, p. 265). -/
theorem sigmaSpaceOver_neg_equivalent (hn : 2 ≤ n) (k : ℤ) :
    (sigmaSpaceOver hn (-k)).Equivalent (sigmaSpaceOver hn k) :=
  ⟨SigmaSpace.psiEquiv k, fun z => Subtype.ext (SigmaSpace.diskCoord_psiEquiv k z)⟩

end TopComb
