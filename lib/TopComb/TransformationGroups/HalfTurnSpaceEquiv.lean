module

public import TopComb.TransformationGroups.HalfTurnSpace

/-!
# Equivalences between the spaces `W(φ)` over `D²`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.4
(pp. 263–264). Let `n ≥ 2` and let `W(φ) = S^{n-1} × Dⁿ ∪_φ S^{n-1} × Dⁿ` be the `O(n)`-space over
`D²` attached along a self-equivalence `φ` of `S^{n-1} × S^{n-1}` over its orbit space
(`TopComb.HalfTurnSpace`).

* `TopComb.pieceGroup n`: the self-equivalences of `S^{n-1} × Dⁿ` over its orbit space `D²₊`
  (equivariant self-homeomorphisms preserving the cross-section coordinate). They preserve the
  torus, and restriction is a homomorphism `TopComb.pieceGroup.restrict` to
  `TopComb.halfTurnGroup n`.
* `TopComb.halfTurnSpaceOver_equivalent_of_pieces`: self-equivalences `α`, `β` of the two copies
  of `S^{n-1} × Dⁿ` with `β φ = ψ α` on the torus give an equivalence `W(φ) ≅ W(ψ)` over `D²`.
  In particular `W(β φ α) ≅ W(φ)` over `D²` when `α` and `β` are restrictions of self-equivalences
  of `S^{n-1} × Dⁿ` (Bredon, p. 263; `TopComb.halfTurnSpaceOver_equivalent_mul`).
* `TopComb.halfTurnSpaceOver_equivalent_of_joined`: **isotopy invariance**. If `φ` and `ψ` lie in
  one path component of `TopComb.halfTurnGroup n` (with the compact-open topology), then `W(φ)`
  and `W(ψ)` are equivalent over `D²`. An isotopy `ρ_t` from the identity to `ψ φ⁻¹` extends to a
  self-equivalence of `S^{n-1} × Dⁿ` over `D²₊`: `(x, y) ↦ |y| ρ_{2|y|-1}(x, y/|y|)` for
  `|y| ≥ 1/2` (scaling the second coordinate), the identity for `|y| ≤ 1/2`
  (`TopComb.isotopyExtension`).
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix unitInterval

open scoped RealInnerProductSpace

namespace TopComb

open scoped CompactOpenHomeomorph

variable {n : ℕ}

/-! ### Self-equivalences of `S^{n-1} × Dⁿ` over `D²₊` -/

variable (n) in
/-- **The self-equivalences of `S^{n-1} × Dⁿ` over its orbit space `D²₊`**: the
`O(n)`-equivariant self-homeomorphisms preserving the cross-section coordinate. -/
def pieceGroup : Subgroup (SigmaPiece n ≃ₜ SigmaPiece n) :=
  equivariantHomeomorphOver (orthogonalGroup (Fin n) ℝ) (SigmaPiece.halfDiskCoord (n := n))

theorem mem_pieceGroup {β : SigmaPiece n ≃ₜ SigmaPiece n} :
    β ∈ pieceGroup n ↔ (∀ (A : orthogonalGroup (Fin n) ℝ) p, β (A • p) = A • β p) ∧
      ∀ p, (β p).halfDiskCoord = p.halfDiskCoord :=
  mem_equivariantHomeomorphOver

namespace pieceGroup

variable (β : pieceGroup n)

theorem map_smul (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    (β : SigmaPiece n ≃ₜ SigmaPiece n) (A • p) = A • (β : SigmaPiece n ≃ₜ SigmaPiece n) p :=
  (mem_pieceGroup.1 β.2).1 A p

theorem halfDiskCoord_apply (p : SigmaPiece n) :
    ((β : SigmaPiece n ≃ₜ SigmaPiece n) p).halfDiskCoord = p.halfDiskCoord :=
  (mem_pieceGroup.1 β.2).2 p

theorem norm_snd_apply (p : SigmaPiece n) :
    ‖((β : SigmaPiece n ≃ₜ SigmaPiece n) p).snd‖ = ‖p.snd‖ := by
  rw [← SigmaPiece.norm_halfDiskCoord, halfDiskCoord_apply, SigmaPiece.norm_halfDiskCoord]

theorem mem_sigmaTorus_apply_iff (p : SigmaPiece n) :
    (β : SigmaPiece n ≃ₜ SigmaPiece n) p ∈ sigmaTorus n ↔ p ∈ sigmaTorus n := by
  change ‖_‖ = 1 ↔ ‖_‖ = 1
  rw [norm_snd_apply]

theorem mem_sigmaTorus_symm_apply (a : SigmaTorus n) :
    (β : SigmaPiece n ≃ₜ SigmaPiece n).symm a.val ∈ sigmaTorus n := by
  rw [← mem_sigmaTorus_apply_iff β, Homeomorph.apply_symm_apply]
  exact a.val_mem

/-- The restriction of a self-equivalence of `S^{n-1} × Dⁿ` to the torus. -/
def torusHomeomorph : SigmaTorus n ≃ₜ SigmaTorus n where
  toFun a := SigmaTorus.ofMem ((β : SigmaPiece n ≃ₜ SigmaPiece n) a.val)
    ((mem_sigmaTorus_apply_iff β _).2 a.val_mem)
  invFun a := SigmaTorus.ofMem ((β : SigmaPiece n ≃ₜ SigmaPiece n).symm a.val)
    (mem_sigmaTorus_symm_apply β a)
  left_inv a := SigmaTorus.val_injective
    ((β : SigmaPiece n ≃ₜ SigmaPiece n).symm_apply_apply a.val)
  right_inv a := SigmaTorus.val_injective
    ((β : SigmaPiece n ≃ₜ SigmaPiece n).apply_symm_apply a.val)
  continuous_toFun := ((β : SigmaPiece n ≃ₜ SigmaPiece n).continuous.comp
    SigmaTorus.continuous_val).subtype_mk (p := fun q => q ∈ sigmaTorus n) _
  continuous_invFun := ((β : SigmaPiece n ≃ₜ SigmaPiece n).symm.continuous.comp
    SigmaTorus.continuous_val).subtype_mk (p := fun q => q ∈ sigmaTorus n) _

@[simp] theorem torusHomeomorph_val (a : SigmaTorus n) :
    (torusHomeomorph β a).val = (β : SigmaPiece n ≃ₜ SigmaPiece n) a.val :=
  rfl

theorem torusHomeomorph_mem : torusHomeomorph β ∈ halfTurnGroup n :=
  mem_halfTurnGroup.2 ⟨fun A a => SigmaTorus.val_injective (map_smul β A a.val), fun a => by
    change ((β : SigmaPiece n ≃ₜ SigmaPiece n) a.val).halfDiskCoord.re = a.val.halfDiskCoord.re
    rw [halfDiskCoord_apply]⟩

/-- **Restriction to the torus**, a homomorphism `Homeo_{D²₊}(S^{n-1} × Dⁿ) → Homeo_I(T)`. -/
def restrict : pieceGroup n →* halfTurnGroup n where
  toFun β := ⟨torusHomeomorph β, torusHomeomorph_mem β⟩
  map_one' := Subtype.ext (Homeomorph.ext fun _ => SigmaTorus.val_injective rfl)
  map_mul' _ _ := Subtype.ext (Homeomorph.ext fun _ => SigmaTorus.val_injective rfl)

@[simp] theorem restrict_apply_val (a : SigmaTorus n) :
    (((restrict β : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n) a).val =
      (β : SigmaPiece n ≃ₜ SigmaPiece n) a.val :=
  rfl

end pieceGroup

/-! ### Equivalences `W(φ) ≅ W(ψ)` from self-equivalences of the pieces -/

/-- The homeomorphism `W(φ) ≅ W(ψ)` given by `α` on the first copy and `β` on the second copy of
`S^{n-1} × Dⁿ`, when `β φ = ψ α` on the torus. -/
def halfTurnSpaceHomeomorph {φ ψ : halfTurnGroup n} (α β : pieceGroup n)
    (h : ∀ a : SigmaTorus n, (β : SigmaPiece n ≃ₜ SigmaPiece n)
      ((φ : SigmaTorus n ≃ₜ SigmaTorus n) a).val =
        ((ψ : SigmaTorus n ≃ₜ SigmaTorus n) (pieceGroup.torusHomeomorph α a)).val) :
    HalfTurnSpace φ ≃ₜ HalfTurnSpace ψ :=
  AdjunctionSpace.mapHomeomorph (α : SigmaPiece n ≃ₜ SigmaPiece n) β
    (fun x => pieceGroup.mem_sigmaTorus_apply_iff α x) fun a => h (SigmaTorus.ofMem a.1 a.2)

theorem halfTurnSpaceHomeomorph_inl {φ ψ : halfTurnGroup n} (α β : pieceGroup n)
    (h : ∀ a : SigmaTorus n, (β : SigmaPiece n ≃ₜ SigmaPiece n)
      ((φ : SigmaTorus n ≃ₜ SigmaTorus n) a).val =
        ((ψ : SigmaTorus n ≃ₜ SigmaTorus n) (pieceGroup.torusHomeomorph α a)).val)
    (p : SigmaPiece n) :
    halfTurnSpaceHomeomorph α β h (HalfTurnSpace.inl p) =
      HalfTurnSpace.inl ((α : SigmaPiece n ≃ₜ SigmaPiece n) p) :=
  rfl

theorem halfTurnSpaceHomeomorph_inr {φ ψ : halfTurnGroup n} (α β : pieceGroup n)
    (h : ∀ a : SigmaTorus n, (β : SigmaPiece n ≃ₜ SigmaPiece n)
      ((φ : SigmaTorus n ≃ₜ SigmaTorus n) a).val =
        ((ψ : SigmaTorus n ≃ₜ SigmaTorus n) (pieceGroup.torusHomeomorph α a)).val)
    (p : SigmaPiece n) :
    halfTurnSpaceHomeomorph α β h (HalfTurnSpace.inr p) =
      HalfTurnSpace.inr ((β : SigmaPiece n ≃ₜ SigmaPiece n) p) :=
  rfl

/-- **Self-equivalences of the pieces give equivalences over `D²`**: if `α`, `β` are
self-equivalences of `S^{n-1} × Dⁿ` over `D²₊` with `β φ = ψ α` on the torus, then `W(φ)` and
`W(ψ)` are equivalent over `D²`, by `α` on the first copy and `β` on the second. -/
theorem halfTurnSpaceOver_equivalent_of_pieces (hn : 2 ≤ n) {φ ψ : halfTurnGroup n}
    (α β : pieceGroup n)
    (h : ∀ a : SigmaTorus n, (β : SigmaPiece n ≃ₜ SigmaPiece n)
      ((φ : SigmaTorus n ≃ₜ SigmaTorus n) a).val =
        ((ψ : SigmaTorus n ≃ₜ SigmaTorus n) (pieceGroup.torusHomeomorph α a)).val) :
    (halfTurnSpaceOver hn φ).Equivalent (halfTurnSpaceOver hn ψ) := by
  refine ⟨⟨halfTurnSpaceHomeomorph α β h, fun A z => ?_⟩, fun z => ?_⟩
  · rcases HalfTurnSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · change halfTurnSpaceHomeomorph α β h (HalfTurnSpace.inl (A • p)) = _
      rw [halfTurnSpaceHomeomorph_inl, halfTurnSpaceHomeomorph_inl, pieceGroup.map_smul]
      rfl
    · change halfTurnSpaceHomeomorph α β h (HalfTurnSpace.inr (A • p)) = _
      rw [halfTurnSpaceHomeomorph_inr, halfTurnSpaceHomeomorph_inr, pieceGroup.map_smul]
      rfl
  · rcases HalfTurnSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [halfTurnSpaceOver_proj, halfTurnSpaceOver_proj]
      refine Subtype.ext ?_
      change HalfTurnSpace.diskCoord ψ (halfTurnSpaceHomeomorph α β h (HalfTurnSpace.inl p)) =
        HalfTurnSpace.diskCoord φ (HalfTurnSpace.inl p)
      rw [halfTurnSpaceHomeomorph_inl, HalfTurnSpace.diskCoord_inl, HalfTurnSpace.diskCoord_inl,
        pieceGroup.halfDiskCoord_apply]
    · rw [halfTurnSpaceOver_proj, halfTurnSpaceOver_proj]
      refine Subtype.ext ?_
      change HalfTurnSpace.diskCoord ψ (halfTurnSpaceHomeomorph α β h (HalfTurnSpace.inr p)) =
        HalfTurnSpace.diskCoord φ (HalfTurnSpace.inr p)
      rw [halfTurnSpaceHomeomorph_inr, HalfTurnSpace.diskCoord_inr, HalfTurnSpace.diskCoord_inr,
        pieceGroup.halfDiskCoord_apply]

/-- **Two-sided composition** (Bredon, p. 263): composing `φ` on either side with
self-equivalences of the torus that extend to `S^{n-1} × Dⁿ` over `D²₊` alters `W(φ)` only by an
equivalence over `D²`. -/
theorem halfTurnSpaceOver_equivalent_mul (hn : 2 ≤ n) (φ : halfTurnGroup n)
    (α β : pieceGroup n) :
    (halfTurnSpaceOver hn φ).Equivalent
      (halfTurnSpaceOver hn (pieceGroup.restrict β * φ * pieceGroup.restrict α)) := by
  refine halfTurnSpaceOver_equivalent_of_pieces hn α⁻¹ β fun a => ?_
  have hα : ∀ b, ((pieceGroup.restrict α : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n)
      (((pieceGroup.restrict α⁻¹ : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n) b) = b :=
    fun b => by
      rw [← Homeomorph.mul_apply, ← Subgroup.coe_mul, ← map_mul, mul_inv_cancel, map_one]
      rfl
  change _ = ((β : SigmaPiece n ≃ₜ SigmaPiece n) ((φ : SigmaTorus n ≃ₜ SigmaTorus n)
    (((pieceGroup.restrict α : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n)
      (((pieceGroup.restrict α⁻¹ : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n) a))).val)
  rw [hα]

/-! ### Extending an isotopy of the torus over `S^{n-1} × Dⁿ` -/

section Extension

/-- The point `(x, y/|y|)` of the torus (`(x, x)` if `y = 0`). -/
def SigmaPiece.normalize (p : SigmaPiece n) : SigmaTorus n :=
  SigmaTorus.mk p.fst (if p.snd = 0 then p.fst else ‖p.snd‖⁻¹ • p.snd) p.norm_fst (by
    split_ifs with h
    · exact p.norm_fst
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])

theorem SigmaPiece.normalize_fst (p : SigmaPiece n) : p.normalize.fst = p.fst :=
  rfl

theorem SigmaPiece.normalize_snd (p : SigmaPiece n) :
    p.normalize.snd = if p.snd = 0 then p.fst else ‖p.snd‖⁻¹ • p.snd :=
  rfl

theorem SigmaPiece.normalize_snd_of_ne {p : SigmaPiece n} (h : p.snd ≠ 0) :
    p.normalize.snd = ‖p.snd‖⁻¹ • p.snd := by
  change (if p.snd = 0 then p.fst else ‖p.snd‖⁻¹ • p.snd) = _
  rw [ite_eq_right h]

theorem SigmaPiece.normalize_smul (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    (A • p).normalize = A • p.normalize := by
  refine SigmaTorus.ext
    (by rw [SigmaPiece.normalize_fst, SigmaPiece.smul_fst, SigmaTorus.smul_fst,
      SigmaPiece.normalize_fst]) ?_
  rw [SigmaPiece.normalize_snd, SigmaTorus.smul_snd, SigmaPiece.normalize_snd,
    SigmaPiece.smul_fst, SigmaPiece.smul_snd]
  have h0 : A • p.snd = 0 ↔ p.snd = 0 := by
    rw [← norm_eq_zero, norm_orthogonalGroup_smul, norm_eq_zero]
  by_cases h : p.snd = 0
  · rw [ite_eq_left (h0.2 h), ite_eq_left h]
  · rw [ite_eq_right (mt h0.1 h), ite_eq_right h, norm_orthogonalGroup_smul, smul_comm]

theorem SigmaPiece.continuousOn_normalize :
    ContinuousOn (SigmaPiece.normalize (n := n)) {p | p.snd ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hv : Continuous fun z : {p : SigmaPiece n | p.snd ≠ 0} => ‖z.1.snd‖⁻¹ • z.1.snd :=
    ((continuous_norm.comp (SigmaPiece.continuous_snd.comp continuous_subtype_val)).inv₀
      fun z => norm_ne_zero_iff.2 z.2).smul (SigmaPiece.continuous_snd.comp continuous_subtype_val)
  have := SigmaTorus.continuous_mk (SigmaPiece.continuous_fst.comp continuous_subtype_val) hv
    (fun z => z.1.norm_fst) fun z => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)]
  refine this.congr fun z => SigmaTorus.ext ?_ ?_
  · rw [SigmaTorus.mk_fst, domRestrict_apply, SigmaPiece.normalize_fst]
    rfl
  · rw [SigmaTorus.mk_snd, domRestrict_apply, SigmaPiece.normalize_snd_of_ne z.2]

/-- The point `(x', |y| y')` for `(x', y')` on the torus and `(x, y) ∈ S^{n-1} × Dⁿ`. -/
def SigmaPiece.rescale (p : SigmaPiece n) (b : SigmaTorus n) : SigmaPiece n :=
  SigmaPiece.mk b.fst (‖p.snd‖ • b.snd) b.norm_fst (by
    rw [norm_smul, norm_norm, b.norm_snd, mul_one]
    exact p.norm_snd_le)

theorem SigmaPiece.rescale_fst (p : SigmaPiece n) (b : SigmaTorus n) :
    (p.rescale b).fst = b.fst :=
  rfl

theorem SigmaPiece.rescale_snd (p : SigmaPiece n) (b : SigmaTorus n) :
    (p.rescale b).snd = ‖p.snd‖ • b.snd :=
  rfl

theorem continuous_sigmaPiece_rescale :
    Continuous fun q : SigmaPiece n × SigmaTorus n => q.1.rescale q.2 :=
  SigmaPiece.continuous_mk (SigmaTorus.continuous_fst.comp continuous_snd)
    ((continuous_norm.comp (SigmaPiece.continuous_snd.comp continuous_fst)).smul
      (SigmaTorus.continuous_snd.comp continuous_snd)) _ _

theorem SigmaPiece.rescale_normalize (p : SigmaPiece n) : p.rescale p.normalize = p := by
  refine SigmaPiece.ext rfl ?_
  change ‖p.snd‖ • p.normalize.snd = p.snd
  by_cases h : p.snd = 0
  · rw [h, norm_zero, zero_smul]
  · rw [SigmaPiece.normalize_snd_of_ne h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h),
      one_smul]

theorem SigmaPiece.norm_rescale_snd (p : SigmaPiece n) (b : SigmaTorus n) :
    ‖(p.rescale b).snd‖ = ‖p.snd‖ := by
  change ‖‖p.snd‖ • b.snd‖ = _
  rw [norm_smul, norm_norm, b.norm_snd, mul_one]

theorem SigmaPiece.normalize_rescale {p : SigmaPiece n} (h : p.snd ≠ 0) (b : SigmaTorus n) :
    (p.rescale b).normalize = b := by
  have h' : (p.rescale b).snd ≠ 0 := by
    rw [← norm_ne_zero_iff, SigmaPiece.norm_rescale_snd]
    exact norm_ne_zero_iff.2 h
  refine SigmaTorus.ext rfl ?_
  rw [SigmaPiece.normalize_snd_of_ne h', SigmaPiece.norm_rescale_snd]
  change ‖p.snd‖⁻¹ • ‖p.snd‖ • b.snd = b.snd
  rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

theorem SigmaPiece.rescale_smul (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n)
    (b : SigmaTorus n) : (A • p).rescale (A • b) = A • p.rescale b := by
  refine SigmaPiece.ext
    (by rw [SigmaPiece.rescale_fst, SigmaPiece.smul_fst, SigmaTorus.smul_fst,
      SigmaPiece.rescale_fst]) ?_
  rw [SigmaPiece.rescale_snd, SigmaPiece.smul_snd, SigmaPiece.smul_snd, SigmaTorus.smul_snd,
    SigmaPiece.rescale_snd, norm_orthogonalGroup_smul, smul_comm]

/-- The cross-section coordinate of `(x, y)` depends only on `x · y` and `|y|`. -/
theorem SigmaPiece.halfDiskCoord_eq_of {p q : SigmaPiece n} (hi : ⟪p.fst, p.snd⟫ = ⟪q.fst, q.snd⟫)
    (hn : ‖p.snd‖ = ‖q.snd‖) : p.halfDiskCoord = q.halfDiskCoord := by
  unfold SigmaPiece.halfDiskCoord
  rw [hi, hn]

theorem SigmaPiece.inner_rescale (p : SigmaPiece n) (b : SigmaTorus n) :
    ⟪(p.rescale b).fst, (p.rescale b).snd⟫ = ‖p.snd‖ * b.inner := by
  change ⟪b.fst, ‖p.snd‖ • b.snd⟫ = _
  rw [real_inner_smul_right]
  rfl

theorem SigmaPiece.inner_eq_norm_mul_normalize (p : SigmaPiece n) :
    ⟪p.fst, p.snd⟫ = ‖p.snd‖ * p.normalize.inner := by
  have := SigmaPiece.inner_rescale p p.normalize
  rwa [SigmaPiece.rescale_normalize] at this

/-- The parameter `2r - 1` clamped to `[0, 1]`. -/
def isotopyParam (r : ℝ) : I := Set.projIcc 0 1 zero_le_one (2 * r - 1)

theorem continuous_isotopyParam : Continuous isotopyParam :=
  continuous_projIcc.comp ((continuous_const.mul continuous_id).sub continuous_const)

theorem isotopyParam_of_le {r : ℝ} (h : r ≤ 1 / 2) : isotopyParam r = 0 :=
  Set.projIcc_of_le_left _ (by linarith)

theorem isotopyParam_one : isotopyParam 1 = 1 :=
  Set.projIcc_of_right_le _ (by norm_num)

variable (F : C(I × SigmaTorus n, SigmaTorus n))

/-- **The extension of an isotopy** `ρ_t` of the torus over `S^{n-1} × Dⁿ`:
`(x, y) ↦ |y| ρ_{2|y| - 1}(x, y/|y|)` for `|y| ≥ 1/2`; for `|y| ≤ 1/2` it is the identity when
`ρ_0` is. -/
def isotopyExtendFun (p : SigmaPiece n) : SigmaPiece n :=
  p.rescale (F (isotopyParam ‖p.snd‖, p.normalize))

variable {F}

theorem isotopyExtendFun_of_le (hF : ∀ a, F (0, a) = a) {p : SigmaPiece n} (h : ‖p.snd‖ ≤ 1 / 2) :
    isotopyExtendFun F p = p := by
  rw [isotopyExtendFun, isotopyParam_of_le h, hF, SigmaPiece.rescale_normalize]

theorem continuous_isotopyExtendFun (hF : ∀ a, F (0, a) = a) :
    Continuous (isotopyExtendFun F) := by
  have hcover : {p : SigmaPiece n | ‖p.snd‖ ≤ 1 / 2} ∪ {p | 1 / 2 ≤ ‖p.snd‖} = univ := by
    ext p
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  have hn : Continuous fun p : SigmaPiece n => ‖p.snd‖ :=
    continuous_norm.comp SigmaPiece.continuous_snd
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hn continuous_const)
    (isClosed_le continuous_const hn)
  · exact continuousOn_id.congr fun p hp => isotopyExtendFun_of_le hF hp
  · have hsub : {p : SigmaPiece n | 1 / 2 ≤ ‖p.snd‖} ⊆ {p | p.snd ≠ 0} := fun p hp h => by
      simp only [mem_ofPred_eq, h, norm_zero] at hp
      linarith
    refine continuous_sigmaPiece_rescale.comp_continuousOn (continuousOn_id.prodMk ?_)
    exact F.continuous.comp_continuousOn ((continuous_isotopyParam.comp hn).continuousOn.prodMk
      (SigmaPiece.continuousOn_normalize.mono hsub))

theorem isotopyExtendFun_smul
    (hFs : ∀ t (A : orthogonalGroup (Fin n) ℝ) a, F (t, A • a) = A • F (t, a))
    (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    isotopyExtendFun F (A • p) = A • isotopyExtendFun F p := by
  have hA : ‖(A • p).snd‖ = ‖p.snd‖ := norm_orthogonalGroup_smul A p.snd
  rw [isotopyExtendFun, isotopyExtendFun, hA, SigmaPiece.normalize_smul, hFs,
    ← SigmaPiece.rescale_smul]

theorem halfDiskCoord_isotopyExtendFun
    (hFi : ∀ t a, (F (t, a)).inner = a.inner) (p : SigmaPiece n) :
    (isotopyExtendFun F p).halfDiskCoord = p.halfDiskCoord := by
  refine SigmaPiece.halfDiskCoord_eq_of ?_ (SigmaPiece.norm_rescale_snd _ _)
  rw [isotopyExtendFun, SigmaPiece.inner_rescale, hFi, SigmaPiece.inner_eq_norm_mul_normalize]

theorem isotopyExtendFun_comp {G : C(I × SigmaTorus n, SigmaTorus n)}
    (hF : ∀ a, F (0, a) = a) (hG : ∀ a, G (0, a) = a) (hGF : ∀ t a, G (t, F (t, a)) = a)
    (p : SigmaPiece n) : isotopyExtendFun G (isotopyExtendFun F p) = p := by
  by_cases h : p.snd = 0
  · have hp : ‖p.snd‖ ≤ 1 / 2 := by rw [h, norm_zero]; norm_num
    rw [isotopyExtendFun_of_le hF hp, isotopyExtendFun_of_le hG hp]
  · rw [isotopyExtendFun, isotopyExtendFun, SigmaPiece.norm_rescale_snd,
      SigmaPiece.normalize_rescale h, hGF]
    refine SigmaPiece.ext rfl ?_
    change ‖(p.rescale _).snd‖ • p.normalize.snd = p.snd
    rw [SigmaPiece.norm_rescale_snd]
    exact congrArg SigmaPiece.snd (SigmaPiece.rescale_normalize p)

theorem isotopyExtendFun_torus (a : SigmaTorus n) :
    isotopyExtendFun F a.val = (F (1, a)).val := by
  have h1 : ‖a.val.snd‖ = 1 := a.norm_snd
  have hne : a.val.snd ≠ 0 := by
    rw [← norm_ne_zero_iff, h1]
    exact one_ne_zero
  have hn : a.val.normalize = a := by
    refine SigmaTorus.ext rfl ?_
    rw [SigmaPiece.normalize_snd_of_ne hne, h1, inv_one, one_smul]
    rfl
  rw [isotopyExtendFun, h1, isotopyParam_one, hn]
  refine SigmaPiece.ext rfl ?_
  change ‖a.val.snd‖ • (F (1, a)).snd = (F (1, a)).snd
  rw [h1, one_smul]

/-- **The extension of an isotopy as a self-equivalence of `S^{n-1} × Dⁿ` over `D²₊`.** For
families `F`, `G` of mutually inverse self-equivalences of the torus over `I` with `F₀ = G₀ = id`,
the map `(x, y) ↦ |y| F_{2|y|-1}(x, y/|y|)` (the identity for `|y| ≤ 1/2`). -/
def isotopyExtension (G : C(I × SigmaTorus n, SigmaTorus n)) (hF : ∀ a, F (0, a) = a)
    (hG : ∀ a, G (0, a) = a) (hGF : ∀ t a, G (t, F (t, a)) = a)
    (hFG : ∀ t a, F (t, G (t, a)) = a) : SigmaPiece n ≃ₜ SigmaPiece n where
  toFun := isotopyExtendFun F
  invFun := isotopyExtendFun G
  left_inv := isotopyExtendFun_comp hF hG hGF
  right_inv := isotopyExtendFun_comp hG hF hFG
  continuous_toFun := continuous_isotopyExtendFun hF
  continuous_invFun := continuous_isotopyExtendFun hG

end Extension

/-! ### Isotopy invariance -/

section Isotopy

theorem continuous_halfTurnGroup_eval :
    Continuous fun q : halfTurnGroup n × SigmaTorus n =>
      (q.1 : SigmaTorus n ≃ₜ SigmaTorus n) q.2 :=
  ContinuousEval.continuous_eval.comp
    (((continuous_homeomorph_toContinuousMap.comp continuous_subtype_val).comp
      continuous_fst).prodMk continuous_snd)

theorem continuous_halfTurnGroup_inv :
    Continuous fun φ : halfTurnGroup n => φ⁻¹ :=
  (continuous_homeomorph_inv.comp continuous_subtype_val).subtype_mk _

theorem continuous_halfTurnGroup_mul_right (ψ : halfTurnGroup n) :
    Continuous fun φ : halfTurnGroup n => φ * ψ :=
  (continuous_homeomorph_mul.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _

/-- **An isotopy of the torus extends over `S^{n-1} × Dⁿ`**: every self-equivalence of
`S^{n-1} × S^{n-1}` over `I` in the path component of the identity is the restriction of a
self-equivalence of `S^{n-1} × Dⁿ` over `D²₊`. -/
theorem exists_restrict_eq_of_joined {χ : halfTurnGroup n} (h : Joined 1 χ) :
    ∃ β : pieceGroup n, pieceGroup.restrict β = χ := by
  obtain ⟨γ⟩ := h
  let F : C(I × SigmaTorus n, SigmaTorus n) :=
    ⟨fun q => ((γ q.1 : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n) q.2,
      continuous_halfTurnGroup_eval.comp ((γ.continuous.comp continuous_fst).prodMk
        continuous_snd)⟩
  let G : C(I × SigmaTorus n, SigmaTorus n) :=
    ⟨fun q => (((γ q.1)⁻¹ : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n) q.2,
      continuous_halfTurnGroup_eval.comp
        (((continuous_halfTurnGroup_inv.comp γ.continuous).comp continuous_fst).prodMk
          continuous_snd)⟩
  have hF : ∀ a, F (0, a) = a := fun a => by
    change ((γ 0 : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n) a = a
    rw [γ.source]
    rfl
  have hG : ∀ a, G (0, a) = a := fun a => by
    change (((γ 0)⁻¹ : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n) a = a
    rw [γ.source, inv_one]
    rfl
  have hGF : ∀ t a, G (t, F (t, a)) = a := fun t a =>
    ((γ t : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n).symm_apply_apply a
  have hFG : ∀ t a, F (t, G (t, a)) = a := fun t a =>
    ((γ t : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n).apply_symm_apply a
  have hFs : ∀ t (A : orthogonalGroup (Fin n) ℝ) a, F (t, A • a) = A • F (t, a) :=
    fun t A a => halfTurnGroup.map_smul (γ t) A a
  have hFi : ∀ t a, (F (t, a)).inner = a.inner := fun t a => halfTurnGroup.inner_apply (γ t) a
  let e := isotopyExtension G hF hG hGF hFG
  have he : e ∈ pieceGroup n :=
    mem_pieceGroup.2 ⟨isotopyExtendFun_smul hFs, halfDiskCoord_isotopyExtendFun hFi⟩
  refine ⟨⟨e, he⟩, Subtype.ext (Homeomorph.ext fun a => SigmaTorus.val_injective ?_)⟩
  rw [pieceGroup.restrict_apply_val]
  change isotopyExtendFun F a.val = _
  rw [isotopyExtendFun_torus]
  change (((γ 1 : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n) a).val = _
  rw [γ.target]

/-- **Isotopy invariance** (Bredon, p. 264): if `φ` and `ψ` lie in one path component of the
group of self-equivalences of `S^{n-1} × S^{n-1}` over `I` (with the compact-open topology), then
`W(φ)` and `W(ψ)` are equivalent over `D²`. -/
theorem halfTurnSpaceOver_equivalent_of_joined (hn : 2 ≤ n) {φ ψ : halfTurnGroup n}
    (h : Joined φ ψ) : (halfTurnSpaceOver hn φ).Equivalent (halfTurnSpaceOver hn ψ) := by
  have h1 : Joined (1 : halfTurnGroup n) (ψ * φ⁻¹) := by
    have := h.map (continuous_halfTurnGroup_mul_right φ⁻¹)
    rwa [mul_inv_cancel] at this
  obtain ⟨β, hβ⟩ := exists_restrict_eq_of_joined h1
  refine halfTurnSpaceOver_equivalent_of_pieces hn 1 β fun a => ?_
  rw [← pieceGroup.restrict_apply_val, hβ]
  change ((ψ : SigmaTorus n ≃ₜ SigmaTorus n)
    ((φ : SigmaTorus n ≃ₜ SigmaTorus n).symm ((φ : SigmaTorus n ≃ₜ SigmaTorus n) a))).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

end Isotopy

end TopComb
