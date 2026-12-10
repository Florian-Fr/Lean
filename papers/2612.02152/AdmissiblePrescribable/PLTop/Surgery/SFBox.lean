module

public import AdmissiblePrescribable.PLTop.Surgery.SFrames
public import AdmissiblePrescribable.PLTop.Surgery.ShearBox

@[expose] public section

/-!
# The `F`-box chart (C1♭)

Box coordinates `x = (t, m, z) ∈ ℝ × ℝ^k × ℝ^r` (`k + r + 1 = p`) are packed into `ℝ^p` by
`pack ε₁ x = ι t (ε₁ • catV m z)`. The `F`-box chart is

`fbox x = u_X + B Φ (pack ε₁ x)`, with `B = [Q₀ | e]` invertible and `Φ` a PL bijection with
bounded displacement (`Shear.exists_twist`).

It is a global PL bijection with an explicit inverse `fboxInv`, PL on bounded sets.
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

namespace SChart

/-- A map between finite-dimensional spaces that is additive and homogeneous is PL. -/
theorem isPL_of_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (a : ℝ) x, f (a • x) = a • f x) (S : Set E) :
    TauCeti.IsPiecewiseAffineOn f S := by
  let L : E →ₗ[ℝ] F := ⟨⟨f, hadd⟩, hsmul⟩
  exact TauCeti.isPiecewiseAffineOn_continuousAffineMap
    (LinearMap.toContinuousLinearMap L).toContinuousAffineMap S

variable {p n k r : ℕ} (hn : n + 1 = p) (hkr : k + r = n)

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin r → ℝ)

/-- Packing box coordinates. -/
def pack (ε₁ : ℝ) (x : X3) : Fin p → ℝ := Shear.ι hn x.1 (ε₁ • catV hkr x.2.1 x.2.2)

/-- Unpacking. -/
def unpack (ε₁ : ℝ) (w : Fin p → ℝ) : X3 :=
  (w (Shear.i₀ hn),
    fun j => ε₁⁻¹ * w ((blkEquiv hn).symm (Sum.inl ((blkEquiv hkr).symm (Sum.inl j)))),
    fun j => ε₁⁻¹ * w ((blkEquiv hn).symm (Sum.inl ((blkEquiv hkr).symm (Sum.inr j)))))

theorem unpack_pack {ε₁ : ℝ} (hε : ε₁ ≠ 0) (x : X3) : unpack hn hkr ε₁ (pack hn hkr ε₁ x) = x := by
  obtain ⟨t, m, z⟩ := x
  simp only [unpack, pack, Shear.ι_i₀, Shear.ι_inl, Pi.smul_apply, smul_eq_mul, catV,
    Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, inv_mul_cancel_left₀ hε]

theorem pack_unpack {ε₁ : ℝ} (hε : ε₁ ≠ 0) (w : Fin p → ℝ) : pack hn hkr ε₁ (unpack hn hkr ε₁ w) = w := by
  ext i
  obtain ⟨i, rfl⟩ := (blkEquiv hn).symm.surjective i
  rcases i with j | j
  · obtain ⟨j, rfl⟩ := (blkEquiv hkr).symm.surjective j
    rcases j with j | j <;>
    · simp only [pack, unpack, Shear.ι_inl, Pi.smul_apply, smul_eq_mul, catV,
        Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr,
        mul_inv_cancel_left₀ hε]
  · rw [Fin.fin_one_eq_zero j]
    simp only [pack, unpack]
    exact Shear.ι_i₀ hn _ _

theorem pack_injective {ε₁ : ℝ} (hε : ε₁ ≠ 0) : Function.Injective (pack hn hkr ε₁ (k := k)) :=
  fun x y h => by rw [← unpack_pack hn hkr hε x, h, unpack_pack hn hkr hε y]

theorem isPL_pack (ε₁ : ℝ) (S : Set X3) : TauCeti.IsPiecewiseAffineOn (pack hn hkr ε₁) S := by
  refine isPL_of_linear _ (fun x y => ?_) (fun a x => ?_) S
  · ext i
    obtain ⟨i, rfl⟩ := (blkEquiv hn).symm.surjective i
    rcases i with j | j
    · obtain ⟨j, rfl⟩ := (blkEquiv hkr).symm.surjective j
      rcases j with j | j <;>
      · simp [pack, Shear.ι_inl, catV, mul_add]
    · rw [Fin.fin_one_eq_zero j]
      simp only [pack, Pi.add_apply, Prod.fst_add]
      rw [show (blkEquiv hn).symm (Sum.inr 0) = Shear.i₀ hn from rfl, Shear.ι_i₀, Shear.ι_i₀,
        Shear.ι_i₀]
  · ext i
    obtain ⟨i, rfl⟩ := (blkEquiv hn).symm.surjective i
    rcases i with j | j
    · obtain ⟨j, rfl⟩ := (blkEquiv hkr).symm.surjective j
      rcases j with j | j <;>
      · simp [pack, Shear.ι_inl, catV]; ring
    · rw [Fin.fin_one_eq_zero j]
      simp only [pack, Pi.smul_apply, Prod.smul_fst, smul_eq_mul]
      rw [show (blkEquiv hn).symm (Sum.inr 0) = Shear.i₀ hn from rfl, Shear.ι_i₀, Shear.ι_i₀]

theorem isPL_unpack (ε₁ : ℝ) (S : Set (Fin p → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (unpack hn hkr ε₁ (k := k)) S :=
  isPL_of_linear _ (fun x y => by ext <;> simp [unpack, mul_add])
    (fun a x => by ext <;> simp [unpack] <;> ring) S

/-- **The `F`-box chart.** -/
def fbox (uX : Fin p → ℝ) (B : Matrix (Fin p) (Fin p) ℝ) (Φ : (Fin p → ℝ) → Fin p → ℝ) (ε₁ : ℝ)
    (x : X3) : Fin p → ℝ :=
  uX + B *ᵥ Φ (pack hn hkr ε₁ x)

/-- Its inverse. -/
def fboxInv (uX : Fin p → ℝ) (B : Matrix (Fin p) (Fin p) ℝ) (Φ' : (Fin p → ℝ) → Fin p → ℝ)
    (ε₁ : ℝ) (u : Fin p → ℝ) : X3 :=
  unpack hn hkr ε₁ (Φ' (B⁻¹ *ᵥ (u - uX)))

variable {hn hkr}

theorem fbox_fboxInv {uX : Fin p → ℝ} {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.det ≠ 0)
    {Φ Φ' : (Fin p → ℝ) → Fin p → ℝ} (hΦ : ∀ w, Φ (Φ' w) = w) {ε₁ : ℝ} (hε : ε₁ ≠ 0)
    (u : Fin p → ℝ) : fbox hn hkr uX B Φ ε₁ (fboxInv hn hkr uX B Φ' ε₁ u) = u := by
  rw [fbox, fboxInv, pack_unpack hn hkr hε, hΦ, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB), one_mulVec, add_sub_cancel]

theorem fboxInv_fbox {uX : Fin p → ℝ} {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.det ≠ 0)
    {Φ Φ' : (Fin p → ℝ) → Fin p → ℝ} (hΦ' : ∀ w, Φ' (Φ w) = w) {ε₁ : ℝ} (hε : ε₁ ≠ 0)
    (x : X3) : fboxInv hn hkr uX B Φ' ε₁ (fbox hn hkr uX B Φ ε₁ x) = x := by
  rw [fbox, fboxInv, add_sub_cancel_left, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB), one_mulVec, hΦ', unpack_pack hn hkr hε]

theorem isPL_fbox (uX : Fin p → ℝ) (B : Matrix (Fin p) (Fin p) ℝ) {Φ : (Fin p → ℝ) → Fin p → ℝ}
    (hΦ : TauCeti.IsPiecewiseAffineOn Φ univ) (ε₁ : ℝ) :
    TauCeti.IsPiecewiseAffineOn (fbox hn hkr uX B Φ ε₁) univ := by
  have h1 : TauCeti.IsPiecewiseAffineOn (fun x : X3 => Φ (pack hn hkr ε₁ x)) univ :=
    hΦ.comp (isPL_pack hn hkr ε₁ univ) (mapsTo_univ _ _)
  exact (TauCeti.isPiecewiseAffineOn_vconst uX _).vadd
    (h1.clm_comp (LinearMap.toContinuousLinearMap (mulVecLin B)))

theorem isPL_fboxInv (uX : Fin p → ℝ) (B : Matrix (Fin p) (Fin p) ℝ)
    {Φ' : (Fin p → ℝ) → Fin p → ℝ} {S : Set (Fin p → ℝ)} (hS : Bornology.IsBounded S)
    (hΦ' : ∀ T : Set (Fin p → ℝ), Bornology.IsBounded T → TauCeti.IsPiecewiseAffineOn Φ' T)
    (ε₁ : ℝ) : TauCeti.IsPiecewiseAffineOn (fboxInv hn hkr uX B Φ' ε₁ (k := k)) S := by
  set A : (Fin p → ℝ) → Fin p → ℝ := fun u => B⁻¹ *ᵥ (u - uX) with hA
  have hAPL : TauCeti.IsPiecewiseAffineOn A univ := by
    have := TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((LinearMap.toContinuousLinearMap (mulVecLin B⁻¹)).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (Fin p → ℝ) (-(B⁻¹ *ᵥ uX))) univ
    refine this.congr fun u _ => ?_
    simp [hA, sub_eq_add_neg, mulVec_add, mulVec_neg]
  have hAb : Bornology.IsBounded (A '' S) :=
    ((hS.isCompact_closure.image (continuousOn_univ.1 hAPL.continuousOn)).isBounded).subset
      (image_mono subset_closure)
  exact (isPL_unpack hn hkr ε₁ univ).comp ((hΦ' _ hAb).comp (hAPL.mono (subset_univ _))
    (mapsTo_image _ _)) (mapsTo_univ _ _)

theorem pack_core (ε₁ t : ℝ) : pack hn hkr ε₁ ((t, 0, 0) : X3) = Shear.ι hn t 0 := by
  rw [pack, catV_zero, smul_zero]

/-- The chart where `Φ` fixes the packed point. -/
theorem fbox_of_fix {uX e : Fin p → ℝ} {Q : Matrix (Fin p) (Fin n) ℝ}
    {Φ : (Fin p → ℝ) → Fin p → ℝ} {ε₁ : ℝ} {x : X3}
    (hfix : Φ (pack hn hkr ε₁ x) = pack hn hkr ε₁ x) :
    fbox hn hkr uX (blk hn Q (colOf e)) Φ ε₁ x = uX + Q *ᵥ (ε₁ • catV hkr x.2.1 x.2.2) + x.1 • e := by
  rw [fbox, hfix, pack, Shear.blk_mulVec_ι, add_assoc]

/-- The chart where `Φ` has turned `Q` into `Q'`. -/
theorem fbox_of_twist {uX e : Fin p → ℝ} {Q Q' : Matrix (Fin p) (Fin n) ℝ}
    {Φ : (Fin p → ℝ) → Fin p → ℝ} {ε₁ : ℝ} {x : X3}
    (htw : blk hn Q (colOf e) *ᵥ Φ (pack hn hkr ε₁ x) =
      Q' *ᵥ (ε₁ • catV hkr x.2.1 x.2.2) + x.1 • e) :
    fbox hn hkr uX (blk hn Q (colOf e)) Φ ε₁ x = uX + Q' *ᵥ (ε₁ • catV hkr x.2.1 x.2.2) + x.1 • e := by
  rw [fbox, htw, add_assoc]

end SChart

end AdmissiblePrescribable
