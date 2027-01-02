import SphericalRips.RipsS2HomNine
import SphericalRips.RipsStackRelGroup

/-!
# The stack bundle is trivial: `D_s ≅ SO(3)/C₃ × (D³, S²)`

Manuscript, proof of `prop:Y9hom` (equation `eq:stackrel`). The manuscript states only that the
disk bundle `D_s` is orientable and uses the Thom isomorphism; this module proves more, that `D_s`
is trivial. The stack `Σ` (Lemma `lem:stack`) has
seven points and orientation-preserving symmetry group `G⁺_Σ ≅ C₃`, the rotations about the
axis `z`. Its balancing polytope `P_s` has dimension `7 - 3 - 1 = 3`
(`SphericalRips.S2Hom.finrank_plane_stack`), and the representation of `C₃` on the direction
space of `P_s` is `1 ⊕ (rotation)`, the restriction of the rotation representation of `SO(3)`
on `ℝ³`. From this we prove here that the disk bundle `D_s = SO(3) ×_{C₃} P_s` is trivial.

* `tEquiv`: a `C₃`-equivariant linear isomorphism `ℝ³ ≅ plane Σ` (the direction space of `P_s`),
  `x ↦ (c(hₑ) (⟪x, Σₑ⟫ - hₑ ⟪x, z⟫) + d(hₑ) ⟪x, z⟫)ₑ`, with `hₑ = ⟪Σₑ, z⟫` the height of the point
  `Σₑ` and suitable constants on the three layers (`tEquiv_rot`).
* `diskR`: the radial rescaling `P_s → D³`, `v ↦ (μ v / ‖S v‖) S v` (`S = tEquiv⁻¹`, `μ` the gauge
  of `P_s`): continuous, bijective, equivariant, with `‖diskR v‖ = μ v`.
* `conj_mem_iff`: with a rotation `c` taking the pole `e₀` to `z`, `g ∈ G⁺_Σ ↔ c⁻¹ g c ∈ C₃`,
  where `C₃` is the rotation group of order three about `e₀` (`SphericalRips.ModelHom.C3G`).
* **`stackHomeo`**: `D_s ≃ₜ SO(3)/C₃ × D³`, `[g, v] ↦ (g c C₃, g · diskR v)`, carrying the sphere
  bundle `S_s` onto `SO(3)/C₃ × S²`, and **`stackPairIso`**: the isomorphism of pairs
  `(D_s, S_s) ≅ SO(3)/C₃ × (D³, S²)`.
-/

noncomputable section

open Finset Topology CategoryTheory
open scoped RealInnerProductSpace

namespace SphericalRips.StackRel

open SphericalRips.Attach SphericalRips.AttHom SphericalRips.Marked
open SphericalRips.ModelHom (Aq C3G K C3 mem_C3 angle pole S2 SO3)

/-! ### The structure group `G⁺_Σ` -/

theorem rot_injective (m : ℕ) : Function.Injective (rot m) := by
  intro a b h
  apply Subtype.ext
  have := Matrix.UnitaryGroup.toLinearIsometryEquiv_injective (ι := Fin m) (𝕜 := ℝ)
    (show Matrix.UnitaryGroup.toLinearIsometryEquiv (soToUnitary m a) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv (soToUnitary m b) from h)
  exact congrArg (fun A : Matrix.unitaryGroup (Fin m) ℝ ↦ (A : Matrix (Fin m) (Fin m) ℝ)) this

/-- `G⁺_Σ` as a group of rotation matrices is the orientation-preserving symmetry group. -/
def attGrpStackEquiv : attGrp stack ≃ symmGroupPlus stack :=
  Equiv.ofBijective (fun h ↦ ⟨rot 3 h, h.2⟩) ⟨fun a b hab ↦ Subtype.ext
    (rot_injective 3 (congrArg Subtype.val hab)), fun L ↦ by
      obtain ⟨g, hg⟩ := exists_rot_eq L.2.2
      exact ⟨⟨g, show rot 3 g ∈ symmGroupPlus stack by rw [hg]; exact L.2⟩, Subtype.ext hg⟩⟩

/-- **`G⁺_Σ` has order three** (`lem:stack`). -/
theorem card_attGrp_stack : Nat.card (attGrp stack) = 3 := by
  rw [Nat.card_congr attGrpStackEquiv, ← Nat.card_congr stackSymmPlusEquiv.toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem pow_three_attGrp (h : attGrp stack) : (h : SOg 3) ^ 3 = 1 := by
  have := pow_card_eq_one' (x := h)
  rw [card_attGrp_stack] at this
  exact congrArg Subtype.val this

/-- The apex `z` of `Σ`. -/
theorem stack_apex : stack (.inr (.inr ())) = zN := rfl

/-- **Every element of `G⁺_Σ` fixes the axis `z`.** -/
theorem rot_zN (h : attGrp stack) : rot 3 h zN = zN :=
  symmGroup_stack_fix_z ⟨rot 3 h, mem_attGrp.1 h.2⟩

/-! ### Conjugating `G⁺_Σ` to the rotations of order three about the pole -/

theorem norm_zN : ‖zN‖ = 1 := stack_unit (.inr (.inr ()))

/-- The axis `z` as a point of `S²`. -/
def zS2 : S2 := ⟨zN, by rw [mem_sphere_zero_iff_norm]; exact norm_zN⟩

/-- A rotation carrying the pole `e₀` to the axis `z`. -/
def cS : SOg 3 := ModelHom.Bun.rotTo zS2

theorem coe_smul_S2 (g : SOg 3) (y : S2) : ((g • y : S2) : Eu 3) = rot 3 g (y : Eu 3) := by
  rw [rot_apply]; rfl

theorem rot_cS_pole : rot 3 cS (pole : Eu 3) = zN := by
  rw [← coe_smul_S2, cS, ModelHom.Bun.rotTo_smul]; rfl

theorem conj_mem_K (h : attGrp stack) : cS⁻¹ * (h : SOg 3) * cS ∈ K := by
  rw [MulAction.mem_stabilizer_iff]
  apply Subtype.ext
  rw [coe_smul_S2, map_mul, map_mul, LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul,
    Function.comp_apply, Function.comp_apply, rot_cS_pole, rot_zN, ← rot_cS_pole, rot_inv_apply]

theorem conj_mem_C3G (h : attGrp stack) : cS⁻¹ * (h : SOg 3) * cS ∈ C3G := by
  refine ⟨⟨_, conj_mem_K h⟩, (mem_C3 _).2 ?_, rfl⟩
  rw [← map_pow]
  have : (⟨_, conj_mem_K h⟩ : K) ^ 3 = 1 := by
    apply Subtype.ext
    change (cS⁻¹ * (h : SOg 3) * cS) ^ 3 = 1
    have h3 := pow_three_attGrp h
    calc (cS⁻¹ * (h : SOg 3) * cS) ^ 3 = cS⁻¹ * (h : SOg 3) ^ 3 * cS := by
          have := conj_pow (i := 3) (a := cS⁻¹) (b := (h : SOg 3)); rwa [inv_inv] at this
      _ = 1 := by rw [h3]; group
  rw [this, map_one]

/-- **`G⁺_Σ = c C₃ c⁻¹`**: a rotation lies in `G⁺_Σ` iff its conjugate by `c` lies in `C₃`. -/
theorem conj_mem_iff (g : SOg 3) : g ∈ attGrp stack ↔ cS⁻¹ * g * cS ∈ C3G := by
  refine ⟨fun hg ↦ conj_mem_C3G ⟨g, hg⟩, fun hg ↦ ?_⟩
  have : Finite C3G := ModelHom.finite_C3G.to_subtype
  let φ : attGrp stack → C3G := fun h ↦ ⟨_, conj_mem_C3G h⟩
  have hφ : Function.Injective φ := fun a b hab ↦ by
    have := congrArg Subtype.val hab
    simp only [φ, mul_left_inj, mul_right_inj] at this
    exact Subtype.ext this
  obtain ⟨h, hh⟩ := (hφ.bijective_of_nat_card_le (by
    rw [card_attGrp_stack, StackRel.card_C3G])).2 ⟨_, hg⟩
  have := congrArg Subtype.val hh
  simp only [φ, mul_left_inj, mul_right_inj] at this
  rw [← this]; exact h.2

/-! ### An equivariant linear isomorphism `ℝ³ ≅ plane Σ` -/

/-- The height `⟪Σₑ, z⟫` of a point of `Σ`. -/
def stackHt (e : StackIdx) : ℝ := ⟪stack e, zN⟫

/-- The horizontal coefficient on the three layers (heights `h`, `-a₉`, `1`). -/
def tCoef (y : ℝ) : ℝ :=
  if y = stackH then stackRv ^ 2 else if y = -aP 9 then -stackRu ^ 2 else 0

/-- The vertical coefficient on the three layers. -/
def tShift (y : ℝ) : ℝ :=
  if y = stackH then aP 9 + 1 else if y = -aP 9 then stackH - 1 else -(3 * (aP 9 + stackH))

/-- The coordinates of the image of `x ∈ ℝ³` in `ℝ^Σ`. -/
def tFun (x : Eu 3) (e : StackIdx) : ℝ :=
  tCoef (stackHt e) * (⟪x, stack e⟫ - stackHt e * ⟪x, zN⟫) + tShift (stackHt e) * ⟪x, zN⟫

theorem stackH_ne : stackH ≠ -aP 9 := neg_a_lt_stackH.ne'

theorem one_ne_stackH : (1 : ℝ) ≠ stackH := stackH_lt_one.ne'

theorem one_ne_neg_a : (1 : ℝ) ≠ -aP 9 := by linarith [a9_bounds.1]

theorem tFun_inl (x : Eu 3) (i : Fin 3) :
    tFun x (.inl i) = stackRv ^ 2 * (stackRu * ⟪x, triDir i⟫) + (aP 9 + 1) * ⟪x, zN⟫ := by
  have hh : stackHt (.inl i) = stackH := inner_stackPt_zN _ _ i
  simp only [tFun, hh, tCoef, tShift, ↓reduceIte]
  change _ * (⟪x, stackRu • triDir i + stackH • zN⟫ - _) + _ = _
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring

theorem tFun_mid (x : Eu 3) (i : Fin 3) :
    tFun x (.inr (.inl i)) = -stackRu ^ 2 * (stackRv * ⟪x, triDir i⟫) +
      (stackH - 1) * ⟪x, zN⟫ := by
  have hh : stackHt (.inr (.inl i)) = -aP 9 := inner_stackPt_zN _ _ i
  simp only [tFun, hh, tCoef, tShift, stackH_ne.symm, ↓reduceIte]
  change _ * (⟪x, stackRv • triDir i + (-aP 9) • zN⟫ - _) + _ = _
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring

theorem tFun_apex (x : Eu 3) (u : Unit) :
    tFun x (.inr (.inr u)) = -(3 * (aP 9 + stackH)) * ⟪x, zN⟫ := by
  have hh : stackHt (.inr (.inr u)) = 1 := inner_zN_zN
  simp only [tFun, hh, tCoef, tShift, one_ne_stackH, one_ne_neg_a, ↓reduceIte]
  ring

/-- `ℝ³ → ℝ^Σ`. -/
def tLin : Eu 3 →ₗ[ℝ] (StackIdx → ℝ) where
  toFun := tFun
  map_add' x y := by funext e; simp only [tFun, inner_add_left, Pi.add_apply]; ring
  map_smul' r x := by
    funext e
    simp only [tFun, real_inner_smul_left, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem tri2_eq : triDir 2 = -triDir 0 - triDir 1 := by
  have h := sum_triDir
  rw [Fin.sum_univ_three] at h
  rw [← sub_eq_zero, ← h]; abel

theorem sum_stackIdx {M : Type*} [AddCommMonoid M] (f : StackIdx → M) :
    ∑ e, f e = (f (.inl 0) + f (.inl 1) + f (.inl 2)) +
      ((f (.inr (.inl 0)) + f (.inr (.inl 1)) + f (.inr (.inl 2))) + f (.inr (.inr ()))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three,
    Fintype.sum_unique]

/-- The image of `ℝ³` is the direction space of `P_s`. -/
theorem tLin_mem (x : Eu 3) : tLin x ∈ plane stack := by
  refine ⟨fun e he ↦ absurd (mem_univ e) he, ?_, ?_⟩
  · change ∑ e, tFun x e = 0
    rw [sum_stackIdx]
    simp only [tFun_inl, tFun_mid, tFun_apex, tri2_eq, inner_sub_right, inner_neg_right]
    ring
  · change ∑ e, tFun x e • stack e = 0
    rw [sum_stackIdx]
    simp only [tFun_inl, tFun_mid, tFun_apex]
    simp only [stack, stackPt]
    simp only [tri2_eq, inner_sub_right, inner_neg_right]
    module

/-- **The map `ℝ³ → ℝ^Σ` is `G⁺_Σ`-equivariant.** -/
theorem tLin_rot (h : attGrp stack) (x : Eu 3) :
    tLin (rot 3 h x) = permL (attPerm attData_stack.inj h) (tLin x) := by
  funext e
  rw [permL_apply]
  have hX : rot 3 h (stack ((attPerm attData_stack.inj h).symm e)) = stack e :=
    rot_attPerm_symm attData_stack.inj h e
  have hz := rot_zN h
  have h1 : stackHt ((attPerm attData_stack.inj h).symm e) = stackHt e := by
    rw [stackHt, stackHt, ← inner_rot h, hX, hz]
  have h2 : ⟪x, stack ((attPerm attData_stack.inj h).symm e)⟫ = ⟪rot 3 h x, stack e⟫ := by
    rw [← inner_rot h, hX]
  have h3 : ⟪x, zN⟫ = ⟪rot 3 h x, zN⟫ := by rw [← inner_rot h, hz]
  change tFun (rot 3 h x) e = tFun x _
  rw [tFun, tFun, h1, h2, h3]

theorem tLin_injective : Function.Injective tLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hap := congrFun hx (.inr (.inr ()))
  change tFun x _ = 0 at hap
  rw [tFun_apex] at hap
  have hpos : 0 < 3 * (aP 9 + stackH) := by linarith [a9_bounds.1, stackH_pos]
  have hc : ⟪x, zN⟫ = 0 := by
    rcases mul_eq_zero.1 hap with h | h
    · linarith
    · exact h
  have hi : ∀ i : Fin 3, ⟪x, stack (.inl i)⟫ = 0 := by
    intro i
    have h := congrFun hx (.inl i)
    change tFun x _ = 0 at h
    have hrv : stackRv ^ 2 ≠ 0 := pow_ne_zero _ stackRv_pos.ne'
    simp only [tFun, show stackHt (.inl i) = stackH from inner_stackPt_zN _ _ i, tCoef, tShift,
      ↓reduceIte, hc, mul_zero, sub_zero, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hrv
  have hall : ∀ v ∈ Submodule.span ℝ (Set.range fun i : Fin 3 ↦ stack (.inl i)), ⟪x, v⟫ = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨i, rfl⟩ := hv; exact hi i
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul r a _ ha => rw [real_inner_smul_right, ha, mul_zero]
  exact inner_self_eq_zero.1 (hall x (by rw [span_stack_upper]; trivial))

/-- `ℝ³ → plane Σ`. -/
def tPlane : Eu 3 →ₗ[ℝ] plane stack := tLin.codRestrict (plane stack) tLin_mem

/-- **The `C₃`-equivariant isomorphism `ℝ³ ≅ plane Σ`.** -/
def tEquiv : Eu 3 ≃ₗ[ℝ] plane stack :=
  LinearMap.linearEquivOfInjective tPlane (fun _ _ h ↦ tLin_injective (congrArg Subtype.val h))
    (by rw [finrank_euclideanSpace_fin, S2Hom.finrank_plane_stack])

theorem coe_tEquiv (x : Eu 3) : ((tEquiv x : plane stack) : StackIdx → ℝ) = tLin x := rfl

theorem tEquiv_rot (h : attGrp stack) (x : Eu 3) :
    tEquiv (rot 3 h x) = pRep attData_stack.inj h (tEquiv x) := by
  apply Subtype.ext
  rw [coe_pRep_apply, coe_tEquiv, coe_tEquiv, tLin_rot]

theorem tEquiv_symm_pRep (h : attGrp stack) (v : plane stack) :
    tEquiv.symm (pRep attData_stack.inj h v) = rot 3 h (tEquiv.symm v) := by
  apply tEquiv.injective
  rw [tEquiv_rot, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-! ### The radial rescaling `P_s → D³` -/

/-- The gauge of `P_s`. -/
abbrev μs : plane stack → ℝ := pGauge attData_stack.inj

theorem isDiskGauge_μs : IsDiskGauge μs := isDiskGauge_pGauge _ attData_stack.intPt

/-- The norm of `ℝ³`, as a disk gauge with disk `D³` and sphere `S²`. -/
abbrev nrm : Eu 3 → ℝ := fun w ↦ ‖w‖

theorem isDiskGauge_nrm : IsDiskGauge nrm where
  continuous := continuous_norm
  smul ht v := by simp only [nrm, norm_smul, Real.norm_of_nonneg ht]
  pos hv := norm_pos_iff.2 hv

/-- The radial rescaling `v ↦ (μ v / ‖S v‖) S v`. -/
def diskR (v : plane stack) : Eu 3 := (μs v / ‖tEquiv.symm v‖) • tEquiv.symm v

/-- Its inverse `w ↦ (‖w‖ / μ (T w)) T w`. -/
def diskRinv (w : Eu 3) : plane stack := (‖w‖ / μs (tEquiv w)) • tEquiv w

theorem norm_diskR (v : plane stack) : ‖diskR v‖ = μs v := by
  by_cases hv : v = 0
  · subst hv; simp [diskR, isDiskGauge_μs.map_zero]
  · have hS : ‖tEquiv.symm v‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hv)
    rw [diskR, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (isDiskGauge_μs.nonneg v),
      abs_norm, div_mul_cancel₀ _ hS]

theorem diskR_zero : diskR 0 = 0 := by simp [diskR]

theorem continuous_diskR : Continuous diskR := by
  have hS : Continuous (tEquiv.symm : plane stack → Eu 3) :=
    LinearMap.continuous_of_finiteDimensional _
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    simp only [diskR_zero, sub_zero, norm_diskR]
    have := isDiskGauge_μs.continuous.tendsto 0
    rwa [isDiskGauge_μs.map_zero] at this
  · have hSv : ‖tEquiv.symm v‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hv)
    exact (isDiskGauge_μs.continuous.continuousAt.div (continuous_norm.comp hS).continuousAt
      hSv).smul hS.continuousAt

theorem diskR_pRep (h : attGrp stack) (v : plane stack) :
    diskR (pRep attData_stack.inj h v) = rot 3 h (diskR v) := by
  have hμ : μs (pRep attData_stack.inj h v) = μs v := pGauge_pRep _ h v
  rw [diskR, diskR, tEquiv_symm_pRep, hμ, norm_rot, LinearIsometryEquiv.map_smul]

theorem diskR_diskRinv (w : Eu 3) : diskR (diskRinv w) = w := by
  by_cases hw : w = 0
  · subst hw; simp [diskRinv, diskR]
  have hu : tEquiv w ≠ 0 := by simpa using hw
  have hμ : 0 < μs (tEquiv w) := isDiskGauge_μs.pos hu
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hk : 0 ≤ ‖w‖ / μs (tEquiv w) := by positivity
  rw [diskR, diskRinv, map_smul, LinearEquiv.symm_apply_apply, isDiskGauge_μs.smul hk,
    norm_smul, Real.norm_of_nonneg hk, smul_smul]
  convert one_smul ℝ w using 2
  field_simp

theorem diskRinv_diskR (v : plane stack) : diskRinv (diskR v) = v := by
  by_cases hv : v = 0
  · subst hv; simp [diskRinv, diskR]
  have hSv : tEquiv.symm v ≠ 0 := by simpa using hv
  have hμ : 0 < μs v := isDiskGauge_μs.pos hv
  have hn : 0 < ‖tEquiv.symm v‖ := norm_pos_iff.2 hSv
  have hk : 0 ≤ μs v / ‖tEquiv.symm v‖ := by positivity
  rw [diskRinv, norm_diskR, diskR, map_smul, LinearEquiv.apply_symm_apply,
    isDiskGauge_μs.smul hk, smul_smul]
  convert one_smul ℝ v using 2
  field_simp

theorem diskR_injective : Function.Injective diskR := fun a b h ↦ by
  rw [← diskRinv_diskR a, h, diskRinv_diskR]

/-! ### The trivialization -/

/-- The stack bundle `D_s`. -/
abbrev Ds : Type := DStar attData_stack.inj

/-- The trivial bundle `SO(3)/C₃ × D³`. -/
abbrev Triv : Type := Aq × Disk nrm

/-- The map on representatives, `(g, v) ↦ (g c C₃, g · diskR v)`. -/
def trivPre (p : SOg 3 × Disk μs) : Triv :=
  ((QuotientGroup.mk (p.1 * cS : SO3) : Aq), ⟨rot 3 p.1 (diskR p.2.1), by
    change ‖rot 3 p.1 (diskR p.2.1)‖ ≤ 1
    rw [norm_rot, norm_diskR]; exact p.2.2⟩)

theorem continuous_trivPre : Continuous trivPre := by
  have h1 : Continuous fun p : SOg 3 × Disk μs ↦ (QuotientGroup.mk (p.1 * cS : SO3) : Aq) :=
    QuotientGroup.continuous_mk.comp (continuous_fst.mul continuous_const)
  have h2 : Continuous fun p : SOg 3 × Disk μs ↦ rot 3 p.1 (diskR p.2.1) :=
    continuous_rot_apply.comp (f := fun p : SOg 3 × Disk μs ↦ (p.1, diskR p.2.1))
      (continuous_fst.prodMk (continuous_diskR.comp (continuous_subtype_val.comp continuous_snd)))
  exact h1.prodMk (h2.subtype_mk _)

theorem trivPre_smul (h : attGrp stack) (p : SOg 3 × Disk μs) :
    trivPre (((p.1 * ((h : SOg 3))⁻¹, linMap (pRep attData_stack.inj h)
      (pGauge_pRep attData_stack.inj h) p.2)) : SOg 3 × Disk μs) = trivPre p := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change (QuotientGroup.mk (p.1 * (h : SOg 3)⁻¹ * cS : SO3) : Aq) = QuotientGroup.mk (p.1 * cS)
    rw [QuotientGroup.eq]
    have := conj_mem_C3G h
    convert this using 1
    group
  · change rot 3 (p.1 * (h : SOg 3)⁻¹) (diskR (pRep attData_stack.inj h p.2.1)) =
      rot 3 p.1 (diskR p.2.1)
    rw [diskR_pRep, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_inv,
      orthEu_inv_self_apply]

/-- **The trivialization `D_s → SO(3)/C₃ × D³`**, `[g, v] ↦ (g c C₃, g · diskR v)`. -/
def triv : Ds → Triv :=
  Quotient.lift (fun p : AttTot (attGrp stack) (pRep attData_stack.inj)
      (pGauge_pRep attData_stack.inj) ↦ trivPre p) fun p q hpq ↦ by
    obtain ⟨h, rfl⟩ := (MulAction.orbitRel_apply).1 hpq
    exact trivPre_smul h q

theorem triv_mk (p : SOg 3 × Disk μs) :
    triv (attMk (attGrp stack) (pRep attData_stack.inj) (pGauge_pRep attData_stack.inj) p) =
      trivPre p := rfl

theorem continuous_triv : Continuous triv :=
  continuous_trivPre.quotient_lift _

theorem triv_injective : Function.Injective triv := by
  rintro ⟨p⟩ ⟨q⟩ hpq
  change trivPre p = trivPre q at hpq
  obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
  rw [QuotientGroup.eq] at h1
  have hg : (p : SOg 3 × Disk μs).1⁻¹ * (q : SOg 3 × Disk μs).1 ∈ attGrp stack := by
    rw [conj_mem_iff]
    convert h1 using 1
    group
  set h : attGrp stack := ⟨_, hg⟩
  have h2' := congrArg Subtype.val h2
  change rot 3 (p : SOg 3 × Disk μs).1 (diskR (p : SOg 3 × Disk μs).2.1) =
    rot 3 (q : SOg 3 × Disk μs).1 (diskR (q : SOg 3 × Disk μs).2.1) at h2'
  have hv : (p : SOg 3 × Disk μs).2.1 = pRep attData_stack.inj h (q : SOg 3 × Disk μs).2.1 := by
    apply diskR_injective
    rw [diskR_pRep]
    change _ = rot 3 ((p : SOg 3 × Disk μs).1⁻¹ * (q : SOg 3 × Disk μs).1) _
    rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, ← h2', map_inv,
      orthEu_inv_self_apply]
  have hpq' : p = h • q := by
    rw [AttHom.smul_def]
    refine Prod.ext ?_ (Subtype.ext hv)
    change _ = (q : SOg 3 × Disk μs).1 * ((p : SOg 3 × Disk μs).1⁻¹ *
      (q : SOg 3 × Disk μs).1)⁻¹
    group
  rw [hpq']
  exact attMk_smul _ _ _ h q

theorem triv_surjective : Function.Surjective triv := by
  rintro ⟨q, w⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  set g : SOg 3 := a * cS⁻¹
  have hv : μs (diskRinv (rot 3 g⁻¹ w)) ≤ 1 := by
    rw [← norm_diskR, diskR_diskRinv, norm_rot]; exact w.2
  refine ⟨attMk _ _ _ ((g, ⟨diskRinv (rot 3 g⁻¹ w), hv⟩) : SOg 3 × Disk μs), ?_⟩
  rw [triv_mk]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change (QuotientGroup.mk (a * cS⁻¹ * cS : SO3) : Aq) = QuotientGroup.mk a
    rw [inv_mul_cancel_right]
  · change rot 3 g (diskR (diskRinv (rot 3 g⁻¹ w))) = (w : Eu 3)
    rw [diskR_diskRinv, rot_apply_inv]

/-- **The stack bundle is trivial: `D_s ≃ₜ SO(3)/C₃ × D³`.** -/
def stackHomeo : Ds ≃ₜ Triv :=
  have := S2Hom.compactSpace_dStar attData_stack
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective triv ⟨triv_injective,
    triv_surjective⟩) continuous_triv

theorem stackHomeo_apply (y : Ds) : stackHomeo y = triv y := rfl

theorem mem_sStar_iff (y : Ds) : y ∈ SStar attData_stack.inj ↔ nrm (stackHomeo y).2.1 = 1 := by
  induction y using Quotient.ind with
  | _ p =>
    change μs (p : SOg 3 × Disk μs).2.1 = 1 ↔
      ‖rot 3 (p : SOg 3 × Disk μs).1 (diskR (p : SOg 3 × Disk μs).2.1)‖ = 1
    rw [norm_rot, norm_diskR]

/-- **The pair `(D_s, S_s)` is the product `SO(3)/C₃ × (D³, S²)`.** -/
def stackPairIso : attPair (attGrp stack) (pRep attData_stack.inj)
    (pGauge_pRep attData_stack.inj) ≅ diskPair Aq nrm :=
  TopPair.ofSubsetIso stackHomeo mem_sStar_iff

end SphericalRips.StackRel
