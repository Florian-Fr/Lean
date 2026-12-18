module

public import TopComb.Cech.CircleProduct
public import TopComb.Cech.Acyclic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

/-!
# Čech cohomology of disks in every dimension

Let `V` be a finite-dimensional real inner product space of dimension `n`, `Dⁿ ⊆ V` its closed
unit ball (`Cech.UnitDisk V`) and `Sⁿ⁻¹ ⊆ Dⁿ` the unit sphere (`Cech.unitDiskBoundary V`). For
every coefficient module `M`,

`Ȟⁱ(Dⁿ, Sⁿ⁻¹; M) ≅ M` for `i = n` and `Ȟⁱ(Dⁿ, Sⁿ⁻¹; M) = 0` for `i ≠ n`

(`Cech.unitDiskTopEquiv`, `Cech.subsingleton_cohomology_unitDisk`); for `n = 0` the disk is a
point and the sphere is empty.

* **Suspension** (`Cech.unitDiskSuspension`): for a unit vector `e` with orthogonal complement
  `W = eᗮ`, the halves `D₊ = {⟪x, e⟫ ≥ 0}` and `D₋ = {⟪x, e⟫ ≤ 0}` of `D(V)` are closed with
  `D₊ ∩ D₋ = D(W)` and `S(V) ∩ D(W) = S(W)`. Each half deforms into its part of `S(V)` by pushing
  along `e` (`Cech.unitDiskPush`), so the Mayer–Vietoris connecting map of the decomposition
  relative to `S(V)` is an isomorphism `Ȟⁱ(D(W), S(W); M) ≅ Ȟⁱ⁺¹(D(V), S(V); M)`, and
  `Ȟ⁰(D(V), S(V); M) = 0` for `V ≠ 0`. This is the step of `Cech.diskSuspensionEquiv` in every
  dimension.
* **The isomorphism in the top degree** (`Cech.unitDiskTopEquiv`) is, by induction on `n`, the
  composite of the inverses of the suspension isomorphisms for chosen unit vectors
  (`Cech.unitVector`), down to `Ȟ⁰(D⁰, ∅; M) = Ȟ⁰(pt; M) ≅ M` (`Cech.pointEquiv`).
-/

noncomputable section

open Set CategoryTheory Limits Topology Module
open scoped unitInterval RealInnerProductSpace

namespace TopComb.Cech

universe u v

section Disk

variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The closed unit disk** `D(V) = {x : ‖x‖ ≤ 1}` of a real inner product space `V`, as a
space. -/
abbrev UnitDisk : Type u :=
  ↥(Metric.closedBall (0 : V) 1)

/-- **The unit sphere** `S(V) = {x : ‖x‖ = 1}` as a subset of the closed unit disk. -/
def unitDiskBoundary : Set (UnitDisk V) :=
  {x | ‖(x : V)‖ = 1}

variable {V}

omit [InnerProductSpace ℝ V] in
theorem norm_le_one_of_unitDisk (x : UnitDisk V) : ‖(x : V)‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 x.2

omit [InnerProductSpace ℝ V] in
theorem isClosed_unitDiskBoundary : IsClosed (unitDiskBoundary V) :=
  isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

instance [FiniteDimensional ℝ V] : CompactSpace (UnitDisk V) :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)

end Disk

section Halves

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The half `{x : 0 ≤ s ⟪x, e⟫}` of the closed unit disk, for `s = ±1`. -/
def unitDiskHalf (e : V) (s : ℝ) : Set (UnitDisk V) :=
  {x | 0 ≤ s * ⟪(x : V), e⟫}

theorem isClosed_unitDiskHalf (e : V) (s : ℝ) : IsClosed (unitDiskHalf e s) :=
  isClosed_le continuous_const
    (continuous_const.mul ((continuous_subtype_val).inner continuous_const))

theorem unitDiskHalf_union (e : V) : unitDiskHalf e 1 ∪ unitDiskHalf e (-1) = univ :=
  eq_univ_of_forall fun x => by
    rcases le_total 0 ⟪(x : V), e⟫ with h | h
    · exact Or.inl (show 0 ≤ 1 * ⟪(x : V), e⟫ by linarith)
    · exact Or.inr (show 0 ≤ -1 * ⟪(x : V), e⟫ by linarith)

/-- The amount `τ (s √(1 - ‖x‖² + ⟪x, e⟫²) - ⟪x, e⟫)` by which `x` is pushed along `e` at
time `τ`. -/
def unitDiskPushCoeff (e : V) (s τ : ℝ) (x : V) : ℝ :=
  τ * (s * √(1 - ‖x‖ ^ 2 + ⟪x, e⟫ ^ 2) - ⟪x, e⟫)

theorem continuous_unitDiskPushCoeff (e : V) (s : ℝ) :
    Continuous fun p : ℝ × V => unitDiskPushCoeff e s p.1 p.2 := by
  unfold unitDiskPushCoeff
  fun_prop

/-- The square of the norm of `x + c e` for a unit vector `e`. -/
theorem norm_add_smul_sq {e : V} (he : ‖e‖ = 1) (x : V) (c : ℝ) :
    ‖x + c • e‖ ^ 2 = ‖x‖ ^ 2 + 2 * c * ⟪x, e⟫ + c ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, he]
  ring

theorem inner_add_smul {e : V} (he : ‖e‖ = 1) (x : V) (c : ℝ) :
    ⟪x + c • e, e⟫ = ⟪x, e⟫ + c := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
  ring

/-- The estimates behind the push: with `a = ⟪x, e⟫`, `w = √(1 - ‖x‖² + a²)` and
`b = (1 - τ) s a + τ w`, the pushed point has `s ⟪x', e⟫ = b`, `‖x'‖² = ‖x‖² - a² + b²` and
`0 ≤ b ≤ w`. -/
theorem unitDiskPush_estimates {e : V} (he : ‖e‖ = 1) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) {x : V} (hx : ‖x‖ ≤ 1) (hsx : 0 ≤ s * ⟪x, e⟫) :
    let a := ⟪x, e⟫
    let w := √(1 - ‖x‖ ^ 2 + a ^ 2)
    let c := unitDiskPushCoeff e s τ x
    s * (a + c) = (1 - τ) * (s * a) + τ * w ∧ 0 ≤ s * (a + c) ∧ s * (a + c) ≤ w ∧
      ‖x + c • e‖ ^ 2 = ‖x‖ ^ 2 - a ^ 2 + (s * (a + c)) ^ 2 ∧ w ^ 2 = 1 - ‖x‖ ^ 2 + a ^ 2 := by
  intro a w c
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hn0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hq : 0 ≤ 1 - ‖x‖ ^ 2 + a ^ 2 := by nlinarith [sq_nonneg a]
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = 1 - ‖x‖ ^ 2 + a ^ 2 := Real.sq_sqrt hq
  have hsaw : s * a ≤ w := by
    have h1 : (s * a) ^ 2 ≤ w ^ 2 := by
      rw [hw2, mul_pow, show s ^ 2 = s * s by ring, hss, one_mul]
      nlinarith
    exact abs_le_of_sq_le_sq' h1 hw0 |>.2
  have hb : s * (a + c) = (1 - τ) * (s * a) + τ * w := by
    change s * (a + τ * (s * w - a)) = _
    linear_combination τ * w * hss
  refine ⟨hb, ?_, ?_, ?_, hw2⟩
  · rw [hb]; positivity
  · rw [hb]; nlinarith
  · rw [norm_add_smul_sq he, show (s * (a + c)) ^ 2 = (s * s) * (a + c) ^ 2 by ring, hss]
    ring

omit [InnerProductSpace ℝ V] in
theorem norm_eq_one_of_sq {y : V} (h : ‖y‖ ^ 2 = 1) : ‖y‖ = 1 :=
  (pow_left_inj₀ (norm_nonneg y) zero_le_one two_ne_zero).1 (h.trans (one_pow 2).symm)

omit [InnerProductSpace ℝ V] in
theorem norm_le_one_of_sq {y : V} (h : ‖y‖ ^ 2 ≤ 1) : ‖y‖ ≤ 1 :=
  (pow_le_pow_iff_left₀ (norm_nonneg y) zero_le_one two_ne_zero).1 (h.trans (one_pow 2).ge)

/-- The pushed point stays in the closed unit disk. -/
theorem norm_add_unitDiskPushCoeff_le {e : V} (he : ‖e‖ = 1) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) {x : V} (hx : ‖x‖ ≤ 1) (hsx : 0 ≤ s * ⟪x, e⟫) :
    ‖x + unitDiskPushCoeff e s τ x • e‖ ≤ 1 := by
  obtain ⟨-, hb0, hbw, hn, hw2⟩ := unitDiskPush_estimates he hs hτ₀ hτ₁ hx hsx
  refine norm_le_one_of_sq ?_
  rw [hn]
  generalize s * (⟪x, e⟫ + unitDiskPushCoeff e s τ x) = b at hb0 hbw
  generalize √(1 - ‖x‖ ^ 2 + ⟪x, e⟫ ^ 2) = w at hbw hw2
  nlinarith

/-- The pushed point stays in the half `unitDiskHalf e s`. -/
theorem inner_add_unitDiskPushCoeff_nonneg {e : V} (he : ‖e‖ = 1) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) {x : V} (hx : ‖x‖ ≤ 1)
    (hsx : 0 ≤ s * ⟪x, e⟫) : 0 ≤ s * ⟪x + unitDiskPushCoeff e s τ x • e, e⟫ := by
  obtain ⟨-, hb0, -, -, -⟩ := unitDiskPush_estimates he hs hτ₀ hτ₁ hx hsx
  rwa [inner_add_smul he]

/-- **The push along `e`**: at time `τ` the point `x` of the half `unitDiskHalf e s` moves to
`x + τ (s √(1 - ‖x‖² + ⟪x, e⟫²) - ⟪x, e⟫) e`; at time `1` it lies on the unit sphere. -/
def unitDiskPush {e : V} (he : ‖e‖ = 1) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    C(I × ↥(unitDiskHalf e s), ↥(unitDiskHalf e s)) where
  toFun p := ⟨⟨(p.2 : V) + unitDiskPushCoeff e s p.1 p.2 • e,
    mem_closedBall_zero_iff.2 (norm_add_unitDiskPushCoeff_le he hs p.1.2.1 p.1.2.2
      (norm_le_one_of_unitDisk p.2.1) p.2.2)⟩,
    inner_add_unitDiskPushCoeff_nonneg he hs p.1.2.1 p.1.2.2 (norm_le_one_of_unitDisk p.2.1)
      p.2.2⟩
  continuous_toFun := by
    have h : Continuous fun p : I × ↥(unitDiskHalf e s) =>
        unitDiskPushCoeff e s p.1 ((p.2 : UnitDisk V) : V) :=
      (continuous_unitDiskPushCoeff e s).comp (f := fun p : I × ↥(unitDiskHalf e s) =>
        ((p.1 : ℝ), ((p.2 : UnitDisk V) : V))) (by fun_prop)
    exact (((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).add
      (h.smul continuous_const)).subtype_mk _).subtype_mk _

theorem unitDiskPush_zero {e : V} (he : ‖e‖ = 1) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (x : ↥(unitDiskHalf e s)) : unitDiskPush he hs (0, x) = x := by
  ext
  change ((x : UnitDisk V) : V) + unitDiskPushCoeff e s 0 x • e = _
  rw [unitDiskPushCoeff, zero_mul, zero_smul, add_zero]

theorem unitDiskPush_one_mem {e : V} (he : ‖e‖ = 1) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (x : ↥(unitDiskHalf e s)) : (unitDiskPush he hs (1, x) : UnitDisk V) ∈ unitDiskBoundary V := by
  obtain ⟨hb, -, -, hn, hw2⟩ := unitDiskPush_estimates he hs zero_le_one le_rfl
    (norm_le_one_of_unitDisk x.1) x.2
  refine norm_eq_one_of_sq ?_
  change ‖((x : UnitDisk V) : V) + unitDiskPushCoeff e s 1 x • e‖ ^ 2 = 1
  rw [hn, hb, sub_self, zero_mul, zero_add, one_mul, hw2]
  ring

/-- **Points of the sphere stay fixed under the push.** -/
theorem unitDiskPush_eq_self {e : V} (he : ‖e‖ = 1) {s : ℝ} (hs : s = 1 ∨ s = -1) (τ : I)
    (x : ↥(unitDiskHalf e s)) (hx : (x : UnitDisk V) ∈ unitDiskBoundary V) :
    unitDiskPush he hs (τ, x) = x := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hx1 : ‖((x : UnitDisk V) : V)‖ = 1 := hx
  have hsx : 0 ≤ s * ⟪((x : UnitDisk V) : V), e⟫ := x.2
  have hw : √(1 - ‖((x : UnitDisk V) : V)‖ ^ 2 + ⟪((x : UnitDisk V) : V), e⟫ ^ 2) =
      s * ⟪((x : UnitDisk V) : V), e⟫ := by
    rw [hx1, one_pow, sub_self, zero_add, ← Real.sqrt_sq hsx, mul_pow,
      show s ^ 2 = s * s by ring, hss, one_mul]
  have hc : unitDiskPushCoeff e s τ x = 0 := by
    unfold unitDiskPushCoeff
    rw [hw, ← mul_assoc, hss, one_mul, sub_self, mul_zero]
  ext
  change ((x : UnitDisk V) : V) + unitDiskPushCoeff e s τ x • e = _
  rw [hc, zero_smul, add_zero]

/-- **The halves deform into the sphere**: the homotopy from the identity of
`unitDiskHalf e s` to the push at time `1`. -/
def unitDiskHomotopy {e : V} (he : ‖e‖ = 1) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (ContinuousMap.id ↥(unitDiskHalf e s)).Homotopy
      ((unitDiskPush he hs).comp ⟨fun x => (1, x), by fun_prop⟩) where
  toContinuousMap := unitDiskPush he hs
  map_zero_left x := unitDiskPush_zero he hs x
  map_one_left _ := rfl

/-- **The halves of the disk relative to the sphere have vanishing cohomology.** -/
theorem subsingleton_cohomology_unitDiskHalf [FiniteDimensional ℝ V] {e : V} (he : ‖e‖ = 1)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
    (n : ℕ) :
    Subsingleton (cohomology PUnit.{1} ↥(unitDiskHalf e s)
      (Subtype.val ⁻¹' unitDiskBoundary V) M n) := by
  have := (isClosed_unitDiskHalf e s).isClosedEmbedding_subtypeVal.paracompactSpace
  exact subsingleton_cohomology_of_homotopy (unitDiskHomotopy he hs)
    (fun x => unitDiskPush_one_mem he hs x)
    (fun t x hx => by
      change ((unitDiskPush he hs (t, x) : ↥(unitDiskHalf e s)) : UnitDisk V) ∈
        unitDiskBoundary V
      rw [unitDiskPush_eq_self he hs t x hx]
      exact hx) .rel M n

end Halves

section Middle

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_eq_zero_of_mem_unitDiskHalf_inter {e : V} {x : UnitDisk V}
    (hx : x ∈ unitDiskHalf e 1 ∩ unitDiskHalf e (-1)) : ⟪(x : V), e⟫ = 0 := by
  have h₁ : 0 ≤ 1 * ⟪(x : V), e⟫ := hx.1
  have h₂ : 0 ≤ -1 * ⟪(x : V), e⟫ := hx.2
  linarith

/-- **The middle piece of the halves is the disk of `eᗮ`**:
`D₊ ∩ D₋ = {x ∈ D(V) : ⟪x, e⟫ = 0} ≅ D(eᗮ)`. -/
def unitDiskMiddleHomeomorph (e : V) :
    ↥(unitDiskHalf e 1 ∩ unitDiskHalf e (-1)) ≃ₜ UnitDisk ↥(ℝ ∙ e)ᗮ where
  toFun z := ⟨⟨(z.1 : V), Submodule.mem_orthogonal_singleton_iff_inner_right.2
      ((real_inner_comm _ _).trans (inner_eq_zero_of_mem_unitDiskHalf_inter z.2))⟩,
    mem_closedBall_zero_iff.2 (norm_le_one_of_unitDisk z.1)⟩
  invFun w := ⟨⟨((w : ↥(ℝ ∙ e)ᗮ) : V), mem_closedBall_zero_iff.2 (norm_le_one_of_unitDisk w)⟩,
    by
      have h : ⟪((w : ↥(ℝ ∙ e)ᗮ) : V), e⟫ = 0 :=
        (real_inner_comm _ _).trans (Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.1.2)
      exact ⟨show 0 ≤ 1 * _ by rw [h, mul_zero], show 0 ≤ -1 * _ by rw [h, mul_zero]⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem unitDiskMiddleHomeomorph_preimage (e : V) :
    unitDiskMiddleHomeomorph e ⁻¹' unitDiskBoundary ↥(ℝ ∙ e)ᗮ =
      (Subtype.val ⁻¹' unitDiskBoundary V : Set ↥(unitDiskHalf e 1 ∩ unitDiskHalf e (-1))) :=
  rfl

end Middle

section Suspension

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V} (he : ‖e‖ = 1) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- The Mayer–Vietoris connecting map of `D(V) = D₊ ∪ D₋` relative to `S(V)`. -/
def unitDiskConnecting (n : ℕ) :
    cohomology PUnit.{1} ↥(unitDiskHalf e 1 ∩ unitDiskHalf e (-1))
        (Subtype.val ⁻¹' unitDiskBoundary V) M n ⟶
      cohomology PUnit.{1} (UnitDisk V) (unitDiskBoundary V) M (n + 1) :=
  mvConnecting isClosed_unitDiskBoundary (isClosed_unitDiskHalf e 1)
    (isClosed_unitDiskHalf e (-1)) (unitDiskHalf_union e) M n

include he in
/-- **The connecting map of the halves of the disk is bijective**: both halves deform into the
sphere. -/
theorem bijective_unitDiskConnecting (n : ℕ) :
    Function.Bijective (unitDiskConnecting (e := e) M n).hom :=
  bijective_mvConnecting_of_pieces _ _ _ _ M n
    (subsingleton_cohomology_unitDiskHalf he (Or.inl rfl) M n)
    (subsingleton_cohomology_unitDiskHalf he (Or.inr rfl) M n)
    (subsingleton_cohomology_unitDiskHalf he (Or.inl rfl) M (n + 1))
    (subsingleton_cohomology_unitDiskHalf he (Or.inr rfl) M (n + 1))

include he in
/-- **`Ȟ⁰(D(V), S(V); M) = 0`** for `V ≠ 0`: both halves deform into the sphere. -/
theorem subsingleton_cohomology_unitDisk_zero :
    Subsingleton (cohomology PUnit.{1} (UnitDisk V) (unitDiskBoundary V) M 0) :=
  subsingleton_cohomology_zero_of_pieces isClosed_unitDiskBoundary (isClosed_unitDiskHalf e 1)
    (isClosed_unitDiskHalf e (-1)) (unitDiskHalf_union e) M
    (subsingleton_cohomology_unitDiskHalf he (Or.inl rfl) M 0)
    (subsingleton_cohomology_unitDiskHalf he (Or.inr rfl) M 0)

/-- **The suspension isomorphism of the disk**: for a unit vector `e` of `V`,
`Ȟⁿ(D(eᗮ), S(eᗮ); M) ≅ Ȟⁿ⁺¹(D(V), S(V); M)`, the identification of `D(eᗮ)` with the middle
piece `{⟪x, e⟫ = 0}` followed by the Mayer–Vietoris connecting map of the halves
`{⟪x, e⟫ ≥ 0}` and `{⟪x, e⟫ ≤ 0}`. -/
def unitDiskSuspension (n : ℕ) :
    cohomology PUnit.{1} (UnitDisk ↥(ℝ ∙ e)ᗮ) (unitDiskBoundary _) M n ≃ₗ[R]
      cohomology PUnit.{1} (UnitDisk V) (unitDiskBoundary V) M (n + 1) :=
  (cohomologyIsoOfHomeomorph .rel M n (unitDiskMiddleHomeomorph e)
    (unitDiskMiddleHomeomorph_preimage e)).toLinearEquiv.trans
      (LinearEquiv.ofBijective _ (bijective_unitDiskConnecting he M n))

theorem unitDiskSuspension_apply (n : ℕ)
    (x : cohomology PUnit.{1} (UnitDisk ↥(ℝ ∙ e)ᗮ) (unitDiskBoundary _) M n) :
    unitDiskSuspension he M n x = (unitDiskConnecting M n).hom
      ((cohomologyMap .rel M n (unitDiskMiddleHomeomorph e).continuous (fun _ _ => rfl)
        (unitDiskMiddleHomeomorph_preimage e).ge).hom x) :=
  rfl

end Suspension

section Induction

/-- A chosen unit vector of a nonzero real inner product space. -/
def unitVector (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V] : V :=
  (exists_norm_eq V zero_le_one).choose

theorem norm_unitVector (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nontrivial V] : ‖unitVector V‖ = 1 :=
  (exists_norm_eq V zero_le_one).choose_spec

/-- **The orthogonal complement of a unit vector has one dimension less.** -/
theorem finrank_orthogonal_unitVector {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Nontrivial V] {n : ℕ} (h : finrank ℝ V = n + 1) :
    finrank ℝ ↥(ℝ ∙ unitVector V)ᗮ = n :=
  haveI : Fact (finrank ℝ V = n + 1) := ⟨h⟩
  Submodule.finrank_orthogonal_span_singleton
    (norm_ne_zero_iff.1 ((norm_unitVector V).symm ▸ one_ne_zero))

/-- **The disk of the zero space is a point.** -/
def unitDiskHomeomorphPoint (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Subsingleton V] : PUnit.{u + 1} ≃ₜ UnitDisk V :=
  haveI : Unique (UnitDisk V) :=
    ⟨⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  Homeomorph.homeomorphOfUnique _ _

theorem unitDiskHomeomorphPoint_preimage (V : Type u) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Subsingleton V] :
    unitDiskHomeomorphPoint V ⁻¹' unitDiskBoundary V = ∅ := by
  refine eq_empty_of_forall_notMem fun p (hp : ‖((unitDiskHomeomorphPoint V p : UnitDisk V) :
    V)‖ = 1) => ?_
  rw [Subsingleton.elim ((unitDiskHomeomorphPoint V p : UnitDisk V) : V) 0, norm_zero] at hp
  exact zero_ne_one hp

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- **The cohomology of the disk is concentrated in the top degree**: for a real inner product
space `V` of finite dimension `n` and `i ≠ n`, `Ȟⁱ(D(V), S(V); M) = 0`. -/
theorem subsingleton_cohomology_unitDisk {n i : ℕ} (V : Type u) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hV : finrank ℝ V = n) (hi : i ≠ n) :
    Subsingleton (cohomology PUnit.{1} (UnitDisk V) (unitDiskBoundary V) M i) := by
  induction n generalizing V i with
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi
    have : Subsingleton V := ⟨fun x y => by
      rw [(finrank_zero_iff_forall_zero.1 hV) x, (finrank_zero_iff_forall_zero.1 hV) y]⟩
    exact ModuleCat.subsingleton_of_isZero ((isZero_cohomology_point.{u, v} M j).of_iso
      (cohomologyIsoOfHomeomorph .rel M (j + 1) (unitDiskHomeomorphPoint V)
        (unitDiskHomeomorphPoint_preimage V)))
  | succ n ih =>
    have : Nontrivial V := nontrivial_of_finrank_eq_succ hV
    cases i with
    | zero => exact subsingleton_cohomology_unitDisk_zero (norm_unitVector V) M
    | succ j =>
      have := ih (i := j) ↥(ℝ ∙ unitVector V)ᗮ (finrank_orthogonal_unitVector hV)
        (fun h => hi (congrArg (· + 1) h))
      exact (unitDiskSuspension (norm_unitVector V) M j).symm.subsingleton

/-- **The top cohomology of the disk**: for a real inner product space `V` of finite dimension
`n`, `Ȟⁿ(D(V), S(V); M) ≅ M`. For `n = 0` this is `Ȟ⁰(pt; M) ≅ M` (`Cech.pointEquiv`); for
`n + 1` it is the inverse of the suspension isomorphism `Cech.unitDiskSuspension` for the unit
vector `Cech.unitVector V`, followed by the isomorphism for its orthogonal complement. -/
def unitDiskTopEquiv : ∀ (n : ℕ) (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V], finrank ℝ V = n →
      (cohomology PUnit.{1} (UnitDisk V) (unitDiskBoundary V) M n ≃ₗ[R] M)
  | 0, V, _, _, _, hV =>
    haveI : Subsingleton V := ⟨fun x y => by
      rw [(finrank_zero_iff_forall_zero.1 hV) x, (finrank_zero_iff_forall_zero.1 hV) y]⟩
    (cohomologyIsoOfHomeomorph .rel M 0 (unitDiskHomeomorphPoint V)
      (unitDiskHomeomorphPoint_preimage V)).toLinearEquiv.trans (pointEquiv M)
  | n + 1, V, _, _, _, hV =>
    haveI : Nontrivial V := nontrivial_of_finrank_eq_succ hV
    (unitDiskSuspension (norm_unitVector V) M n).symm.trans
      (unitDiskTopEquiv n ↥(ℝ ∙ unitVector V)ᗮ (finrank_orthogonal_unitVector hV))

end Induction

end TopComb.Cech
