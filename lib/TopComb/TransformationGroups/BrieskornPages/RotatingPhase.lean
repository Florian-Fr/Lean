module

public import TopComb.TransformationGroups.BrieskornPages.NeighbourhoodDeformation
public import TopComb.TransformationGroups.BrieskornPages.StarProduct
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Pages of a space with a circle action and an equivariant function

Let the circle act on a compact Hausdorff space `X` and let `g : X → ℂ` be a map with
`g(c x) = c^w g(x)`, `w ≥ 1` (`TopComb.RotatingPhase`). For a set `J ⊆ ℝ` of angles let

`S_J = {x | g(x) = r e^{iθ} for some r ≥ 0, θ ∈ J}` (`TopComb.RotatingPhase.sector`),

the union of the pages over the angles in `J`; all pages contain the set `g = 0`. The rotation by
`s` is `R_s(x) = e^{is/w} x`; it maps `S_J` to `S_{J + s}`.

* `TopComb.RotatingPhase.bijective_restrict_page`: for an interval `[α, β]` with `β < α + 2π` and
  `τ ∈ [α, β]` the restriction `Ȟⁿ(S_{[α,β]}) → Ȟⁿ(S_τ)` is an isomorphism;
* `TopComb.RotatingPhase.rotMap_restrict`: for `z ∈ Ȟⁿ(S_{[α,β]})` one has
  `R_{β-α}^*(z|_{S_β}) = z|_{S_α}`;
* `TopComb.RotatingPhase.starProduct_rot`: the product `x ⋆ y ∈ Ȟᵖ⁺^q⁺¹(X)` of `x ∈ Ȟᵖ(S_J)` and
  `y ∈ Ȟ^q(S_{J'})`, `S_J ∪ S_{J'} = X`, is invariant under the monodromy `R_{2π}^*`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology Real
open scoped unitInterval

namespace TopComb

/-- **A map `g : X → ℂ` with `g(c x) = c^w g(x)`** for an action of the circle on `X`. -/
structure RotatingPhase (X : Type) [TopologicalSpace X] [MulAction Circle X] where
  /-- the function -/
  g : C(X, ℂ)
  /-- the weight -/
  w : ℕ
  w_ne : w ≠ 0
  g_smul : ∀ (c : Circle) x, g (c • x) = (c : ℂ) ^ w * g x

namespace RotatingPhase

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] (B : RotatingPhase X)

/-- **The union of the pages over the angles in `J`.** -/
def sector (J : Set ℝ) : Set X :=
  {x | ∃ r : ℝ, 0 ≤ r ∧ ∃ θ ∈ J, B.g x = r * Complex.exp (θ * Complex.I)}

variable {B}

theorem sector_mono {J J' : Set ℝ} (h : J ⊆ J') : B.sector J ⊆ B.sector J' := by
  rintro x ⟨r, hr, θ, hθ, e⟩
  exact ⟨r, hr, θ, h hθ, e⟩

theorem mem_sector_of_eq_zero {J : Set ℝ} (hJ : J.Nonempty) {x : X} (hx : B.g x = 0) :
    x ∈ B.sector J := by
  obtain ⟨θ, hθ⟩ := hJ
  exact ⟨0, le_rfl, θ, hθ, by rw [hx, Complex.ofReal_zero, zero_mul]⟩

/-- The radius is `|g(x)|`. -/
theorem mem_sector_iff {J : Set ℝ} {x : X} : x ∈ B.sector J ↔
    ∃ θ ∈ J, B.g x = ‖B.g x‖ * Complex.exp (θ * Complex.I) := by
  refine ⟨?_, fun ⟨θ, hθ, e⟩ => ⟨_, norm_nonneg _, θ, hθ, e⟩⟩
  rintro ⟨r, hr, θ, hθ, e⟩
  have hn : ‖B.g x‖ = r := by
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr]
  exact ⟨θ, hθ, by rw [hn]; exact e⟩

theorem exp_add_two_pi (θ : ℝ) : Complex.exp ((θ + 2 * π : ℝ) * Complex.I) =
    Complex.exp (θ * Complex.I) := by
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The pages over `θ` and `θ + 2π` are equal. -/
theorem sector_singleton_add_two_pi (θ : ℝ) : B.sector {θ + 2 * π} = B.sector {θ} := by
  ext x
  simp only [sector, mem_ofPred_eq, mem_singleton_iff, exists_eq_left, exp_add_two_pi]

/-- **A closed interval of length `2π` gives the whole space.** -/
theorem sector_Icc_add_two_pi (α : ℝ) : B.sector (Icc α (α + 2 * π)) = univ := by
  refine eq_univ_of_forall fun x => mem_sector_iff.2 ?_
  obtain ⟨θ, hθ, e⟩ : ∃ θ ∈ Ico α (α + 2 * π), Complex.exp (θ * Complex.I) =
      Complex.exp (Complex.arg (B.g x) * Complex.I) := by
    refine ⟨toIcoMod two_pi_pos α (Complex.arg (B.g x)), toIcoMod_mem_Ico _ _ _, ?_⟩
    have h := self_sub_toIcoDiv_zsmul two_pi_pos α (Complex.arg (B.g x))
    rw [← h]
    push_cast
    rw [sub_mul, Complex.exp_sub]
    have : Complex.exp ((toIcoDiv two_pi_pos α (Complex.arg (B.g x)) • (2 * π : ℝ) : ℝ) *
        Complex.I) = 1 := Complex.exp_eq_one_iff.2 ⟨toIcoDiv two_pi_pos α (Complex.arg (B.g x)), by
      rw [zsmul_eq_mul]
      push_cast
      ring⟩
    push_cast at this
    rw [this, div_one]
  exact ⟨θ, Ico_subset_Icc_self hθ, by rw [e, Complex.norm_mul_exp_arg_mul_I]⟩

theorem sector_union (J J' : Set ℝ) : B.sector J ∪ B.sector J' = B.sector (J ∪ J') := by
  ext x
  simp only [mem_union, mem_sector_iff, or_and_right, exists_or]

/-- **Two complementary closed arcs.** -/
theorem sector_union_eq_univ {α β : ℝ} (h : α ≤ β) (h' : β ≤ α + 2 * π) :
    B.sector (Icc α β) ∪ B.sector (Icc β (α + 2 * π)) = univ := by
  rw [sector_union, Icc_union_Icc_eq_Icc h h', sector_Icc_add_two_pi]

theorem isClosed_sector {J : Set ℝ} (hJ : IsCompact J) : IsClosed (B.sector J) := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  have h : B.sector J = Prod.fst '' {p : X × J | B.g p.1 = ‖B.g p.1‖ *
      Complex.exp ((p.2 : ℝ) * Complex.I)} := by
    ext x
    rw [mem_sector_iff]
    exact ⟨fun ⟨θ, hθ, e⟩ => ⟨(x, ⟨θ, hθ⟩), e, rfl⟩, by
      rintro ⟨p, e, rfl⟩
      exact ⟨p.2, p.2.2, e⟩⟩
  rw [h]
  refine isClosedMap_fst_of_compactSpace _ (isClosed_eq ?_ ?_) <;> fun_prop

/-! ### Rotations -/

section Rotation

variable [ContinuousSMul Circle X]

variable (B) in
/-- **The rotation by the angle `s`**: `R_s(x) = e^{is/w} x`. -/
def rot (s : ℝ) : C(X, X) := ⟨fun x => Circle.exp (s / B.w) • x, continuous_const_smul _⟩

omit [ContinuousSMul Circle X] in
theorem g_exp_smul (s : ℝ) (x : X) :
    B.g (Circle.exp (s / B.w) • x) = Complex.exp (s * Complex.I) * B.g x := by
  have hw : (B.w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 B.w_ne
  rw [B.g_smul, Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  field_simp

theorem mapsTo_rot (s : ℝ) {J J' : Set ℝ} (h : ∀ θ ∈ J, θ + s ∈ J') :
    MapsTo (B.rot s) (B.sector J) (B.sector J') := by
  rintro x ⟨r, hr, θ, hθ, e⟩
  refine ⟨r, hr, θ + s, h θ hθ, ?_⟩
  change B.g (Circle.exp (s / B.w) • x) = _
  rw [g_exp_smul, e]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- The rotation by `2π` preserves every page. -/
theorem mapsTo_rot_two_pi (J : Set ℝ) : MapsTo (B.rot (2 * π)) (B.sector J) (B.sector J) := by
  rintro x ⟨r, hr, θ, hθ, e⟩
  refine ⟨r, hr, θ, hθ, ?_⟩
  change B.g (Circle.exp (2 * π / B.w) • x) = _
  rw [g_exp_smul, e]
  push_cast
  rw [Complex.exp_two_pi_mul_I, one_mul]

variable (B) in
/-- The rotations are homotopic to the identity. -/
def rotHomotopy (s : ℝ) : (ContinuousMap.id X).Homotopy (B.rot s) where
  toFun p := Circle.exp (p.1 * s / B.w) • p.2
  continuous_toFun := by
    have : Continuous fun p : I × X => Circle.exp ((p.1 : ℝ) * s / B.w) :=
      Circle.exp.continuous.comp (by fun_prop)
    exact this.smul continuous_snd
  map_zero_left x := by
    change Circle.exp (((0 : I) : ℝ) * s / B.w) • x = x
    rw [Set.Icc.coe_zero, zero_mul, zero_div, Circle.exp_zero, one_smul]
  map_one_left x := by
    change Circle.exp (((1 : I) : ℝ) * s / B.w) • x = Circle.exp (s / B.w) • x
    rw [Set.Icc.coe_one, one_mul]

variable [CompactSpace X] [T2Space X] {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **A rotation and the inclusion are homotopic** in `S_J` when the angles on the way lie in `J`:
the maps `Ȟⁿ(S_J) → Ȟⁿ(S_{J₀})` are equal. -/
theorem subsetMap_rot_eq {s : ℝ} {J₀ J : Set ℝ} (hJ₀ : IsCompact J₀)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ θ ∈ J₀, θ + t * s ∈ J)
    (h₀ : J₀ ⊆ J) (h₁ : ∀ θ ∈ J₀, θ + s ∈ J)
    (z : Cech.cohomology PUnit.{1} ↥(B.sector J) (Subtype.val ⁻¹' ∅) M n) :
    Cech.subsetMap M n (B.rot s) (mapsTo_rot s h₁) z =
      (Cech.subsetRestrict ∅ M n (sector_mono h₀)).hom z := by
  have : CompactSpace ↥(B.sector J₀) :=
    isCompact_iff_compactSpace.1 (isClosed_sector hJ₀).isCompact
  let f₀ : C(↥(B.sector J₀), ↥(B.sector J)) := ⟨_, continuous_inclusion (sector_mono h₀)⟩
  let f₁ : C(↥(B.sector J₀), ↥(B.sector J)) := ⟨_, (B.rot s).continuous.restrict (mapsTo_rot s h₁)⟩
  let H : f₀.Homotopy f₁ :=
    { toFun := fun p => ⟨B.rotHomotopy s (p.1, p.2.1),
        mapsTo_rot (p.1 * s) (h _ p.1.2.1 p.1.2.2) p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext ((B.rotHomotopy s).map_zero_left x.1)
      map_one_left := fun x => Subtype.ext ((B.rotHomotopy s).map_one_left x.1) }
  have e := Cech.cohomologyMap_eq_of_homotopy (k := .rel) (M := M) (n := n) H
    (A := Subtype.val ⁻¹' ∅) (B := Subtype.val ⁻¹' ∅) (fun _ _ hx => hx) (fun _ hx => hx)
    (fun _ hx => hx)
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) z).symm

/-- **Transport of classes along an arc is the inverse of a rotation**: for `z ∈ Ȟⁿ(S_{[α,β]})`,
`R_{β-α}^*(z|_{S_β}) = z|_{S_α}`. -/
theorem rotMap_restrict {α β : ℝ} (h : α ≤ β)
    (z : Cech.cohomology PUnit.{1} ↥(B.sector (Icc α β)) (Subtype.val ⁻¹' ∅) M n) :
    Cech.subsetMap M n (B.rot (β - α))
        (mapsTo_rot (B := B) (β - α) (J := {α}) (J' := {β}) (by simp))
        ((Cech.subsetRestrict ∅ M n
          (sector_mono (singleton_subset_iff.2 (right_mem_Icc.2 h)))).hom z) =
      (Cech.subsetRestrict ∅ M n (sector_mono (singleton_subset_iff.2 (left_mem_Icc.2 h)))).hom
        z := by
  rw [← subsetMap_rot_eq (B := B) M n (s := β - α) (J₀ := {α}) (J := Icc α β)
    isCompact_singleton ?_
    (singleton_subset_iff.2 (left_mem_Icc.2 h)) (by simp [h])]
  · exact Cech.cohomologyMap_apply_comp _ _ _ (fun _ => rfl) _ _ _ z
  · intro t h₀ h₁ θ hθ
    rw [mem_singleton_iff.1 hθ]
    have : 0 ≤ β - α := sub_nonneg.2 h
    exact ⟨by nlinarith, by nlinarith⟩

end Rotation

/-! ### Deformation of an arc into the neighbourhoods of a page -/

section Deformation

variable [ContinuousSMul Circle X] [CompactSpace X] [T2Space X]

/-- The angle from the middle of an arc. -/
theorem arg_mul_exp_neg {r θ μ : ℝ} (hr : 0 < r) (h : |θ - μ| < π) :
    Complex.arg (r * Complex.exp (θ * Complex.I) * Complex.exp (-μ * Complex.I)) = θ - μ := by
  have e : (r : ℂ) * Complex.exp (θ * Complex.I) * Complex.exp (-μ * Complex.I) =
      r * (Complex.cos ((θ - μ : ℝ)) + Complex.sin ((θ - μ : ℝ)) * Complex.I) := by
    rw [← Complex.exp_mul_I, mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [e]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩

variable (B) in
/-- The amount of rotation: `min(|g x| / ε, 1)` times the angle from `g x` to `τ`, for an arc with
the middle `μ`. -/
def turn (ε μ τ : ℝ) (x : X) : ℝ :=
  min (‖B.g x‖ / ε) 1 * (τ - μ - Complex.arg (B.g x * Complex.exp (-μ * Complex.I)))

omit [ContinuousSMul Circle X] [CompactSpace X] [T2Space X] in
theorem turn_eq {ε μ τ θ r : ℝ} (hr : 0 < r) (h : |θ - μ| < π) {x : X}
    (hx : B.g x = r * Complex.exp (θ * Complex.I)) :
    B.turn ε μ τ x = min (r / ε) 1 * (τ - θ) := by
  rw [turn, hx, arg_mul_exp_neg hr h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr.le]
  ring

variable {α β : ℝ}

theorem abs_sub_middle_lt (hβ : β < α + 2 * π) {θ : ℝ} (hθ : θ ∈ Icc α β) :
    |θ - (α + β) / 2| < π :=
  abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

omit [ContinuousSMul Circle X] [T2Space X] in
theorem continuous_turn (hβ : β < α + 2 * π) {ε : ℝ} (hε : 0 < ε) (τ : ℝ) :
    Continuous fun x : ↥(B.sector (Icc α β)) => B.turn ε ((α + β) / 2) τ x := by
  set μ := (α + β) / 2 with hμ
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hg : Continuous fun x : ↥(B.sector (Icc α β)) => B.g x.1 := by fun_prop
  have hm : Continuous fun x : ↥(B.sector (Icc α β)) => min (‖B.g x.1‖ / ε) 1 := by fun_prop
  by_cases hx : B.g x.1 = 0
  · have h0 : B.turn ε μ τ x.1 = 0 := by
      rw [turn, hx, norm_zero, zero_div, min_eq_left zero_le_one, zero_mul]
    change Filter.Tendsto _ _ (𝓝 (B.turn ε μ τ x.1))
    rw [h0]
    refine squeeze_zero_norm (a := fun y => min (‖B.g y.1‖ / ε) 1 * (|τ - μ| + π)) (fun y => ?_) ?_
    · have h1 : 0 ≤ min (‖B.g y.1‖ / ε) 1 := le_min (by positivity) zero_le_one
      rw [turn, norm_mul, Real.norm_of_nonneg h1, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (add_le_add_right (Complex.abs_arg_le_pi _) _)) h1
    · have := (hm.tendsto x).mul_const (|τ - μ| + π)
      rwa [hx, norm_zero, zero_div, min_eq_left zero_le_one, zero_mul] at this
  · refine hm.continuousAt.mul (continuousAt_const.sub ?_)
    refine ContinuousAt.comp (g := Complex.arg) ?_ (hg.mul continuous_const).continuousAt
    refine Complex.continuousAt_arg ?_
    obtain ⟨θ, hθ, e⟩ := mem_sector_iff.1 x.2
    have hr : 0 < ‖B.g x.1‖ := norm_pos_iff.2 hx
    have h1 := abs_sub_middle_lt hβ hθ
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, mul_ne_zero hx (Complex.exp_ne_zero _)⟩
    rw [e, arg_mul_exp_neg hr h1]
    exact (abs_lt.1 h1).2.ne

omit [T2Space X] in
theorem hasNeighbourhoodDeformations_page (hβ : β < α + 2 * π) {τ : ℝ} (hτ : τ ∈ Icc α β) :
    Cech.HasNeighbourhoodDeformations
      (Subtype.val ⁻¹' B.sector {τ} : Set ↥(B.sector (Icc α β))) := by
  intro U hU hFU
  have hcl : IsClosed (B.sector (Icc α β)) := isClosed_sector isCompact_Icc
  have : CompactSpace ↥(B.sector (Icc α β)) := isCompact_iff_compactSpace.1 hcl.isCompact
  have hg : Continuous fun x : ↥(B.sector (Icc α β)) => ‖B.g x.1‖ := by fun_prop
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ x ∈ Uᶜ, ε ≤ ‖B.g x.1‖ := by
    rcases Uᶜ.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x₀, hx₀, hm⟩ := hU.isClosed_compl.isCompact.exists_isMinOn h hg.continuousOn
      refine ⟨_, norm_pos_iff.2 fun h0 => hx₀ (hFU ?_), fun x hx => hm hx⟩
      exact mem_sector_of_eq_zero (singleton_nonempty τ) h0
  set μ := (α + β) / 2 with hμ
  have ht := continuous_turn (B := B) hβ hε τ
  -- the angle after the rotation
  have key : ∀ (t : I) (x : ↥(B.sector (Icc α β))),
      Circle.exp (t * B.turn ε μ τ x.1 / B.w) • x.1 ∈ B.sector (Icc α β) := fun t x => by
    obtain ⟨θ, hθ, e⟩ := mem_sector_iff.1 x.2
    rcases eq_or_ne (B.g x.1) 0 with h0 | h0
    · exact mem_sector_of_eq_zero ⟨τ, hτ⟩ (by rw [g_exp_smul, h0, mul_zero])
    · have hr : 0 < ‖B.g x.1‖ := norm_pos_iff.2 h0
      rw [turn_eq hr (abs_sub_middle_lt hβ hθ) e]
      set m := min (‖B.g x.1‖ / ε) 1
      have hm0 : 0 ≤ m := le_min (by positivity) zero_le_one
      have hm1 : m ≤ 1 := min_le_right _ _
      refine mapsTo_rot (J := {θ}) (t * (m * (τ - θ))) ?_ ⟨_, norm_nonneg _, θ, rfl, e⟩
      rintro _ rfl
      have h1 : 0 ≤ t * m := mul_nonneg t.2.1 hm0
      have h2 : t * m ≤ 1 := by nlinarith [t.2.1, t.2.2]
      rw [← mul_assoc]
      exact ⟨by nlinarith [hθ.1, hτ.1], by nlinarith [hθ.2, hτ.2]⟩
  let H' : I × ↥(B.sector (Icc α β)) → ↥(B.sector (Icc α β)) := fun p => ⟨_, key p.1 p.2⟩
  have hH' : Continuous H' := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul (Circle.exp.continuous.comp ?_) (by fun_prop)
    exact ((continuous_subtype_val.comp continuous_fst).mul (ht.comp continuous_snd)).div_const _
  refine ⟨⟨fun x => H' (1, x), hH'.comp (by fun_prop)⟩,
    { toFun := H'
      continuous_toFun := hH'
      map_zero_left := fun x => Subtype.ext (by
        change Circle.exp (((0 : I) : ℝ) * B.turn ε μ τ x.1 / B.w) • x.1 = x.1
        rw [Set.Icc.coe_zero, zero_mul, zero_div, Circle.exp_zero, one_smul])
      map_one_left := fun x => rfl }, fun t x hx => ?_, fun x => ?_⟩
  · -- points of the page `τ` do not move
    have h0 : B.turn ε μ τ x.1 = 0 := by
      obtain ⟨θ, rfl, e⟩ := mem_sector_iff.1 hx
      rcases eq_or_ne (B.g x.1) 0 with h0 | h0
      · rw [turn, h0, norm_zero, zero_div, min_eq_left zero_le_one, zero_mul]
      · rw [turn_eq (norm_pos_iff.2 h0) (abs_sub_middle_lt hβ hτ) e, sub_self, mul_zero]
    change Circle.exp (t * B.turn ε μ τ x.1 / B.w) • x.1 ∈ B.sector {τ}
    rw [h0, mul_zero, zero_div, Circle.exp_zero, one_smul]
    exact hx
  · by_contra hU'
    have h1 := hεU _ hU'
    have h2 : ‖B.g (H' (1, x)).1‖ = ‖B.g x.1‖ := by
      change ‖B.g (Circle.exp (((1 : I) : ℝ) * B.turn ε μ τ x.1 / B.w) • x.1)‖ = _
      rw [g_exp_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    change ε ≤ ‖B.g (H' (1, x)).1‖ at h1
    rw [h2] at h1
    refine hU' (hFU ?_)
    obtain ⟨θ, hθ, e⟩ := mem_sector_iff.1 x.2
    have hr : 0 < ‖B.g x.1‖ := hε.trans_le h1
    change Circle.exp (((1 : I) : ℝ) * B.turn ε μ τ x.1 / B.w) • x.1 ∈ B.sector {τ}
    rw [turn_eq hr (abs_sub_middle_lt hβ hθ) e, min_eq_right ((one_le_div hε).2 h1), one_mul,
      Set.Icc.coe_one, one_mul]
    exact mapsTo_rot (J := {θ}) (τ - θ) (by simp) ⟨_, norm_nonneg _, θ, rfl, e⟩

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **The restriction from an arc of pages to a page is an isomorphism**: for `β < α + 2π` and
`τ ∈ [α, β]`, `Ȟⁿ(S_{[α,β]}; M) ≅ Ȟⁿ(S_τ; M)`. -/
theorem bijective_restrict_page (hβ : β < α + 2 * π) {τ : ℝ} (hτ : τ ∈ Icc α β) :
    Function.Bijective (Cech.subsetRestrict ∅ M n
      (sector_mono (B := B) (singleton_subset_iff.2 hτ))).hom :=
  Cech.bijective_subsetRestrict_of_deformations M n (isClosed_sector isCompact_Icc)
    (isClosed_sector isCompact_singleton) _ (hasNeighbourhoodDeformations_page hβ hτ)

/-- **The restriction from an arc of pages to a smaller arc is an isomorphism.** -/
theorem bijective_restrict_arc {α' β' : ℝ} (hβ : β < α + 2 * π) (h : α' ≤ β')
    (hα : α ≤ α') (hβ' : β' ≤ β) :
    Function.Bijective (Cech.subsetRestrict ∅ M n
      (sector_mono (B := B) (Icc_subset_Icc hα hβ'))).hom := by
  have h₁ := bijective_restrict_page (B := B) M n (α := α') (β := β') (by linarith)
    (left_mem_Icc.2 h)
  have h₂ := bijective_restrict_page (B := B) M n hβ (τ := α') ⟨hα, h.trans hβ'⟩
  refine (Function.Bijective.of_comp_iff' h₁ _).1 ?_
  convert h₂ using 1
  exact funext fun z => Cech.subsetRestrict_apply_apply _ _ z

end Deformation

/-! ### Invariance of the product under the monodromy -/

section Star

variable [ContinuousSMul Circle X] [CompactSpace X] [T2Space X] {R : Type} [CommRing R] {p q : ℕ}
  {J J' : Set ℝ}

/-- **The product `x ⋆ y` of classes on two complementary arcs is invariant under the monodromy**
`R_{2π}^*`. -/
theorem starProduct_rot (hJ : IsCompact J) (hJ' : IsCompact J')
    (hu : B.sector J ∪ B.sector J' = univ)
    (x : Cech.cohomology PUnit.{1} ↥(B.sector J) (Subtype.val ⁻¹' ∅)
      (Smith.fieldCoeff.{0, 0} R) p)
    (y : Cech.cohomology PUnit.{1} ↥(B.sector J') (Subtype.val ⁻¹' ∅)
      (Smith.fieldCoeff.{0, 0} R) q) :
    Cech.starProduct R (isClosed_sector hJ) (isClosed_sector hJ') p q
        (Cech.subsetMap _ p (B.rot (2 * π)) (mapsTo_rot_two_pi J) x)
        (Cech.subsetMap _ q (B.rot (2 * π)) (mapsTo_rot_two_pi J') y) =
      Cech.starProduct R (isClosed_sector hJ) (isClosed_sector hJ') p q x y := by
  rw [← Cech.starProduct_map (isClosed_sector hJ) (isClosed_sector hJ') _ _ (B.rot (2 * π))
    (mapsTo_rot_two_pi J) (mapsTo_rot_two_pi J')]
  set S := B.sector J ∪ B.sector J' with hS
  have hmem : ∀ x : X, x ∈ S := fun x => hu ▸ mem_univ x
  have : CompactSpace ↥S := isCompact_iff_compactSpace.1
    ((isClosed_sector hJ).union (isClosed_sector hJ')).isCompact
  let f₁ : C(↥S, ↥S) := ⟨_, (B.rot (2 * π)).continuous.restrict
    ((mapsTo_rot_two_pi J).union_union (mapsTo_rot_two_pi J'))⟩
  let H : (ContinuousMap.id ↥S).Homotopy f₁ :=
    { toFun := fun p => ⟨B.rotHomotopy (2 * π) (p.1, p.2.1), hmem _⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext ((B.rotHomotopy (2 * π)).map_zero_left x.1)
      map_one_left := fun x => Subtype.ext ((B.rotHomotopy (2 * π)).map_one_left x.1) }
  have e := Cech.cohomologyMap_eq_of_homotopy (k := .rel) (M := Smith.fieldCoeff.{0, 0} R)
    (n := p + q + 1) H (A := Subtype.val ⁻¹' ∅) (B := Subtype.val ⁻¹' ∅) (fun _ _ hx => hx)
    (fun _ hx => hx) (fun _ hx => hx)
  have e' := Cech.cohomologyMap_eq_id .rel (Smith.fieldCoeff.{0, 0} R) (p + q + 1)
    (ContinuousMap.id ↥S).continuous (fun _ _ => rfl) rfl (A := Subtype.val ⁻¹' ∅)
    (fun _ hx => hx)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.symm.trans e')) _

end Star

end RotatingPhase

end TopComb
