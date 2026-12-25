module

public import TopComb.TransformationGroups.BrieskornPages.ComplementaryArcs
public import TopComb.TransformationGroups.BrieskornPages.ShearCoordinates

/-!
# The product on the pages of a Brieskorn manifold is not zero

Let `W_a ⊆ ℂ^ι` be a Brieskorn manifold with `m + 2` coordinates, `m ≥ 1`, `z_k` a coordinate with
`a_k = 2` and `S_J` the union of the pages over the angles in `J`. If the exponents are among
`2, 3, 5` and one exponent `a_u`, `u ≠ k`, is prime to all the others, then for all
`α < β < α + 2π` there are classes `x ∈ Ȟᵐ(S_{[α,β]}; ℚ)` and `y ∈ Ȟᵐ(S_{[β,α+2π]}; ℚ)` with
`x ⋆ y = δ(x ∪ y) ≠ 0` in `Ȟ²ᵐ⁺¹(W_a; ℚ)` (`TopComb.Brieskorn.isLinked`).

The proof: `(u, z) ↦ u` is, up to homotopy, the orbit map `W_a → S²ᵐ⁺¹` of the involution
`z ↦ -z`, hence injective in rational cohomology (`TopComb.Brieskorn.injective_projMap`). The
adapted coordinates `φ : ℂⁿ → ℝⁿ × ℝⁿ` of `TopComb.exists_adapted_homeomorph` map the parts of `W_a`
with `Im z² ≤ 0` and `Im z² ≥ 0` into the two parts of the join `S²ᵐ⁺¹ = Sᵐ * Sᵐ`, where the
product of the two generators is not zero. This gives the linking of the union of the quadrants
two and four with the union of the quadrants one and three, and
`TopComb.RotatingPhase.isLinked_of_quadrants` passes to complementary arcs.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Module Metric MulAction Real
open scoped unitInterval

namespace TopComb.Brieskorn

/-! ### The radial homotopy equivalence -/

section Radial

variable (κ : Type) [Fintype κ]

/-- The points `u ≠ 0` of `ℂ^κ`. -/
abbrev Punctured : Type := {u : EuclideanSpace ℂ κ // u ≠ 0}

/-- The inclusion of the unit sphere. -/
def sphereIncl : C(sphere (0 : EuclideanSpace ℂ κ) 1, Punctured κ) where
  toFun s := ⟨s.1, ne_zero_of_mem_unit_sphere s⟩
  continuous_toFun := by fun_prop

/-- The radial projection to the unit sphere. -/
def radial : C(Punctured κ, sphere (0 : EuclideanSpace ℂ κ) 1) where
  toFun u := ⟨‖u.1‖⁻¹ • u.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 u.2)]⟩
  continuous_toFun := by
    have h : Continuous fun u : Punctured κ => u.1 := continuous_subtype_val
    exact ((h.norm.inv₀ fun u => norm_ne_zero_iff.2 u.2).smul h).subtype_mk _

/-- The radial homotopy. -/
def radialHomotopy :
    (ContinuousMap.id (Punctured κ)).Homotopy ((sphereIncl κ).comp (radial κ)) where
  toFun p := ⟨(1 - (p.1 : ℝ) + p.1 * ‖p.2.1‖⁻¹) • p.2.1, by
    have hn : 0 < ‖p.2.1‖ := norm_pos_iff.2 p.2.2
    refine smul_ne_zero (ne_of_gt ?_) p.2.2
    rcases p.1.2.2.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg p.1.2.1 (inv_pos.2 hn).le)
    · rw [h, sub_self, zero_add, one_mul]
      exact inv_pos.2 hn⟩
  continuous_toFun := by
    have h : Continuous fun p : I × Punctured κ => ‖p.2.1‖⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => norm_ne_zero_iff.2 p.2.2
    fun_prop
  map_zero_left u := Subtype.ext (by
    change (1 - ((0 : I) : ℝ) + ((0 : I) : ℝ) * _) • u.1 = u.1
    rw [Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul])
  map_one_left u := Subtype.ext (by
    change (1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) * ‖u.1‖⁻¹) • u.1 = ‖u.1‖⁻¹ • u.1
    rw [Set.Icc.coe_one, sub_self, zero_add, one_mul])

theorem bijective_sphereIncl {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ) :
    Function.Bijective (Cech.cohomologyMap .rel M n (sphereIncl κ).continuous
      (Cech.punit_equivariant _) (A := ∅) (B := ∅) (empty_subset _)).hom :=
  Cech.bijective_cohomologyMap_of_homotopyInverse M n (sphereIncl κ) (radial κ)
    (radialHomotopy κ) (fun s => Subtype.ext (by
      change ‖s.1‖⁻¹ • s.1 = s.1
      rw [norm_eq_of_mem_sphere, inv_one, one_smul])) rfl rfl _

end Radial

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} (ha : ∀ i, 0 < a i) (k : ι)

/-! ### The projection `W_a → ℂ^{ι - k} ∖ 0` -/

/-- **The projection** `z ↦ (zⱼ)_{j ≠ k}`. -/
def projMap : C(Brieskorn a, Punctured {j // j ≠ k}) where
  toFun z := ⟨proj k z, proj_ne_zero ha k z⟩
  continuous_toFun := ((continuous_proj k).comp continuous_subtype_val).subtype_mk _

/-- The orbit map to the unit sphere. -/
def orbitMap : C(Brieskorn a, sphere (0 : EuclideanSpace ℂ {j // j ≠ k}) 1) where
  toFun z := ⟨orbitFun a k z, mem_sphere_zero_iff_norm.2 (norm_orbitFun ha k z)⟩
  continuous_toFun := (continuous_orbitFun ha k).subtype_mk _

/-- **The projection is homotopic to the orbit map**, by the weighted scaling. -/
def projHomotopy : (projMap ha k).Homotopy ((sphereIncl _).comp (orbitMap ha k)) := by
  let T : Brieskorn a → ℝ := fun z => normTime (projWeight a k) (proj k (z : EuclideanSpace ℂ ι))
  have hT : ∀ z, 0 < T z := fun z => normTime_pos (projWeight_ne_zero ha k) (proj_ne_zero ha k z)
  have hp : Continuous fun z : Brieskorn a => proj k (z : EuclideanSpace ℂ ι) :=
    (continuous_proj k).comp continuous_subtype_val
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun z =>
    (continuousAt_normTime (projWeight_ne_zero ha k) (proj_ne_zero ha k z)).comp
      (f := fun z : Brieskorn a => proj k (z : EuclideanSpace ℂ ι)) hp.continuousAt
  exact
    { toFun := fun p => ⟨wscale (projWeight a k) (1 - (p.1 : ℝ) + p.1 * T p.2) (proj k p.2), by
        have hc : 0 < 1 - (p.1 : ℝ) + p.1 * T p.2 := by
          rcases p.1.2.2.lt_or_eq with h | h
          · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg p.1.2.1 (hT _).le)
          · rw [h, sub_self, zero_add, one_mul]
            exact hT _
        intro h
        have h₂ := congrArg (wscale (projWeight a k) (1 - (p.1 : ℝ) + p.1 * T p.2)⁻¹) h
        rw [wscale_wscale, inv_mul_cancel₀ hc.ne', wscale_one, wscale_zero] at h₂
        exact proj_ne_zero ha k p.2 h₂⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ((continuous_wscale _).comp (Continuous.prodMk ?_
          (hp.comp continuous_snd))) _
        fun_prop
      map_zero_left := fun z => Subtype.ext (by
        change wscale _ (1 - ((0 : I) : ℝ) + ((0 : I) : ℝ) * T z) _ = proj k _
        rw [Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, wscale_one])
      map_one_left := fun z => Subtype.ext (by
        change wscale _ (1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) * T z) _ = orbitFun a k z
        rw [Set.Icc.coe_one, sub_self, zero_add, one_mul]
        rfl) }

variable (n : ℕ)

/-- **The orbit map is injective in rational cohomology**, by the transfer. -/
theorem injective_orbitMap : Function.Injective (Cech.cohomologyMap .rel
    (Smith.fieldCoeff.{0, 0} ℚ) n (orbitMap ha k).continuous (Cech.punit_equivariant _)
      (A := ∅) (B := ∅) (empty_subset _)).hom := by
  have : NeZero (a k) := ⟨(ha k).ne'⟩
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  let e := Cech.cohomologyIsoOfHomeomorph .rel (Smith.fieldCoeff.{0, 0} ℚ) n
    (orbitHomeomorph ha k) (A := Quotient.mk (orbitRel (CoordRoots a k) (Brieskorn a)) '' ∅)
      (B := ∅) (by rw [image_empty, preimage_empty])
  have h₁ : (Cech.quotientProjCohomologyMap (CoordRoots a k) (X := Brieskorn a) ∅
      (Smith.fieldCoeff.{0, 0} ℚ) n).hom (e.toLinearEquiv y) = 0 := by
    refine Eq.trans ?_ hy
    exact Cech.cohomologyMap_apply_comp (B := ∅) (B' := ∅) _ _ _ (fun _ => rfl) _ _ _ y
  have h₂ := Cech.transferCohomology_quotientProjCohomologyMap (G := CoordRoots a k)
    (Smith.fieldCoeff.{0, 0} ℚ) n (Cech.smul_emptySet_subset (X := Brieskorn a))
    (e.toLinearEquiv y)
  rw [h₁, map_zero] at h₂
  have h₃ := (_root_.smul_eq_zero.1 h₂.symm).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  exact (map_eq_zero_iff _ e.toLinearEquiv.injective).1 h₃

/-- **The projection is injective in rational cohomology.** -/
theorem injective_projMap : Function.Injective (Cech.cohomologyMap .rel
    (Smith.fieldCoeff.{0, 0} ℚ) n (projMap ha k).continuous (Cech.punit_equivariant _)
      (A := ∅) (B := ∅) (empty_subset _)).hom := by
  have e := Cech.cohomologyMap_eq_of_homotopy (k := .rel) (M := Smith.fieldCoeff.{0, 0} ℚ)
    (n := n) (projHomotopy ha k) (A := ∅) (B := ∅) (fun _ _ hx => hx) (empty_subset _)
    (empty_subset _)
  have h : ⇑(Cech.cohomologyMap .rel (Smith.fieldCoeff.{0, 0} ℚ) n (projMap ha k).continuous
      (Cech.punit_equivariant _) (A := ∅) (B := ∅) (empty_subset _)).hom =
      ⇑(Cech.cohomologyMap .rel (Smith.fieldCoeff.{0, 0} ℚ) n (orbitMap ha k).continuous
        (Cech.punit_equivariant _) (A := ∅) (B := ∅) (empty_subset _)).hom ∘
      ⇑(Cech.cohomologyMap .rel (Smith.fieldCoeff.{0, 0} ℚ) n
        (sphereIncl {j // j ≠ k}).continuous (Cech.punit_equivariant _) (A := ∅) (B := ∅)
        (empty_subset _)).hom := funext fun x =>
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) x).trans
      (Cech.cohomologyMap_apply_comp (B := ∅) (B₁ := ∅) (B' := ∅) (orbitMap ha k).continuous
        (sphereIncl _).continuous ((sphereIncl _).comp (orbitMap ha k)).continuous
        (fun _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _) x).symm
  rw [h]
  exact (injective_orbitMap ha k n).comp (bijective_sphereIncl _ _ n).1

/-! ### The linking -/

include ha in
/-- **The rational cohomology of `W_a` in the middle degrees vanishes** if an exponent is prime to
all others. -/
theorem subsingleton_cohomology_rat {u : ι} (hu : ∀ j, j ≠ u → Nat.Coprime (a u) (a j))
    (hι : 2 ≤ Fintype.card ι) {i : ℕ} (hi0 : 0 < i) (hi : i < 2 * (Fintype.card ι - 1) - 1) :
    Subsingleton (Cech.cohomology PUnit.{1} (Brieskorn a) ∅ (Smith.fieldCoeff.{0, 0} ℚ) i) := by
  refine (rank_zero_iff (R := ℚ)).1 ((Cech.rank_rat_eq_rank_int _ ∅ i).trans ?_)
  refine rank_eq_zero_iff.2 fun x => ⟨(a u : ℤ), Nat.cast_ne_zero.2 (ha u).ne', ?_⟩
  refine Eq.trans ?_ (smul_eq_zero ha hu hι hi0 hi x)
  exact Nat.cast_smul_eq_nsmul ℤ (a u) x

/-- On a compact set where `f ≠ 0`, `g` is bounded by a multiple of `f`. -/
theorem exists_mul_norm_le {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {K : Set X} (hK : IsCompact K) {f g : X → E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ K, f x ≠ 0) : ∃ ε > 0, ∀ x ∈ K, ε * ‖g x‖ ≤ ‖f x‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf.norm.continuousOn
  obtain ⟨x₁, hx₁, hmax⟩ := hK.exists_isMaxOn hne hg.norm.continuousOn
  have h₀ : 0 < ‖f x₀‖ := norm_pos_iff.2 (h x₀ hx₀)
  have h₁ : 0 < ‖g x₁‖ + 1 := by positivity
  refine ⟨‖f x₀‖ / (‖g x₁‖ + 1), div_pos h₀ h₁, fun x hx => ?_⟩
  refine le_trans ?_ (hmin hx)
  rw [div_mul_eq_mul_div, div_le_iff₀ h₁]
  have : ‖g x‖ ≤ ‖g x₁‖ := hmax hx
  exact mul_le_mul_of_nonneg_left (by linarith) h₀.le

/-- The sign of `Im z_k²` on the pages of the arc `[α, β]`. -/
theorem im_sq_eq {J : Set ℝ} {z : Brieskorn a} (hz : z ∈ (phase a ha k).sector J) :
    ∃ θ ∈ J, ((z : EuclideanSpace ℂ ι) k ^ 2).im =
      ‖(z : EuclideanSpace ℂ ι) k‖ ^ 2 * Real.sin (2 * θ) := by
  obtain ⟨θ, hθ, e⟩ := RotatingPhase.mem_sector_iff.1 hz
  refine ⟨θ, hθ, ?_⟩
  change (z : EuclideanSpace ℂ ι) k = ‖(z : EuclideanSpace ℂ ι) k‖ * _ at e
  rw [congrArg (· ^ 2) e, mul_pow, ← Complex.ofReal_pow, Complex.im_ofReal_mul,
    ← Complex.exp_nat_mul]
  congr 1
  rw [show ((2 : ℕ) : ℂ) * (θ * Complex.I) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

/-- **Complementary arcs of pages are linked**: let `W_a` have `m + 2` coordinates, `m ≥ 1`, with
exponents `2, 3, 5` (in general, exponents with `TopComb.HasSignShear`), let `a_k = 2`, and let one
exponent be prime to all others. Then for `α < β < α + 2π` there are classes
`x ∈ Ȟᵐ(S_{[α,β]}; ℚ)` and `y ∈ Ȟᵐ(S_{[β,α+2π]}; ℚ)` with `δ(x ∪ y) ≠ 0` in `Ȟ²ᵐ⁺¹(W_a; ℚ)`. -/
theorem isLinked (hs : ∀ j, HasSignShear (a j)) (hk : a k = 2) {u : ι}
    (hu : ∀ j, j ≠ u → Nat.Coprime (a u) (a j)) {m : ℕ} (hm : m ≠ 0)
    (hι : Fintype.card ι = m + 2) {α β : ℝ} (hα : α < β) (hβ : β < α + 2 * π) :
    (phase a ha k).IsLinked ℚ m α β := by
  have hπ := pi_pos
  obtain ⟨φ, h0, h₁, h₂⟩ := exists_adapted_homeomorph (κ := {j // j ≠ k}) (a := fun j => a j.1)
    (fun j => hs j.1) (card_ne k hι)
  -- the map to the pairs `(v₁, v₂) ≠ 0`
  let φ' : Punctured {j // j ≠ k} ≃ₜ JoinModel.T m := φ.subtype fun u => by
    rw [← h0, φ.injective.ne_iff]
  let q : C(Brieskorn a, JoinModel.T m) := (φ' : C(_, _)).comp (projMap ha k)
  have hq : Function.Injective (Cech.cohomologyMap .rel (Smith.fieldCoeff.{0, 0} ℚ) (m + m + 1)
      q.continuous (Cech.punit_equivariant _) (A := ∅) (B := ∅) (empty_subset _)).hom := by
    let e := Cech.cohomologyIsoOfHomeomorph .rel (Smith.fieldCoeff.{0, 0} ℚ) (m + m + 1) φ'
      (A := ∅) (B := ∅) rfl
    have h : ⇑(Cech.cohomologyMap .rel (Smith.fieldCoeff.{0, 0} ℚ) (m + m + 1)
        q.continuous (Cech.punit_equivariant _) (A := ∅) (B := ∅) (empty_subset _)).hom =
        ⇑(Cech.cohomologyMap .rel (Smith.fieldCoeff.{0, 0} ℚ) (m + m + 1)
          (projMap ha k).continuous (Cech.punit_equivariant _) (A := ∅) (B := ∅)
          (empty_subset _)).hom ∘ e.toLinearEquiv := funext fun x =>
      (Cech.cohomologyMap_apply_comp (B := ∅) (B₁ := ∅) (B' := ∅) (projMap ha k).continuous
        φ'.continuous q.continuous (fun _ => rfl) (empty_subset _) (empty_subset _)
        (empty_subset _) x).symm
    rw [h]
    exact (injective_projMap ha k _).comp e.toLinearEquiv.injective
  -- the signs
  have hsum : ∀ z : Brieskorn a, (∑ j : {j // j ≠ k}, proj k (z : EuclideanSpace ℂ ι) j ^
      a j.1).im = -((z : EuclideanSpace ℂ ι) k ^ 2).im := fun z => by
    have := congrArg Complex.im (sum_pow_eq_zero z)
    rw [sum_split k, hk, Complex.add_im, Complex.zero_im] at this
    linarith
  have hc : Continuous fun z : Brieskorn a => ((z : EuclideanSpace ℂ ι) k ^ 2).im :=
    Complex.continuous_im.comp (((phase a ha k).g.continuous).pow 2)
  have hK₁ : IsCompact {z : Brieskorn a | ((z : EuclideanSpace ℂ ι) k ^ 2).im ≤ 0} :=
    (isClosed_le hc continuous_const).isCompact
  have hK₂ : IsCompact {z : Brieskorn a | 0 ≤ ((z : EuclideanSpace ℂ ι) k ^ 2).im} :=
    (isClosed_le continuous_const hc).isCompact
  obtain ⟨ε₁, hε₁, hb₁⟩ := exists_mul_norm_le hK₁ (f := fun z => (q z).1.1)
    (g := fun z => (q z).1.2) (by fun_prop) (by fun_prop) fun z hz =>
      h₁ _ (proj_ne_zero ha k z) ((neg_nonneg.2 hz).trans_eq (hsum z).symm)
  obtain ⟨ε₂, hε₂, hb₂⟩ := exists_mul_norm_le hK₂ (f := fun z => (q z).1.2)
    (g := fun z => (q z).1.1) (by fun_prop) (by fun_prop) fun z hz =>
      h₂ _ (proj_ne_zero ha k z) ((hsum z).trans_le (neg_nonpos.2 hz))
  set ε := min (min ε₁ ε₂) 1 with hε
  have hε0 : 0 < ε := lt_min (lt_min hε₁ hε₂) one_pos
  have hεle₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hεle₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨x, y, hxy⟩ := JoinModel.exists_starProduct_ne_zero hm hε0 (min_le_right _ _)
  set B := phase a ha k
  have hP : MapsTo q (B.sector (Icc (π / 2) π) ∪ B.sector (Icc (3 * π / 2) (2 * π)))
      (JoinModel.P m ε) := fun z hz => by
    refine le_trans (mul_le_mul_of_nonneg_right hεle₁ (norm_nonneg _)) (hb₁ z ?_)
    change ((z : EuclideanSpace ℂ ι) k ^ 2).im ≤ 0
    rcases hz with hz | hz <;> obtain ⟨θ, hθ, e⟩ := im_sq_eq ha k hz <;> rw [e] <;>
      refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
    · rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hθ.2]) (by linarith [hθ.1])
    · rw [← Real.sin_sub_two_pi, ← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hθ.2]) (by linarith [hθ.1])
  have hQ : MapsTo q (B.sector (Icc 0 (π / 2)) ∪ B.sector (Icc π (3 * π / 2)))
      (JoinModel.Q m ε) := fun z hz => by
    refine le_trans (mul_le_mul_of_nonneg_right hεle₂ (norm_nonneg _)) (hb₂ z ?_)
    change 0 ≤ ((z : EuclideanSpace ℂ ι) k ^ 2).im
    rcases hz with hz | hz <;> obtain ⟨θ, hθ, e⟩ := im_sq_eq ha k hz <;> rw [e] <;>
      refine mul_nonneg (sq_nonneg _) ?_
    · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    · rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hPc : IsClosed (B.sector (Icc (π / 2) π) ∪ B.sector (Icc (3 * π / 2) (2 * π))) :=
    (RotatingPhase.isClosed_sector isCompact_Icc).union
      (RotatingPhase.isClosed_sector isCompact_Icc)
  have hQc : IsClosed (B.sector (Icc 0 (π / 2)) ∪ B.sector (Icc π (3 * π / 2))) :=
    (RotatingPhase.isClosed_sector isCompact_Icc).union
      (RotatingPhase.isClosed_sector isCompact_Icc)
  have hu' : (B.sector (Icc (π / 2) π) ∪ B.sector (Icc (3 * π / 2) (2 * π))) ∪
      (B.sector (Icc 0 (π / 2)) ∪ B.sector (Icc π (3 * π / 2))) = univ := by
    refine eq_univ_of_univ_subset ?_
    rw [← RotatingPhase.sector_Icc_add_two_pi (B := B) 0]
    simp only [RotatingPhase.sector_union]
    refine RotatingPhase.sector_mono fun θ hθ => ?_
    rcases le_total θ (π / 2) with h | h
    · exact Or.inr (Or.inl ⟨hθ.1, h⟩)
    rcases le_total θ π with h' | h'
    · exact Or.inl (Or.inl ⟨h, h'⟩)
    rcases le_total θ (3 * π / 2) with h'' | h''
    · exact Or.inr (Or.inr ⟨h', h''⟩)
    · exact Or.inl (Or.inr ⟨h'', by linarith [hθ.2]⟩)
  have hxy' : Cech.starProduct ℚ hPc hQc m m (Cech.subsetMap _ m q hP x)
      (Cech.subsetMap _ m q hQ y) ≠ 0 := by
    rw [← Cech.starProduct_map (JoinModel.isClosed_P ε) (JoinModel.isClosed_Q ε)]
    exact (map_ne_zero_iff _ (Cech.injective_subsetMap_of_univ _ _ q hu'
      (JoinModel.union_eq_univ (min_le_right _ _)) _ hq)).2 hxy
  have hH := subsingleton_cohomology_rat ha hu (by omega) (i := m + 1) (by omega) (by omega)
  rcases RotatingPhase.isLinked_of_quadrants hH rfl rfl hPc hQc hxy' with h | h
  · exact h.of_isLinked (by linarith) (by linarith) hα hβ
  · exact h.of_isLinked (by linarith) (by linarith) hα hβ

end TopComb.Brieskorn
