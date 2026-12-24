module

public import TopComb.TransformationGroups.KnotManifoldCoverings
public import TopComb.TransformationGroups.KnotManifoldRoots
public import TauCeti.Topology.Covering.Pullback
public import Mathlib.Analysis.Complex.CoveringMap

/-!
# Double coverings branched along a subset

* `TopComb.IsBranchedDoubleCover q K`: the map `q : N → Y` is a double covering branched along the
  subset `K` of `Y`: it is a two-sheeted covering over `Y - K` with connected total space, and there
  is exactly one point of `N` over each point of `K`.
* `TopComb.IsBranchedDoubleCover.exists_homeomorph`: if `K` is closed and `Y - K` is path connected
  and locally path connected with cyclic `H₁(Y - K; ℤ)`, two compact double coverings of `Y`
  branched along `K` are homeomorphic over `Y`. This applies to a knot `K` in `Y = S³`, where the
  covering is the space `M³(K)` in Theorem V.11.5 of G. E. Bredon, *Introduction to Compact
  Transformation Groups* (Academic Press, 1972), p. 291.
* `TopComb.SquareRoot.isBranchedDoubleCover`: the space of square roots of a function `w : Y → ℂ` is
  a double covering branched along the zeros of `w` if `w/|w|` has odd degree on some loop of the
  complement.
-/

@[expose] public section

noncomputable section

open Set Function Topology TauCeti Filter

namespace TopComb

open AlexanderDuality

/-- **Double coverings branched along a subset**: a map `q : N → Y` that is a two-sheeted covering
over the complement of `K`, with connected total space `q⁻¹(Y - K)`, and has exactly one point over
each point of `K`. -/
structure IsBranchedDoubleCover {N Y : Type*} [TopologicalSpace N] [TopologicalSpace Y] (q : N → Y)
    (K : Set Y) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous q
  /-- It is a covering over the complement of `K`. -/
  isCoveringMapOn : IsCoveringMapOn q Kᶜ
  /-- The covering has two sheets. -/
  ncard_fiber : ∀ y ∉ K, (q ⁻¹' {y}).ncard = 2
  /-- There is one point over each point of `K`. -/
  existsUnique : ∀ y ∈ K, ∃! x, q x = y
  /-- The covering over the complement of `K` is connected. -/
  isConnected : IsConnected (q ⁻¹' Kᶜ)

namespace IsBranchedDoubleCover

variable {N N' : Type*} {Y : Type} [TopologicalSpace N] [TopologicalSpace N'] [TopologicalSpace Y]
  {q : N → Y} {q' : N' → Y} {K : Set Y}

omit [TopologicalSpace N] [TopologicalSpace Y] in
/-- The fibres of the restriction of `q` to the part over `Y - K`. -/
theorem ncard_fiber_restrictPreimage (h : ∀ y ∉ K, (q ⁻¹' {y}).ncard = 2) (y : ↥Kᶜ) :
    (Kᶜ.restrictPreimage q ⁻¹' {y}).ncard = 2 := by
  rw [← h y y.2, ← ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact congrArg Subtype.val hx
  · exact fun hx => ⟨⟨x, fun h => y.2 (hx ▸ h)⟩, Subtype.ext hx, rfl⟩

theorem pathConnectedSpace (hq : IsBranchedDoubleCover q K) [LocallyPathConnectedSpace ↥Kᶜ] :
    PathConnectedSpace ↥(q ⁻¹' Kᶜ) := by
  have : ConnectedSpace ↥(q ⁻¹' Kᶜ) := isConnected_iff_connectedSpace.1 hq.isConnected
  have := hq.isCoveringMapOn.isCoveringMap_restrictPreimage.isLocalHomeomorph
    |>.locallyPathConnectedSpace
  exact PathConnectedSpace.of_locallyPathConnectedSpace

open Classical in
/-- **Extension over the branch set**: a map over `Y - K` between two branched double coverings,
followed on `K` by the bijection between the points over `K`. -/
theorem exists_extension (hq : IsBranchedDoubleCover q K) (hq' : IsBranchedDoubleCover q' K)
    [CompactSpace N'] [T2Space Y] (hK : IsClosed K) (F : C(↥(q ⁻¹' Kᶜ), ↥(q' ⁻¹' Kᶜ)))
    (hF : ∀ x, q' (F x) = q x) :
    ∃ G : C(N, N'), (∀ x, q' (G x) = q x) ∧ ∀ x : ↥(q ⁻¹' Kᶜ), G x = F x := by
  let G : N → N' := fun x =>
    if h : q x ∈ K then (hq'.existsUnique _ h).exists.choose else F ⟨x, h⟩
  have hG (x : N) : q' (G x) = q x := by
    by_cases h : q x ∈ K
    · simp only [G, dite_eq_left h]
      exact (hq'.existsUnique _ h).exists.choose_spec
    · simp only [G, dite_eq_right h]
      exact hF _
  have hGF (x : ↥(q ⁻¹' Kᶜ)) : G x = F x := dite_eq_right x.2
  refine ⟨⟨G, continuous_iff_continuousAt.2 fun x => ?_⟩, hG, hGF⟩
  by_cases h : q x ∈ K
  · intro V hV
    have h₁ := hq'.continuous.isClosedMap.eventually_nhds_fiber (p := (· ∈ V)) (q x)
      fun y hy => by
        rw [(hq'.existsUnique _ h).unique hy (hG x)]
        exact hV
    exact (hq.continuous.continuousAt.eventually h₁).mono fun y hy => hy _ (hG y)
  · have ho : IsOpen (q ⁻¹' Kᶜ) := hK.isOpen_compl.preimage hq.continuous
    refine (ho.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, h⟩)).1 ?_
    refine ContinuousAt.congr (f := fun y => (F y : N')) (by fun_prop) ?_
    exact .of_forall fun y => (hGF y).symm

/-- **Uniqueness of the branched double covering**: let `K` be closed in `Y`, let `Y - K` be path
connected and locally path connected and let `H₁(Y - K; ℤ)` be cyclic. Then two compact double
coverings of `Y` branched along `K` are homeomorphic over `Y`. -/
theorem exists_homeomorph (hq : IsBranchedDoubleCover q K) (hq' : IsBranchedDoubleCover q' K)
    [CompactSpace N] [CompactSpace N'] [T2Space Y] (hK : IsClosed K)
    [PathConnectedSpace ↥Kᶜ] [LocallyPathConnectedSpace ↥Kᶜ]
    {z : singularHomology intModule 1 (TopCat.of ↥Kᶜ)}
    (hz : ∀ w : singularHomology intModule 1 (TopCat.of ↥Kᶜ), ∃ m : ℤ, w = m • z) :
    ∃ F : N ≃ₜ N', ∀ x, q' (F x) = q x := by
  have := hq.pathConnectedSpace
  have := hq'.pathConnectedSpace
  obtain ⟨F, hF⟩ := exists_homeomorph_of_covering_two
    hq.isCoveringMapOn.isCoveringMap_restrictPreimage
    hq'.isCoveringMapOn.isCoveringMap_restrictPreimage (ncard_fiber_restrictPreimage hq.ncard_fiber)
    (ncard_fiber_restrictPreimage hq'.ncard_fiber) hz
  have hF₁ (x) : q' (F x) = q x := congrArg Subtype.val (hF x)
  have hF₂ (x) : q (F.symm x) = q' x := by rw [← hF₁, F.apply_symm_apply]
  obtain ⟨G, hG, hGF⟩ := hq.exists_extension hq' hK F hF₁
  obtain ⟨G', hG', hGF'⟩ := hq'.exists_extension hq hK F.symm hF₂
  refine ⟨⟨⟨G, G', fun x => ?_, fun x => ?_⟩, G.continuous, G'.continuous⟩, hG⟩
  · by_cases h : q x ∈ K
    · exact (hq.existsUnique _ h).unique ((hG' _).trans (hG x)) rfl
    · have h₁ := hGF ⟨x, h⟩
      dsimp only at h₁
      rw [h₁]
      exact (hGF' _).trans (congrArg Subtype.val (F.symm_apply_apply _))
  · by_cases h : q' x ∈ K
    · exact (hq'.existsUnique _ h).unique ((hG _).trans (hG' x)) rfl
    · have h₁ := hGF' ⟨x, h⟩
      dsimp only at h₁
      rw [h₁]
      exact (hGF _).trans (congrArg Subtype.val (F.apply_symm_apply _))

end IsBranchedDoubleCover

namespace SquareRoot

variable {Z : Type} [TopologicalSpace Z] {w : C(Z, ℂ)}

/-- **The space of square roots of `w` is a covering off the zeros of `w`.** -/
theorem isCoveringMapOn_proj : IsCoveringMapOn (proj (w := w)) (w ⁻¹' {0}ᶜ) := by
  have h := (isCoveringMapOn_npow (𝕜 := ℂ) 2 (by norm_num)).pullback_fst w.continuous
  let e : SquareRoot w ≃ₜ (w : Z → ℂ).Pullback (fun x : ℂ => x ^ 2) :=
    (Homeomorph.refl (Z × ℂ)).subtype fun _ => eq_comm
  exact h.comp_homeomorph e

/-- The fibre over a point with `w ≠ 0` consists of two opposite square roots. -/
theorem ncard_fiber {z : Z} (hz : w z ≠ 0) : (proj (w := w) ⁻¹' {z}).ncard = 2 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (w z) two_pos
  have hζ' : (-ζ) ^ 2 = w z := by rw [neg_sq, hζ]
  refine ncard_eq_two.2 ⟨⟨(z, ζ), hζ⟩, ⟨(z, -ζ), hζ'⟩, fun h => hz ?_, ?_⟩
  · have h₁ : ζ = -ζ := congrArg root h
    rw [← hζ, self_eq_neg.1 h₁, zero_pow two_ne_zero]
  · ext p
    constructor
    · intro hp
      have h : root p ^ 2 = ζ ^ 2 := by
        rw [root_sq, hζ]
        exact congrArg w hp
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
      · exact .inl (ext hp h)
      · exact .inr (ext hp h)
    · rintro (rfl | rfl) <;> rfl

/-- **The space of square roots of `w` as a branched double covering**: let `K` be the set of zeros
of `w : Y → ℂ`, let `Y - K` be path connected, and let `γ = w/|w| : Y - K → S¹` have odd degree on
some loop. Then `{(y, ζ) | ζ² = w(y)}` is a double covering of `Y` branched along `K`. -/
theorem isBranchedDoubleCover {K : Set Z} (hK : ∀ z, z ∈ K ↔ w z = 0) [PathConnectedSpace ↥Kᶜ]
    {γ : C(↥Kᶜ, Circle)} (hγ : ∀ z : ↥Kᶜ, (γ z : ℂ) = w z / (‖w z‖ : ℂ)) {x : ↥Kᶜ} (l : Path x x)
    (hl : Odd (Circle.degree (l.map γ.continuous))) :
    IsBranchedDoubleCover (proj (w := w)) K := by
  have hKw : Kᶜ = w ⁻¹' {0}ᶜ := Set.ext fun z => not_congr (hK z)
  have hcov : IsCoveringMapOn (proj (w := w)) Kᶜ := hKw ▸ isCoveringMapOn_proj
  have hfib (z : Z) (hz : z ∉ K) : (proj (w := w) ⁻¹' {z}).ncard = 2 :=
    ncard_fiber fun h => hz ((hK z).2 h)
  have hr (p : ↥(proj (w := w) ⁻¹' Kᶜ)) : root p.1 ≠ 0 := fun h => p.2 ((hK _).2 (by
    rw [← root_sq, h, zero_pow two_ne_zero]))
  refine ⟨continuous_proj, hcov, hfib, fun z hz => ?_, ?_⟩
  · refine ⟨⟨(z, 0), by rw [(hK z).1 hz, zero_pow two_ne_zero]⟩, rfl, fun p hp => ext hp ?_⟩
    have h : root p ^ 2 = 0 := by rw [root_sq, hp, (hK z).1 hz]
    exact pow_eq_zero_iff two_ne_zero |>.1 h
  · let ρ : C(↥(proj (w := w) ⁻¹' Kᶜ), Circle) :=
      ⟨fun p => ⟨root p.1 / (‖root p.1‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hr p))])⟩, by
        have h : Continuous fun p : ↥(proj (w := w) ⁻¹' Kᶜ) => root p.1 :=
          continuous_root.comp continuous_subtype_val
        exact Continuous.subtype_mk (h.div (Complex.continuous_ofReal.comp h.norm) fun p =>
          Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hr p))) _⟩
    have h := pathConnectedSpace_of_sq (hcov.isCoveringMap_restrictPreimage)
      (IsBranchedDoubleCover.ncard_fiber_restrictPreimage hfib)
      (γ := γ) (ρ := ρ) (fun p => Circle.ext (by
        rw [hγ, Circle.coe_mul]
        change w (proj p.1) / (‖w (proj p.1)‖ : ℂ) =
          root p.1 / (‖root p.1‖ : ℂ) * (root p.1 / (‖root p.1‖ : ℂ))
        rw [← root_sq, norm_pow, Complex.ofReal_pow, ← div_pow, pow_two])) l hl
    exact isConnected_iff_connectedSpace.2 inferInstance

/-- Replacing the base by a homeomorphic space. -/
def baseCongr {Z' : Type} [TopologicalSpace Z'] (e : Z' ≃ₜ Z) :
    SquareRoot (w.comp (e : C(Z', Z))) ≃ₜ SquareRoot w where
  toFun p := ⟨(e p.1.1, p.1.2), p.2⟩
  invFun p := ⟨(e.symm p.1.1, p.1.2), p.2.trans (congrArg w (e.apply_symm_apply _).symm)⟩
  left_inv _ := ext (e.symm_apply_apply _) rfl
  right_inv _ := ext (e.apply_symm_apply _) rfl
  continuous_toFun := Continuous.subtype_mk
    ((e.continuous.comp continuous_proj).prodMk continuous_root) _
  continuous_invFun := Continuous.subtype_mk
    ((e.symm.continuous.comp continuous_proj).prodMk continuous_root) _

end SquareRoot

end TopComb
