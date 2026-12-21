module

public import TauCeti.Topology.Covering.AssociatedBundle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TopComb.Cohomology.BorelPairs
public import TopComb.Cohomology.ThomArbitraryBase

/-!
# The vector bundle of a representation over the Borel construction

Let `G` be a discrete group acting on a space `X` and linearly on a finite-dimensional complex
vector space `V`. The Borel construction `(V × X)_G = EG ×_G (V × X)` lies over `X_G = EG ×_G X`
by the projection `V × X → X`; it is a complex vector bundle with fibre `V`, the bundle associated
with the covering `EG × X → X_G` and the representation `V`. This file builds it as a Mathlib
vector bundle and identifies its total space with the Borel construction:

* `TopComb.isQuotientCoveringMap_borelMk`: `EG × X → X_G`, `(e, x) ↦ [e, x]`, is a quotient
  covering map for the diagonal action of `G`.
* `TopComb.borelRep`: the representation `G → GL(V)` of a linear action.
* `TopComb.borelCore`: the vector bundle over `X_G` associated with the covering and the
  representation (TauCeti's `IsQuotientCoveringMap.associatedCore`).
* `TopComb.borelTotalHomeomorph`: the homeomorphism from `(V × X)_G` onto its total space,
  `[e, (v, x)] ↦` the vector with coordinate `v` in the chart through `(e, x)`; it lies over
  `X_G` (`TopComb.proj_borelTotalHomeomorph`) and sends `[e, (v, x)]` to a nonzero vector exactly
  when `v ≠ 0` (`TopComb.borelTotalHomeomorph_ne_zero_iff`).
* `TopComb.borelThomPairIso`: hence the pair `((V × X)_G, (V₀ × X)_G)`, `V₀ = V ∖ {0}`, is the
  Thom pair of the bundle.
* `TopComb.exists_isThomClass_borelCore`, `TopComb.exists_bijective_borelThom`: the bundle is
  oriented by its complex structure, so it has a Thom class
  `t ∈ H²ᵈ((V × X)_G, (V₀ × X)_G; k)`, `d = dim_ℂ V`, with coefficients in any field `k`, and
  **the Thom isomorphism**
  `Hᵖ_G(X; M) ≅ Hᵖ⁺²ᵈ_G(V × X, V₀ × X; M)`, `a ↦ pr^*a ⌣ t`, holds in every degree, for every
  `k`-module `M` (when `d ≥ 1`).

This is T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), III.(1.10), p. 180, for discrete
`G`, with the pair `(V × X, V₀ × X)` in place of the disc and sphere pair `(DV × X, SV × X)` and
coefficients in a field.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology Set Bundle Module TauCeti AlgebraicTopology

namespace TopComb

section Covering

variable (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **The Borel construction is the quotient of a covering**: the map `EG × X → X_G`,
`(e, x) ↦ [e, x]`, is a quotient covering map for the diagonal action of `G`. -/
theorem isQuotientCoveringMap_borelMk :
    IsQuotientCoveringMap (fun p : universalGSpace G × X ↦ borelMk G p.1 p.2) G :=
  BalancedProduct.isQuotientCoveringMap_mk X (isQuotientCoveringMap_classifyingSpaceProj G)

end Covering

section Representation

variable (G V : Type) [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V]

/-- The linear map `v ↦ g • v`. -/
def borelSmulLinear (g : G) : V →ₗ[ℂ] V where
  toFun v := g • v
  map_add' := smul_add g
  map_smul' c v := smul_comm g c v

/-- The representation `G → GL(V)` of a linear action of `G` on a finite-dimensional complex vector
space, `g ↦ (v ↦ g • v)`. -/
def borelRep : G →* (V →L[ℂ] V)ˣ where
  toFun g :=
    { val := LinearMap.toContinuousLinearMap (borelSmulLinear G V g)
      inv := LinearMap.toContinuousLinearMap (borelSmulLinear G V g⁻¹)
      val_inv := ContinuousLinearMap.ext fun v ↦ by
        simp [borelSmulLinear, smul_smul]
      inv_val := ContinuousLinearMap.ext fun v ↦ by
        simp [borelSmulLinear, smul_smul] }
  map_one' := Units.ext (ContinuousLinearMap.ext fun v ↦ by simp [borelSmulLinear])
  map_mul' g h := Units.ext (ContinuousLinearMap.ext fun v ↦ by simp [borelSmulLinear, mul_smul])

variable {G V}

@[simp]
theorem borelRep_apply (g : G) (v : V) : (borelRep G V g : V →L[ℂ] V) v = g • v := by
  simp [borelRep, borelSmulLinear]

end Representation

section Bundle

variable (G X V : Type) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]

/-- **The vector bundle `EG ×_G (V × X) → X_G`** of a complex representation `V`: the bundle over
`X_G` associated with the covering `EG × X → X_G` and the representation. Its chart through
`(e, x) ∈ EG × X` lives over the domain of the local section of the covering through `(e, x)`. -/
abbrev borelCore : VectorBundleCore ℂ (borelSpace G X) V (universalGSpace G × X) :=
  (isQuotientCoveringMap_borelMk G X).associatedCore (borelRep G V)

variable {G X V}

local notation "hq" => isQuotientCoveringMap_borelMk G X

/-- The chosen point of `EG × X` over `b ∈ X_G`, the index of the preferred chart at `b`. -/
def borelIdx (b : borelSpace G X) : universalGSpace G × X :=
  Function.surjInv (hq).surjective b

theorem borelMk_borelIdx (b : borelSpace G X) :
    borelMk G (borelIdx b).1 (borelIdx b).2 = b :=
  Function.surjInv_eq (hq).surjective b

theorem borelCore_indexAt (b : borelSpace G X) : (borelCore G X V).indexAt b = borelIdx b :=
  IsQuotientCoveringMap.associatedCore_indexAt _ _ b

theorem borelCore_baseSet (i : universalGSpace G × X) :
    (borelCore G X V).baseSet i = ((hq).isLocalHomeomorph.localInverseAt i).source :=
  IsQuotientCoveringMap.associatedCore_baseSet _ _ i

theorem borelCore_coordChange (i j : universalGSpace G × X) (b : borelSpace G X) (v : V) :
    (borelCore G X V).coordChange i j b v = (hq).deckChange i j b • v := by
  rw [show (borelCore G X V).coordChange i j b = borelRep G V ((hq).deckChange i j b) from
    IsQuotientCoveringMap.associatedCore_coordChange _ _ i j b, borelRep_apply]

/-- A vector of the fibre over `b`, as a vector of `V`. -/
def borelFiberVec {b : borelSpace G X} (w : (borelCore G X V).Fiber b) : V := w

/-- The point `[y]` lies in the domain of the local section through `y`. -/
theorem borelMk_mem_source (y : universalGSpace G × X) :
    borelMk G y.1 y.2 ∈ ((hq).isLocalHomeomorph.localInverseAt y).source :=
  (hq).isLocalHomeomorph.apply_self_mem_localInverseAt_source

theorem mem_source_borelIdx (b : borelSpace G X) :
    b ∈ ((hq).isLocalHomeomorph.localInverseAt (borelIdx b)).source := by
  have h := borelMk_mem_source (borelIdx b)
  rwa [borelMk_borelIdx] at h

/-- The local section through a point `i` over `b` takes the value `i` at `b`. -/
theorem localInverseAt_borelIdx (b : borelSpace G X) :
    (hq).isLocalHomeomorph.localInverseAt (borelIdx b) b = borelIdx b := by
  have h := (hq).isLocalHomeomorph.localInverseAt_apply_self (x := borelIdx b)
  rwa [show borelMk G (borelIdx b).1 (borelIdx b).2 = b from borelMk_borelIdx b] at h

/-- The transition from the chart through `g • y` to a chart through `i` is the transition from
the chart through `y` followed by `g⁻¹`. -/
theorem deckChange_smul_left (y : universalGSpace G × X) (g : G)
    (i : universalGSpace G × X)
    (hi : borelMk G y.1 y.2 ∈ ((hq).isLocalHomeomorph.localInverseAt i).source) :
    (hq).deckChange (g • y) i (borelMk G y.1 y.2) =
      (hq).deckChange y i (borelMk G y.1 y.2) * g⁻¹ := by
  have hgy : borelMk G y.1 y.2 ∈ ((hq).isLocalHomeomorph.localInverseAt (g • y)).source := by
    have := borelMk_mem_source (g • y)
    rwa [show borelMk G (g • y).1 (g • y).2 = borelMk G y.1 y.2 from borelMk_smul_diag g _ _]
      at this
  have hc := (hq).deckChange_mul_deckChange ⟨⟨borelMk_mem_source y, hgy⟩, hi⟩
  have hs : (hq).deckChange y (g • y) (borelMk G y.1 y.2) = g := (hq).deckChange_self_smul y g
  rw [hs] at hc
  rw [← hc, mul_inv_cancel_right]

/-- The point `borelIdx b` is `g • y` for every `y` over `b`, with `g` the transition from the
chart through `y` to the preferred chart. -/
theorem borelIdx_eq_smul (y : universalGSpace G × X) :
    borelIdx (borelMk G y.1 y.2) =
      (hq).deckChange y (borelIdx (borelMk G y.1 y.2)) (borelMk G y.1 y.2) • y := by
  have h := (hq).deckChange_smul_localInverseAt (e := y) (e' := borelIdx (borelMk G y.1 y.2))
    ⟨borelMk_mem_source y, mem_source_borelIdx _⟩
  rw [(hq).isLocalHomeomorph.localInverseAt_apply_self, localInverseAt_borelIdx] at h
  exact h.symm

variable (G X V) in
/-- The vector over `[y]` with coordinate `v` in the chart through `y`. -/
def borelTotalFun (z : universalGSpace G × (V × X)) : TotalSpace V (borelCore G X V).Fiber :=
  ⟨borelMk G z.1 z.2.2, (hq).deckChange (z.1, z.2.2) (borelIdx (borelMk G z.1 z.2.2))
    (borelMk G z.1 z.2.2) • z.2.1⟩

theorem borelTotalFun_eq_symm (z : universalGSpace G × (V × X)) :
    borelTotalFun G X V z = ((borelCore G X V).localTriv (z.1, z.2.2)).toOpenPartialHomeomorph.symm
      (borelMk G z.1 z.2.2, z.2.1) := by
  rw [VectorBundleCore.localTriv_symm_fst, borelCore_coordChange, borelCore_indexAt]
  rfl

theorem borelTotalFun_smul (g : G) (z : universalGSpace G × (V × X)) :
    borelTotalFun G X V (g • z) = borelTotalFun G X V z := by
  obtain ⟨e, v, x⟩ := z
  have hb : borelMk G (g • e) (g • x) = borelMk G e x := borelMk_smul_diag g e x
  simp only [borelTotalFun, Prod.smul_mk]
  rw [show ((g • e, g • x) : universalGSpace G × X) = g • (e, x) from rfl, hb,
    deckChange_smul_left (e, x) g _ (mem_source_borelIdx _), mul_smul, inv_smul_smul]

theorem continuous_borelTotalFun : Continuous (borelTotalFun G X V) := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
  set y₀ : universalGSpace G × X := (z₀.1, z₀.2.2)
  set L := (hq).isLocalHomeomorph.localInverseAt y₀
  set T := (borelCore G X V).localTriv y₀
  have hcont : Continuous fun z : universalGSpace G × (V × X) ↦ (z.1, z.2.2) := by fun_prop
  have hqc : Continuous (fun p : universalGSpace G × X ↦ borelMk G p.1 p.2) := (hq).continuous
  -- Near `z₀`, the chart through `(z.1, z.2.2)` agrees with the chart through `y₀`.
  have hloc : ∀ᶠ z in 𝓝 z₀, borelTotalFun G X V z =
      T.toOpenPartialHomeomorph.symm (borelMk G z.1 z.2.2, z.2.1) := by
    have hy₀ : y₀ ∈ L.target := by
      have h := L.map_source (borelMk_mem_source y₀)
      rwa [(hq).isLocalHomeomorph.localInverseAt_apply_self] at h
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (L.open_target.mem_nhds hy₀)] with z hz
    set y : universalGSpace G × X := (z.1, z.2.2)
    have hLy : L (borelMk G y.1 y.2) = y := by
      have h := L.right_inv hz
      rwa [(hq).isLocalHomeomorph.localInverseAt_symm] at h
    have hyS : borelMk G y.1 y.2 ∈ L.source := by
      have h := L.map_target hz
      rwa [(hq).isLocalHomeomorph.localInverseAt_symm] at h
    have h1 : (hq).deckChange y₀ y (borelMk G y.1 y.2) = 1 := by
      have := (hq).deckChange_localInverseAt hyS
      rwa [hLy] at this
    have hc := (hq).deckChange_mul_deckChange
      ⟨⟨hyS, borelMk_mem_source y⟩, mem_source_borelIdx (borelMk G y.1 y.2)⟩
    rw [h1, mul_one] at hc
    rw [VectorBundleCore.localTriv_symm_fst, borelCore_coordChange, borelCore_indexAt]
    simp only [borelTotalFun]
    rw [hc]
  refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hloc)
  refine (T.toOpenPartialHomeomorph.continuousAt_symm ?_).comp ?_
  · rw [VectorBundleCore.mem_localTriv_target, ← VectorBundleCore.baseSet_at, borelCore_baseSet]
    exact borelMk_mem_source y₀
  · exact ((hqc.comp hcont).prodMk (continuous_fst.comp continuous_snd)).continuousAt

variable (G X V) in
/-- The inverse of `borelTotalHomeomorph`: the vector `w` over `b` is `[e, (w, x)]` for the
chosen point `(e, x)` over `b`, the index of the preferred chart. -/
def borelTotalInv (p : TotalSpace V (borelCore G X V).Fiber) : borelSpace G (V × X) :=
  borelMk G (borelIdx p.1).1 (borelFiberVec p.2, (borelIdx p.1).2)

theorem borelTotalFun_borelTotalInv (p : TotalSpace V (borelCore G X V).Fiber) :
    borelTotalFun G X V ((borelIdx p.1).1, (borelFiberVec p.2, (borelIdx p.1).2)) = p := by
  obtain ⟨b, w⟩ := p
  simp only [borelTotalFun]
  rw [borelMk_borelIdx b]
  rw [show (((borelIdx b).1, (borelIdx b).2) : universalGSpace G × X) = borelIdx b from rfl,
    (hq).deckChange_self (mem_source_borelIdx b), one_smul]
  rfl

variable (G X V) in
/-- `borelTotalFun` descends to the Borel construction. -/
def borelTotalHomeomorphFun : borelSpace G (V × X) → TotalSpace V (borelCore G X V).Fiber :=
  Quotient.lift (borelTotalFun G X V) fun _ _ ⟨g, hg⟩ ↦ hg ▸ borelTotalFun_smul g _

@[simp]
theorem borelTotalHomeomorphFun_mk (e : universalGSpace G) (v : V) (x : X) :
    borelTotalHomeomorphFun G X V (borelMk G e (v, x)) = borelTotalFun G X V (e, (v, x)) :=
  rfl

theorem borelTotalInv_borelTotalHomeomorphFun (z : borelSpace G (V × X)) :
    borelTotalInv G X V (borelTotalHomeomorphFun G X V z) = z := by
  obtain ⟨⟨e, v, x⟩, rfl⟩ := borelMk_surjective z
  simp only [borelTotalHomeomorphFun_mk, borelTotalFun, borelTotalInv, borelFiberVec]
  have hi := borelIdx_eq_smul (e, x)
  set g := (hq).deckChange (e, x) (borelIdx (borelMk G e x)) (borelMk G e x)
  rw [show borelMk G (e, x).1 (e, x).2 = borelMk G e x from rfl] at hi
  rw [hi]
  exact borelMk_smul_diag g e (v, x)

theorem borelTotalHomeomorphFun_borelTotalInv (p : TotalSpace V (borelCore G X V).Fiber) :
    borelTotalHomeomorphFun G X V (borelTotalInv G X V p) = p :=
  borelTotalFun_borelTotalInv p

theorem continuous_borelTotalHomeomorphFun : Continuous (borelTotalHomeomorphFun G X V) :=
  continuous_borelTotalFun.quotient_lift _

theorem continuous_borelTotalInv : Continuous (borelTotalInv G X V) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  set i₀ := borelIdx p₀.1
  set L := (hq).isLocalHomeomorph.localInverseAt i₀
  set T := (borelCore G X V).localTriv i₀
  have hp₀ : p₀.1 ∈ L.source := mem_source_borelIdx p₀.1
  have hT₀ : p₀ ∈ T.source := by
    rw [VectorBundleCore.mem_localTriv_source, borelCore_baseSet]
    exact hp₀
  -- Over the chart through `i₀`, the inverse is `[L b, (T p).2]`.
  have hloc : ∀ᶠ p in 𝓝 p₀, borelTotalInv G X V p =
      borelMk G (L p.1).1 ((T p).2, (L p.1).2) := by
    filter_upwards [T.open_source.mem_nhds hT₀] with p hp
    obtain ⟨b, w⟩ := p
    have hb : b ∈ L.source := by
      rw [VectorBundleCore.mem_localTriv_source, borelCore_baseSet] at hp
      exact hp
    set s := L b
    have hs : borelMk G s.1 s.2 = b := (hq).isLocalHomeomorph.apply_localInverseAt_of_mem hb
    -- `borelIdx b = h • s` with `h` the transition from the chart through `s`.
    have hii := borelIdx_eq_smul s
    rw [hs] at hii
    set h := (hq).deckChange s (borelIdx b) b
    -- The transition from the preferred chart to the chart through `i₀` is `h⁻¹`, since the
    -- chart through `s` is the chart through `i₀` near `b`.
    have hLs : (hq).deckChange i₀ s b = 1 := (hq).deckChange_localInverseAt hb
    have hsS : b ∈ ((hq).isLocalHomeomorph.localInverseAt s).source := by
      have := borelMk_mem_source s
      rwa [hs] at this
    have hc₁ := (hq).deckChange_mul_deckChange ⟨⟨mem_source_borelIdx b, hsS⟩, hb⟩
    have hc₂ := (hq).deckChange_mul_deckChange ⟨⟨hb, hsS⟩, mem_source_borelIdx b⟩
    have hc₃ := (hq).deckChange_mul_deckChange
      ⟨⟨mem_source_borelIdx b, hb⟩, mem_source_borelIdx b⟩
    rw [hLs, mul_one] at hc₂
    rw [(hq).deckChange_self (mem_source_borelIdx b)] at hc₃
    have hh : h = (hq).deckChange i₀ (borelIdx b) b := hc₂
    have hinv : (hq).deckChange (borelIdx b) i₀ b = h⁻¹ := by
      rw [hh]
      exact eq_inv_of_mul_eq_one_right hc₃
    rw [show (T ⟨b, w⟩).2 = (borelCore G X V).coordChange ((borelCore G X V).indexAt b) i₀ b
        (borelFiberVec w) from rfl, borelCore_coordChange, borelCore_indexAt, hinv]
    simp only [borelTotalInv]
    rw [hii, show (h • s).1 = h • s.1 from rfl, show (h • s).2 = h • s.2 from rfl,
      ← borelMk_smul_diag h⁻¹ (h • s.1) (borelFiberVec w, h • s.2)]
    simp only [inv_smul_smul, Prod.smul_mk]
  refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hloc)
  have hL : ContinuousAt (fun p : TotalSpace V (borelCore G X V).Fiber ↦ L p.1) p₀ :=
    (L.continuousAt hp₀).comp (FiberBundle.continuous_proj V _).continuousAt
  have hT : ContinuousAt (fun p : TotalSpace V (borelCore G X V).Fiber ↦ (T p).2) p₀ :=
    continuous_snd.continuousAt.comp (T.continuousAt hT₀)
  exact continuous_quotient_mk'.continuousAt.comp
    (f := fun p : TotalSpace V (borelCore G X V).Fiber ↦ ((L p.1).1, ((T p).2, (L p.1).2)))
    ((continuous_fst.continuousAt.comp hL).prodMk
      (hT.prodMk (continuous_snd.continuousAt.comp hL)))

variable (G X V) in
/-- **The Borel construction `(V × X)_G` is the total space of the bundle `borelCore`**:
`[e, (v, x)]` is sent to the vector over `[e, x]` with coordinate `v` in the chart through
`(e, x)`. -/
def borelTotalHomeomorph : borelSpace G (V × X) ≃ₜ TotalSpace V (borelCore G X V).Fiber where
  toFun := borelTotalHomeomorphFun G X V
  invFun := borelTotalInv G X V
  left_inv := borelTotalInv_borelTotalHomeomorphFun
  right_inv := borelTotalHomeomorphFun_borelTotalInv
  continuous_toFun := continuous_borelTotalHomeomorphFun
  continuous_invFun := continuous_borelTotalInv

@[simp]
theorem borelTotalHomeomorph_mk (e : universalGSpace G) (v : V) (x : X) :
    borelTotalHomeomorph G X V (borelMk G e (v, x)) = borelTotalFun G X V (e, (v, x)) :=
  rfl

/-- The homeomorphism lies over `X_G`. -/
theorem proj_borelTotalHomeomorph (e : universalGSpace G) (v : V) (x : X) :
    (borelTotalHomeomorph G X V (borelMk G e (v, x))).proj = borelMk G e x :=
  rfl

/-- `[e, (v, x)]` is sent to a nonzero vector exactly when `v ≠ 0`. -/
theorem borelTotalHomeomorph_ne_zero_iff (e : universalGSpace G) (v : V) (x : X) :
    borelFiberVec (borelTotalHomeomorph G X V (borelMk G e (v, x))).2 ≠ 0 ↔ v ≠ 0 :=
  not_congr (smul_eq_zero_iff_eq _)

/-! ### The Thom pair -/

variable (G X V) in
/-- The projection `V × X → X`, a `G`-map. -/
def borelVecProj : EquivariantMap G (V × X) X where
  toFun := Prod.snd
  continuous_toFun := continuous_snd
  map_smul' _ _ := rfl

variable (G X V) in
/-- The invariant subset `V₀ × X` of `V × X`, `V₀ = V ∖ {0}`. -/
def borelNonzero : SubMulAction G (V × X) where
  carrier := {p | p.1 ≠ 0}
  smul_mem' g p hp := show (g • p).1 ≠ 0 from (smul_ne_zero_iff_ne g).2 hp

/-- The homeomorphism `borelTotalHomeomorph` lies over `X_G`. -/
theorem proj_comp_borelTotalHomeomorph (z : borelSpace G (V × X)) :
    (borelTotalHomeomorph G X V z).proj = borelMap (borelVecProj G X V) z := by
  obtain ⟨⟨e, v, x⟩, rfl⟩ := borelMk_surjective z
  change (borelTotalHomeomorph G X V (borelMk G e (v, x))).proj =
    borelMap (borelVecProj G X V) (borelMk G e (v, x))
  rw [borelMap_mk]
  rfl

/-- The image of `(V₀ × X)_G` consists of nonzero vectors. -/
theorem borelTotalHomeomorph_mem_zeroSectionCompl (z : borelSpace G (borelNonzero G X V)) :
    borelTotalHomeomorph G X V (borelMap (Volovikov.subMulActionIncl _) z) ∈
      zeroSectionCompl V (borelCore G X V).Fiber := by
  obtain ⟨⟨e, ⟨⟨v, x⟩, hv⟩⟩, rfl⟩ := borelMk_surjective z
  change borelTotalHomeomorph G X V (borelMap (Volovikov.subMulActionIncl _)
    (borelMk G e ⟨(v, x), hv⟩)) ∈ zeroSectionCompl V (borelCore G X V).Fiber
  rw [borelMap_mk, mem_zeroSectionCompl]
  exact (borelTotalHomeomorph_ne_zero_iff e v x).2 hv

omit [ContinuousConstSMul G X] in
/-- A linear action on a finite-dimensional space is by homeomorphisms. -/
theorem borelContinuousConstSMul : ContinuousConstSMul G V :=
  ⟨fun g ↦ (borelRep G V g : V →L[ℂ] V).continuous.congr fun v ↦ borelRep_apply g v⟩

attribute [local instance] borelContinuousConstSMul

local instance borelCoreReal : VectorBundle ℝ V (borelCore G X V).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ V (borelCore G X V).Fiber

variable (G X V) in
/-- The map of pairs `((V × X)_G, (V₀ × X)_G) → (E, E₀)` onto the Thom pair of `borelCore`. -/
def borelThomPairHom :
    borelPair (borelNonzero G X V) ⟶ thomPair V (borelCore G X V).Fiber :=
  TopPair.ofHom (TopCat.isoOfHomeo (X := TopCat.of (borelSpace G (V × X)))
    (Y := TopCat.of (TotalSpace V (borelCore G X V).Fiber)) (borelTotalHomeomorph G X V)).hom
    (TopCat.ofHom ⟨fun z ↦ ⟨borelTotalHomeomorph G X V (borelMap (Volovikov.subMulActionIncl _) z),
      borelTotalHomeomorph_mem_zeroSectionCompl z⟩,
      ((borelTotalHomeomorph G X V).continuous.comp (borelMap _).continuous).subtype_mk _⟩)
    rfl

instance isIso_borelThomPairHom : IsIso (borelThomPairHom G X V) := by
  have : IsIso (TopPair.Hom.fst (borelThomPairHom G X V)) :=
    (TopCat.isoOfHomeo (X := TopCat.of (borelSpace G (V × X)))
      (Y := TopCat.of (TotalSpace V (borelCore G X V).Fiber))
      (borelTotalHomeomorph G X V)).isIso_hom
  refine TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun y ↦ ?_
  obtain ⟨y, hy⟩ := y
  set z := (borelTotalHomeomorph G X V).symm y
  have hz : borelTotalHomeomorph G X V z = y := (borelTotalHomeomorph G X V).apply_symm_apply y
  obtain ⟨⟨e, v, x⟩, hzmk⟩ := borelMk_surjective z
  have hv : v ≠ 0 := by
    have := hy
    rw [← hz, ← hzmk, mem_zeroSectionCompl] at this
    exact (borelTotalHomeomorph_ne_zero_iff e v x).1 this
  refine ⟨borelMk G e ⟨(v, x), hv⟩, Subtype.ext ?_⟩
  change borelTotalHomeomorph G X V (borelMap (Volovikov.subMulActionIncl _)
    (borelMk G e ⟨(v, x), hv⟩)) = y
  rw [borelMap_mk]
  exact (congrArg (borelTotalHomeomorph G X V) hzmk).trans hz

variable (G X V) in
/-- **The pair `((V × X)_G, (V₀ × X)_G)` is the Thom pair of `borelCore`.** -/
def borelThomPairIso : borelPair (borelNonzero G X V) ≅ thomPair V (borelCore G X V).Fiber :=
  asIso (borelThomPairHom G X V)

theorem borelThomPairIso_hom_fst :
    TopPair.Hom.fst (borelThomPairIso G X V).hom ≫
        TopCat.ofHom ⟨π V (borelCore G X V).Fiber, FiberBundle.continuous_proj V _⟩ =
      TopCat.ofHom (borelMap (borelVecProj G X V)) ≫ 𝟙 _ :=
  TopCat.ext fun z ↦ by
    change (borelTotalHomeomorph G X V z).proj = borelMap (borelVecProj G X V) z
    exact proj_comp_borelTotalHomeomorph z

variable (k : Type) [Field k] (M : ModuleCat.{0} k)

/-- **The Borel pair of a complex representation has a Thom class**: since `borelCore` is a complex
vector bundle, it is oriented, and its Thom pair has a Thom class with coefficients in any
commutative ring; transported to `((V × X)_G, (V₀ × X)_G)`. -/
theorem exists_isThomClass_borelCore (K : Type) [CommRing K] :
    ∃ u : (thomPair V (borelCore G X V).Fiber).singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) (finrank ℝ V),
      IsThomClass V (borelCore G X V).Fiber u :=
  (VectorBundleOrientation.complex V (borelCore G X V).Fiber).exists_isThomClass
    (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]) K

/-- **The Thom isomorphism for the Borel construction** (tom Dieck III.(1.10), field
coefficients). Let `V` be a complex representation of the discrete group `G` with `dim_ℂ V ≥ 1`,
`X` a `G`-space and `k` a field. There is a class `t ∈ Hʳ_G(V × X, V₀ × X; k)`, `r = dim_ℝ V`,
such that for every `k`-module `M` and every degree `p` the map
`Hᵖ_G(X; M) → Hᵖ⁺ʳ_G(V × X, V₀ × X; M)`, `a ↦ pr^*a ⌣ t`, is bijective. -/
theorem exists_bijective_borelThom (hV : 1 ≤ finrank ℂ V) :
    ∃ t : (borelPair (borelNonzero G X V)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) (finrank ℝ V),
      ∀ (M : ModuleCat.{0} k) (p m : ℕ) (h : p + finrank ℝ V = m),
        Function.Bijective ((borelPair (borelNonzero G X V)).pullbackCup M
          (TopCat.ofHom (borelMap (borelVecProj G X V))) _ p m h t) := by
  obtain ⟨u, hu⟩ := exists_isThomClass_borelCore (G := G) (X := X) (V := V) k
  have hF : 2 ≤ finrank ℝ V := by rw [finrank_real_eq_two_mul_finrank_complex]; omega
  refine ⟨TopPair.singularCohomologyMap (borelThomPairIso G X V).hom _ u, fun M p m h ↦ ?_⟩
  refine (TopPair.bijective_pullbackCup_iff_of_isIso (borelThomPairIso G X V).hom (𝟙 _)
    borelThomPairIso_hom_fst h u).2 ?_
  have := TopComb.IsThomClass.bijective_thomMap_of_field M hF hu h
  rwa [thomMap_def, thomPairProj_def] at this

end Bundle

end TopComb
