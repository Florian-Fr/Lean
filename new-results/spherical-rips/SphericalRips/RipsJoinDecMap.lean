import SphericalRips.RipsJoinDecProd

/-!
# The map to the join and the gluing argument (proof of Theorem `thm:join`)

For a complex `K` whose vertex vectors are in general position on the faces, the map
`joinFun E s₀ z₀ : |K| → S^{m-1} ∗ Z`, `μ ↦ [m(μ)/‖m(μ)‖, T_{w_μ} μ, 1 - ρ(μ)]`, is continuous
(`continuous_joinFun`; the junk values `s₀`, `z₀` are never seen). It sends `U` into `{t < 1}`,
`V` into `{t > 0}`, and its composites with the projections of the join are the retraction
`U → Z`, the normalized mean `V → S^{m-1}` and the map `U ∩ V → S^{m-1} × Z`.

* `exists_homotopyEquiv_joinFun`: **if the normalized mean `V → S^{m-1}` is a homotopy
  equivalence, then `joinFun` is a homotopy equivalence `|K| ≃ S^{m-1} ∗ Z`.**
* `joinFun_natural`: for a subcomplex `K ≤ K'` in general position, `joinFun` commutes with the
  inclusions of realizations and of zero slices (naturality in the scale).
-/

noncomputable section

open Set Topology Filter Real AbstractSimplicialComplex TopComb TopComb.Nerve TauCeti.SetLike
open TopComb.QuotientJoin
open scoped RealInnerProductSpace unitInterval ContinuousMap

namespace SphericalRips.JoinDec

open Law

variable {m : ℕ} {ι : Type*} {K : AbstractSimplicialComplex ι} {E : ι → Eu m}

/-! ## The three coordinates -/

variable (E) in
open Classical in
/-- The sphere coordinate: the normalized mean (`s₀` where the mean vanishes). -/
def hTot (s₀ : SphM m) (μ : Realization K) : SphM m :=
  if h : meanR E μ ≠ 0 then ⟨nrm (meanR E μ), nrm_mem h⟩ else s₀

variable (E) in
open Classical in
/-- The zero-slice coordinate: the balanced point (`z₀` outside `U`). -/
def zTot (z₀ : ZSl E K) (μ : Realization K) : ZSl E K :=
  if h : μ ∈ tiltSet E then ⟨nuPt E μ, nuPt_mem_zeroSet h⟩ else z₀

variable (E) in
/-- The join parameter `1 - ρ(μ)`. -/
def rhoV (μ : Realization K) : I :=
  ⟨1 - rhoU E μ, by constructor <;> linarith [rhoU_nonneg (E := E) μ, rhoU_le_one (E := E) μ]⟩

variable (E) in
/-- **The map to the join**, `μ ↦ [m(μ)/‖m(μ)‖, T_{w_μ} μ, 1 - ρ(μ)]`. -/
def joinFun (s₀ : SphM m) (z₀ : ZSl E K) (μ : Realization K) : QuotientJoin (SphM m) (ZSl E K) :=
  mk (hTot E s₀ μ, zTot E z₀ μ, rhoV E μ)

theorem hTot_of_mem {s₀ : SphM m} {μ : Realization K} (h : μ ∈ vSet E) :
    hTot E s₀ μ = ⟨nrm (meanR E μ), nrm_mem h⟩ := by
  have h' : meanR E μ ≠ 0 := h
  simp only [hTot, h', ne_eq, not_false_eq_true, ↓reduceDIte]

theorem zTot_of_mem {z₀ : ZSl E K} {μ : Realization K} (h : μ ∈ tiltSet E) :
    zTot E z₀ μ = ⟨nuPt E μ, nuPt_mem_zeroSet h⟩ := by
  simp only [zTot, h, ↓reduceDIte]

theorem continuous_rhoV (hK : GenFaces E K) : Continuous (rhoV (K := K) E) :=
  (continuous_const.sub (continuous_rhoU hK)).subtype_mk _

theorem rhoV_lt_one_iff (μ : Realization K) : (rhoV E μ : ℝ) < 1 ↔ μ ∈ tiltSet E := by
  change 1 - rhoU E μ < 1 ↔ _
  rw [← rhoU_pos_iff]
  constructor <;> intro h <;> linarith

theorem rhoV_pos_iff (hK : GenFaces E K) (μ : Realization K) :
    0 < (rhoV E μ : ℝ) ↔ μ ∈ vSet E := by
  change 0 < 1 - rhoU E μ ↔ meanR E μ ≠ 0
  have h1 := rhoU_le_one (E := E) μ
  have h2 := rhoU_eq_one_iff hK μ
  constructor
  · intro h h0
    have := h2.2 h0
    linarith
  · intro h
    have : rhoU E μ ≠ 1 := fun h' => h (h2.1 h')
    exact sub_pos.2 (lt_of_le_of_ne h1 this)

theorem rhoV_eq_zero_of_not_mem (hK : GenFaces E K) {μ : Realization K} (h : μ ∉ vSet E) :
    rhoV E μ = 0 := by
  have hz : μ ∈ zeroSet E := Classical.byContradiction fun hc => h hc
  apply Subtype.ext
  change 1 - rhoU E μ = 0
  rw [(rhoU_eq_one_iff hK μ).2 hz, sub_self]

theorem rhoV_eq_one_of_not_mem {μ : Realization K} (h : μ ∉ tiltSet E) : rhoV E μ = 1 := by
  apply Subtype.ext
  change 1 - rhoU E μ = 1
  have : rhoU E μ = 0 := by simp [rhoU, h]
  rw [this, sub_zero]

theorem continuousAt_hTot {s₀ : SphM m} {μ : Realization K} (h : μ ∈ vSet E) :
    ContinuousAt (hTot (K := K) E s₀) μ := by
  have hc : ContinuousAt (fun ν : Realization K => nrm (meanR E ν)) μ :=
    ContinuousAt.comp (g := nrm) (continuousAt_nrm h) continuous_meanR.continuousAt
  refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 (hc.congr ?_)
  filter_upwards [isOpen_vSet.mem_nhds h] with ν hν
  change _ = (hTot E s₀ ν).1
  rw [hTot_of_mem hν]

theorem continuousAt_zTot (hK : GenFaces E K) {z₀ : ZSl E K} {μ : Realization K}
    (h : μ ∈ tiltSet E) : ContinuousAt (zTot E z₀) μ := by
  have hon : ContinuousOn (nuPt (K := K) E) (tiltSet E) :=
    continuousOn_iff_continuous_domRestrict.2 (continuous_nuPt_tiltSet hK)
  have hc : ContinuousAt (nuPt (K := K) E) μ := hon.continuousAt ((isOpen_tiltSet hK).mem_nhds h)
  refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 (hc.congr ?_)
  filter_upwards [(isOpen_tiltSet hK).mem_nhds h] with ν hν
  change _ = (zTot E z₀ ν).1
  rw [zTot_of_mem hν]

/-- The balanced points with support in a finite set, together with the junk point, form a
compact subset of the zero slice. -/
theorem isCompact_zTot_face (z₀ : ZSl E K) (τ : Finset ι) :
    IsCompact ({z : ZSl E K | z.1.1.support ⊆ τ} ∪ {z₀}) := by
  refine IsCompact.union ?_ isCompact_singleton
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have hc : IsCompact {x : Realization K | (x.1.support : Set ι) ⊆ (τ : Set ι)} :=
    K.isCompact_setOf_support_subset (τ : Set ι) τ.finite_toSet
  have h : Subtype.val '' {z : ZSl E K | z.1.1.support ⊆ τ} =
      {x : Realization K | (x.1.support : Set ι) ⊆ (τ : Set ι)} ∩ zeroSet E := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Finset.coe_subset.2 hz, z.2⟩
    · rintro ⟨hx, hz⟩
      exact ⟨⟨x, hz⟩, Finset.coe_subset.1 hx, rfl⟩
  rw [h]
  exact hc.inter_right (isClosed_zeroSet (E := E))

theorem continuous_joinFun (hK : GenFaces E K) (s₀ : SphM m) (z₀ : ZSl E K) :
    Continuous (joinFun (K := K) E s₀ z₀) := by
  refine continuous_iff_faceInclusion.2 fun τ => continuous_iff_continuousAt.2 fun x₀ => ?_
  have hc : ContinuousAt (fun x => rhoV E (faceInclusion K τ x)) x₀ :=
    ((continuous_rhoV hK).comp (continuous_faceInclusion K τ)).continuousAt
  have hfi := (continuous_faceInclusion K τ).continuousAt (x := x₀)
  by_cases hV : faceInclusion K τ x₀ ∈ vSet E
  · by_cases hU : faceInclusion K τ x₀ ∈ tiltSet E
    · have ha : ContinuousAt (fun x => hTot E s₀ (faceInclusion K τ x)) x₀ :=
        ContinuousAt.comp (g := hTot E s₀) (continuousAt_hTot hV) hfi
      have hb : ContinuousAt (fun x => zTot E z₀ (faceInclusion K τ x)) x₀ :=
        ContinuousAt.comp (g := zTot E z₀) (continuousAt_zTot hK hU) hfi
      exact continuous_mk.continuousAt.comp (ha.prodMk (hb.prodMk hc))
    · have ha : ContinuousAt (fun x => hTot E s₀ (faceInclusion K τ x)) x₀ :=
        ContinuousAt.comp (g := hTot E s₀) (continuousAt_hTot hV) hfi
      refine continuousAt_mk_of_param_one (isCompact_zTot_face z₀ τ.1) (fun x => ?_) ha hc
        (rhoV_eq_one_of_not_mem hU)
      by_cases hx : faceInclusion K τ x ∈ tiltSet E
      · left
        rw [zTot_of_mem hx]
        change (nuPt E (faceInclusion K τ x)).1.support ⊆ τ.1
        rw [support_nuPt]
        exact support_faceInclusion τ x
      · right
        simp [zTot, hx]
  · have hU : faceInclusion K τ x₀ ∈ tiltSet E :=
      zeroSet_subset_tiltSet (Classical.byContradiction fun hc => hV hc)
    have hb : ContinuousAt (fun x => zTot E z₀ (faceInclusion K τ x)) x₀ :=
      ContinuousAt.comp (g := zTot E z₀) (continuousAt_zTot hK hU) hfi
    exact continuousAt_mk_of_param_zero hb hc (rhoV_eq_zero_of_not_mem hK hV)

variable (E) in
/-- The map to the join as a continuous map. -/
def joinMap (hK : GenFaces E K) (s₀ : SphM m) (z₀ : ZSl E K) :
    C(Realization K, QuotientJoin (SphM m) (ZSl E K)) :=
  ⟨joinFun E s₀ z₀, continuous_joinFun hK s₀ z₀⟩

/-! ## The gluing argument -/

theorem mapsTo_joinFun_tiltSet (s₀ : SphM m) (z₀ : ZSl E K) :
    MapsTo (joinFun (K := K) E s₀ z₀) (tiltSet E) nearY := fun μ hμ =>
  (rhoV_lt_one_iff μ).2 hμ

theorem mapsTo_joinFun_vSet (hK : GenFaces E K) (s₀ : SphM m) (z₀ : ZSl E K) :
    MapsTo (joinFun (K := K) E s₀ z₀) (vSet E) nearX := fun μ hμ =>
  (rhoV_pos_iff hK μ).2 hμ

/-- **`thm:join` for a complex in general position**: if the normalized mean `V → S^{m-1}` is a
homotopy equivalence, the map `μ ↦ [m(μ)/‖m(μ)‖, T_{w_μ} μ, 1 - ρ(μ)]` is a homotopy equivalence
of the weak realization with the join `S^{m-1} ∗ Z` of the sphere and the zero slice. -/
theorem exists_homotopyEquiv_joinMap (hK : GenFaces E K) (s₀ : SphM m) (z₀ : ZSl E K)
    (hV : ∃ e : vSet (K := K) E ≃ₕ SphM m, e.toFun = hSMap) :
    ∃ e : Realization K ≃ₕ QuotientJoin (SphM m) (ZSl E K), e.toFun = joinMap E hK s₀ z₀ := by
  have hA : IsHomotopyEquivOn (joinMap E hK s₀ z₀) (tiltSet E) nearY := by
    rw [isHomotopyEquivOn_iff (mapsTo_joinFun_tiltSet s₀ z₀)]
    refine exists_homotopyEquiv_of_comp_left (g := toY) ⟨nearYEquiv s₀, rfl⟩
      ⟨uEquivZ hK, ContinuousMap.ext fun μ => ?_⟩
    have h1 := toY_mk (hTot E s₀ μ.1, zTot E z₀ μ.1, rhoV E μ.1)
      (mapsTo_joinFun_tiltSet s₀ z₀ μ.2)
    refine Eq.trans ?_ h1.symm
    exact (zTot_of_mem μ.2).symm
  have hB : IsHomotopyEquivOn (joinMap E hK s₀ z₀) (vSet E) nearX := by
    rw [isHomotopyEquivOn_iff (mapsTo_joinFun_vSet hK s₀ z₀)]
    obtain ⟨e, he⟩ := hV
    refine exists_homotopyEquiv_of_comp_left (g := toX) ⟨nearXEquiv z₀, rfl⟩
      ⟨e, ContinuousMap.ext fun μ => ?_⟩
    rw [he]
    have h1 := toX_mk (hTot E s₀ μ.1, zTot E z₀ μ.1, rhoV E μ.1)
      (mapsTo_joinFun_vSet hK s₀ z₀ μ.2)
    refine Eq.trans ?_ h1.symm
    exact (hTot_of_mem μ.2).symm
  have hI : IsHomotopyEquivOn (joinMap E hK s₀ z₀) (tiltSet E ∩ vSet E) (nearY ∩ nearX) := by
    have hm : MapsTo (joinMap E hK s₀ z₀) (tiltSet E ∩ vSet E) (nearY ∩ nearX) := fun μ hμ =>
      ⟨mapsTo_joinFun_tiltSet s₀ z₀ hμ.1, mapsTo_joinFun_vSet hK s₀ z₀ hμ.2⟩
    rw [isHomotopyEquivOn_iff hm]
    refine exists_homotopyEquiv_of_comp_left (g := toProd) ⟨nearProdEquiv, rfl⟩
      ⟨pEquiv hK, ContinuousMap.ext fun μ => ?_⟩
    have h1 := toProd_mk (hTot E s₀ μ.1, zTot E z₀ μ.1, rhoV E μ.1) (hm μ.2)
    refine Eq.trans ?_ h1.symm
    exact Prod.ext (hTot_of_mem μ.2.2).symm (zTot_of_mem μ.2.1).symm
  refine exists_homotopyEquiv_of_union_of_partition
    ⟨fun μ => (rhoV E μ : ℝ), continuous_subtype_val.comp (continuous_rhoV hK)⟩
    (fun μ => (rhoV E μ).2.1) (fun μ => (rhoV E μ).2.2) (fun μ h => ?_) (fun μ h => ?_)
    ⟨fun z => (param z : ℝ), continuous_subtype_val.comp param.continuous⟩
    (fun z => (param z).2.1) (fun z => (param z).2.2) (fun z h => ?_) (fun z h => ?_) hA hB hI
  · exact (rhoV_lt_one_iff μ).1 (lt_of_le_of_ne (rhoV E μ).2.2 h)
  · exact (rhoV_pos_iff hK μ).1 (lt_of_le_of_ne (rhoV E μ).2.1 (Ne.symm h))
  · exact lt_of_le_of_ne (param z).2.2 h
  · exact lt_of_le_of_ne (param z).2.1 (Ne.symm h)

/-! ## Naturality -/

theorem GenFaces.of_le {K' : AbstractSimplicialComplex ι} (hK' : GenFaces E K') (h : K ≤ K') :
    GenFaces E K := fun τ hτ => hK' τ (h hτ)

theorem realizationMap_mem_zeroSet {K₁ K₂ : AbstractSimplicialComplex ι} (h : K₁ ≤ K₂)
    {μ : Realization K₁} (hμ : μ ∈ zeroSet E) : realizationMap h μ ∈ zeroSet E := by
  change meanR E (realizationMap h μ) = 0
  unfold meanR
  rw [realizationMap_val]
  exact hμ

/-- The inclusion of zero slices for `K ≤ K'`. -/
def zMap (E : ι → Eu m) {K₁ K₂ : AbstractSimplicialComplex ι} (h : K₁ ≤ K₂) :
    C(ZSl E K₁, ZSl E K₂) :=
  ⟨fun z => ⟨realizationMap h z.1, realizationMap_mem_zeroSet h z.2⟩,
    ((continuous_realizationMap h).comp continuous_subtype_val).subtype_mk _⟩

section Natural

variable {K' : AbstractSimplicialComplex ι} (hKK' : K ≤ K')

theorem meanR_realizationMap (μ : Realization K) :
    meanR E (realizationMap hKK' μ) = meanR E μ := by
  simp [meanR]

theorem tM_realizationMap (w : Eu m) (μ : Realization K) :
    tM E w (realizationMap hKK' μ) = tM E w μ := by
  simp [tM]

theorem tZ_realizationMap (w : Eu m) (μ : Realization K) :
    tZ E w (realizationMap hKK' μ) = tZ E w μ := by
  simp [tZ]

theorem mem_tiltSet_realizationMap (μ : Realization K) :
    realizationMap hKK' μ ∈ tiltSet E ↔ μ ∈ tiltSet E := by
  simp only [tiltSet, mem_ofPred_eq, tM_realizationMap]

theorem balP_realizationMap (hK' : GenFaces E K') (μ : Realization K) :
    balP E (realizationMap hKK' μ) = balP E μ := by
  by_cases h : μ ∈ tiltSet E
  · exact (eq_balP hK' (by rw [tM_realizationMap]; exact tM_balP h)).symm
  · have h' : realizationMap hKK' μ ∉ tiltSet E := by rwa [mem_tiltSet_realizationMap]
    have e1 : ¬ ∃ w, tM E w (realizationMap hKK' μ) = 0 := h'
    have e2 : ¬ ∃ w, tM E w μ = 0 := h
    simp only [balP, e1, e2, ↓reduceDIte]

theorem tiltPt_realizationMap (w : Eu m) (μ : Realization K) :
    (tiltPt E w (realizationMap hKK' μ)).1 = (tiltPt E w μ).1 := by
  ext i
  rw [tiltPt_apply, tiltPt_apply, tZ_realizationMap, realizationMap_val]

theorem rhoU_realizationMap (hK' : GenFaces E K') (μ : Realization K) :
    rhoU E (realizationMap hKK' μ) = rhoU E μ := by
  have h1 := mem_tiltSet_realizationMap (E := E) hKK' μ
  unfold rhoU
  by_cases h : μ ∈ tiltSet E
  · simp only [h, h1.2 h, ↓reduceIte, balP_realizationMap hKK' hK']
  · have h' : realizationMap hKK' μ ∉ tiltSet E := fun h'' => h (h1.1 h'')
    simp only [h, h', ↓reduceIte]

/-- **Naturality**: the map to the join commutes with the inclusions for `K ≤ K'`. -/
theorem joinFun_natural (hK' : GenFaces E K') (s₀ : SphM m) (z₀ : ZSl E K) (z₀' : ZSl E K')
    (μ : Realization K) :
    joinFun E s₀ z₀' (realizationMap hKK' μ) =
      QuotientJoin.map (ContinuousMap.id _) (zMap E hKK') (joinFun E s₀ z₀ μ) := by
  have hr : rhoV E (realizationMap hKK' μ) = rhoV E μ :=
    Subtype.ext (by simp only [rhoV, rhoU_realizationMap hKK' hK'])
  rw [joinFun, joinFun, map_mk, hr]
  simp only [ContinuousMap.id_apply]
  by_cases hU : μ ∈ tiltSet E
  · have hU' : realizationMap hKK' μ ∈ tiltSet E := (mem_tiltSet_realizationMap hKK' μ).2 hU
    have hz : zTot E z₀' (realizationMap hKK' μ) = zMap E hKK' (zTot E z₀ μ) := by
      rw [zTot_of_mem hU', zTot_of_mem hU]
      refine Subtype.ext (Subtype.ext ?_)
      change (tiltPt E _ (realizationMap hKK' μ)).1 = (realizationMap hKK' (tiltPt E _ μ)).1
      rw [tiltPt_realizationMap, realizationMap_val, balP_realizationMap hKK' hK']
    rw [hz]
    by_cases hV : μ ∈ vSet E
    · have hV' : realizationMap hKK' μ ∈ vSet E := by
        change meanR E _ ≠ 0; rw [meanR_realizationMap]; exact hV
      rw [hTot_of_mem hV', hTot_of_mem hV]
      simp only [meanR_realizationMap]
    · exact mk_eq_of_eq_zero (rhoV_eq_zero_of_not_mem (hK'.of_le hKK') hV)
  · exact mk_eq_of_eq_one (rhoV_eq_one_of_not_mem hU)

end Natural

end SphericalRips.JoinDec
