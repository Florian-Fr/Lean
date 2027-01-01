module

public import TopComb.SpacesWithCenters.HomotopyInverses
public import TopComb.SpacesWithCenters.SubdivisionHomotopy

/-!
# Inclusions of Vietoris–Rips complexes of spaces with centers

Let `X` have `λ`-centers below `D₀`. For `0 < β ≤ β' < D₀` the inclusion `ℛ_β(X) → ℛ_{β'}(X)` of
closed Vietoris–Rips complexes is a homotopy equivalence
(`TopComb.SpacesWithCenters.HasCenters.isHomotopyEquiv_ripsInclusion`, Proposition 5.1 of
R. Komendarczyk, *Homotopy stability and Vietoris–Rips reconstruction for spaces with centers*,
arXiv:2612.46767). Completeness of `X` is not assumed.

* `CenterMap.simplicialMap`: for a vertex map `f : K → X` with `d(f(u), f(w)) ≤ b < D₀` on every
  simplex and `λ b ≤ a`, the map `σ ↦ c(f(σ))` is a simplicial map `sd K → ℛ_a(X)`.
* `toSd_realizationInclusion`: the homeomorphism `|K| ≅ |sd K|` is natural for subcomplexes.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex TauCeti.SetLike
open PreAbstractSimplicialComplex (SimplicialMap)

namespace TopComb.SpacesWithCenters

universe u v

attribute [local instance] Classical.decEq

/-! ### Subdivisions of subcomplexes -/

section Subcomplex

variable {V : Type v} {K K' : AbstractSimplicialComplex V}

/-- The inclusion of a subcomplex as a continuous map of realizations. -/
def realizationInclusion (h : K ≤ K') : C(Realization K, Realization K') :=
  (SimplicialMap.inclusion (K := K.toPreAbstractSimplicialComplex)
    (K' := K'.toPreAbstractSimplicialComplex) h).realizationMap

@[simp]
theorem realizationInclusion_val (h : K ≤ K') (p : Realization K) :
    (realizationInclusion h p).1 = p.1 := by
  simp only [realizationInclusion, SimplicialMap.realizationMap_val, SimplicialMap.coe_inclusion,
    Finsupp.mapDomain_id]

/-- The inclusion `sd K → sd K'` of the subdivision of a subcomplex. -/
def sdInclusion (h : K ≤ K') :
    SimplicialMap (sd K).toPreAbstractSimplicialComplex (sd K').toPreAbstractSimplicialComplex where
  toFun σ := ⟨σ.1, h σ.2⟩
  map_face' ρ hρ := by
    have h1 := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.1 hρ
    refine TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.2
      ⟨h1.1.image _, fun σ hσ τ hτ => ?_⟩
    obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.1 hσ
    obtain ⟨τ₀, hτ₀, rfl⟩ := Finset.mem_image.1 hτ
    exact h1.2 σ₀ hσ₀ τ₀ hτ₀

@[simp]
theorem sdInclusion_apply (h : K ≤ K') (σ : Face K) : sdInclusion h σ = ⟨σ.1, h σ.2⟩ := rfl

/-- The identification of `|K|` with `|sd K|` is natural for subcomplexes. -/
theorem toSd_realizationInclusion (h : K ≤ K') (p : Realization K) :
    toSd K' (realizationInclusion h p) = (sdInclusion h).realizationMap (toSd K p) := by
  rw [toSd, Homeomorph.symm_apply_eq, barycentricSubdivisionRealizationHomeomorph_apply]
  apply Subtype.ext
  rw [barycentricSubdivisionRealizationMap_val, SimplicialMap.realizationMap_val,
    barycentricSubdivisionLinearMap_eq_linearCombination, Finsupp.linearCombination_mapDomain]
  have hb : faceBarycenter K' ∘ (sdInclusion h) = faceBarycenter K := by
    funext σ
    apply Finsupp.ext
    intro v
    simp only [Function.comp_apply, faceBarycenter_apply, sdInclusion_apply]
  rw [hb, realizationInclusion_val, ← barycentricSubdivisionLinearMap_eq_linearCombination,
    ← barycentricSubdivisionRealizationMap_val, barycentricSubdivisionRealizationMap_toSd]

end Subcomplex

/-! ### Centers of simplices as a simplicial map -/

namespace CenterMap

variable {X : Type u} [MetricSpace X] {lam D₀ : ℝ} (c : CenterMap X lam D₀)

/-- For a vertex map `f : K → X` with `d(f(u), f(w)) ≤ b < D₀` on every simplex and `λ b ≤ a`, the
simplicial map `sd K → ℛ_a(X)` that sends a simplex `σ` to the center `c(f(σ))`. -/
def simplicialMap {V : Type v} (K : AbstractSimplicialComplex V) (f : V → X) {a b : ℝ}
    (ha : 0 < a) (hb : b < D₀) (hab : lam * b ≤ a)
    (h : ∀ σ ∈ K, ∀ u ∈ σ, ∀ w ∈ σ, dist (f u) (f w) ≤ b) :
    SimplicialMap (sd K).toPreAbstractSimplicialComplex
      (ripsComplex X ha).toPreAbstractSimplicialComplex where
  toFun := c.subdivide K f
  map_face' ρ hρ := by
    refine ⟨((sd K).isRelLowerSet_faces hρ).1.image _, ?_⟩
    simp only [Finset.forall_mem_image]
    exact fun τ hτ τ' hτ' => (c.dist_subdivide_subdivide_le hρ hb
      (fun τ _ => h τ.1 τ.2) τ hτ τ' hτ').trans hab

@[simp]
theorem simplicialMap_apply {V : Type v} {K : AbstractSimplicialComplex V} {f : V → X} {a b : ℝ}
    {ha : 0 < a} {hb : b < D₀} {hab : lam * b ≤ a}
    {h : ∀ σ ∈ K, ∀ u ∈ σ, ∀ w ∈ σ, dist (f u) (f w) ≤ b} (σ : Face K) :
    c.simplicialMap K f ha hb hab h σ = c.subdivide K f σ := rfl

end CenterMap

/-! ### Proposition 5.1 -/

variable {X : Type u} [MetricSpace X] {lam D₀ : ℝ}

/-- The inclusion `|ℛ_β(X)| → |ℛ_{β'}(X)|` for `β ≤ β'`. -/
def ripsInclusion (X : Type u) [MetricSpace X] {β β' : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    (h : β ≤ β') : C(Realization (ripsComplex X hβ), Realization (ripsComplex X hβ')) :=
  realizationInclusion (ripsComplex_mono hβ hβ' h)

theorem ripsInclusion_val {β β' : ℝ} {hβ : 0 < β} {hβ' : 0 < β'} {h : β ≤ β'}
    (p : Realization (ripsComplex X hβ)) : (ripsInclusion X hβ hβ' h p).1 = p.1 :=
  realizationInclusion_val _ p

theorem ripsInclusion_self {β : ℝ} (hβ : 0 < β) :
    ripsInclusion X hβ hβ le_rfl = ContinuousMap.id _ :=
  ContinuousMap.ext fun p => Subtype.ext (ripsInclusion_val p)

theorem ripsInclusion_comp {β β' β'' : ℝ} {hβ : 0 < β} {hβ' : 0 < β'} {hβ'' : 0 < β''}
    {h : β ≤ β'} {h' : β' ≤ β''} : (ripsInclusion X hβ' hβ'' h').comp (ripsInclusion X hβ hβ' h) =
      ripsInclusion X hβ hβ'' (h.trans h') :=
  ContinuousMap.ext fun p => Subtype.ext <| by
    rw [ContinuousMap.comp_apply, ripsInclusion_val, ripsInclusion_val, ripsInclusion_val]

/-- One step of Proposition 5.1 of arXiv:2612.46767: the case `λ t ≤ β`. -/
theorem CenterMap.isHomotopyEquiv_ripsInclusion_of_mul_le (c : CenterMap X lam D₀) {β t : ℝ}
    (hβ : 0 < β) (ht : 0 < t) (hβt : β ≤ t) (htD : t < D₀) (hl : lam * t ≤ β) :
    IsHomotopyEquiv (ripsInclusion X hβ ht hβt) := by
  have hK : ∀ {s : ℝ} (hs : 0 < s), s ≤ t → ∀ σ ∈ ripsComplex X hs, ∀ u ∈ σ, ∀ w ∈ σ,
      dist (id u) (id w) ≤ t := fun hs hst σ hσ u hu w hw => (hσ.2 u hu w hw).trans hst
  -- the centers of the simplices of `ℛ_s(X)`, as a vertex of `ℛ_β(X)`
  let F := fun {s : ℝ} (hs : 0 < s) (hst : s ≤ t) =>
    c.simplicialMap (ripsComplex X hs) id hβ htD hl (hK hs hst)
  -- `σ` together with its center is a simplex
  have hins : ∀ {s : ℝ} (hs : 0 < s) (hst : s ≤ t) (σ : Face (ripsComplex X hs)),
      insert (c.subdivide (ripsComplex X hs) id σ) σ.1 ∈ ripsComplex X hs := by
    intro s hs hst σ
    have h1 : ∀ x ∈ σ.1, dist (c.subdivide (ripsComplex X hs) id σ) x ≤ s := fun x hx =>
      (c.dist_subdivide_le (f := id) (hst.trans_lt htD) (fun u hu w hw => σ.2.2 u hu w hw)
        hx).trans (by nlinarith [c.lt_one])
    refine ⟨Finset.insert_nonempty _ _, fun x hx y hy => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · simpa using hs.le
    · exact h1 y hy
    · rw [dist_comm]
      exact h1 x hx
    · exact σ.2.2 x hx y hy
  refine ⟨((F ht le_rfl).realizationMap).comp (toSdMap _), ?_, ?_⟩
  · -- the composite on `ℛ_β(X)`
    have h := realizationMap_homotopic_of_barycentricSubdivision (isFlagComplex_ripsComplex hβ)
      (SimplicialMap.id (ripsComplex X hβ).toPreAbstractSimplicialComplex) (F hβ hβt)
      fun σ => by
        rw [SimplicialMap.coe_id, Finset.image_id]
        exact hins hβ hβt σ
    rw [SimplicialMap.realizationMap_id] at h
    convert h.symm using 1
    refine ContinuousMap.ext fun p => ?_
    change (F ht le_rfl).realizationMap (toSd _ (realizationInclusion _ p)) =
      (F hβ hβt).realizationMap (toSd _ p)
    rw [toSd_realizationInclusion, ← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp]
    congr 2
    refine DFunLike.coe_injective ?_
    rw [SimplicialMap.coe_comp]
    rfl
  · -- the composite on `ℛ_t(X)`
    have h := realizationMap_homotopic_of_barycentricSubdivision (isFlagComplex_ripsComplex ht)
      (SimplicialMap.id (ripsComplex X ht).toPreAbstractSimplicialComplex)
      ((SimplicialMap.inclusion (ripsComplex_mono hβ ht hβt)).comp (F ht le_rfl))
      fun σ => by
        rw [SimplicialMap.coe_id, Finset.image_id, SimplicialMap.coe_comp,
          SimplicialMap.coe_inclusion, Function.id_comp]
        exact hins ht le_rfl σ
    rw [SimplicialMap.realizationMap_id, SimplicialMap.realizationMap_comp] at h
    exact h.symm

/-- **Proposition 5.1 of arXiv:2612.46767.** Let `X` have `λ`-centers below `D₀`. If
`0 < β ≤ β' < D₀`, then the inclusion `ℛ_β(X) → ℛ_{β'}(X)` is a homotopy equivalence. -/
theorem HasCenters.isHomotopyEquiv_ripsInclusion (h : HasCenters X lam D₀) {β β' : ℝ}
    (hβ : 0 < β) (hβ' : 0 < β') (hββ' : β ≤ β') (hD : β' < D₀) :
    IsHomotopyEquiv (ripsInclusion X hβ hβ' hββ') := by
  obtain ⟨c⟩ := h
  -- finitely many steps by factors at most `1 / λ` suffice
  obtain ⟨n, hn⟩ : ∃ n : ℕ, lam ^ n * β' ≤ β := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one c.lam_nonneg c.lt_one).mul_const β'
    rw [zero_mul] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hβ)).exists
    exact ⟨n, hn.le⟩
  induction n generalizing β' with
  | zero =>
    obtain rfl : β = β' := le_antisymm hββ' (by simpa using hn)
    rw [ripsInclusion_self]
    exact IsHomotopyEquiv.id _
  | succ n ih =>
    have hpos : 0 < max β (lam * β') := lt_max_of_lt_left hβ
    have hle : max β (lam * β') ≤ β' := max_le hββ' (by nlinarith [c.lt_one])
    have h1 := c.isHomotopyEquiv_ripsInclusion_of_mul_le hpos hβ' hle hD (le_max_right _ _)
    have h2 := ih hpos (le_max_left _ _) (hle.trans_lt hD) (by
      rw [mul_max_of_nonneg _ _ (pow_nonneg c.lam_nonneg n)]
      refine max_le (mul_le_of_le_one_left hβ.le (pow_le_one₀ c.lam_nonneg c.lt_one.le)) ?_
      rwa [← mul_assoc, ← pow_succ])
    have h3 := h1.comp h2
    rwa [ripsInclusion_comp] at h3

/-- Proposition 5.1 of arXiv:2612.46767 as a homotopy equivalence of spaces, for scales in any
order. -/
theorem HasCenters.nonempty_homotopyEquiv_ripsComplex (h : HasCenters X lam D₀) {β β' : ℝ}
    (hβ : 0 < β) (hβ' : 0 < β') (hD : β < D₀) (hD' : β' < D₀) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex X hβ))
      (Realization (ripsComplex X hβ'))) := by
  rcases le_total β β' with hle | hle
  · exact (h.isHomotopyEquiv_ripsInclusion hβ hβ' hle hD').nonempty_homotopyEquiv
  · exact (h.isHomotopyEquiv_ripsInclusion hβ' hβ hle hD).nonempty_homotopyEquiv.map .symm

end TopComb.SpacesWithCenters
