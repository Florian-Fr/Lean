module

public import TauCeti.Topology.VectorBundle.IdempotentRange
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TopComb.InvolutionInvariant.PointGerms

@[expose] public section

/-!
# The class of a family of projections with positive frames

Let `Q : B → End(V)` be a continuous family of projections of rank `r = dim F`. An orientation of
the bundle of the spaces `Q_b(V)` is given by sets of positive frames `F → Q_b(V)`: two positive
frames differ by an automorphism of `F` with a positive determinant, and near a positive frame over
`b` there are positive frames over the points near `b`
(`TopComb.InvolutionInvariant.IsFrameOrientation`). For a class `g ∈ Hʳ(F, F ∖ 0)` there is a class
of the total space that pulls back to `g` along each positive frame
(`TopComb.InvolutionInvariant.IsFrameOrientation.exists_class`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Bundle CategoryTheory
open TopComb.FramedManifolds TopComb.BaseBordism

namespace TopComb.InvolutionInvariant

variable {B V F : Type} [TopologicalSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F]

/-- **Orientations by positive frames** of the bundle of the ranges of a family of projections. -/
structure IsFrameOrientation [NormedSpace ℝ F] (Q : C(B, V →L[ℝ] V)) (Pos : B → Set (F →L[ℝ] V)) :
    Prop where
  /-- Each fibre has a positive frame. -/
  nonempty : ∀ b, (Pos b).Nonempty
  /-- The values of a frame are in the fibre. -/
  apply_eq : ∀ b, ∀ κ ∈ Pos b, ∀ v, Q b (κ v) = κ v
  /-- Frames are injective. -/
  injective : ∀ b, ∀ κ ∈ Pos b, Injective κ
  /-- Two positive frames differ by an automorphism with a positive determinant. -/
  det_pos : ∀ b, ∀ κ ∈ Pos b, ∀ κ' ∈ Pos b, ∀ L : F →L[ℝ] F, κ' = κ ∘L L → 0 < L.det
  /-- Near a positive frame there are positive frames over the points near its base point. -/
  eventually : ∀ b₀, ∀ κ₀ ∈ Pos b₀, ∀ U ∈ 𝓝 κ₀, ∀ᶠ b in 𝓝 b₀, ∃ κ ∈ Pos b, κ ∈ U

namespace IsFrameOrientation

variable [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ V]
  {Q : C(B, V →L[ℝ] V)} {Pos : B → Set (F →L[ℝ] V)}

/-- A frame as an isomorphism with the fibre. -/
def equiv (H : IsFrameOrientation Q Pos)
    (hr : ∀ b, finrank ℝ (Q b : V →ₗ[ℝ] V).range = finrank ℝ F) {b : B} {κ : F →L[ℝ] V}
    (hκ : κ ∈ Pos b) : F ≃L[ℝ] (Q b).range :=
  (LinearEquiv.ofInjectiveOfFinrankEq
    ((κ : F →ₗ[ℝ] V).codRestrict (Q b).range fun v ↦ ⟨κ v, H.apply_eq b κ hκ v⟩)
      (fun _ _ h ↦ H.injective b κ hκ (congrArg Subtype.val h)) (hr b).symm).toContinuousLinearEquiv

theorem coe_equiv (H : IsFrameOrientation Q Pos)
    (hr : ∀ b, finrank ℝ (Q b : V →ₗ[ℝ] V).range = finrank ℝ F) {b : B} {κ : F →L[ℝ] V}
    (hκ : κ ∈ Pos b) (v : F) : (H.equiv hr hκ v : V) = κ v := rfl

/-- **The class of an orientation by positive frames.** -/
theorem exists_class (H : IsFrameOrientation Q Pos) (hQ : ∀ b, IsIdempotentElem (Q b))
    (hr : ∀ b, finrank ℝ (Q b : V →ₗ[ℝ] V).range = finrank ℝ F)
    (g : PairH ℝ F {0}ᶜ (finrank ℝ F)) :
    ∃ Θ : PairH ℝ (Tot Q) {z | z.vec ≠ 0} (finrank ℝ F), ∀ b κ (hκ : κ ∈ Pos b),
      pairPull (fibreMap b κ (H.apply_eq b κ hκ))
        (mapsTo_fibreMap (H.apply_eq b κ hκ) (H.injective b κ hκ)) (finrank ℝ F) Θ = g := by
  have hF (y) : Nonempty (F ≃L[ℝ] (Q y).range) := ⟨ContinuousLinearEquiv.ofFinrankEq (hr y).symm⟩
  let _ : FiberBundle F fun y => (Q y).range := rangeFiberBundle Q.continuous hQ hF
  have : VectorBundle ℝ F fun y => (Q y).range := rangeVectorBundle Q.continuous hQ hF
  let E : B → Type := fun y => (Q y).range
  let ι := Fin (finrank ℝ F)
  have hι : Fintype.card ι = finrank ℝ F := Fintype.card_fin _
  let ω : Orientation ℝ F ι := (Module.finBasisOfFinrankEq ℝ F rfl).orientation
  have hω {b κ κ'} (hκ : κ ∈ Pos b) (hκ' : κ' ∈ Pos b) :
      Orientation.map ι (H.equiv hr hκ).toLinearEquiv ω =
        Orientation.map ι (H.equiv hr hκ').toLinearEquiv ω := by
    let L := (H.equiv hr hκ).trans (H.equiv hr hκ').symm
    have hL : 0 < (L : F →L[ℝ] F).det := H.det_pos b κ' hκ' κ hκ L <| by
      ext v
      change _ = κ' ((H.equiv hr hκ').symm (H.equiv hr hκ v))
      rw [← H.coe_equiv hr hκ', ContinuousLinearEquiv.apply_symm_apply, coe_equiv]
    have h₁ := (Orientation.map_eq_iff_det_pos ω L.toLinearEquiv hι).2 hL
    have h₂ : L.toLinearEquiv.trans (H.equiv hr hκ').toLinearEquiv =
        (H.equiv hr hκ).toLinearEquiv :=
      LinearEquiv.ext fun v ↦ (H.equiv hr hκ').apply_symm_apply _
    rw [← h₂, Orientation.map_trans, h₁]
  let o : VectorBundleOrientation F E ι :=
    { toFun := fun b ↦ Orientation.map ι (H.equiv hr (H.nonempty b).some_mem).toLinearEquiv ω
      eventually_mapOrientation_eq' := fun b ↦ by
        let e := trivializationAt F E b
        have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
        obtain ⟨x₀, φ, he⟩ := (mem_trivializationAtlas_rangeFiberBundle_iff Q.continuous hQ hF e).1
          (trivialization_mem_atlas F E b)
        let c (z : B × (F →L[ℝ] V)) : F →L[ℝ] F := (φ.symm : (Q x₀).range →L[ℝ] F) ∘L
          (Q x₀).rangeRestrict ∘L Ring.inverse (Q z.1 * Q x₀ + (1 - Q z.1) * (1 - Q x₀)) ∘L z.2
        have hc {x : B} (hx : x ∈ e.baseSet) {κ} (hκ : κ ∈ Pos x) :
            (((H.equiv hr hκ).toLinearEquiv.trans (e.linearEquivAt ℝ x hx) : F ≃ₗ[ℝ] F) :
              F →ₗ[ℝ] F) = c (x, κ) := by
          refine LinearMap.ext fun v ↦ (congrArg (fun t : Trivialization F (π F E) ↦
            (t ⟨x, H.equiv hr hκ v⟩).2) he).symm.trans ?_
          exact congrArg Prod.snd (rangeTrivialization_apply Q.continuous hQ x₀ φ _)
        let κ₀ := (H.nonempty b).some
        have hκ₀ : κ₀ ∈ Pos b := (H.nonempty b).some_mem
        have hcc : ContinuousAt (fun z ↦ (c z).det) (b, κ₀) := by
          have h₁ : ContinuousAt
              (fun x ↦ Ring.inverse (Q x * Q x₀ + (1 - Q x) * (1 - Q x₀))) b := by
            refine (continuousOn_inverse_intertwiner Q.continuous x₀).continuousAt ?_
            filter_upwards [e.open_baseSet.mem_nhds hb] with x hx
            rw [← he] at hx
            exact (mem_baseSet_rangeTrivialization_iff Q.continuous hQ x₀ φ).1 hx
          have h₂ : ContinuousAt (fun z : B × (F →L[ℝ] V) ↦
              Ring.inverse (Q z.1 * Q x₀ + (1 - Q z.1) * (1 - Q x₀))) (b, κ₀) :=
            h₁.comp_of_eq (f := Prod.fst) continuousAt_fst rfl
          exact ContinuousLinearMap.continuous_det.continuousAt.comp (continuousAt_const.clm_comp
            (continuousAt_const.clm_comp (h₂.clm_comp continuousAt_snd)))
        have h₀ : (c (b, κ₀)).det ≠ 0 := by
          change LinearMap.det (c (b, κ₀) : F →ₗ[ℝ] F) ≠ 0
          rw [← hc hb hκ₀]
          exact (LinearEquiv.isUnit_det' _).ne_zero
        have h₁ := (hcc.mul continuousAt_const).eventually (lt_mem_nhds (mul_self_pos.2 h₀))
        rw [nhds_prod_eq] at h₁
        obtain ⟨W, hW, U, hU, hWU⟩ := Filter.eventually_prod_iff.1 h₁
        filter_upwards [hW, H.eventually b κ₀ hκ₀ {κ | U κ} hU] with x hx ⟨κ, hκ, hκU⟩ hxe
        rw [hω (H.nonempty x).some_mem hκ, Trivialization.mapOrientation_apply,
          Trivialization.mapOrientation_apply, ← Orientation.map_trans, ← Orientation.map_trans,
          Orientation.map_eq_map_iff_det_mul_pos _ _ _ hι, hc hxe hκ, hc hb hκ₀]
        exact hWU hx hκU }
  let Θ₀ := o.thomClassOfModel hι ω g
  let m : C(Tot Q, TotalSpace F E) :=
    ⟨fun z => ⟨z.pt, ⟨z.vec, z.vec, z.apply_vec⟩⟩,
      (isEmbedding_totalSpace_range F Q).continuous_iff.2
        (Tot.continuous_pt.prodMk Tot.continuous_vec)⟩
  have hm : MapsTo m {z | z.vec ≠ 0} (zeroSectionCompl F E) :=
    fun z hz => (mem_zeroSectionCompl (v := m z)).2 fun h₀ => hz (congrArg Subtype.val h₀)
  refine ⟨pairPull m hm _ Θ₀, fun b κ hκ ↦ ?_⟩
  let φ := H.equiv hr hκ
  let e : Trivialization F (π F E) := rangeTrivialization Q.continuous hQ b φ
  have hb : b ∈ e.baseSet := mem_baseSet_rangeTrivialization Q.continuous hQ b φ
  have : MemTrivializationAtlas e :=
    ⟨(mem_trivializationAtlas_rangeFiberBundle_iff Q.continuous hQ hF e).2 ⟨b, φ, rfl⟩⟩
  have heφ (w : (Q b).range) : e.linearEquivAt ℝ b hb w = φ.symm w :=
    congrArg Prod.snd (rangeTrivialization_apply_self Q.continuous hQ b φ w)
  have hoe : e.mapOrientation ι hb (o b) = ω := by
    change e.mapOrientation ι hb (Orientation.map ι _ ω) = ω
    rw [hω (H.nonempty b).some_mem hκ, Trivialization.mapOrientation_apply,
      ← Orientation.map_trans]
    have h₁ : φ.toLinearEquiv.trans (e.linearEquivAt ℝ b hb) = LinearEquiv.refl ℝ F :=
      LinearEquiv.ext fun v ↦ (heφ _).trans (φ.symm_apply_apply v)
    refine (congrArg (fun L ↦ Orientation.map ι L ω) h₁).trans ?_
    rw [Orientation.map_refl]
    rfl
  have h₁ := o.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
    (hι := hι) (g := g) e hb hoe
  rw [fiberThomPairMap_eq_ofSubsetMap, ContinuousLinearEquiv.complZeroPairIso_hom] at h₁
  let a : C((Q b).range, F) := (e.continuousLinearEquivAt ℝ b hb : C((Q b).range, F))
  have ha : MapsTo a {0}ᶜ {0}ᶜ := (e.continuousLinearEquivAt ℝ b hb).mapsTo_compl_zero
  let i : C((Q b).range, TotalSpace F E) :=
    ⟨(TotalSpace.mk b : E b → TotalSpace F E), FiberBundle.continuous_totalSpaceMk F E b⟩
  have hi : MapsTo i {0}ᶜ (zeroSectionCompl F E) := fun _ hx ↦ mem_zeroSectionCompl.2 hx
  have h₃ : pairPull i hi (finrank ℝ F) Θ₀ = pairPull a ha (finrank ℝ F) g := h₁
  have hφ : MapsTo (φ : C(F, (Q b).range)) {0}ᶜ {0}ᶜ := fun v hv h ↦ hv (φ.map_eq_zero_iff.1 h)
  have h₂ := congrArg (pairPull (φ : C(F, (Q b).range)) hφ (finrank ℝ F)) h₃
  rw [pairPull_pairPull, pairPull_pairPull] at h₂
  rw [pairPull_pairPull]
  refine h₂.trans ?_
  have h₄ : a.comp (φ : C(F, (Q b).range)) = ContinuousMap.id F :=
    ContinuousMap.ext fun v ↦ (heφ _).trans (φ.symm_apply_apply v)
  refine (LinearMap.congr_fun (pairPull_congr h₄ _ (mapsTo_id _) _) g).trans ?_
  exact pairPull_id _ _ g

/-- Each frame of a fibre is a positive frame up to an automorphism of `F`. -/
theorem exists_comp_eq (H : IsFrameOrientation Q Pos)
    (hr : ∀ b, finrank ℝ (Q b : V →ₗ[ℝ] V).range = finrank ℝ F) {b : B} {κ : F →L[ℝ] V}
    (hκ : ∀ y, Q b (κ y) = κ y) (hi : Injective κ) :
    ∃ (κ' : F →L[ℝ] V) (_ : κ' ∈ Pos b) (L : F ≃L[ℝ] F), ∀ v, κ (L v) = κ' v := by
  obtain ⟨κ', hκ'⟩ := H.nonempty b
  let φ : F ≃L[ℝ] (Q b).range := (LinearEquiv.ofInjectiveOfFinrankEq
    ((κ : F →ₗ[ℝ] V).codRestrict (Q b).range fun v ↦ ⟨κ v, hκ v⟩)
      (fun _ _ h ↦ hi (congrArg Subtype.val h)) (hr b).symm).toContinuousLinearEquiv
  exact ⟨κ', hκ', (H.equiv hr hκ').trans φ.symm, fun v ↦
    congrArg Subtype.val (φ.apply_symm_apply (H.equiv hr hκ' v))⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
theorem pairPull_fibreMap_comp {b : B} {κ κ' : F →L[ℝ] V} {L : F ≃L[ℝ] F}
    (hL : ∀ v, κ (L v) = κ' v) (hκ : ∀ y, Q b (κ y) = κ y) (hi : Injective κ)
    (hκ' : ∀ y, Q b (κ' y) = κ' y) (hi' : Injective κ') {n : ℕ}
    (Θ : PairH ℝ (Tot Q) {z | z.vec ≠ 0} n) :
    pairPull (fibreMap b κ' hκ') (mapsTo_fibreMap hκ' hi') n Θ =
      pairPull (L : C(F, F)) (mapsTo_equiv L) n
        (pairPull (fibreMap b κ hκ) (mapsTo_fibreMap hκ hi) n Θ) := by
  have h : fibreMap b κ' hκ' = (fibreMap b κ hκ).comp (L : C(F, F)) :=
    ContinuousMap.ext fun v ↦ Tot.ext rfl (hL v).symm
  rw [pairPull_pairPull]
  exact LinearMap.congr_fun (pairPull_congr h _ _ _) Θ

/-- The class is not zero on the fibres, if `g ≠ 0`. -/
theorem isFibrewiseNonzero (H : IsFrameOrientation Q Pos)
    (hr : ∀ b, finrank ℝ (Q b : V →ₗ[ℝ] V).range = finrank ℝ F)
    {g : PairH ℝ F {0}ᶜ (finrank ℝ F)} (hg : g ≠ 0)
    {Θ : PairH ℝ (Tot Q) {z | z.vec ≠ 0} (finrank ℝ F)} (hΘ : ∀ b κ (hκ : κ ∈ Pos b),
      pairPull (fibreMap b κ (H.apply_eq b κ hκ))
        (mapsTo_fibreMap (H.apply_eq b κ hκ) (H.injective b κ hκ)) (finrank ℝ F) Θ = g) :
    IsFibrewiseNonzero F Θ := by
  intro b κ hκ hi h₀
  obtain ⟨κ', hκ', L, hL⟩ := H.exists_comp_eq hr hκ hi
  have h₁ := pairPull_fibreMap_comp hL hκ hi (H.apply_eq b κ' hκ') (H.injective b κ' hκ') Θ
  rw [h₀, map_zero] at h₁
  exact hg ((hΘ b κ' hκ').symm.trans h₁)

end IsFrameOrientation

end TopComb.InvolutionInvariant
