module

public import TopComb.Polytopes.AvoidingFaces
public import TopComb.Polytopes.Graph
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TopComb.PLMfd.LinearSimplicial
public import TopComb.Polytope.Surjective

/-!
# The faces above a vertex

Let `f` be a linear functional that is not constant on any edge of the polytope `P`
(`TopComb.Polytopes.IsGeneric`), and let `w` be a vertex of `P`. The faces `F ≠ {w}` of `P` on which `f` is minimal at `w` form a poset
`UpFace P f w`. If `w` is neither the minimum nor the maximum of `f` on `P`, this poset is
contractible (`TopComb.Polytopes.contractibleSpace_upFace`).

For the proof let `R` be the part of `P` where `f ≥ f w`. The faces of `P` that contain `w` and a
point with `f > f w` correspond up to homotopy to the faces of `R` that contain `w` and are not
contained in the face `R ∩ {f = f w}`; these are contractible by
`TopComb.Polytopes.contractibleSpace_ge_not_le`. An induction on the dimension and Quillen's fiber
lemma pass to `UpFace P f w`.
-/

@[expose] public section

open Set Convex Filter Topology TauCeti.AbstractSimplicialComplex

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
  {f : E →ₗ[ℝ] ℝ} {w : E}

/-- The faces `F ≠ {w}` of `P` that contain `w` and on which `f` is minimal at `w`. -/
abbrev UpFace (P : Set E) (f : E →ₗ[ℝ] ℝ) (w : E) : Type _ :=
  {F : FaceLattice P // w ∈ F.1 ∧ F.1 ≠ {w} ∧ ∀ x ∈ F.1, f w ≤ f x}

/-- The linear functional `f` is **generic** for `P`: it is not constant on any edge of `P`. -/
def IsGeneric (P : Set E) (f : E →ₗ[ℝ] ℝ) : Prop := ∀ u, ∀ v ∈ neighbors P u, f u ≠ f v

/-- A functional that is injective on the vertices is generic. -/
theorem isGeneric_of_injOn (hP : IsPolytope P) [FiniteDimensional ℝ E]
    (hf : InjOn f (P.extremePoints ℝ)) : IsGeneric P f := by
  intro u v hv h
  obtain ⟨hvP, hne, hF⟩ := hv
  refine hne (hf hvP ?_ h.symm)
  rw [← isFace_singleton_iff hP]
  refine hF.trans hP ((isFace_singleton_iff (hP.of_isFace hF)).2 ?_)
  have hS := hP.of_isFace hF
  by_contra hu
  have hsub : (segment ℝ u v).extremePoints ℝ ⊆ {v} := fun x hx => by
    have h1 : x ∈ ({u, v} : Set E) := by
      rw [← convexHull_pair u v] at hx
      exact extremePoints_convexHull_subset hx
    rcases h1 with rfl | h1
    · exact absurd hx hu
    · exact h1
  have h2 : u ∈ ({v} : Set E) := by
    have h3 := left_mem_segment ℝ u v
    rw [hS.convexHull_extremePoints] at h3
    exact convexHull_min hsub (convex_singleton v) h3
  exact hne h2.symm

theorem IsGeneric.face [FiniteDimensional ℝ E] (hP : IsPolytope P) (hf : IsGeneric P f) {F : Set E}
    (hF : IsFace P F) : IsGeneric F f := by
  intro u v hv
  have hu : u ∈ F := hv.2.2.subset (left_mem_segment ℝ u v)
  rw [neighbors_face hP hF hu] at hv
  exact hf u v hv.1

/-- If the generic functional `f` is minimal at the vertex `w` on the face `F ≠ {w}`, then `f` has a
larger value on `F`. -/
theorem exists_lt_of_ne_singleton [FiniteDimensional ℝ E] (hP : IsPolytope P) (hf : IsGeneric P f)
    (hw : w ∈ P.extremePoints ℝ) {F : Set E} (hF : IsFace P F)
    (hwF : w ∈ F) (hne : F ≠ {w}) (hmin : ∀ x ∈ F, f w ≤ f x) : ∃ x ∈ F, f w < f x := by
  have hFP := hP.of_isFace hF
  have hwF' : w ∈ F.extremePoints ℝ := (mem_extremePoints_face hF).2 ⟨hw, hwF⟩
  obtain ⟨v, hv⟩ : (neighbors F w).Nonempty := by
    by_contra! hcon
    have h1 := span_neighbors hFP hwF'
    rw [hcon, image_empty, Submodule.span_empty] at h1
    refine hne (Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 hwF))
    have h2 := vsub_mem_vectorSpan ℝ hx hwF
    rw [← h1, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at h2
    exact h2
  have hvF : v ∈ F := hv.2.2.subset (right_mem_segment ℝ w v)
  exact ⟨v, hvF, lt_of_le_of_ne (hmin v hvF) (hf.face hP hF w v hv)⟩

/-- The part of `P` where `f ≥ c`. -/
def upperPart (P : Set E) (f : E →ₗ[ℝ] ℝ) (c : ℝ) : Set E := P ∩ {x | c ≤ f x}

theorem isFace_inter_upperPart {F : Set E} {c : ℝ} (hF : IsFace P F) :
    IsFace (upperPart P f c) (F ∩ {x | c ≤ f x}) := by
  intro hne
  obtain ⟨z, hz⟩ := hne
  obtain ⟨l, rfl⟩ := hF ⟨z, hz.1⟩
  refine ⟨l, Set.ext fun x => ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, fun y hy => hx.1.2 y hy.1⟩, fun hx =>
    ⟨⟨hx.1.1, fun y hy => (hz.1.2 y hy).trans (hx.2 z ⟨hz.1.1, hz.2⟩)⟩, hx.1.2⟩⟩⟩

variable [FiniteDimensional ℝ E]

theorem isPolytope_upperPart (hP : IsPolytope P) (f : E →ₗ[ℝ] ℝ) (c : ℝ) :
    IsPolytope (upperPart P f c) := by
  rcases (upperPart P f c).eq_empty_or_nonempty with h | h
  · rw [h]
    exact isPolytope_empty
  · have hP' := isCompactPolyhedron_iff_nonempty_and_isPolytope.2 ⟨h.mono inter_subset_left, hP⟩
    let g : E →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ E c -
      f.toContinuousLinearMap.toContinuousAffineMap
    have hset : {x : E | c ≤ f x} = {x | g x ≤ 0} := by
      ext x
      change c ≤ f x ↔ c - f x ≤ 0
      rw [sub_nonpos]
    refine (isCompactPolyhedron_iff_nonempty_and_isPolytope.1 (isCompactPolyhedron_iff.2
      ⟨h, ?_, ?_⟩)).2
    · refine hP.isCompact.inter_right ?_
      exact isClosed_le continuous_const f.continuous_of_finiteDimensional
    · rw [upperPart, hset]
      exact hP'.isConvexPolyhedron.inter (TauCeti.isConvexPolyhedron_setOf_le g)

/-- The part of the upper part of `P` where `f = c` is a face. -/
theorem isFace_level (P : Set E) (f : E →ₗ[ℝ] ℝ) (c : ℝ) :
    IsFace (upperPart P f c) {x ∈ upperPart P f c | f x ≤ c} := by
  intro hne
  obtain ⟨z, hz⟩ := hne
  refine ⟨-f.toContinuousLinearMap, Set.ext fun x => and_congr_right fun hx => ⟨fun h y hy => ?_,
    fun h => ?_⟩⟩
  · change -f y ≤ -f x
    exact neg_le_neg (h.trans hy.2)
  · have h1 : -f z ≤ -f x := h z hz.1
    linarith [hz.2]

/-- A face `F ≠ P` does not contain the upper part of `P`, if `f` has a value larger than `c`. -/
theorem not_upperPart_subset (hP : IsPolytope P) {c : ℝ} (hq : ∃ q ∈ P, c < f q) {F : Set E}
    (hF : IsFace P F) (hFP : F ≠ P) : ¬upperPart P f c ⊆ F := by
  intro hsub
  obtain ⟨q, hq, hcq⟩ := hq
  refine hFP (hF.subset.antisymm fun z hz => ?_)
  have hcont : Tendsto (fun ε : ℝ => f (AffineMap.lineMap q z ε)) (𝓝[>] 0) (𝓝 (f q)) := by
    have h1 : Continuous fun ε : ℝ => f (AffineMap.lineMap q z ε) :=
      f.continuous_of_finiteDimensional.comp AffineMap.lineMap_continuous
    have h2 := h1.tendsto 0
    simp only [AffineMap.lineMap_apply_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hε, hε0⟩, hε1⟩ := ((hcont.eventually (lt_mem_nhds hcq)).and
    self_mem_nhdsWithin |>.and (Ioo_mem_nhdsGT one_pos)).exists
  have hseg := lineMap_mem_openSegment (x := q) (y := z) hε0 hε1.2
  have hmem : AffineMap.lineMap q z ε ∈ F :=
    hsub ⟨hP.convex.segment_subset hq hz (openSegment_subset_segment ℝ q z hseg), hε.le⟩
  exact (((hP.isFace_iff_convex_and_isExtreme).1 hF).2).2 hz hq hmem (openSegment_symm ℝ q z ▸ hseg)

/-- A face `H` of the upper part of `P` other than the whole upper part and not in the level `c` is
contained in a proper face of `P`. -/
theorem exists_proper_face_superset (hP : IsPolytope P) {c : ℝ} {H : Set E}
    (hH : IsFace (upperPart P f c) H) (hHR : H ≠ upperPart P f c) (hx : ∃ x ∈ H, c < f x) :
    ∃ F, IsFace P F ∧ F ≠ P ∧ H ⊆ F := by
  have hR := isPolytope_upperPart hP f c
  have hHp := hR.of_isFace hH
  obtain ⟨y, hyH, hy⟩ := hx
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior hHp.convex ⟨y, hyH⟩
  have hxH := intrinsicInterior_subset hx
  have hxR := hH.subset hxH
  have hcx : c < f x := by
    refine lt_of_le_of_ne hxR.2 fun h => ?_
    have h1 := Polytope.subset_of_isFace_of_mem_intrinsicInterior (isFace_level P f c) hH.subset
      ⟨hxR, h.ge⟩ hx hyH
    exact hy.not_ge h1.2
  refine ⟨minimalFace P x, isFace_minimalFace hP hxR.1, fun hF => ?_,
    Polytope.subset_of_isFace_of_mem_intrinsicInterior (isFace_minimalFace hP hxR.1)
      (hH.subset.trans inter_subset_left) (mem_minimalFace P x) hx⟩
  have hxP : x ∈ intrinsicInterior ℝ P := by
    have := mem_intrinsicInterior_minimalFace hP hxR.1
    rwa [hF] at this
  refine hHR (hH.subset.antisymm fun z hz => ?_)
  have hcont : Tendsto (fun ε : ℝ => f (x + ε • (x - z))) (𝓝[>] 0) (𝓝 (f x)) := by
    have h1 : Continuous fun ε : ℝ => f (x + ε • (x - z)) :=
      f.continuous_of_finiteDimensional.comp (by fun_prop)
    have h2 := h1.tendsto 0
    simp only [zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hε, hεP⟩, hε0⟩ := (((hcont.eventually (lt_mem_nhds hcx)).and
    (eventually_add_smul_sub_mem hxP hz.1)).and self_mem_nhdsWithin).exists
  exact (((hR.isFace_iff_convex_and_isExtreme).1 hH).2).2 hz ⟨hεP, hε.le⟩ hxH
    (mem_openSegment_add_smul_sub hε0)

/-- The proper faces of `P` that contain `w` and a point where `f` is larger than `f w`. -/
private abbrev MixedFace (P : Set E) (f : E →ₗ[ℝ] ℝ) (w : E) : Type _ :=
  {F : FaceLattice P // w ∈ F.1 ∧ (∃ x ∈ F.1, f w < f x) ∧ F ≠ ⊤}

private theorem contractibleSpace_mixedFace (hP : IsPolytope P) (hw : w ∈ P.extremePoints ℝ)
    (hp : ∃ p ∈ P, f p < f w) (hq : ∃ q ∈ P, f w < f q) :
    ContractibleSpace (orderComplex (MixedFace P f w)).Realization := by
  classical
  have hR := isPolytope_upperPart hP f (f w)
  have := Fact.mk hP
  have := Fact.mk hR
  have hwR : w ∈ (upperPart P f (f w)).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset inter_subset_left
      ⟨⟨hw.1, le_refl (f w)⟩, hw⟩
  let A : FaceLattice (upperPart P f (f w)) := ⟨{w}, (isFace_singleton_iff hR).2 hwR⟩
  let T : FaceLattice (upperPart P f (f w)) := ⟨_, isFace_level P f (f w)⟩
  have hAT : A < T := by
    refine lt_of_le_of_ne (singleton_subset_iff.2 ⟨hwR.1, le_rfl⟩) fun h => ?_
    obtain ⟨p, hpP, hpw⟩ := hp
    obtain ⟨q, hqP, hqw⟩ := hq
    have hd : 0 < f q - f p := by linarith
    have hseg := lineMap_mem_openSegment (x := p) (y := q) (t := (f w - f p) / (f q - f p))
      (div_pos (by linarith) hd) ((div_lt_one hd).2 (by linarith))
    set z := AffineMap.lineMap p q ((f w - f p) / (f q - f p)) with hz
    have hfz : f z = f w := by
      rw [hz, AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul,
        div_mul_cancel₀ _ hd.ne']
      ring
    have hzT : z ∈ T.1 := ⟨⟨hP.convex.segment_subset hpP hqP (openSegment_subset_segment ℝ p q hseg),
      hfz.ge⟩, hfz.le⟩
    rw [← h] at hzT
    have hzw : z = w := hzT
    have h1 := (mem_extremePoints_iff_left.1 hw).2 p hpP q hqP (hzw ▸ hseg)
    exact hpw.ne (congrArg f h1)
  have hT : T ≠ ⊤ := fun h => by
    obtain ⟨q, hqP, hqw⟩ := hq
    have h1 : q ∈ T.1 := h ▸ (⟨hqP, hqw.le⟩ : q ∈ upperPart P f (f w))
    exact hqw.not_ge h1.2
  have hW := contractibleSpace_ge_not_le hR
    (FaceLattice.ne_bot_iff.2 (singleton_nonempty w) : A ≠ ⊥) hAT hT
  let φ : MixedFace P f w →o
      {H : FaceLattice (upperPart P f (f w)) // A ≤ H ∧ ¬H ≤ T ∧ H ≠ ⊤} :=
    { toFun := fun F => ⟨⟨F.1.1 ∩ {x | f w ≤ f x}, isFace_inter_upperPart F.1.2⟩,
        singleton_subset_iff.2 ⟨F.2.1, le_refl (f w)⟩, fun h => by
          obtain ⟨x, hx, hwx⟩ := F.2.2.1
          exact hwx.not_ge (h ⟨hx, hwx.le⟩).2, fun h => by
          have h1 : F.1.1 ∩ {x | f w ≤ f x} = upperPart P f (f w) := congrArg Subtype.val h
          exact not_upperPart_subset hP hq F.1.2 (fun h' => F.2.2.2 (Subtype.ext h'))
            (h1 ▸ inter_subset_left)⟩
      monotone' := fun _ _ h => inter_subset_inter_left _ h }
  obtain ⟨e, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap_of_ge φ fun H => by
    obtain ⟨x, hxH, hwx⟩ : ∃ x ∈ H.1.1, f w < f x := by
      by_contra! hcon
      exact H.2.2.1 fun x hx => ⟨H.1.2.subset hx, hcon x hx⟩
    obtain ⟨F, hF, hFP, hHF⟩ := exists_proper_face_superset hP H.1.2
      (fun h => H.2.2.2 (Subtype.ext h)) ⟨x, hxH, hwx⟩
    let F₀ : FaceLattice P := sInf {G | H.1.1 ⊆ G.1}
    have hF₀ : H.1.1 ⊆ F₀.1 := subset_inter (H.1.2.subset.trans inter_subset_left)
      (subset_sInter (by rintro _ ⟨G, hG, rfl⟩; exact hG))
    have hF₀le : ∀ G : FaceLattice P, H.1.1 ⊆ G.1 → F₀ ≤ G := fun G hG => sInf_le hG
    have hF₀top : F₀ ≠ ⊤ := fun h => hFP (hF.subset.antisymm
      (show (⊤ : FaceLattice P) ≤ ⟨F, hF⟩ from h ▸ hF₀le ⟨F, hF⟩ hHF))
    have : OrderBot {F : MixedFace P f w // H ≤ φ F} :=
      { bot := ⟨⟨F₀, hF₀ (H.2.1 rfl), ⟨x, hF₀ hxH, hwx⟩, hF₀top⟩,
          subset_inter hF₀ fun x hx => (H.1.2.subset hx).2⟩
        bot_le := fun G => hF₀le G.1.1
          (Subset.trans (show H.1.1 ⊆ _ from G.2) inter_subset_left) }
    exact PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_orderBot
  exact e.contractibleSpace

/-- **The faces above a vertex that is neither the minimum nor the maximum** form a contractible
poset. -/
theorem contractibleSpace_upFace (hP : IsPolytope P) (hf : IsGeneric P f)
    (hw : w ∈ P.extremePoints ℝ) (hp : ∃ p ∈ P, f p < f w) (hq : ∃ q ∈ P, f w < f q) :
    ContractibleSpace (orderComplex (UpFace P f w)).Realization := by
  classical
  induction hn : faceRank P using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    have := Fact.mk hP
    have hV := contractibleSpace_mixedFace hP hw hp hq
    let ψ : UpFace P f w →o MixedFace P f w :=
      { toFun := fun F => ⟨F.1, F.2.1, exists_lt_of_ne_singleton hP hf hw F.1.2 F.2.1 F.2.2.1
          F.2.2.2, fun h => by
          obtain ⟨p, hpP, hpw⟩ := hp
          exact hpw.not_ge (F.2.2.2 p (h ▸ hpP))⟩
        monotone' := fun _ _ h => h }
    obtain ⟨e, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap ψ fun K => by
      have hKP := hP.of_isFace K.1.2
      by_cases hK : ∀ x ∈ K.1.1, f w ≤ f x
      · refine Nerve.contractibleSpace_realization_orderComplex_of_forall_le
          (⟨⟨K.1, K.2.1, fun h => ?_, hK⟩, le_rfl⟩ : {F : UpFace P f w // ψ F ≤ K}) fun F => F.2
        obtain ⟨x, hx, hwx⟩ := K.2.2.1
        rw [h, mem_singleton_iff] at hx
        exact hwx.ne (by rw [hx])
      · push Not at hK
        have hlt := faceRank_lt hP (lt_top_iff_ne_top.2 K.2.2.2)
        refine contractibleSpace_of_orderIso ?_ (ih (faceRank K.1.1) (hn ▸ hlt) hKP (hf.face hP K.1.2)
          (inter_extremePoints_subset_extremePoints_of_subset K.1.2.subset ⟨K.2.1, hw⟩) hK
          K.2.2.1 rfl)
        exact
          { toFun := fun F => ⟨⟨⟨F.1.1, K.1.2.trans hP F.1.2⟩, F.2⟩, F.1.2.subset⟩
            invFun := fun F => ⟨⟨F.1.1.1, isFace_of_subset F.1.1.2 K.1.2 F.2⟩, F.1.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
    exact e.contractibleSpace

end TopComb.Polytopes
