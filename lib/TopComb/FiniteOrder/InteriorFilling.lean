module

public import TopComb.FiniteOrder.SumFilling
public import TopComb.CircleBoundaryIndex.Fillings

@[expose] public section

/-!
# The interior of a parallelizable manifold with boundary as a framed filling

* `TopComb.FiniteOrder.isDetected_interior`: the points of the interior of a compact manifold `W`
  outside of a collar are detected by the fundamental class of `∂W`;
* `TopComb.FiniteOrder.exists_filling_of_isParallelizable`: the interior of a compact connected
  parallelizable manifold with boundary `S` is a connected framed filling of `S`.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric TopologicalSpace Module CategoryTheory
open TopComb.FramedManifolds TopComb.FramedSurgery TopComb.InvolutionInvariant

open scoped ContDiff Manifold

namespace TopComb.FiniteOrder

section Collar

variable {W S X : Type} [TopologicalSpace W] [TopologicalSpace S] [TopologicalSpace X]
  [CompactSpace W] [Nonempty X] (c : ClosedCollar W S) {e : X → W} (he : IsOpenEmbedding e)
  (hr : range e = {x | 0 < c.dist x}) {d : ℕ}

omit [CompactSpace W] in
include he hr in
/-- The interior of a connected space with a collar is connected. -/
theorem connectedSpace_interior [ConnectedSpace W] : ConnectedSpace X := by
  have h1 : IsPreconnected (range (c.squeeze he hr)) :=
    isPreconnected_range (c.squeeze he hr).continuous
  have h2 : ∀ s : unitInterval, ∀ x, e x ∈ range e → c.pushIn (s, e x) ∈ range e := fun s x hx ↦ by
    rw [hr] at hx ⊢
    exact (show 0 < c.dist (e x) from hx).trans_le ((le_max_left _ _).trans_eq
      (c.dist_pushIn s (e x)).symm)
  have h3 : ∀ x, JoinedIn univ x (c.squeeze he hr (e x)) := fun x ↦ by
    let f : unitInterval → range e := fun s ↦ ⟨c.pushIn (s, e x), h2 s x (mem_range_self x)⟩
    have hf : Continuous f :=
      (c.continuous_pushIn.comp (continuous_id.prodMk continuous_const)).subtype_mk _
    refine joinedIn_univ.2 ⟨⟨⟨fun s ↦ he.isEmbedding.toHomeomorph.symm (f s), by fun_prop⟩, ?_, ?_⟩⟩
    · refine (Homeomorph.symm_apply_eq _).2 (Subtype.ext ?_)
      exact c.pushIn_zero _
    · refine (Homeomorph.symm_apply_eq _).2 (Subtype.ext ?_)
      exact (c.apply_squeeze he hr _).symm
  refine connectedSpace_iff_univ.2 ⟨univ_nonempty, ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine isPreconnected_of_forall (c.squeeze he hr (e x₀)) fun y _ ↦ ?_
  obtain ⟨γ⟩ := joinedIn_univ.1 (h3 y)
  refine ⟨range γ ∪ range (c.squeeze he hr), subset_univ _, .inr (mem_range_self _),
    .inl ⟨0, γ.source⟩, ?_⟩
  exact IsPreconnected.union _ ⟨1, γ.target⟩ (mem_range_self _)
    (isPreconnected_range γ.continuous) h1

omit [CompactSpace W] in
/-- The homology of a space with a collar injects into the homology of the interior. -/
theorem homMap_squeeze_injective {n : ℕ} (z : AbsHomology W n)
    (hz : homMap (c.squeeze he hr) n z = 0) : z = 0 := by
  let f : C(X, W) := ⟨e, he.continuous⟩
  have h1 : (ContinuousMap.id W).Homotopic (f.comp (c.squeeze he hr)) :=
    ⟨{ toFun := c.pushIn
       continuous_toFun := c.continuous_pushIn
       map_zero_left := c.pushIn_zero
       map_one_left := fun x ↦ (c.apply_squeeze he hr x).symm }⟩
  have h2 : homMap (ContinuousMap.id W) n z = z := by
    exact ConcreteCategory.congr_hom
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj intObj).map_id
        (TopCat.of W)) z
  rw [← h2, homMap_eq_of_homotopic h1, homMap_comp, hz, map_zero]

/-- The boundary value of the slice of the collar. -/
theorem homMap_slice_interior (i : C(S, W)) (hi : ∀ y, c.incl y = i y) (u : AbsHomology S d)
    (hu : homMap i d u = 0) : homMap (c.interior he hr).slice d u = 0 := by
  have h1 : (c.squeeze he hr).comp i = (c.interior he hr).slice := ContinuousMap.ext fun y ↦
    (congrArg _ (hi y).symm).trans (c.squeeze_incl he hr y)
  rw [← h1, homMap_comp, hu, map_zero]

/-- **The points outside of the collar are detected.** Let `w ∈ H_{d+1}(W, A; ℤ)` be a class with
the boundary `i_* u` for the collared boundary `A = i(S)`, and let `x` be a point outside of the
collar such that the image of `w` in `H_{d+1}(W, W ∖ x; ℤ)` is not zero. If `H_{d+1}(W; ℤ) = 0`,
then the point `x` of the interior is detected by `u`. -/
theorem isDetected_interior {A : Set W} (i : C(S, A)) (hi : ∀ y, c.incl y = (i y : W))
    (u : AbsHomology S d) (w : PairHomology W A (d + 1))
    (hw : (TopPair.ofSubset (X := TopCat.of W) A).singularHomologyδ intObj (d + 1) d rfl w =
      homMap i d u) (hW : ∀ z : AbsHomology W (d + 1), z = 0) {x : X}
    (hx : c.size ≤ c.dist (e x)) (hA : MapsTo (𝟙 (TopCat.of W)) A ({e x}ᶜ : Set W))
    (hwx : TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of W)) hA) intObj (d + 1) w ≠
      0) : IsDetected (c.interior he hr).slice u x := by
  have hs : ∀ y, (c.interior he hr).slice y ∈ ({x}ᶜ : Set X) := fun y h ↦ by
    have h1 : (c.interior he hr).dist ((c.interior he hr).slice y) < c.size :=
      (c.interior he hr).slice_mem y
    rw [show (c.interior he hr).slice y = x from h] at h1
    exact absurd h1 (not_lt.2 hx)
  refine ⟨hs, fun h0 ↦ hwx ?_⟩
  have hp : ∀ s y, c.pushIn (s, c.incl y) ∈ ({e x}ᶜ : Set W) := fun s y h ↦ by
    have h1 := c.dist_pushIn s (c.incl y)
    have h2 : c.dist (c.incl y) = 0 := c.dist_param 0 y le_rfl c.size_pos
    rw [show c.pushIn (s, c.incl y) = e x from h, h2] at h1
    refine absurd hx (not_le.2 (h1.trans_lt (max_lt c.size_pos ?_)))
    exact (mul_le_of_le_one_left (half_pos c.size_pos).le s.2.2).trans_lt (half_lt_self c.size_pos)
  have hj : ∀ y, c.incl y ∈ ({e x}ᶜ : Set W) := fun y ↦ c.pushIn_zero (c.incl y) ▸ hp 0 y
  let j : C(S, ({e x}ᶜ : Set W)) := ⟨fun y ↦ ⟨c.incl y, hj y⟩, c.incl.continuous.subtype_mk _⟩
  let j' : C(S, ({e x}ᶜ : Set W)) := ⟨fun y ↦ ⟨c.pushIn (1, c.incl y), hp 1 y⟩,
    (c.continuous_pushIn.comp (continuous_const.prodMk c.incl.continuous)).subtype_mk _⟩
  have h1 : j.Homotopic j' :=
    ⟨{ toFun := fun p ↦ ⟨c.pushIn (p.1, c.incl p.2), hp p.1 p.2⟩
       continuous_toFun := (c.continuous_pushIn.comp
         (continuous_fst.prodMk (c.incl.continuous.comp continuous_snd))).subtype_mk _
       map_zero_left := fun y ↦ Subtype.ext (c.pushIn_zero _)
       map_one_left := fun y ↦ rfl }⟩
  let f : C(({x}ᶜ : Set X), ({e x}ᶜ : Set W)) := ⟨fun y ↦ ⟨e y, fun h ↦ y.2 (he.injective h)⟩,
    (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h2 : j' = f.comp ⟨fun y ↦ ⟨(c.interior he hr).slice y, hs y⟩,
      (c.interior he hr).slice.continuous.subtype_mk _⟩ := ContinuousMap.ext fun y ↦ Subtype.ext
    ((c.apply_squeeze he hr (c.incl y)).symm.trans (congrArg e (c.squeeze_incl he hr y)))
  have h3 : homMap j d u = 0 := by
    rw [homMap_eq_of_homotopic h1, h2, homMap_comp, h0, map_zero]
  -- the boundary of the local class
  let I : C(A, ({e x}ᶜ : Set W)) := ⟨fun y ↦ ⟨y, hA y.2⟩, continuous_subtype_val.subtype_mk _⟩
  have h4 : I.comp i = j := ContinuousMap.ext fun y ↦ Subtype.ext (hi y).symm
  have h5 := ConcreteCategory.congr_hom (TopPair.singularHomologyδ_naturality intObj
    (TopPair.ofSubsetMap (𝟙 (TopCat.of W)) hA) (d + 1) d) w
  have h6 : homMap I d (homMap i d u) = 0 := by rw [← homMap_comp, h4, h3]
  have h7 : TopPair.Hom.snd (TopPair.ofSubsetMap (𝟙 (TopCat.of W)) hA) = TopCat.ofHom I :=
    TopCat.ext fun x ↦ Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ _)
  rw [← hw] at h6
  rw [h7] at h5
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 ((TopPair.ofSubset (X := TopCat.of W)
    ({e x}ᶜ : Set W)).singularHomology_exact_relative intObj (d + 1) d) _ (h5.symm.trans h6)
  refine hz.symm.trans ?_
  rw [show z = 0 from hW z]
  exact map_zero _

omit [TopologicalSpace X] [CompactSpace W] [Nonempty X] in
include hr in
/-- There are infinitely many points of the interior in each closed part of the collar. -/
theorem infinite_le_dist [Nonempty S] {ε : ℝ} (hε : 0 < ε) (hε' : ε < c.size) :
    {x : X | ε ≤ c.dist (e x)}.Infinite := by
  obtain ⟨y₀⟩ := ‹Nonempty S›
  have hex : ∀ t : Ico ε c.size, ∃ x : X, c.dist (e x) = t := fun t ↦ by
    have h0 : 0 < (t : ℝ) := hε.trans_le t.2.1
    obtain ⟨x, hx⟩ := c.exists_param_eq hr y₀ h0 t.2.2
    exact ⟨x, (congrArg c.dist hx).trans (c.dist_param _ _ h0.le t.2.2)⟩
  choose g hg using hex
  have : Infinite (Ico ε c.size) := (Ico_infinite hε').to_subtype
  have hgi : Injective g := fun t t' h ↦ Subtype.ext <|
    (hg t).symm.trans ((congrArg (fun x ↦ c.dist (e x)) h).trans (hg t'))
  exact (infinite_range_of_injective hgi).mono
    (range_subset_iff.2 fun t ↦ t.2.1.trans_eq (hg t).symm)

end Collar

section Filling

variable {m : ℕ} {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S]
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W] [ConnectedSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
  (K : Type) [NormedAddCommGroup K] [NormedSpace ℝ K]

omit [T2Space S] [CompactSpace S] [Nonempty S] [ChartedSpace (EuclideanSpace ℝ (Fin m)) S]
  [IsManifold (𝓡 m) ∞ S] [ConnectedSpace W] [IsManifold (𝓡∂ (m + 1)) ∞ W] in
/-- **The fundamental class detects the points of the interior** outside of a collar. -/
theorem isDetected_of_isRelFundamentalClass {X : Type} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [NoncompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
    (c : ClosedCollar W S) {e : X → W} (he : IsOpenEmbedding e)
    (hr : range e = {x | 0 < c.dist x}) (hc : c.boundary = (𝓡∂ (m + 1)).boundary W)
    (j : C(S, (𝓡∂ (m + 1)).boundary W)) (hj : ∀ y, c.incl y = (j y : W)) {u : AbsHomology S m}
    {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)} (hw : IsRelFundamentalClass w)
    (hb : (TopPair.ofSubset (X := TopCat.of W) ((𝓡∂ (m + 1)).boundary W)).singularHomologyδ intObj
      (m + 1) m rfl w = homMap j m u) {x : X} (hx : c.size ≤ c.dist (e x)) :
    IsDetected (c.interior he hr).slice u x := by
  have hW : ∀ z : AbsHomology W (m + 1), z = 0 := fun z ↦ by
    refine homMap_squeeze_injective c he hr z ?_
    exact (ModuleCat.subsingleton_of_isZero (isZero_singularHomology_of_noncompactSpace
      (E := EuclideanSpace ℝ (Fin (m + 1))) (M := X) intObj (by simp) le_rfl)).elim _ _
  have hx' : e x ∈ (𝓡∂ (m + 1)).interior W := by
    rw [← ModelWithCorners.compl_boundary, ← hc]
    exact fun h ↦ absurd (c.size_pos.trans_le hx) (not_lt.2 (le_of_eq h))
  refine isDetected_interior c he hr j hj u w hb hW hx (mapsTo_boundary_compl_singleton hx')
    fun h ↦ ?_
  let f := (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ) intObj he x (m + 1)).symm ≪≫
    singularHomologyComplSingletonIsoOfFinrankEq (A := ModuleCat.{0} ℤ) intObj
      (chartAt (EuclideanSpace ℝ (Fin (m + 1))) x) (mem_chart_source _ x) (n := m) (by simp)
  exact (hw _ hx').neg_ne f (by rw [h, neg_zero])

/-- **The interior of a parallelizable manifold with boundary.** Let `W` be a compact connected
parallelizable manifold of dimension `m + 1 = 4n` with a fundamental class `w` of `(W, ∂W)` and with
an embedding `i : S → W` onto the boundary such that `∂w = i_* u`. The interior of `W` is a
connected framed filling of `S` with infinitely many points detected by `u`, and its index is the
index of `W`. -/
theorem exists_filling_of_isParallelizable {n : ℕ} (hm : m + 1 = 4 * n) {u : AbsHomology S m}
    {i : S → W} (hi : IsSmoothEmbedding (𝓡 m) (𝓡∂ (m + 1)) ∞ i)
    (hr : range i = (𝓡∂ (m + 1)).boundary W)
    {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)} (hw : IsRelFundamentalClass w)
    (hb : (TopPair.ofSubset (X := TopCat.of W) ((𝓡∂ (m + 1)).boundary W)).singularHomologyδ intObj
      (m + 1) m rfl w = homMap (⟨fun x ↦ ⟨i x, hr ▸ mem_range_self x⟩,
        hi.isEmbedding.continuous.subtype_mk _⟩ : C(S, (𝓡∂ (m + 1)).boundary W)) m u)
    (hP : haveI : IsManifold (𝓡∂ (m + 1)) 1 W := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W) :
    ∃ P : FramedFilling (𝓡 m) u (ℝ × K) (EuclideanSpace ℝ (Fin (m + 1)) × (ℝ × K)),
      ConnectedSpace P.carrier ∧ (detectedPoints P).Infinite ∧
      ∃ ν : PairH ℝ P.carrier P.collar.collarSet (m + 1) →ₗ[ℝ] ℝ,
        HasBoundaryValue ν P.collar.slice (fun φ ↦ cycleValue φ u) ∧
        pairIndex P.collar.collarSet (m := 2 * n) (by omega) ν = fillingIndex hm w := by
  have : IsManifold (𝓡∂ (m + 1)) 1 W := .of_le (n := ∞) (by simp)
  let a₁ : MulAction Circle S :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let a₂ : MulAction Circle W :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have : ContMDiffSMul (𝓡 1) (𝓡 m) ∞ Circle S := ⟨contMDiff_snd⟩
  have : ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W := ⟨contMDiff_snd⟩
  obtain ⟨X, _, _, _, _, e, c₀, he, hr', hM, -, hd, -, hi', hb', hc⟩ :=
    exists_interiorManifold (G := Circle) (𝓡 1) (.of_isSmoothEmbedding hi) hr fun _ _ ↦ rfl
  have hε : 0 < c₀.size / 2 := half_pos c₀.size_pos
  have hε' : c₀.size / 2 ≤ c₀.size := half_le_self c₀.size_pos.le
  let c := c₀.shrink hε hε'
  let j : C(S, (𝓡∂ (m + 1)).boundary W) := ⟨fun x ↦ ⟨i x, hr ▸ mem_range_self x⟩,
    hi.isEmbedding.continuous.subtype_mk _⟩
  have hij : ∀ y, c.incl y = (j y : W) := hi'
  have : T2Space X := he.isEmbedding.t2Space
  have : SecondCountableTopology (EuclideanHalfSpace (m + 1)) :=
    (𝓡∂ (m + 1)).secondCountableTopology
  have : SecondCountableTopology W := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace (m + 1)) W
  have : SecondCountableTopology X := he.isEmbedding.secondCountableTopology
  have hX : ConnectedSpace X := connectedSpace_interior c he hr'
  have := noncompactSpace_of_collar (c.interior he hr')
  obtain ⟨θ, hθ⟩ := (hP.hasFraming (ℝ × K)).of_isLocalDiffeomorph hd
  obtain ⟨ν, hν, hν'⟩ := c.exists_functional he hr' hb' (d := 2 * n) (by omega) w j hij
    u hb
  have hhom : homMap (c.interior he hr').slice m u = 0 :=
    homMap_slice_interior c he hr'
      ((⟨Subtype.val, continuous_subtype_val⟩ : C((𝓡∂ (m + 1)).boundary W, W)).comp j) hij u
      (homMap_eq_zero_of_boundary j u w hb)
  let P : FramedFilling (𝓡 m) u (ℝ × K) (EuclideanSpace ℝ (Fin (m + 1)) × (ℝ × K)) :=
    { carrier := X
      collar := c.interior he hr'
      isSmooth := (hc _ hε hε').1
      framing := θ
      isFraming := hθ
      homMap_slice := hhom }
  refine ⟨P, hX, ?_, ν, hν, hν'⟩
  exact (infinite_le_dist c₀ hr' hε (half_lt_self c₀.size_pos)).mono fun x hx ↦
    ⟨hx, isDetected_of_isRelFundamentalClass c he hr' hb' j hij hw hb hx⟩

end Filling

end TopComb.FiniteOrder
