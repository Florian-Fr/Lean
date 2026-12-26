module

public import TopComb.BrieskornFibres.CollaredInterior
public import TopComb.CircleBoundaryIndex.Fillings
public import TopComb.NormalFieldCuts.InteriorOrientation
public import TopComb.InvolutionSignature.LocalDuality
public import TopComb.Index.EquivHopf.Cylinder
public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological

@[expose] public section

/-!
# Fundamental classes of compact manifolds with boundary

Let `W` be a compact smooth manifold with boundary, and let `j : S → W` be a smooth embedding of a
closed manifold with image `∂W`.

* `TopComb.BrieskornFibres.exists_orientation_of_isFundamentalClass`: each fundamental class of a
  closed manifold is the fundamental class of an orientation.
* `TopComb.BrieskornFibres.exists_relFundamentalClass`: if `W` is simply connected, then `(W, ∂W)`
  has a fundamental class `w`, and `∂w` is the image of the fundamental class of an orientation of
  `S`.
* `TopComb.BrieskornFibres.eq_zero_of_forall_pairEval`: the pairing `(x, κ) ↦ ⟨x ⌣ κ, w⟩` of
  `Hᵖ(W, ∂W; ℝ)` and `H^q(W; ℝ)` is nondegenerate in `κ`.
-/

noncomputable section

open Set Function Topology ContinuousMap Module TauCeti CategoryTheory
open TopComb.FramedManifolds TopComb.InvolutionSignature TopComb.NormalFieldCuts

open scoped Manifold ContDiff

namespace TopComb.BrieskornFibres

section Closed

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S] {n : ℕ}

/-- **A fundamental class of a closed manifold** is the fundamental class of an orientation. -/
theorem exists_orientation_of_isFundamentalClass (hn : finrank ℝ E = n) {u : AbsHomology S n}
    (hu : IsFundamentalClass u) :
    ∃ o : HomologicalOrientation S E n, o.fundamentalClass hn = u := by
  let s : ∀ x : S, LocalOrientation S x n := fun x =>
    ⟨singularHomologyToLocalHomology intObj x n u,
      (isFundamentalClass_iff_forall_isLocalOrientation u).1 hu x⟩
  obtain ⟨o, ho⟩ := exists_orientation_of_compact (E := E) s fun K _ =>
    ⟨localHomologyRestriction intObj (subset_univ K) n
      (((TopPair.ofSubset ((univ : Set (TopCat.of S))ᶜ)).singularHomologyπ
        (C := ModuleCat.{0} ℤ) intObj n).hom u), fun x hx => by
      change _ = singularHomologyToLocalHomology intObj x n u
      rw [singularHomologyToLocalHomology_apply]
      exact congrArg (fun φ => ModuleCat.Hom.hom φ (((TopPair.ofSubset
        ((univ : Set (TopCat.of S))ᶜ)).singularHomologyπ (C := ModuleCat.{0} ℤ) intObj n).hom u))
          (localHomologyRestriction_comp intObj (singleton_subset_iff.2 hx) (subset_univ K) n)⟩
  exact ⟨o, (o.eq_fundamentalClass hn fun x => (congrArg Subtype.val (ho x)).symm).symm⟩

end Closed

/-- **Fundamental classes and homeomorphisms.** -/
theorem isFundamentalClass_map_homeomorph {n : ℕ} {S T : Type} [TopologicalSpace S]
    [TopologicalSpace T] [T1Space T] (φ : S ≃ₜ T) {u : AbsHomology S n}
    (hu : IsFundamentalClass u) :
    IsFundamentalClass (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      intObj).map (TopCat.ofHom ⟨φ, φ.continuous⟩) u) := by
  refine (isFundamentalClass_iff_forall_isLocalOrientation _).2 fun y => ?_
  obtain ⟨x, rfl⟩ := φ.surjective y
  have h : (⟨φ, φ.continuous⟩ : C(S, T)) ⁻¹' {φ x} ⊆ {x} := fun z hz => φ.injective hz
  have h₁ := (isFundamentalClass_iff_forall_isLocalOrientation u).1 hu x
  rw [singularHomologyToLocalHomology_eq_singularHomologyπ] at h₁
  have h₂ : Bijective (localHomologyMap intObj ⟨φ, φ.continuous⟩ h n) := by
    rw [localHomologyMap_def]
    exact bijective_pairPush (f := ⟨φ, φ.continuous⟩) φ.isOpenEmbedding x n
  rw [EquivHopf.singularHomologyToLocalHomology_map _ _ _ h]
  have : IsIso (localHomologyMap intObj ⟨φ, φ.continuous⟩ h n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 h₂
  exact h₁.map (asIso (localHomologyMap intObj ⟨φ, φ.continuous⟩ h n))

section Boundary

variable {m : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W] [T2Space W] [CompactSpace W]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin m)) S]
  [IsManifold (𝓡 m) ∞ S] [T2Space S] [CompactSpace S] [Nonempty S] {j : S → W}

omit [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W] in
/-- A class of `(W, A)`, `A` the complement of an open manifold `X`, from an orientation of `X`. -/
theorem exists_class_of_orientation {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] {e : X → W} (he : IsOpenEmbedding e)
    (o : HomologicalOrientation X (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) {A : Set W}
    (hA : A = (range e)ᶜ) (hc : IsCollared (Subtype.val : A → W)) :
    ∃ w : PairHomology W A (m + 1),
      (∀ x (hx : x ∉ A), IsLocalOrientation x (m + 1)
        (pairPush (.id W) (NormalFieldCuts.mapsTo_id_compl hx) (m + 1) w)) ∧
      IsFundamentalClass (M := A) (n := m)
        ((TopPair.ofSubset (X := TopCat.of W) A).singularHomologyδ intObj (m + 1) m rfl w) := by
  subst hA
  have hf : range e = (range (Subtype.val : ↥((range e)ᶜ) → W))ᶜ := by
    rw [Subtype.range_coe, compl_compl]
  refine ⟨o.fundamentalClassRel (by simp) he hf hc, fun x hx => ?_,
    o.isFundamentalClass_singularHomologyδ_fundamentalClassRel (by simp) he hf hc⟩
  have h := o.isLocalOrientation_localHomologyRestriction_fundamentalClassRel (by simp) he hf hc
    (notMem_compl_iff.1 hx)
  rw [localHomologyRestriction_def] at h
  exact h

omit [IsManifold (𝓡∂ (m + 1)) ∞ W] [T2Space W] [CompactSpace W] in
theorem isRelFundamentalClass_of_pairPush {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)}
    (hw : ∀ x (hx : x ∉ (𝓡∂ (m + 1)).boundary W), IsLocalOrientation x (m + 1)
      (pairPush (.id W) (NormalFieldCuts.mapsTo_id_compl hx) (m + 1) w)) :
    IsRelFundamentalClass w := fun x hx => hw x (by
  rw [← ModelWithCorners.compl_boundary] at hx
  exact hx)

/-- **Fundamental classes of a simply connected manifold with boundary.** There are a fundamental
class `w` of `(W, ∂W)` and an orientation of `S` such that `∂w = j_*[S]`. -/
theorem exists_relFundamentalClass [SimplyConnectedSpace W]
    (hj : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin m)) (𝓡∂ (m + 1)) j)
    (hjb : range j = (𝓡∂ (m + 1)).boundary W) (hje : IsEmbedding j) :
    ∃ (w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1))
      (o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m), IsRelFundamentalClass w ∧
      (TopPair.ofSubset (X := TopCat.of W) ((𝓡∂ (m + 1)).boundary W)).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 1) m rfl w =
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom (⟨fun x => ⟨j x, hjb ▸ mem_range_self x⟩,
              hje.continuous.subtype_mk _⟩ : C(S, (𝓡∂ (m + 1)).boundary W)))
          (o.fundamentalClass (by simp)) := by
  obtain ⟨X, _, _, _, e, c, he, hr, _, hi, hb⟩ := exists_collaredInterior hj hjb
  have : T2Space X := he.isEmbedding.t2Space
  have hXW : X ≃ₕ W := (he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).toHomotopyEquiv
    |>.trans (interiorEquiv c).symm
  have : SimplyConnectedSpace X := hXW.simplyConnectedSpace
  obtain ⟨oX⟩ : Nonempty (HomologicalOrientation X (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :=
    HomologicalOrientation.nonempty_of_simplyConnectedSpace (by simp)
  have hA : (𝓡∂ (m + 1)).boundary W = (range e)ᶜ := by
    rw [← hb, hr]
    ext x
    exact (le_antisymm_iff.trans (and_iff_left (c.dist_nonneg x))).trans not_lt.symm
  obtain ⟨w, hw, hδ⟩ := exists_class_of_orientation he oX hA
    isCollared_subtypeVal_boundary_of_compactSpace
  let φ : S ≃ₜ ↥((𝓡∂ (m + 1)).boundary W) := hje.toHomeomorph.trans (Homeomorph.setCongr hjb)
  obtain ⟨o, ho⟩ := exists_orientation_of_isFundamentalClass
    (E := EuclideanSpace ℝ (Fin m)) (by simp) (isFundamentalClass_map_homeomorph φ.symm hδ)
  refine ⟨w, o, isRelFundamentalClass_of_pairPush hw, ?_⟩
  rw [ho]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj intObj).map_comp
      (TopCat.ofHom ⟨φ.symm, φ.symm.continuous⟩) (TopCat.ofHom ⟨φ, φ.continuous⟩)) _)
  have h : TopCat.ofHom (⟨φ.symm, φ.symm.continuous⟩ : C(_, _)) ≫
      TopCat.ofHom (⟨φ, φ.continuous⟩ : C(_, _)) = 𝟙 _ :=
    TopCat.ext fun x => φ.apply_symm_apply x
  rw [h, CategoryTheory.Functor.map_id]
  rfl

/-- **Duality for a compact manifold with boundary**: a class `κ ∈ H^q(W; ℝ)` with
`⟨x ⌣ κ, w⟩ = 0` for all `x ∈ Hᵖ(W, ∂W; ℝ)`, `p + q = dim W`, is zero. -/
theorem eq_zero_of_forall_pairEval
    (hj : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin m)) (𝓡∂ (m + 1)) j)
    (hjb : range j = (𝓡∂ (m + 1)).boundary W) {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)}
    (hw : IsRelFundamentalClass w) {p q : ℕ} (h : q + p = m + 1) (κ : AbsH ℝ W q)
    (hκ : ∀ x : PairH ℝ W ((𝓡∂ (m + 1)).boundary W) p,
      pairEval w (cupPull _ (ContinuousMap.id W) h x κ) = 0) : κ = 0 := by
  obtain ⟨X, _, _, _, e, c, he, hr, _, hi, hb⟩ := exists_collaredInterior hj hjb
  have : T2Space X := he.isEmbedding.t2Space
  obtain ⟨o, ho⟩ := exists_isRestrictedOrientation (E := EuclideanSpace ℝ (Fin (m + 1)))
    he c hr hb (w := w) fun x hx => hw x (by
      rw [← ModelWithCorners.compl_boundary]
      exact hx)
  -- the map to the interior and the inclusion
  have hpush {c' : ClosedCollar W S} (hr' : range e = {x | 0 < c'.dist x}) (κ : AbsH ℝ W q) :
      absPull (c'.squeeze he hr') q (absPull ⟨e, he.continuous⟩ q κ) = κ := by
    let H : (ContinuousMap.id W).Homotopy
        ((⟨e, he.continuous⟩ : C(X, W)).comp (c'.squeeze he hr')) :=
      { toFun := c'.pushIn
        continuous_toFun := c'.continuous_pushIn
        map_zero_left := c'.pushIn_zero
        map_one_left := fun x => (c'.apply_squeeze he hr' x).symm }
    rw [absPull_absPull, ← absPull_eq_of_homotopy H, absPull_id]
  suffices h₁ : absPull ⟨e, he.continuous⟩ q κ = 0 by
    rw [← hpush hr κ, h₁, map_zero]
  refine eq_zero_of_forall_compact o (by simp) (add_comm q p ▸ h) _ fun K a => ?_
  obtain ⟨ε, hε, hεc, hKε⟩ : ∃ ε, 0 < ε ∧ ε ≤ c.size ∧ ∀ x ∈ (K : Set X), ε ≤ c.dist (e x) := by
    rcases (K : Set X).eq_empty_or_nonempty with hK | hne
    · exact ⟨c.size, c.size_pos, le_rfl, fun x hx => (hK ▸ hx : x ∈ (∅ : Set X)).elim⟩
    · obtain ⟨x, hx, h1⟩ := K.isCompact.exists_isMinOn hne
        (c.continuous_dist.comp he.continuous).continuousOn
      have h2 : 0 < c.dist (e x) := (hr ▸ mem_range_self x : e x ∈ {x | 0 < c.dist x})
      exact ⟨min c.size (c.dist (e x)), lt_min c.size_pos h2, min_le_left _ _,
        fun y hy => (min_le_right _ _).trans (h1 hy)⟩
  let c' := c.shrink hε hεc
  have hb' : c'.boundary = (𝓡∂ (m + 1)).boundary W := hb
  have hr' : range e = {x | 0 < c'.dist x} := hr
  have h3 : MapsTo (c'.squeeze he hr') ((𝓡∂ (m + 1)).boundary W) (K : Set X)ᶜ := fun z hz h =>
    mapsTo_squeeze_compl he c' hr' hb' (hKε _ h) hz rfl
  rw [← ho.pairPush_squeeze_eq he c' hr' hb' (by simp) K.isCompact hKε h3, ← pairEval_pairPull,
    leftCup_eq_cupPull _ h, map_zsmul, map_zsmul, pairPull_cupPull, ContinuousMap.id_comp]
  have h4 := cupPull_comp (k := ℝ) (A := (𝓡∂ (m + 1)).boundary W) (ContinuousMap.id W)
    (c'.squeeze he hr') h (pairPull (c'.squeeze he hr') h3 p a) (absPull ⟨e, he.continuous⟩ q κ)
  rw [ContinuousMap.comp_id, hpush hr' κ] at h4
  rw [h4, hκ, smul_zero]

end Boundary

end TopComb.BrieskornFibres
