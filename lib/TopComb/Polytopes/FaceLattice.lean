module

public import TopComb.Polytopes.Graph
public import PaperLib.Order.Interval.ShellablePoset
public import PaperLib.Geometry.Convex.RegularPolytope

/-!
# The face lattice of a polytope

`FaceLattice P` is the type of the faces of `P`, with `∅` and `P`, ordered by inclusion.

* `TopComb.Polytopes.FaceLattice.instCompleteLattice`: the faces of a polytope form a lattice; the
  infimum is the intersection.
* `TopComb.Polytopes.FaceLattice.instGradeOrder`: it is graded by `faceRank F = dim F + 1`, and
  `faceRank ∅ = 0`.
* `TopComb.Polytopes.exists_dual`: **every polytope has a dual polytope** of the same dimension with
  the opposite face lattice.
* `TopComb.Polytopes.exists_interval`: **every interval of a face lattice is the face lattice of a
  polytope**.
* `TopComb.Polytopes.isThinPoset_faceLattice`: the **diamond property**.

Assumptions on `P` for instances are given in the form `[Fact (IsPolytope P)]`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

/-- **The face lattice of a polytope**: the faces, with `∅` and `P`, ordered by inclusion. -/
abbrev FaceLattice {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E) :
    Type _ := {F : Set E // IsFace P F}

namespace FaceLattice

section Order

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P : Set E}

instance instBoundedOrder : BoundedOrder (FaceLattice P) where
  bot := ⟨∅, isFace_empty P⟩
  bot_le F := empty_subset F.1
  top := ⟨P, isFace_self P⟩
  le_top F := F.2.subset

@[simp] theorem coe_bot : ((⊥ : FaceLattice P) : Set E) = ∅ := rfl

@[simp] theorem coe_top : ((⊤ : FaceLattice P) : Set E) = P := rfl

theorem le_iff {F G : FaceLattice P} : F ≤ G ↔ F.1 ⊆ G.1 := Iff.rfl

theorem ne_bot_iff {F : FaceLattice P} : F ≠ ⊥ ↔ F.1.Nonempty := by
  rw [nonempty_iff_ne_empty, Ne, Ne, Subtype.ext_iff, coe_bot]

end Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

instance instFinite [h : Fact (IsPolytope P)] : Finite (FaceLattice P) := h.out.finite_faces

/-- Intersections of faces are faces. -/
theorem _root_.TopComb.Polytopes.isFace_sInter (hP : IsPolytope P) {S : Set (Set E)}
    (hS : ∀ F ∈ S, IsFace P F) : IsFace P (P ∩ ⋂₀ S) := by
  have hfin : S.Finite := hP.finite_faces.subset hS
  induction S, hfin using Finite.induction_on with
  | empty => simpa using isFace_self P
  | @insert F S _ _ ih =>
    rw [sInter_insert, inter_left_comm]
    exact (hS F (mem_insert F S)).inter (ih fun G hG => hS G (mem_insert_of_mem F hG))

instance instInfSet [Fact (IsPolytope P)] : InfSet (FaceLattice P) where
  sInf S := ⟨P ∩ ⋂₀ (Subtype.val '' S), isFace_sInter Fact.out (by rintro _ ⟨F, -, rfl⟩; exact F.2)⟩

theorem coe_sInf [Fact (IsPolytope P)] (S : Set (FaceLattice P)) :
    ((sInf S : FaceLattice P) : Set E) = P ∩ ⋂₀ (Subtype.val '' S) := rfl

/-- **The faces of a polytope form a lattice.** -/
noncomputable instance instCompleteLattice [Fact (IsPolytope P)] :
    CompleteLattice (FaceLattice P) where
  __ := instBoundedOrder
  inf F G := ⟨F.1 ∩ G.1, F.2.inter G.2⟩
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter
  __ := completeLatticeOfInf (FaceLattice P) fun S =>
    ⟨fun F hF => inter_subset_right.trans (sInter_subset_of_mem ⟨F, hF, rfl⟩),
      fun F hF => subset_inter F.2.subset (subset_sInter (by rintro _ ⟨G, hG, rfl⟩; exact hF hG))⟩

/-- The infimum of two faces is their intersection. -/
theorem coe_inf [Fact (IsPolytope P)] (F G : FaceLattice P) :
    ((F ⊓ G : FaceLattice P) : Set E) = F.1 ∩ G.1 := rfl

end FaceLattice

/-! ### The grading -/

section Rank

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

open scoped Classical in
/-- The rank of a face in the face lattice: `dim F + 1`, and `0` for the empty face. -/
noncomputable def faceRank (F : Set E) : ℕ := if F = ∅ then 0 else affineDim F + 1

@[simp] theorem faceRank_empty : faceRank (∅ : Set E) = 0 := ite_eq_left rfl

theorem faceRank_of_nonempty {F : Set E} (hF : F.Nonempty) : faceRank F = affineDim F + 1 :=
  ite_eq_right hF.ne_empty

theorem faceRank_eq_zero_iff {F : Set E} : faceRank F = 0 ↔ F = ∅ := by
  rw [faceRank]
  split_ifs with h <;> simp [h]

end Rank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F G : Set E}

/-- A face of `P` in a face `G` is a face of `G`. -/
theorem isFace_of_subset (hF : IsFace P F) (hG : IsFace P G) (h : F ⊆ G) : IsFace G F :=
  PaperLib.isExposed_of_subset_of_isExposed hF h hG.subset

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The faces of a face `G` are the faces of `P` in `G`. -/
def iicFaceOrderIso (hP : IsPolytope P) (G : FaceLattice P) : Set.Iic G ≃o FaceLattice G.1 where
  toFun F := ⟨F.1.1, isFace_of_subset F.1.2 G.2 F.2⟩
  invFun F := ⟨⟨F.1, G.2.trans hP F.2⟩, F.2.subset⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The ranks of the faces are strictly increasing. -/
theorem faceRank_lt (hP : IsPolytope P) {F G : FaceLattice P} (h : F < G) :
    faceRank F.1 < faceRank G.1 := by
  have hne : F.1 ≠ G.1 := fun h' => h.ne (Subtype.ext h')
  have hG : G.1.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h'
    exact hne ((subset_empty_iff.1 (h' ▸ h.le)).trans h'.symm)
  rcases F.1.eq_empty_or_nonempty with h' | h'
  · rw [h', faceRank_empty, faceRank_of_nonempty hG]
    exact Nat.succ_pos _
  · rw [faceRank_of_nonempty h', faceRank_of_nonempty hG]
    exact Nat.succ_lt_succ (affineDim_lt_of_isFace_ne (hP.of_isFace G.2).convex
      (isFace_of_subset F.2 G.2 h.le) h' hne)

theorem faceRank_covBy (hP : IsPolytope P) {F G : FaceLattice P} (h : F ⋖ G) :
    faceRank G.1 = faceRank F.1 + 1 := by
  have hne : F.1 ≠ G.1 := fun h' => h.ne (Subtype.ext h')
  have hGP := hP.of_isFace G.2
  rcases F.1.eq_empty_or_nonempty with h' | h'
  · have hG : G.1.Nonempty := nonempty_iff_ne_empty.2 fun h'' => hne (h'.trans h''.symm)
    obtain ⟨v, hv, -⟩ := exists_vertex_max hGP hG 0
    have hvG : IsFace P {v} := G.2.trans hP ((isFace_singleton_iff hGP).2 hv)
    have : (⟨{v}, hvG⟩ : FaceLattice P) = G := by
      by_contra hvne
      refine h.2 (c := ⟨{v}, hvG⟩) (lt_of_le_of_ne ?_ ?_)
        (lt_of_le_of_ne (singleton_subset_iff.2 hv.1) hvne)
      · rw [FaceLattice.le_iff, h']
        exact empty_subset _
      · intro h''
        have : (∅ : Set E) = {v} := h' ▸ congrArg Subtype.val h''
        exact singleton_ne_empty v this.symm
    rw [← this, h', faceRank_empty, faceRank_of_nonempty (singleton_nonempty v),
      affineDim_singleton]
  · obtain ⟨H, hH, hFH⟩ := exists_isFacet_superset hGP (isFace_of_subset F.2 G.2 h.le) h' hne
    have hHP : IsFace P H := G.2.trans hP hH.1
    have : F = ⟨H, hHP⟩ := by
      by_contra hFne
      exact h.2 (c := ⟨H, hHP⟩) (lt_of_le_of_ne hFH hFne)
        (lt_of_le_of_ne hH.1.subset fun h'' => hH.2.2.1 (congrArg Subtype.val h''))
    rw [faceRank_of_nonempty (h'.mono h.le), this, faceRank_of_nonempty hH.2.1, hH.2.2.2]

/-- **The face lattice is graded** by `faceRank`. -/
noncomputable instance FaceLattice.instGradeOrder [Fact (IsPolytope P)] :
    GradeOrder ℕ (FaceLattice P) where
  grade F := faceRank F.1
  grade_strictMono _ _ h := faceRank_lt Fact.out h
  covBy_grade _ _ h := Order.covBy_iff_add_one_eq.2 (faceRank_covBy Fact.out h).symm

@[simp] theorem grade_faceLattice [Fact (IsPolytope P)] (F : FaceLattice P) :
    grade ℕ F = faceRank F.1 := rfl

end FiniteDimensional

/-- An isomorphism to the opposite order reverses the grading. -/
theorem grade_add_grade_of_orderIso {X Y : Type*} [PartialOrder X] [PartialOrder Y] [BoundedOrder X]
    [BoundedOrder Y] [GradeOrder ℕ X] [GradeOrder ℕ Y] (hX : grade ℕ (⊥ : X) = 0)
    (e : X ≃o Yᵒᵈ) (x : X) :
    grade ℕ x + grade ℕ (OrderDual.ofDual (e x)) = grade ℕ (⊤ : Y) := by
  induction hn : grade ℕ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases eq_or_ne x ⊥ with rfl | hx
    · rw [← hn, hX, zero_add, e.map_bot]
      rfl
    · obtain ⟨z, -, hz⟩ := Order.exists_le_covBy_of_lt_of_gradeOrder (bot_lt_iff_ne_bot.2 hx)
      have h1 := Order.covBy_iff_add_one_eq.1 (hz.grade ℕ)
      have h2 : OrderDual.ofDual (e x) ⋖ OrderDual.ofDual (e z) :=
        ((apply_covBy_apply_iff e).2 hz).ofDual
      have h3 := Order.covBy_iff_add_one_eq.1 (h2.grade ℕ)
      have h4 := ih (grade ℕ z) (by omega) z rfl
      omega

/-! ### Affine maps -/

section Comap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] {ψ : E' →ᵃ[ℝ] E}

theorem isFace_preimage_iff (hψ : Function.Injective ψ) (hP : P ⊆ range ψ) (hF : F ⊆ P) :
    IsFace (ψ ⁻¹' P) (ψ ⁻¹' F) ↔ IsFace P F := by
  have hval : ∀ (l : E →ₗ[ℝ] ℝ) x y, l (ψ x) ≤ l (ψ y) ↔ l (ψ.linear x) ≤ l (ψ.linear y) := by
    intro l x y
    have h : ∀ z, l (ψ z) = l (ψ.linear z) + l (ψ 0) := fun z => by
      rw [← map_add, ← vadd_eq_add, ← ψ.map_vadd, vadd_eq_add, add_zero]
    rw [h x, h y, add_le_add_iff_right]
  constructor
  · intro h hne
    obtain ⟨_, hx⟩ := hne
    obtain ⟨x, rfl⟩ := hP (hF hx)
    obtain ⟨l, hl⟩ := h ⟨x, hx⟩
    obtain ⟨g, hg⟩ := ψ.linear.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 ((AffineMap.linear_injective_iff ψ).2 hψ))
    refine ⟨(l.toLinearMap ∘ₗ g).toContinuousLinearMap, ?_⟩
    have hgl : ∀ z, (l.toLinearMap ∘ₗ g) (ψ.linear z) = l z := fun z =>
      congrArg l (LinearMap.congr_fun hg z)
    ext z
    constructor
    · intro hz
      obtain ⟨z, rfl⟩ := hP (hF hz)
      have hz' : z ∈ {x ∈ ψ ⁻¹' P | ∀ y ∈ ψ ⁻¹' P, l y ≤ l x} := hl ▸ hz
      refine ⟨hF hz, fun y hy => ?_⟩
      obtain ⟨y, rfl⟩ := hP hy
      change (l.toLinearMap ∘ₗ g) _ ≤ (l.toLinearMap ∘ₗ g) _
      rw [hval, hgl, hgl]
      exact hz'.2 y hy
    · rintro ⟨hz, hmax⟩
      obtain ⟨z, rfl⟩ := hP hz
      have : z ∈ {x ∈ ψ ⁻¹' P | ∀ y ∈ ψ ⁻¹' P, l y ≤ l x} := by
        refine ⟨hz, fun y hy => ?_⟩
        have := hmax (ψ y) hy
        change (l.toLinearMap ∘ₗ g) _ ≤ (l.toLinearMap ∘ₗ g) _ at this
        rwa [hval, hgl, hgl] at this
      rw [← hl] at this
      exact this
  · intro h hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨l, hl⟩ := h ⟨ψ x, hx⟩
    refine ⟨(l.toLinearMap ∘ₗ ψ.linear).toContinuousLinearMap, ?_⟩
    rw [hl]
    ext z
    refine and_congr_right fun _ => ⟨fun h y hy => (hval l.toLinearMap y z).1 (h (ψ y) hy),
      fun h y hy => ?_⟩
    obtain ⟨y, rfl⟩ := hP hy
    exact (hval l.toLinearMap y z).2 (h y hy)

/-- An injective affine map whose range contains `P` induces an isomorphism of the face lattices. -/
def faceLatticeComap (hψ : Function.Injective ψ) (hP : P ⊆ range ψ) :
    FaceLattice P ≃o FaceLattice (ψ ⁻¹' P) where
  toFun F := ⟨ψ ⁻¹' F.1, (isFace_preimage_iff hψ hP F.2.subset).2 F.2⟩
  invFun F := ⟨ψ '' F.1, by
    have h : ψ '' F.1 ⊆ P := image_subset_iff.2 F.2.subset
    rw [← isFace_preimage_iff hψ hP h, preimage_image_eq _ hψ]
    exact F.2⟩
  left_inv F := Subtype.ext (image_preimage_eq_of_subset (F.2.subset.trans hP))
  right_inv F := Subtype.ext (preimage_image_eq _ hψ)
  map_rel_iff' {F _} := preimage_subset_preimage_iff (F.2.subset.trans hP)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem affineDim_preimage (hψ : Function.Injective ψ) (hP : P ⊆ range ψ) :
    affineDim (ψ ⁻¹' P) = affineDim P := by
  conv_rhs => rw [← image_preimage_eq_of_subset hP, affineDim,
    ← AffineMap.map_vectorSpan]
  exact (Submodule.equivMapOfInjective ψ.linear ((AffineMap.linear_injective_iff ψ).2 hψ)
    (vectorSpan ℝ (ψ ⁻¹' P))).finrank_eq

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem isPolytope_preimage (hψ : Function.Injective ψ) (hP : P ⊆ range ψ) (h : IsPolytope P) :
    IsPolytope (ψ ⁻¹' P) := by
  classical
  obtain ⟨S, hS⟩ := h
  refine ⟨S.preimage ψ hψ.injOn, ?_⟩
  rw [Finset.coe_preimage, ← hψ.preimage_image (convexHull ℝ _), AffineMap.image_convexHull,
    image_preimage_eq_of_subset ((hS ▸ subset_convexHull ℝ _ : (S : Set E) ⊆ P).trans hP), hS]

end Comap

/-! ### Dual polytopes -/

variable [FiniteDimensional ℝ E]

/-- Every polytope is affinely isomorphic to a polytope of full dimension whose vertices have the
centroid `0`. -/
theorem exists_centered (hP : IsPolytope P) (hne : P.Nonempty) :
    ∃ P' : Set (EuclideanSpace ℝ (Fin (affineDim P))), IsPolytope P' ∧ IsFullDimensional P' ∧
      HasCentroidAtOrigin P' ∧ Nonempty (FaceLattice P ≃o FaceLattice P') := by
  classical
  have hfin := hP.extremePoints_finite
  obtain ⟨v, hv, -⟩ := exists_vertex_max hP hne 0
  set V := hfin.toFinset with hV
  have hVc : (V : Set E) = P.extremePoints ℝ := hfin.coe_toFinset
  have hVne : V.Nonempty := ⟨v, hfin.mem_toFinset.2 hv⟩
  set c := V.centroid ℝ id with hc
  have hcP : c ∈ P := by
    rw [hP.convexHull_extremePoints, ← hVc]
    exact V.centroid_mem_convexHull hVne
  let L : EuclideanSpace ℝ (Fin (affineDim P)) ≃ₗ[ℝ] vectorSpan ℝ P :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin, affineDim])
  let ψ : EuclideanSpace ℝ (Fin (affineDim P)) →ᵃ[ℝ] E :=
    ((vectorSpan ℝ P).subtype ∘ₗ L.toLinearMap).toAffineMap + AffineMap.const ℝ _ c
  have hψv : ∀ y, ψ y = (L y : E) + c := fun y => rfl
  have hψ : Function.Injective ψ := fun a b h => by
    rw [hψv, hψv, add_left_inj] at h
    exact L.injective (Subtype.ext h)
  have hrange : P ⊆ range ψ := fun x hx => by
    refine ⟨L.symm ⟨x - c, vsub_mem_vectorSpan ℝ hx hcP⟩, ?_⟩
    rw [hψv, L.apply_symm_apply, sub_add_cancel]
  have hpoly := isPolytope_preimage hψ hrange hP
  have hne' : (ψ ⁻¹' P).Nonempty := ⟨0, by
    rw [mem_preimage, hψv, map_zero, ZeroMemClass.coe_zero, zero_add]; exact hcP⟩
  refine ⟨ψ ⁻¹' P, hpoly, ?_, ?_, ⟨faceLatticeComap hψ hrange⟩⟩
  · rw [isFullDimensional_iff, AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
      ℝ _ _ hne']
    refine Submodule.eq_top_of_finrank_eq ?_
    have := affineDim_preimage hψ hrange
    rw [affineDim] at this
    rw [this, finrank_euclideanSpace_fin]
  · have hext : ∀ y, y ∈ (ψ ⁻¹' P).extremePoints ℝ ↔ ψ y ∈ P.extremePoints ℝ := by
      intro y
      by_cases hy : ψ y ∈ P
      · rw [← isFace_singleton_iff hpoly, ← isFace_singleton_iff hP,
          ← isFace_preimage_iff hψ hrange (singleton_subset_iff.2 hy)]
        have : ψ ⁻¹' {ψ y} = {y} := by
          ext z
          exact hψ.eq_iff
        rw [this]
      · exact ⟨fun h => absurd h.1 hy, fun h => absurd h.1 hy⟩
    have himage : ψ '' (V.preimage ψ hψ.injOn : Set _) = V := by
      rw [Finset.coe_preimage]
      exact image_preimage_eq_of_subset (hVc ▸ fun x hx => hrange hx.1)
    have hVne' : (V.preimage ψ hψ.injOn).Nonempty := by
      obtain ⟨x, hx⟩ := hVne
      obtain ⟨y, hy, -⟩ : x ∈ ψ '' (V.preimage ψ hψ.injOn : Set _) := himage.symm ▸ hx
      exact ⟨y, hy⟩
    refine ⟨V.preimage ψ hψ.injOn, hVne', ?_, ?_⟩
    · ext y
      rw [Finset.coe_preimage, hVc, mem_preimage, hext]
    · refine hψ ?_
      have h1 : ψ ((V.preimage ψ hψ.injOn).centroid ℝ id) =
          (V.preimage ψ hψ.injOn).centroid ℝ ψ := by
        rw [Finset.centroid_def, Finset.centroid_def, Finset.map_affineCombination _ _ _
          (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hVne')]
        rfl
      rw [h1, hψv, map_zero, ZeroMemClass.coe_zero, zero_add, hc]
      refine Finset.centroid_eq_of_inj_on_of_image_eq ℝ _ _ (fun _ _ _ _ h => hψ h)
        (fun _ _ _ _ h => h) ?_
      rw [himage, image_id]

/-- **The dual polytope**: for every nonempty polytope `P` there is a polytope `Q` of the same dimension
whose face lattice is the opposite of the face lattice of `P`. -/
theorem exists_dual (hP : IsPolytope P) (hne : P.Nonempty) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin (affineDim P))), IsPolytope Q ∧ Q.Nonempty ∧
      affineDim Q = affineDim P ∧ Nonempty (FaceLattice P ≃o (FaceLattice Q)ᵒᵈ) := by
  obtain ⟨P', hP', hfull, hcent, ⟨e⟩⟩ := exists_centered hP hne
  obtain ⟨hQ, hQne, -, hint⟩ := isPolytope_oneSidedPolar hP' hfull hcent
  refine ⟨_, hQ, hQne, ?_, ⟨e.trans (dualFaceOrderIso hP' hfull hcent)⟩⟩
  have h := affineSpan_eq_top_of_nonempty_interior
    (s := InnerProductSpace.oneSidedPolar P') (by
      rw [hQ.convex.convexHull_eq]
      exact ⟨0, hint⟩)
  rw [affineDim_eq_finrank_direction_affineSpan, h, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin]

private theorem exists_dual' (hP : IsPolytope P) :
    ∃ (n : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n))), IsPolytope Q ∧ faceRank Q = faceRank P ∧
      Nonempty (FaceLattice P ≃o (FaceLattice Q)ᵒᵈ) := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, ∅, isPolytope_empty, by simp, ⟨⟨⟨fun _ => ⊥, fun _ => ⊥, ?_, ?_⟩, ?_⟩⟩⟩
    · exact fun F => Subtype.ext (subset_empty_iff.1 F.2.subset).symm
    · exact fun F => Subtype.ext (subset_empty_iff.1 F.2.subset).symm
    · intro F G
      have : F = G := Subtype.ext ((subset_empty_iff.1 F.2.subset).trans
        (subset_empty_iff.1 G.2.subset).symm)
      simp [this]
  · obtain ⟨Q, hQ, hQne, hd, e⟩ := exists_dual hP hne
    exact ⟨_, Q, hQ, by rw [faceRank_of_nonempty hne, faceRank_of_nonempty hQne, hd], e⟩

private def iciOrderIso {X Y : Type*} [PartialOrder X] [PartialOrder Y] (e : X ≃o Yᵒᵈ) (x : X) :
    Set.Ici x ≃o (Set.Iic (OrderDual.ofDual (e x)))ᵒᵈ where
  toFun y := OrderDual.toDual ⟨OrderDual.ofDual (e y.1), e.monotone y.2⟩
  invFun y := ⟨e.symm (OrderDual.toDual (OrderDual.ofDual y).1), by
    rw [mem_Ici, e.le_symm_apply]
    exact (OrderDual.ofDual y).2⟩
  left_inv y := Subtype.ext (e.symm_apply_apply y.1)
  right_inv y := congrArg OrderDual.toDual (Subtype.ext (congrArg OrderDual.ofDual
    (e.apply_symm_apply (OrderDual.toDual (OrderDual.ofDual y).1))))
  map_rel_iff' {a b} := e.le_iff_le (x := a.1) (y := b.1)

/-- **Every interval of the face lattice of a polytope is the face lattice of a polytope**, of
dimension `dim G - dim F - 1`. For `G = P` this polytope is called the quotient `P / F`, or the vertex
figure if `F` is a vertex. -/
theorem exists_interval (hP : IsPolytope P) {F G : FaceLattice P} (hFG : F ≤ G) :
    ∃ (n : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n))), IsPolytope Q ∧
      faceRank F.1 + faceRank Q = faceRank G.1 ∧ Nonempty (Set.Icc F G ≃o FaceLattice Q) := by
  have hG := hP.of_isFace G.2
  let F' : FaceLattice G.1 := ⟨F.1, isFace_of_subset F.2 G.2 hFG⟩
  let e₀ : Set.Icc F G ≃o Set.Ici F' :=
    { toFun := fun H => ⟨⟨H.1.1, isFace_of_subset H.1.2 G.2 H.2.2⟩, H.2.1⟩
      invFun := fun H => ⟨⟨H.1.1, G.2.trans hP H.1.2⟩, H.2, H.1.2.subset⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  obtain ⟨n, D, hD, hDr, ⟨e₁⟩⟩ := exists_dual' hG
  have hH := hD.of_isFace (OrderDual.ofDual (e₁ F')).2
  obtain ⟨m, Q, hQ, hQr, ⟨e₂⟩⟩ := exists_dual' hH
  refine ⟨m, Q, hQ, ?_, ⟨((e₀.trans (iciOrderIso e₁ F')).trans
    (iicFaceOrderIso hD (OrderDual.ofDual (e₁ F'))).dual).trans
    (e₂.dual.trans (OrderIso.dualDual _).symm)⟩⟩
  have := Fact.mk hG
  have := Fact.mk hD
  have h := grade_add_grade_of_orderIso (by simp) e₁ F'
  rw [hQr, ← hDr]
  exact h

/-! ### The diamond property -/

/-- A polytope of dimension one has two vertices, and its proper nonempty faces are the vertices. -/
theorem exists_pair_of_affineDim_eq_one (hP : IsPolytope P) (h1 : affineDim P = 1) :
    ∃ F G : FaceLattice P, F ≠ G ∧ Set.Ioo ⊥ ⊤ = {F, G} := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at h1
  obtain ⟨v, hv, -⟩ := exists_vertex_max hP hne 0
  obtain ⟨w, hw⟩ : (neighbors P v).Nonempty := by
    rw [← ncard_pos (finite_neighbors hP v)]
    have := affineDim_le_card_neighbors hP hv
    omega
  have hvw : ({v} : Set E) ≠ {w} := fun h => hw.2.1 (singleton_injective h).symm
  have hdim : ∀ F, IsFace P F → F.Nonempty → F ≠ P → affineDim F = 0 := fun F hF hne hFP => by
    have := affineDim_lt_of_isFace_ne hP.convex hF hne hFP
    omega
  have hseg : segment ℝ v w = P := by
    by_contra hcon
    have := hdim _ hw.2.2 ⟨v, left_mem_segment ℝ v w⟩ hcon
    rw [affineDim_eq_zero_iff_subsingleton] at this
    exact hw.2.1 (this (right_mem_segment ℝ v w) (left_mem_segment ℝ v w))
  have hext : P.extremePoints ℝ ⊆ {v, w} := by
    rw [← hseg, ← convexHull_pair]
    exact extremePoints_convexHull_subset
  have hsv := (isFace_singleton_iff hP).2 hv
  have hsw := (isFace_singleton_iff hP).2 hw.1
  have hneP : ∀ x : E, ({x} : Set E) ≠ P := fun x h => by
    rw [← h, affineDim_singleton] at h1
    exact absurd h1 zero_ne_one
  refine ⟨⟨_, hsv⟩, ⟨_, hsw⟩, fun h => hvw (congrArg Subtype.val h), ?_⟩
  ext F
  constructor
  · rintro ⟨h0, h2⟩
    have hFne : F.1.Nonempty := FaceLattice.ne_bot_iff.1 h0.ne'
    have hF0 := hdim F.1 F.2 hFne fun h => h2.ne (Subtype.ext h)
    rw [affineDim_eq_zero_iff_subsingleton] at hF0
    obtain ⟨u, hu⟩ := hFne
    have hFu := hF0.eq_singleton_of_mem hu
    have huP : u ∈ P.extremePoints ℝ := (isFace_singleton_iff hP).1 (hFu ▸ F.2)
    rcases hext huP with rfl | rfl
    · exact Or.inl (Subtype.ext hFu)
    · exact Or.inr (Subtype.ext hFu)
  · have key : ∀ (x : E) (hx : IsFace P {x}), (⟨{x}, hx⟩ : FaceLattice P) ∈ Set.Ioo ⊥ ⊤ := fun x hx =>
      ⟨bot_lt_iff_ne_bot.2 (FaceLattice.ne_bot_iff.2 (singleton_nonempty x)),
        lt_top_iff_ne_top.2 fun h => hneP x (congrArg Subtype.val h)⟩
    rintro (rfl | rfl)
    · exact key v hsv
    · exact key w hsw

/-- **The diamond property**: every interval of length two in the face lattice of a polytope has
exactly four elements. -/
theorem isThinPoset_faceLattice [h : Fact (IsPolytope P)] : Order.IsThinPoset (FaceLattice P) := by
  rw [Order.isThinPoset_iff_exists_Ioo_eq_pair]
  intro F G hFG hr
  obtain ⟨n, Q, hQ, hQr, ⟨e⟩⟩ := exists_interval h.out hFG
  rw [grade_faceLattice, grade_faceLattice] at hr
  have hQ2 : faceRank Q = 2 := by omega
  have hQne : Q.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hQ2
  rw [faceRank_of_nonempty hQne] at hQ2
  obtain ⟨A, B, hAB, hIoo⟩ := exists_pair_of_affineDim_eq_one hQ (by omega)
  have hbot : e ⟨F, le_rfl, hFG⟩ = ⊥ := by
    rw [eq_bot_iff, ← e.le_symm_apply]
    exact (e.symm ⊥).2.1
  have htop : e ⟨G, hFG, le_rfl⟩ = ⊤ := by
    rw [eq_top_iff, ← e.symm_apply_le]
    exact (e.symm ⊤).2.2
  refine ⟨(e.symm A).1, (e.symm B).1, fun h => hAB (e.symm.injective (Subtype.ext h)), ?_⟩
  ext H
  constructor
  · intro hH
    have : e ⟨H, hH.1.le, hH.2.le⟩ ∈ Set.Ioo ⊥ ⊤ := by
      rw [← hbot, ← htop]
      exact ⟨e.strictMono hH.1, e.strictMono hH.2⟩
    rw [hIoo] at this
    rcases this with h | h
    · exact Or.inl (by rw [← h, e.symm_apply_apply])
    · exact Or.inr (by rw [mem_singleton_iff.1 h |>.symm, e.symm_apply_apply]; rfl)
  · have key : ∀ C ∈ Set.Ioo (⊥ : FaceLattice Q) ⊤, (e.symm C).1 ∈ Set.Ioo F G := by
      intro C hC
      rw [← hbot, ← htop] at hC
      have h1 := e.symm.strictMono hC.1
      have h2 := e.symm.strictMono hC.2
      rw [e.symm_apply_apply] at h1 h2
      exact ⟨h1, h2⟩
    rintro (rfl | rfl)
    · exact key A (hIoo ▸ Or.inl rfl)
    · exact key B (hIoo ▸ Or.inr rfl)

end TopComb.Polytopes
