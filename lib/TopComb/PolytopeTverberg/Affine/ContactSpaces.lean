module

public import TopComb.PolytopeTverberg.Affine.IncidenceSpaces
public import TopComb.PolytopeTverberg.Affine.LiftedPolytopes
public import TopComb.PolytopeTverberg.Affine.Perturbations

/-!
# The contact space of a test map on the join of a polytope

Let `P` be a polytope, `Q = P^{*r}` with the projection `π : Q → P`, `D = P^{*r}_Δ` the deleted
join, and `Φ : Q → V` an affine map to a Euclidean space with the diagonal relation
`Φ₁(x) + ⋯ + Φ_r(x) = 0` on `P`. For a unit vector `y` let `λ_y = ⟨y, Φ(·)⟩` (`innerFunctional Φ y`)
and let `h_y(x)` be the maximum of `λ_y` on the points of `Q` over `x`. The *contact space* is
`Y = {(z, y) ∈ D × S(V) | λ_y(z) = h_y(π(z))}` (`contactSpace ι P Φ`).

* `TopComb.PolytopeTverberg.affineDim_liftedImage_joinPower`: if the affine hull of `Φ(Q)` is `V`,
  the polytope `R_y = (π, λ_y)(Q)` has dimension `dim P + 1`.
* `TopComb.PolytopeTverberg.fibre_contactSpace_eq_iUnion`: the fibre `Y_y` is the union of the sets
  `D ∩ F` for the nonempty faces `F` of `Q` such that there is an affine function `γ` on `P` with
  `λ_y ≤ γ ∘ π` on `Q` and equality on `F`.
* `TopComb.PolytopeTverberg.nonempty_fibre_contactSpace`, `isClosed_contactSpace` and
  `contactSpace_subset_incidenceSpace`: the fibres are not empty, `Y` is closed, and `Y` is a subset
  of the incidence space `X`. This is part (I) of Lemma 3.3 in the polytopal case.
* `TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_of_isIso_fibres`: a map that is affine on the
  faces of the deleted join of a face family has a zero, if the deleted join and the fibres of a
  closed subset of the incidence space are acyclic in a range. This form serves the polytopal case
  and the simplicial-ball case.
* `TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_of_acyclic`: Theorem 2.1 in the polytopal
  case, with the acyclicity of the deleted join and of the fibres `Y_y` as assumptions.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Sections 3
  and 5.
-/

@[expose] public section

noncomputable section

open Set Convex Module CategoryTheory TopComb.Polytopes TopComb.Cech
open scoped RealInnerProductSpace

universe u

namespace TopComb.PolytopeTverberg

/-! ### Definitions -/

section Definitions

variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The affine functions `λ_y = ⟨y, Φ(·)⟩`**, as a linear function of `y`. -/
def innerFunctional (Φ : W →ᵃ[ℝ] V) : V →ₗ[ℝ] W →ᵃ[ℝ] ℝ where
  toFun y := (innerₛₗ ℝ y).toAffineMap.comp Φ
  map_add' y y' := by
    ext w
    exact inner_add_left y y' (Φ w)
  map_smul' c y := by
    ext w
    exact real_inner_smul_left y (Φ w) c

@[simp] theorem innerFunctional_apply (Φ : W →ᵃ[ℝ] V) (y : V) (w : W) :
    innerFunctional Φ y w = ⟪y, Φ w⟫ := rfl

end Definitions

section Contact

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : Set E} {Φ : JoinSpace ι E →ᵃ[ℝ] V}

variable (ι P) in
/-- **The contact space** `Y = {(z, y) ∈ D × S(V) | λ_y(z) = h_y(π(z))}` of Section 5 of
arXiv:2609.12483, where `D` is the deleted join of the polytope `P`, `λ_y = ⟨y, Φ(·)⟩` and `h_y(x)`
is the maximum of `λ_y` on the points of `P^{*r}` over `x`. -/
def contactSpace (Φ : JoinSpace ι E →ᵃ[ℝ] V) : Set (JoinSpace ι E × V) :=
  {q | q.1 ∈ deletedJoin ι {F | IsFace P F} ∧ q.2 ∈ Metric.sphere (0 : V) 1 ∧
    innerFunctional Φ q.2 q.1 =
      fibreMax (joinPower ι P) (joinProj ι E) (innerFunctional Φ q.2) (joinProj ι E q.1)}

omit [Fintype ι] in
/-- The deleted join of a polytope is a subset of the join. -/
theorem deletedJoin_faces_subset (P : Set E) :
    deletedJoin ι {F | IsFace P F} ⊆ joinPower ι P :=
  deletedJoin_subset_joinPower fun _ (h : IsFace P _) => h.subset

/-- The fibre of the contact space over a unit vector `y`. -/
theorem fibre_contactSpace {y : V} (hy : y ∈ Metric.sphere (0 : V) 1) :
    {z | (z, y) ∈ contactSpace ι P Φ} = deletedJoin ι {F | IsFace P F} ∩
      fibreMaxSet (joinPower ι P) (joinProj ι E) (innerFunctional Φ y) := by
  ext z
  exact ⟨fun h => ⟨h.1, deletedJoin_faces_subset P h.1, h.2.2⟩, fun h => ⟨h.1, hy, h.2.2⟩⟩

theorem joinProj_image_joinPower [Nonempty ι] (hP : Convex ℝ P) :
    joinProj ι E '' joinPower ι P = P := by
  rw [joinProj_image_joinHull, iUnion_const, hP.convexHull_eq]

/-- **Claim 5.3 of arXiv:2609.12483**: the fibres of the contact space are not empty. They contain
the vertices of `P^{*r}` in which `λ_y` is maximal. -/
theorem nonempty_fibre_contactSpace [FiniteDimensional ℝ E] [Nonempty ι] (hP : IsPolytope P)
    (hne : P.Nonempty) (Φ : JoinSpace ι E →ᵃ[ℝ] V) {y : V} (hy : y ∈ Metric.sphere (0 : V) 1) :
    {z | (z, y) ∈ contactSpace ι P Φ}.Nonempty := by
  have hQ : IsPolytope (joinPower ι P) := isPolytope_joinHull fun _ => hP
  have hQne : (joinPower ι P).Nonempty := joinHull_nonempty_iff.2 ⟨Classical.arbitrary ι, hne⟩
  let l := innerFunctional Φ y
  have hl : Continuous l := l.continuous_of_finiteDimensional
  obtain ⟨w, hw, hmax⟩ := hQ.isCompact.exists_isMaxOn hQne hl.continuousOn
  let G := {z ∈ joinPower ι P | (l - AffineMap.const ℝ (JoinSpace ι E) (l w)) z = 0}
  have hG : IsFace (joinPower ι P) G :=
    isFace_setOf_affineMap_eq_zero _ fun z hz => sub_nonpos.2 (hmax hz)
  have hGne : G.Nonempty := ⟨w, hw, sub_self _⟩
  obtain ⟨v, hv⟩ := (hQ.of_isFace hG).isCompact.extremePoints_nonempty hGne
  have hvG := extremePoints_subset hv
  rw [IsFace.extremePoints_eq hG] at hv
  have hv' := hv.1
  rw [extremePoints_joinHull fun _ => hP] at hv'
  obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hv'
  refine ⟨joinIncl i x, ?_⟩
  rw [fibre_contactSpace hy]
  refine ⟨joinIncl_mem_deletedJoin (isFace_empty P) (F := {x})
    ((isFace_singleton_iff hP).2 hx) rfl i, mem_fibreMaxSet_of_isMaxOn hQ hvG.1 fun z hz => ?_⟩
  have h1 : l (joinIncl i x) = l w := sub_eq_zero.1 hvG.2
  exact (hmax hz).trans h1.ge

/-- **Claim 5.2 of arXiv:2609.12483**: the fibre of the contact space over `y` is the union of the
sets `D ∩ F` for the nonempty faces `F` of `P^{*r}` such that there is an affine function `γ` with
`λ_y ≤ γ ∘ π` on `P^{*r}` and equality on `F`. -/
theorem fibre_contactSpace_eq_iUnion [FiniteDimensional ℝ E] (hP : IsPolytope P) {y : V}
    (hy : y ∈ Metric.sphere (0 : V) 1) :
    {z | (z, y) ∈ contactSpace ι P Φ} = ⋃ F ∈ {F | IsFace (joinPower ι P) F ∧ F.Nonempty ∧
      HasMajorant (joinPower ι P) (joinProj ι E) (innerFunctional Φ y) F},
        deletedJoin ι {F | IsFace P F} ∩ F := by
  have hQ : IsPolytope (joinPower ι P) := isPolytope_joinHull fun _ => hP
  rw [fibre_contactSpace hy, fibreMaxSet_eq_iUnion_hasMajorant hQ, inter_iUnion₂]

/-- **Claim 5.4 of arXiv:2609.12483**: the contact space is closed. -/
theorem isClosed_contactSpace [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] (hP : IsPolytope P)
    (Φ : JoinSpace ι E →ᵃ[ℝ] V) : IsClosed (contactSpace ι P Φ) := by
  have hQ : IsPolytope (joinPower ι P) := isPolytope_joinHull fun _ => hP
  have h : contactSpace ι P Φ = ⋃ F ∈ {F | IsFace (joinPower ι P) F},
      (deletedJoin ι {F | IsFace P F} ∩ F) ×ˢ (Metric.sphere (0 : V) 1 ∩
        {y | HasMajorant (joinPower ι P) (joinProj ι E) (innerFunctional Φ y) F}) := by
    ext ⟨z, y⟩
    simp only [mem_iUnion, mem_prod, mem_inter_iff, mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      obtain ⟨F, hF, hz, hm⟩ := exists_isFace_hasMajorant hQ (l := innerFunctional Φ y)
        ⟨deletedJoin_faces_subset P h.1, h.2.2⟩
      exact ⟨F, hF, ⟨h.1, hz⟩, h.2.1, hm⟩
    · rintro ⟨F, hF, ⟨hz, hzF⟩, hy, hm⟩
      exact ⟨hz, hy, (hm.subset_fibreMaxSet hQ hF.subset hzF).2⟩
  rw [h]
  refine hQ.finite_faces.isClosed_biUnion fun F hF => ?_
  exact (((isFaceFamily_faces hP).isCompact_deletedJoin.isClosed).inter
    (hQ.of_isFace hF).isCompact.isClosed).prod
      (Metric.isClosed_sphere.inter (isClosed_setOf_hasMajorant hQ hF _ _))

/-- An affine majorant of `λ_y` is nonnegative on `P`, by the diagonal relation. -/
theorem majorant_nonneg [Nonempty ι] (hΦ : ∀ x ∈ P, ∑ i, Φ (joinIncl i x) = 0) {y : V}
    {γ : E →ᵃ[ℝ] ℝ} (hγ : ∀ w ∈ joinPower ι P, innerFunctional Φ y w ≤ γ (joinProj ι E w))
    {x : E} (hx : x ∈ P) : 0 ≤ γ x := by
  have h1 : ∑ i : ι, innerFunctional Φ y (joinIncl i x) = 0 := by
    simp only [innerFunctional_apply]
    rw [← inner_sum, hΦ x hx, inner_zero_right]
  have h2 : ∑ i : ι, innerFunctional Φ y (joinIncl i x) ≤ ∑ _i : ι, γ x :=
    Finset.sum_le_sum fun i _ => by
      simpa only [joinProj_joinIncl] using hγ _ (joinIncl_mem_joinHull hx)
  rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  exact nonneg_of_mul_nonneg_right h2 (Nat.cast_pos.2 Fintype.card_pos)

/-- **Claim 5.6 of arXiv:2609.12483**: the contact space is a subset of the incidence space, that
is, `λ_y ≥ 0` on a face of the deleted join that contains `z`, for all `(z, y)` in the contact
space. -/
theorem contactSpace_subset_incidenceSpace {ι E V : Type u} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ E] [Nonempty ι] {P : Set E} (hP : IsPolytope P)
    {Φ : JoinSpace ι E →ᵃ[ℝ] V} (hΦ : ∀ x ∈ P, ∑ i, Φ (joinIncl i x) = 0) :
    contactSpace ι P Φ ⊆ incidenceSpace (deletedJoinFaces ι {F | IsFace P F}) Φ := by
  rintro ⟨z, y⟩ ⟨⟨G, hG, hzG⟩, hy, h⟩
  have hQ : IsPolytope (joinPower ι P) := isPolytope_joinHull fun _ => hP
  have hfam := (isFaceFamily_faces hP).deletedJoinFaces (ι := ι)
  have hGQ : IsFace (joinPower ι P) G := by
    have := deletedJoinFaces_subset _ hG
    rwa [joinFaces_faces] at this
  obtain ⟨F, hF, hzF, γ, h1, h2⟩ := exists_isFace_hasMajorant hQ
    (l := innerFunctional Φ y) ⟨hGQ.subset hzG, h⟩
  refine mem_incidenceSpace.2 ⟨G ∩ F, hfam.mem_of_isFace G hG _
    (isFace_of_subset (hGQ.inter hF) hGQ inter_subset_left), ⟨hzG, hzF⟩, hy, fun w hw => ?_⟩
  rw [← innerFunctional_apply, h2 w hw.2]
  refine majorant_nonneg hΦ h1 ?_
  rw [← joinProj_image_joinPower (ι := ι) hP.convex]
  exact mem_image_of_mem _ (hF.subset hw.2)

/-- **Claim 5.1 of arXiv:2609.12483**: if the affine hull of `Φ(P^{*r})` is `V`, then for every
`y ≠ 0` the polytope `R_y = (π, λ_y)(P^{*r})` has dimension `dim P + 1`. -/
theorem affineDim_liftedImage_joinPower [FiniteDimensional ℝ E] [Nonempty ι] (hP : IsPolytope P)
    (hΦ : ∀ x ∈ P, ∑ i, Φ (joinIncl i x) = 0) (hnd : affineSpan ℝ (Φ '' joinPower ι P) = ⊤)
    {y : V} (hy : y ≠ 0) : affineDim (liftedImage (joinPower ι P) (joinProj ι E)
      (innerFunctional Φ y)) = affineDim P + 1 := by
  rw [affineDim_liftedImage, joinProj_image_joinPower hP.convex]
  rintro ⟨β, hβ⟩
  have h1 : ∀ x ∈ P, β x = 0 := fun x hx => by
    have h2 : ∑ i : ι, innerFunctional Φ y (joinIncl i x) = 0 := by
      simp only [innerFunctional_apply]
      rw [← inner_sum, hΦ x hx, inner_zero_right]
    simp only [hβ _ (joinIncl_mem_joinHull (F := fun _ => P) hx), joinProj_joinIncl,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have h3 : affineSpan ℝ (Φ '' joinPower ι P) ≤ (innerₛₗ ℝ y).ker.toAffineSubspace := by
    refine affineSpan_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    have h4 : innerFunctional Φ y w = 0 := by
      rw [hβ w hw]
      refine h1 _ ?_
      rw [← joinProj_image_joinPower (ι := ι) hP.convex]
      exact mem_image_of_mem _ hw
    exact h4
  rw [hnd] at h3
  have h5 : ⟪y, y⟫ = 0 := h3 (AffineSubspace.mem_top ℝ V y)
  exact hy (inner_self_eq_zero.1 h5)

end Contact

/-! ### The reduction to the acyclicity of the deleted join and of the fibres -/

/-- A map that is affine on every member of a face family is continuous on the union. -/
theorem IsFaceFamily.continuousOn_sUnion {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V] {𝒢 : Set (Set W)}
    (h : IsFaceFamily 𝒢) {Φ : W → V} (hΦ : ∀ G ∈ 𝒢, ∃ A : W →ᵃ[ℝ] V, EqOn Φ A G) :
    ContinuousOn Φ (⋃₀ 𝒢) := by
  have : Finite 𝒢 := h.finite
  rw [sUnion_eq_iUnion]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun G => (h.isPolytope G.1 G.2).isCompact.isClosed) fun G => ?_
  obtain ⟨A, hA⟩ := hΦ G.1 G.2
  exact A.continuous_of_finiteDimensional.continuousOn.congr hA

/-- **Zeros on the deleted join of a face family, from the acyclicity statements** (the proof of
Theorem 2.1 of arXiv:2609.12483 from Lemmas 3.2 and 3.3, in a form for both cases). Let `D` be the
deleted join of a face family `𝓕`, and let `Φ : D → V` be a map to a Euclidean space of dimension
`n + 1`, `n ≥ 1`, that is affine on every face of `D`. Let `k` be a field.

The conclusions of the two lemmas are assumptions here: `hD` is the statement of Lemma 3.2,
`Ȟⁿ(D; k) = 0`, and `Y` is the closed subset of the incidence space of Lemma 3.3, whose fibres over
the unit vectors have the Čech cohomology of a point in the degrees below `n`. Then `Φ` has a zero
on `D`. For the faces of a polytope this is the polytopal case; for the simplices of the boundary of
a simplicial ball, with the empty set, it is the simplicial-ball case. -/
theorem zero_mem_image_deletedJoin_of_isIso_fibres {ι E V : Type u} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {𝓕 : Set (Set E)} (h𝓕 : IsFaceFamily 𝓕)
    {Φ : JoinSpace ι E → V}
    (hΦ : ∀ G ∈ deletedJoinFaces ι 𝓕, ∃ A : JoinSpace ι E →ᵃ[ℝ] V, EqOn Φ A G)
    {n : ℕ} (hn : 0 < n) (hV : finrank ℝ V = n + 1) {k : Type} [Field k]
    (hD : Subsingleton (cohomology PUnit.{1} ↥(deletedJoin ι 𝓕) ∅ (Smith.fieldCoeff.{0, u} k) n))
    {Y : Set (JoinSpace ι E × V)} (hYc : IsClosed Y)
    (hYX : Y ⊆ incidenceSpace (deletedJoinFaces ι 𝓕) Φ)
    (hYf : ∀ y ∈ Metric.sphere (0 : V) 1, ∀ j < n,
      IsIso (pointCohomologyMap ↥{z | (z, y) ∈ Y} (Smith.fieldCoeff.{0, u} k) j)) :
    0 ∈ Φ '' deletedJoin ι 𝓕 := by
  have hfam := h𝓕.deletedJoinFaces (ι := ι)
  refine zero_mem_image_of_isIso_fibres hfam.finite (fun G hG => (hfam.isPolytope G hG).isCompact)
    (fun x hx => hfam.exists_minimal hx) (hfam.continuousOn_sUnion hΦ) (fun G hG => ?_) hn hV hD
    hYc hYX hYf
  obtain ⟨A, hA⟩ := hΦ G hG
  rw [hA.image_eq]
  exact (hfam.convex hG).affine_image A

/-- **Theorem 2.1 of arXiv:2609.12483 in the polytopal case, from the acyclicity statements.** Let
`P` be a polytope of dimension `n + 1`, `n ≥ 1`, let `Q` be the join and `D` the deleted join of
`r ≥ 2` copies of `P`, and let `Φ : Q → V` be an affine map to a Euclidean space of dimension
`n + 1` with `Φ₁(x) + ⋯ + Φ_r(x) = 0` on `P`. Let `k` be a field.

The conclusions of two lemmas are assumptions here. `hD` is the statement of Lemma 3.2 in the
polytopal case, `Ȟⁿ(D; k) = 0`. `hY` is the statement of Lemma 3.3 (II) for the contact space: for
every map `Φ'` with the diagonal relation for which the affine hull of `Φ'(Q)` is `V`, the fibres of
the contact space over the unit vectors have the Čech cohomology of a point in the degrees below
`n`. Then `Φ` has a zero on `D`. -/
theorem zero_mem_image_deletedJoin_of_acyclic {ι E V : Type u} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial ι] {P : Set E}
    (hP : IsPolytope P) {n : ℕ} (hn : 0 < n) (hdim : affineDim P = n + 1)
    (hV : finrank ℝ V = n + 1) {k : Type} [Field k]
    (hD : Subsingleton (cohomology PUnit.{1} ↥(deletedJoin ι {F | IsFace P F}) ∅
      (Smith.fieldCoeff.{0, u} k) n))
    (hY : ∀ Φ' : JoinSpace ι E →ᵃ[ℝ] V, (∀ x ∈ P, ∑ i, Φ' (joinIncl i x) = 0) →
      affineSpan ℝ (Φ' '' joinPower ι P) = ⊤ → ∀ y ∈ Metric.sphere (0 : V) 1, ∀ j < n,
        IsIso (pointCohomologyMap ↥{z | (z, y) ∈ contactSpace ι P Φ'}
          (Smith.fieldCoeff.{0, u} k) j))
    {Φ : JoinSpace ι E →ᵃ[ℝ] V} (hΦ : ∀ x ∈ P, ∑ i, Φ (joinIncl i x) = 0) :
    0 ∈ Φ '' deletedJoin ι {F | IsFace P F} := by
  by_contra h0
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [affineDim_empty] at hdim
    omega
  obtain ⟨Φ', hΦ', h0', hnd⟩ := exists_nondegenerate_map hne (hdim.trans hV.symm)
    (isFaceFamily_faces hP).isCompact_deletedJoin hΦ h0
  exact h0' (zero_mem_image_deletedJoin_of_isIso_fibres (isFaceFamily_faces hP)
    (fun _ _ => ⟨Φ', eqOn_refl _ _⟩) hn hV hD (isClosed_contactSpace hP Φ')
    (contactSpace_subset_incidenceSpace hP hΦ') (hY Φ' hΦ' hnd))

end TopComb.PolytopeTverberg
