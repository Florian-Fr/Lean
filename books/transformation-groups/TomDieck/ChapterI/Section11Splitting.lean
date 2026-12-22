module

public import TopComb.Algebra.CategoryModules.EISplittingTheorem

/-!
# Chapter I, Section 11.B: the splitting theorem

T. tom Dieck, *Transformation Groups*, pp. 82–85. Here `Γ` is a small EI-category,
`E_x` is induction along the inclusion of the full subcategory on `x`, and `S_x` is
the quotient by the singular part at `x`. The off-diagonal assertion of (11.16)(i) is
`TomDieck.proposition_I_11_16_i` in Section11. The splitting theorem is given both for
an arbitrary complete system of isomorphism class representatives and for the finite
set of classes meeting a chosen set of generating objects.
-/

@[expose] public section

open CategoryTheory Opposite Limits TopComb

universe u

namespace TomDieck

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  {M : Γᵒᵖ ⥤ ModuleCat.{u} R}

variable (R) in
/-- **Proposition I.(11.16)(i)**, diagonal case (p. 82). The composite `S_x E_x` is naturally
isomorphic to the identity. -/
theorem proposition_I_11_16_i_diagonal [IsEICategory Γ] (x : Γ) :
    Nonempty (inductionFunctor R (pointInclusion x) ⋙ splitting R x ≅ 𝟭 _) :=
  ⟨splittingExtensionIso R x⟩

variable (R) in
/-- **Proposition I.(11.16)(ii)** (pp. 82–83). Extension and splitting are additive and both
preserve finitely generated, free and projective modules. -/
theorem proposition_I_11_16_ii [IsEICategory Γ] (x : Γ) :
    (inductionFunctor R (pointInclusion x)).Additive ∧ (splitting R x).Additive ∧
    (∀ A : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R,
      let E := (inductionFunctor R (pointInclusion x)).obj A
      (IsFinitelyGeneratedCategoryModule A → IsFinitelyGeneratedCategoryModule E) ∧
      (IsFreeCategoryModule A → IsFreeCategoryModule E) ∧ (Projective A → Projective E)) ∧
    (∀ N : Γᵒᵖ ⥤ ModuleCat.{u} R,
      let S := (splitting R x).obj N
      (IsFinitelyGeneratedCategoryModule N → IsFinitelyGeneratedCategoryModule S) ∧
      (IsFreeCategoryModule N → IsFreeCategoryModule S) ∧ (Projective N → Projective S)) := by
  have e := induction_preservesFreeGenerators R (pointInclusion x)
  have s := splitting_preservesFreeGenerators R x
  exact ⟨inferInstance, inferInstance, fun _ => ⟨e.finitelyGenerated, e.free, e.projective⟩,
    fun _ => ⟨s.finitelyGenerated, s.free, s.projective⟩⟩

/-- **Display I.(11.17)** (p. 83). Finite type means a quotient of a sum of representables
based at finitely many objects, with arbitrary multiplicities. In particular, finitely
generated modules have finite type. -/
theorem display_I_11_17 (M : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    (IsFiniteTypeCategoryModule M ↔ ∃ (ι : Type u) (v : ι → Γ), (Set.range v).Finite ∧
      ∃ p : ∐ (fun i => freeYoneda R (v i)) ⟶ M, Epi p) ∧
    (IsFinitelyGeneratedCategoryModule M → IsFiniteTypeCategoryModule M) :=
  ⟨IsFiniteTypeCategoryModule.iff_finite_range, IsFinitelyGeneratedCategoryModule.finiteType⟩

/-- **Theorem I.(11.18)** (pp. 83–85). For a projective module `M` of finite type and any
representatives `v` of the isomorphism classes of `Γ`, `M ≅ ⊕_x E_x S_x M`. -/
theorem theorem_I_11_18 [IsEICategory Γ] (hM : IsFiniteTypeCategoryModule M)
    (hP : Projective M) {ι : Type u} (v : ι → Γ)
    (unique : ∀ i j, Nonempty (v i ≅ v j) → i = j)
    (covers : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z)) :
    Nonempty (M ≅ ∐ (fun i => pointSummand M (v i))) :=
  hM.decomposition_all hP v unique covers

/-- **Theorem I.(11.18)** (p. 83), finite version. A representative from each generating
class suffices. -/
theorem theorem_I_11_18_finite [IsEICategory Γ] {s : Set Γ} (h : GeneratedIn M s)
    (hs : s.Finite) (hP : Projective M) :
    ∃ (ι : Type u) (v : ι → Γ), GeneratingRepresentatives s v ∧
      Nonempty (M ≅ ∐ (fun i => pointSummand M (v i))) :=
  h.decomposition hs hP

/-- **Display I.(11.19)** (p. 83). The natural sequence `E_x Res_x M → M → Cok_x M → 0`
is exact. Its quotient has zero value at `x`. -/
theorem display_I_11_19 (x : Γ) (M : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    (ShortComplex.mk ((pointCounit R x).app M) ((pointQuotient R x).app M)
      (pointCounit_quotient x M)).Exact ∧ Epi ((pointQuotient R x).app M) ∧
      Subsingleton (((pointCokernel R x).obj M).obj (op x)) :=
  ⟨(pointCokernel_exact x M).1, (pointCokernel_exact x M).2, pointCokernel_zero_at_point x M⟩

/-- **Display I.(11.20)** (p. 84). At a maximal object the sequence
`0 → E_x S_x M → M → Cok_x M → 0` of a free module is split exact. -/
theorem display_I_11_20 [IsEICategory Γ] {x : Γ} (hx : IsModuleMaximal M x)
    (h : IsFreeCategoryModule M) : hx.sequence.ShortExact ∧ Nonempty hx.sequence.Splitting :=
  h.sequence_split hx

variable (R) in
/-- **Display I.(11.21)** (p. 84). For the free family indexed by `p`, the counit identifies
with inclusion of the summands based at objects isomorphic to `x`, and the quotient identifies
with projection onto the complementary summands. -/
theorem display_I_11_21 {x : Γ} {ι : Type u} (p : ι → Γ)
    (hx : IsMaximalIn x (Set.range p)) : IsPointFreeSumDecomposition R x p :=
  point_freeSum_decomposition R p hx

/-- **Display I.(11.21)** (p. 84). On each free summand the sequence keeps one term and
annihilates the other. The resulting retraction is defined on the whole sum. -/
theorem display_I_11_21_generators {x : Γ} {s : Set Γ} (hx : IsMaximalIn x s)
    {ι : Type u} {F : ι → Γᵒᵖ ⥤ ModuleCat.{u} R} (hF : ∀ i, IsFreeSummandIn s (F i)) :
    (∀ i, (IsIso ((pointCounit R x).app (F i)) ∧ IsZero ((pointCokernel R x).obj (F i))) ∨
      (IsZero ((pointER R x).obj (F i)) ∧ IsIso ((pointQuotient R x).app (F i)))) ∧
    ∃ r : ∐ F ⟶ (pointER R x).obj (∐ F), (pointCounit R x).app (∐ F) ≫ r = 𝟙 _ :=
  ⟨fun i => ((hF i).point_dichotomy hx).imp_right fun h => ⟨h.1, h.2.1⟩,
    pointCounit_retraction_sum hx hF⟩

/-- **Proposition I.(11.22)** (p. 84). The maximal-object sequence of a projective module
is split exact, and `Cok_x` preserves finite generation, freeness and projectivity. -/
theorem proposition_I_11_22 [IsEICategory Γ] {x : Γ} (hx : IsModuleMaximal M x) :
    (Projective M → hx.sequence.ShortExact ∧ Nonempty hx.sequence.Splitting) ∧
    (IsFinitelyGeneratedCategoryModule M →
      IsFinitelyGeneratedCategoryModule ((pointCokernel R x).obj M)) ∧
    (IsFreeCategoryModule M → IsFreeCategoryModule ((pointCokernel R x).obj M)) ∧
    (Projective M → Projective ((pointCokernel R x).obj M)) :=
  ⟨fun hp => ⟨hx.sequence_shortExact hp, hx.sequence_split hp⟩,
    fun h => h.pointCokernel x, fun h => h.pointCokernel hx, hx.pointCokernel_projective⟩

end TomDieck
