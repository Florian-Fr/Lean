module

public import TopComb.EquivariantHomotopy.StableTheoryLie.Additivity
public import TopComb.EquivariantHomotopy.StableTheoryLie.IntegerDegrees
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.RealGradings
public import TopComb.KTheory.EquivariantMapDegrees.CohomotopyIntegerGrading
import TopComb.EquivariantHomotopy.LocalizationLie.ZeroSets
import TopComb.EquivariantHomotopy.StableStemSplittingLie.InfiniteWeylVanishing

/-!
# Stable cohomotopy of compact Lie groups and gradings over `ℤ`

Let `G` be a compact Lie group. Stable equivariant cohomotopy `ω_Gᵃ(X)`, `a ∈ R(G) × ℤ`, formed over
the continuous representations, has the same groups as a theory graded over `ℤ`, along the
augmentation `(V, n) ↦ dim_ℝ V + n`, if and only if `G` is trivial
(`TopComb.exists_integerGrading_stableCohomotopyOver_iff`).

If `G` is not trivial, then there is a continuous complex representation `V ≠ 0` without fixed
vectors `v ≠ 0` (`TopComb.exists_continuousRep_without_fixed`). The degrees `(V, 0)` and
`(0, 2|V|)`, `|V| = dim_ℂ V`, have the same image in `ℤ`, but

* the group `ω_G^{(V, 0)}(S⁰)` contains the class of the inclusion `S⁰ → S^V`, which is not zero,
  since on the fixed points of `G` it is the identity of `S⁰`. This holds over each class of
  representations of a group which contains `V` (`TopComb.nontrivial_stableCohomotopyOver`);
* the group `ω_G^{(0, n)}(S⁰)` is zero for `n ≥ 1`, since for each subgroup `K` the homotopy groups
  of `(S^V ∧ Sⁿ)^K` vanish in the dimensions `≤ dim V^K` (`TopComb.stableCohomotopyOver_eq_zero`).

Hence these two groups are not isomorphic. Compare T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, II §6, p. 145.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Module OnePoint

universe u

namespace TopComb

open AdmissibleReps

/-! ### Representations without fixed vectors -/

/-- **A compact Lie group which is not trivial** has a continuous complex representation `V ≠ 0`
without fixed vectors `v ≠ 0`. -/
theorem exists_continuousRep_without_fixed {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Nontrivial G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ V : ComplexRep G, V ∈ continuous G ∧ 0 < finrank ℂ V ∧
      ∀ v : V, (∀ g : G, g • v = v) → v = 0 := by
  have : T2Space G := hG.1
  have h : (⊥ : Subgroup G) ∈ movableSubgroups (continuousWithoutTrivialSummand G) :=
    (mem_movableSubgroups_continuousWithoutTrivialSummand hG
      (by rw [Subgroup.coe_bot]; exact isClosed_singleton)).2 bot_ne_top
  obtain ⟨V, hV, v, hv, -⟩ := h
  obtain ⟨h1, h2⟩ := mk_mem_continuousWithoutTrivialSummand.1 hV
  have : Nontrivial V := ⟨v, 0, hv⟩
  exact ⟨V, mem_continuous_iff.2 h2, finrank_pos, h1⟩

/-! ### Stable maps `S⁰ → Sⁿ` -/

/-- **The group** `ω₀ᴳ(S⁰; Sⁿ)` **is zero** for a compact Lie group `G`, `n ≥ 1` and the trivial
action on `Sⁿ`. -/
theorem StableClassesOver.eq_zero_of_trivialRep {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (n : ℕ) (hn : 1 ≤ n) (z : StableClassesOver (continuous G) (ZeroSphere.fix.{u} G)
      (trivialBase n (ZeroSphere.fix.{u} G))) : z = 0 := by
  let E := TrivialRep G n
  have hE : finrank ℝ E = n := finrank_trivialRep n
  let e := smashZeroSphere.{u} G E
  have he : ∀ (g : G) v, e (g • v) = g • e v := fun _ _ ↦ rfl
  have he' : ∀ (g : G) y, e.symm (g • y) = g • e.symm y := fun g y ↦ by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  have he0 : e ∞ = Smash.base := Smash.mk_left _
  let β : PointedEquivariantMap G (RepSuspension G E (ZeroSphere.fix.{u} G)) (OnePoint E)
      Smash.base ∞ := ⟨⟨⟨e.symm, e.symm.continuous⟩, he'⟩, (e.symm_apply_eq).2 he0.symm⟩
  let β' : PointedEquivariantMap G (OnePoint E) (RepSuspension G E (ZeroSphere.fix.{u} G))
      ∞ Smash.base := ⟨⟨⟨e, e.continuous⟩, he⟩, he0⟩
  have hfix : ∀ K : Subgroup G, MulAction.fixedPoints K (OnePoint E) = Set.univ := fun K ↦
    Set.eq_univ_of_forall fun v g ↦ by cases v <;> rfl
  have : SMulCommClass G ℝ E := ⟨fun _ _ _ ↦ rfl⟩
  have : ContinuousSMul G E := ⟨continuous_snd⟩
  have hE' := isGENR_onePoint G E
  have := hE'.continuousSMul
  have h1 : ∀ w : StableClassesOver (continuous G) (ZeroSphere.fix.{u} G)
      (onePoint_smul_infty (G := G) (X := E)), w = 0 := by
    refine StableClassesOver.eq_zero_of_finite_weyl hG _
      (fun K _ ↦ hE'.hasHomotopyExtensionProperty_fixedPoints hG onePoint_smul_infty K)
      fun K _ _ ↦ ?_
    have h2 : PathConnectedSpace (OnePoint E) := by
      have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
        isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
          (Module.one_lt_rank_of_one_lt_finrank (by
            rw [finrank_euclideanSpace_fin]; omega)) _ zero_le_one)
      let φ := onePointEquivSphereOfFinrankEq (ι := Fin (n + 1)) (V := E)
        (by rw [hE, Fintype.card_fin])
      exact φ.symm.surjective.pathConnectedSpace φ.symm.continuous
    refine isPathConnected_iff_pathConnectedSpace.1 ?_
    rw [hfix]
    exact isPathConnected_univ
  let w : StableClassesOver (continuous G) (ZeroSphere.fix.{u} G)
      (onePoint_smul_infty (G := G) (X := E)) := StableClassesOver.mapHom (.id G _) β z
  have h2 : (StableClassesOver.mapHom (.id G _) β' w : StableClassesOver (continuous G)
      (ZeroSphere.fix.{u} G) (trivialBase n (ZeroSphere.fix.{u} G))) = z := by
    refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans ?_
    have h4 : β'.comp β = .id G _ := Subtype.ext (EquivariantMap.ext e.apply_symm_apply)
    rw [h4]
    exact DFunLike.congr_fun StableClassesOver.mapHom_id z
  rw [← h2, h1 w]
  exact map_zero _

/-! ### The theory -/

section Euler

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}

/-- **The class of the inclusion** `S⁰ → S^V`: over a class `𝒜` of representations of a group `G`
the group `ω_G^{(V, 0)}(S⁰)` is not zero for each `V ∈ 𝒜` without fixed vectors `v ≠ 0`. -/
theorem nontrivial_stableCohomotopyOver (hS : C (pointedZeroSphere G)) {V : ComplexRep G}
    (hV𝒜 : V ∈ 𝒜) (hV : ∀ v : V, (∀ g : G, g • v = v) → v = 0) :
    Nontrivial (((stableCohomotopyOver 𝒜 C).h (classOf hV𝒜, 0)).obj (.op ⟨_, hS⟩)) := by
  let P : DegreePairOver 𝒜 := (⟨⟨.zero G, 0⟩, zero_mem⟩, ⟨⟨V, 0⟩, hV𝒜⟩)
  have hP : P.degree = -(classOf hV𝒜, 0) := by
    change (classOf (𝒜 := 𝒜) zero_mem, ((0 : ℕ) : ℤ)) - (classOf hV𝒜, ((0 : ℕ) : ℤ)) = _
    rw [classOf_zero]
    exact zero_sub _
  let θ := stableCohomotopyTheoryOverEquiv (C := C) (pointedZeroSphere G) P hP ⟨_, hS⟩
  have h0 : Subsingleton (TrivialRep G 0) := inferInstanceAs (Subsingleton (Fin 0 → ℝ))
  have hs : Subsingleton P.1.Space :=
    inferInstanceAs (Subsingleton (ComplexRep.zero G × TrivialRep G 0))
  have h1 : ∀ v : P.1.Space, (∀ g : G, g • v = v) → v = 0 := fun v _ ↦ Subsingleton.elim _ _
  have h2 : ∀ v : P.2.Space, (∀ g : G, g • v = v) → v = 0 := fun v hv ↦
    Prod.ext (hV v.1 fun g ↦ congrArg Prod.fst (hv g)) (Subsingleton.elim (α := TrivialRep G 0) _ _)
  let f₀ : P.1.Space →ₗ[ℝ] P.2.Space := 0
  have hf₀ : IsClosedEmbedding f₀ :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 fun _ _ _ ↦
      Subsingleton.elim _ _)
  let f : PointedEquivariantMap G (OnePoint P.1.Space) (OnePoint P.2.Space) ∞ ∞ :=
    ⟨⟨⟨OnePoint.map f₀, OnePoint.continuous_map hf₀.continuous (by
      rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
      exact hf₀.tendsto_cocompact)⟩, fun g v ↦ by
        cases v with
        | infty => rfl
        | coe v => exact congrArg OnePoint.some (smul_zero g).symm⟩, rfl⟩
  let F := smashLeft onePoint_smul_infty onePoint_smul_infty (ZeroSphere.fix.{u} G) f
  have h3 := StableClasses.classOfMap_ne_zero (ht₀ := fun g ↦ Smash.smul_base g)
    (hy₀ := fun g ↦ Smash.smul_base g) (StableClasses.smashZeroModel.{u} G h1)
    (StableClasses.smashZeroModel.{u} G h2) F fun t ↦ by
      rcases t with ⟨⟩ | ⟨⟩
      · rfl
      · exact F.2.symm
  have h4 : StableClassesOver.ofMap 𝒜 (fun g ↦ Smash.smul_base g) (fun g ↦ Smash.smul_base g) F ≠
      0 := fun h ↦ h3 ((StableClassesOver.toStableClasses_ofMap F).symm.trans
        ((congrArg _ h).trans (map_zero _)))
  exact ⟨θ.symm (StableClassesOver.ofMap 𝒜 _ _ F), 0,
    fun h ↦ h4 ((θ.symm_apply_eq.1 h).trans (map_zero θ))⟩

end Euler

section Theory

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- For the trivial group the kernel of `R(G) × ℤ → ℤ` is the kernel of `R(G) × ℤ → RO(G)`. -/
theorem ker_intGrading_of_subsingleton (G : Type u) [Group G] [TopologicalSpace G]
    [Subsingleton G] : (intGrading (continuous G)).ker = (contGradingToReal G).ker := by
  refine le_antisymm (fun a ha ↦ ?_) ker_contGradingToReal_le
  have h := StableOver.degree_pairOf a
  rw [AddMonoidHom.mem_ker, ← contRealDimension_contGradingToReal, ← h] at ha
  rw [AddMonoidHom.mem_ker, ← h]
  have := continuousSMul_gradedRep (StableOver.pairOf a).1
  have := continuousSMul_gradedRep (StableOver.pairOf a).2
  have h1 : contGradingToReal G (StableOver.pairOf a).degree =
      contRealClass G (StableOver.pairOf a).1.Space -
        contRealClass G (StableOver.pairOf a).2.Space :=
    (map_sub _ _ _).trans
      (congrArg₂ (· - ·) (contGradingToReal_degree _) (contGradingToReal_degree _))
  rw [h1, map_sub, contRealDimension_contRealClass, contRealDimension_contRealClass, sub_eq_zero,
    Nat.cast_inj] at ha
  rw [h1, sub_eq_zero]
  refine contRealClass_congr (LinearEquiv.ofFinrankEq _ _ ha) fun g v ↦ ?_
  rw [Subsingleton.elim g 1, one_smul, one_smul]

variable [IsTopologicalGroup G] [CompactSpace G] {C : ObjectProperty (PointedGSpace.{u} G)}

/-- **The group** `ω_G^{(0, n)}(S⁰)` **is zero** for a compact Lie group `G` and `n ≥ 1`. -/
theorem stableCohomotopyOver_eq_zero (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hS : C (pointedZeroSphere G)) (n : ℕ) (hn : 1 ≤ n)
    (z : ((stableCohomotopyOver (continuous G) C).h (0, (n : ℤ))).obj (.op ⟨_, hS⟩)) : z = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let θ := stableCohomotopyTheoryOverIntEquiv (𝒜 := continuous G) (C := C) (pointedZeroSphere G)
    ((k + 1 : ℕ) : ℤ) ⟨_, hS⟩
  obtain ⟨w, hw⟩ := θ.surjective z
  have hw0 : w = 0 := StableClassesOver.eq_zero_of_trivialRep hG (k + 1) hn w
  rw [← hw, hw0]
  exact map_zero θ

/-- **Two degrees with the same dimension and different groups**: for a compact Lie group `G ≠ 1`
there are degrees `a` and `b` in `R(G) × ℤ` with the same image in `ℤ` such that the stable
cohomotopy groups `ω_Gᵃ(S⁰)` and `ω_Gᵇ(S⁰)` are not isomorphic. -/
theorem exists_stableCohomotopyOver_not_iso [Nontrivial G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hS : C (pointedZeroSphere G)) :
    ∃ a b : (continuous G).RepGroup × ℤ,
      intGrading (continuous G) a = intGrading (continuous G) b ∧
      IsEmpty (((stableCohomotopyOver (continuous G) C).h a).obj (.op ⟨_, hS⟩) ≃+
        ((stableCohomotopyOver (continuous G) C).h b).obj (.op ⟨_, hS⟩)) := by
  obtain ⟨V, hVc, hV0, hV⟩ := exists_continuousRep_without_fixed hG
  refine ⟨(classOf hVc, 0), (0, ((2 * finrank ℂ V : ℕ) : ℤ)), ?_, ⟨fun e ↦ ?_⟩⟩
  · rw [intGrading_classOf, intGrading_int, Nat.cast_mul, Nat.cast_ofNat]
  · have := nontrivial_stableCohomotopyOver hS hVc hV
    obtain ⟨x, hx⟩ := exists_ne
      (0 : ((stableCohomotopyOver (continuous G) C).h (classOf hVc, 0)).obj (.op ⟨_, hS⟩))
    refine hx (e.injective ?_)
    rw [stableCohomotopyOver_eq_zero hG hS _ (by omega) (e x), map_zero]

/-- **Stable cohomotopy and gradings over `ℤ`** for a compact Lie group `G`: for a class `C` of
pointed `G`-spaces which is stable under the action of the ring of stable maps and contains `S⁰`
there is a theory graded over `ℤ` with the same groups as `ω_G^*`, along `(V, n) ↦ dim_ℝ V + n`, if
and only if `G` is trivial. -/
theorem exists_integerGrading_stableCohomotopyOver_iff [C.IsClosedUnderIsomorphisms]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hC : IsGradedActionStable (continuous G) C) (hS : C (pointedZeroSphere G)) :
    (∃ T' : StableCohomologyTheoryOver.{u, u, u} (continuous G) C ℤ,
      Nonempty ((stableCohomotopyOver (continuous G) C).Comparison T'
        (intGrading (continuous G)))) ↔ Subsingleton G := by
  constructor
  · rintro ⟨T', ⟨Φ⟩⟩
    by_contra h
    have := not_subsingleton_iff_nontrivial.1 h
    obtain ⟨a, b, hab, ⟨he⟩⟩ := exists_stableCohomotopyOver_not_iso (C := C) hG hS
    let i := Φ.θ a ≪≫ eqToIso (congrArg T'.h hab) ≪≫ (Φ.θ b).symm
    exact he (i.app (.op ⟨_, hS⟩)).addCommGroupIsoToAddEquiv
  · intro h
    have hT : (stableCohomotopyOver (continuous G) C).degreeHom =
        .id _ := AddMonoidHom.coprod_inl_inr
    rw [StableCohomologyTheoryOver.exists_comparison_iff, ker_intGrading_of_subsingleton]
    exact ⟨StableCohomologyTheoryOver.contRealTransitions hC _ hT⟩

end Theory

end TopComb
