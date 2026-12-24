module

public import TopComb.KTheory.EquivariantPeriodicity.IntegralDegrees
public import TopComb.KTheory.EquivariantThom.ThomIsomorphism

/-!
# The Thom isomorphism in the degrees `-n` and for connecting homomorphisms

Let `V` be a unitary representation of the finite group `G`. For a pointed compact Hausdorff
`G`-space `Y` the Thom isomorphism of `Sⁿ ∧ Y`, followed by the exchange of `S^V` and `Sⁿ`, is an
isomorphism `K̃_G^{-n}(Y) ≅ K̃_G^{-n}(S^V ∧ Y)` (`TopComb.EquivariantThom.degreeThom`).

* These isomorphisms commute with the periodicity isomorphisms
  (`TopComb.EquivariantThom.pointedBott_degreeThom`).
* They commute with the connecting homomorphisms of a closed embedding `A → Y` and of the closed
  embedding `S^V ∧ A → S^V ∧ Y` (`TopComb.EquivariantThom.pointedBoundary_degreeThom`).

The suspension coordinate of the connecting homomorphisms is moved past `S^V`; no sign appears,
since the identifications of the spheres are the exchange maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set unitInterval

universe u v

namespace TopComb.EquivariantThom

open BurnsideRing PointedGSpace GTopPair

variable {G : Type u} [Group G]

/-! ### Exchanges -/

section Twist

variable (A V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A] (Y : PointedGSpace.{v} G)

/-- The exchange `S^A ∧ S^V ∧ Y → S^V ∧ S^A ∧ Y`. -/
def repTwist : (suspension A).obj ((suspension V).obj Y) ⟶
    (suspension V).obj ((suspension A).obj Y) := twistMap Y.smul_pt A V

theorem repTwist_mk (s : OnePoint A) (t : OnePoint V) (y : Y) :
    (map (repTwist A V Y)).1 (Smash.mk s (Smash.mk t y)) = Smash.mk t (Smash.mk s y) :=
  twistMap_mk Y.smul_pt s t y

theorem repTwist_comp : repTwist A V Y ≫ repTwist V A Y = 𝟙 _ :=
  twistMap_comp_twistMap (A := V) (V := A) Y.smul_pt

variable {Y} in
theorem repTwist_naturality {Y' : PointedGSpace.{v} G} (f : Y ⟶ Y') :
    (suspension A).map ((suspension V).map f) ≫ repTwist A V Y' =
      repTwist A V Y ≫ (suspension V).map ((suspension A).map f) := by
  refine Smash.map_ext fun s z ↦ ?_
  induction z using Smash.mk_induction with
  | h t y =>
    refine (repTwist_mk A V Y' s t _).trans (Eq.symm ?_)
    exact congrArg (map ((suspension V).map ((suspension A).map f))).1 (repTwist_mk A V Y s t y)

/-- The isomorphism `K̃_G(S^V ∧ S^A ∧ Y) ≅ K̃_G(S^A ∧ S^V ∧ Y)` of the exchange. -/
def repTwistK : reducedContinuousK ((suspension V).obj ((suspension A).obj Y)) ≃ₗ[repRing ℂ G]
    reducedContinuousK ((suspension A).obj ((suspension V).obj Y)) :=
  reducedKEquiv (repTwist A V Y) (repTwist V A Y) (repTwist_comp A V Y) (repTwist_comp V A Y)

theorem repTwistK_apply (z) : repTwistK A V Y z = reducedKMap (repTwist A V Y) z := rfl

/-- The exchange is compatible with the identifications `S^A ∧ S^B ≅ S^C`. -/
theorem repTwist_sum {B C : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [DistribMulAction G B] [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [DistribMulAction G C] (φ : (A × B) ≃ₗ[ℝ] C) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (s : ∀ Z : PointedGSpace.{v} G,
      (suspension A).obj ((suspension B).obj Z) ⟶ (suspension C).obj Z)
    (hs : ∀ Z, s Z = sphereSumMap Z.smul_pt φ hφ) :
    (suspension A).map (repTwist B V Y) ≫ repTwist A V ((suspension B).obj Y) ≫
        (suspension V).map (s Y) = s ((suspension V).obj Y) ≫ repTwist C V Y := by
  refine Smash.map_ext fun a z ↦ ?_
  induction z using smash₂_induction with
  | h b t y =>
    have h1 := repTwist_mk B V Y b t y
    have h2 := repTwist_mk A V ((suspension B).obj Y) a t (Smash.mk b y)
    have h3 : (map (s Y)).1 (Smash.mk a (Smash.mk b y)) = Smash.mk (sphereAdd φ (a, b)) y := by
      rw [hs]
      exact sphereSumHomeomorph_mk Y.smul_pt φ a b y
    have h4 : (map (s ((suspension V).obj Y))).1 (Smash.mk a (Smash.mk b (Smash.mk t y))) =
        Smash.mk (sphereAdd φ (a, b)) (Smash.mk t y) := by
      rw [hs]
      exact sphereSumHomeomorph_mk ((suspension V).obj Y).smul_pt φ a b _
    have h5 := repTwist_mk C V Y (sphereAdd φ (a, b)) t y
    refine Eq.trans ?_ ((congrArg (map (repTwist C V Y)).1 h4).trans h5).symm
    refine Eq.trans ?_ (congrArg (Smash.mk t) h3)
    have h6 : (map (repTwist A V ((suspension B).obj Y))).1 (Smash.mk a
        ((map (repTwist B V Y)).1 (Smash.mk b (Smash.mk t y)))) =
          Smash.mk t (Smash.mk a (Smash.mk b y)) := by rw [h1]; exact h2
    have h7 := congrArg (map ((suspension V).map (s Y))).1 h6
    exact h7

end Twist

/-! ### Mapping cones and suspensions with a representation sphere -/

section Cone

variable (V : Type) [NormedAddCommGroup V] [DistribMulAction G V] {A Y Q : PointedGSpace.{v} G}

/-- The map `C(S^V ∧ j) → S^V ∧ C(j)`, `[s ∧ a, t] ↦ s ∧ [a, t]`. -/
def repConeSuspension (j : A ⟶ Y) : cone ((suspension V).map j) ⟶ (suspension V).obj (cone j) :=
  MappingCone.desc ((suspension V).obj A).smul_pt _
    (fun z t ↦ (map ((suspension V).map (coneSlice j (conePoint_pt j) t))).1 z)
    (map ((suspension V).map (coneIncl j))).1
    (fun z ↦ by
      refine Eq.trans ?_ (map ((suspension V).map (coneIncl j))).2.symm
      induction z using Smash.mk_induction with
      | h s a => exact (congrArg (Smash.mk s) (conePoint_zero j a)).trans (Smash.mk_right s))
    (fun t ↦ (map ((suspension V).map (coneSlice j (conePoint_pt j) t))).2.trans
      (map ((suspension V).map (coneIncl j))).2.symm)
    (fun z ↦ by
      induction z using Smash.mk_induction with
      | h s a => exact congrArg (Smash.mk s) (conePoint_one j a))
    (by
      have h : Continuous fun p : I × (suspension V).obj A ↦
          (map ((suspension V).map (coneSlice j (conePoint_pt j) p.1))).1 p.2 := by
        refine Smash.continuous_prod (Collapse.continuous_mk.comp
          ((continuous_fst.comp continuous_snd).prodMk ((continuous_conePoint j).comp
            ((continuous_snd.comp continuous_snd).prodMk continuous_fst))))
      exact h.comp continuous_swap)
    (map ((suspension V).map (coneIncl j))).1.continuous
    (fun g z t ↦ (map ((suspension V).map (coneSlice j (conePoint_pt j) t))).1.map_smul g z)
    (map ((suspension V).map (coneIncl j))).1.map_smul
    (map ((suspension V).map (coneIncl j))).2

theorem repConeSuspension_comp_coneToCofibre {j : A ⟶ Y} {c : Y ⟶ Q}
    (h : ∀ a, (map c).1 ((map j).1 a) = Q.pt)
    (h' : ∀ z, (map ((suspension V).map c)).1 ((map ((suspension V).map j)).1 z) =
      ((suspension V).obj Q).pt) :
    repConeSuspension V j ≫ (suspension V).map (coneToCofibre j c h) =
      coneToCofibre ((suspension V).map j) ((suspension V).map c) h' := by
  refine cone_hom_ext _ (fun z t ↦ ?_) fun z ↦ ?_
  · induction z using Smash.mk_induction with
    | h s a => exact Smash.mk_right s
  · induction z using Smash.mk_induction with
    | h s y => rfl

theorem repConeSuspension_comp_coneToLine [NormedSpace ℝ V] [FiniteDimensional ℝ V] (j : A ⟶ Y) :
    repConeSuspension V j ≫ (suspension V).map (coneToLine j) =
      coneToLine ((suspension V).map j) ≫ repTwist (TrivialRep G 1) V A := by
  refine cone_hom_ext _ (fun z t ↦ ?_) fun z ↦ ?_
  · induction z using Smash.mk_induction with
    | h s a => exact (repTwist_mk (TrivialRep G 1) V A (lineCoord G t) s a).symm
  · refine Eq.trans ?_ (map (repTwist (TrivialRep G 1) V A)).2.symm
    induction z using Smash.mk_induction with
    | h s y => exact Smash.mk_right s

variable [ProperSpace V] [ContinuousConstSMul G V] {j : A ⟶ Y} {c : Y ⟶ Q}

theorem isClosedEmbedding_repSuspension (hA : IsCompactT2 A) (hY : IsCompactT2 Y)
    (hj : IsClosedEmbedding (map j).1) : IsClosedEmbedding (map ((suspension V).map j)).1 :=
  have := (isCompactT2_repSuspension V hA).compactSpace
  have := (isCompactT2_repSuspension V hY).t2Space
  (map ((suspension V).map j)).1.continuous.isClosedEmbedding
    (suspension_map_injective hj.injective)

theorem isCollapse_repSuspension (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q)
    (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) :
    IsCollapse (map ((suspension V).map c)).1 (range (map ((suspension V).map j)).1)
      ((suspension V).obj Q).pt := by
  have := (isCompactT2_repSuspension V hY).compactSpace
  have := (isCompactT2_repSuspension V hQ).t2Space
  refine isCollapse_of_compact (map ((suspension V).map c)).1.continuous (fun z ↦ ?_) ?_
    fun z z' h hz ↦ ?_
  · induction z using Smash.mk_induction with
    | h s q =>
      obtain ⟨y, rfl⟩ := hc.isQuotientMap.surjective q
      exact ⟨Smash.mk s y, rfl⟩
  · rintro _ ⟨z, rfl⟩
    induction z using Smash.mk_induction with
    | h s a =>
      rw [suspension_map_smash_mk, suspension_map_smash_mk, hc.map_eq _ ⟨a, rfl⟩]
      exact Smash.mk_right s
  · induction z using Smash.mk_induction with
    | h s y =>
      induction z' using Smash.mk_induction with
      | h s' y' =>
        have h1 : s ≠ OnePoint.infty := by
          rintro rfl
          exact hz ⟨((suspension V).obj A).pt, (map _).2.trans (Smash.mk_left y).symm⟩
        have h2 : y ∉ range (map j).1 := by
          rintro ⟨a, rfl⟩
          exact hz ⟨Smash.mk s a, rfl⟩
        rw [suspension_map_smash_mk, suspension_map_smash_mk] at h
        obtain ⟨rfl, h3⟩ := (smash_mk_eq_iff h1 (ne_pt_of_isCollapse hc h2)).1 h
        rcases hc.eq_of_map_eq _ _ h3 with rfl | h4
        · rfl
        · exact absurd h4.1 h2

end Cone

/-! ### Periodicity and connecting homomorphisms for pointed spaces -/

section Pointed

variable [Finite G] (n : ℕ) {A Y Q : PointedGSpace.{v} G}

/-- The periodicity isomorphism `K̃_G^{-n}(Y) ≅ K̃_G^{-n-2}(Y)` for a pointed space. -/
def pointedBott (hY : IsCompactT2 Y) :
    reducedContinuousK ((suspension (TrivialRep G n)).obj Y) ≃ₗ[repRing ℂ G]
      reducedContinuousK ((suspension (TrivialRep G (n + 2))).obj Y) :=
  (bottEquiv (hY.suspension n)).trans (planeSuspensionK n Y).symm

/-- The connecting homomorphism `K̃_G^{-n-1}(A) → K̃_G^{-n}(Q)` of a closed embedding `A → Y` with
quotient `Q`. -/
def pointedBoundary {j : A ⟶ Y} {c : Y ⟶ Q} (hA : IsCompactT2 A) (hY : IsCompactT2 Y)
    (hQ : IsCompactT2 Q) (hj : IsClosedEmbedding (map j).1)
    (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) :
    reducedContinuousK ((suspension (TrivialRep G (n + 1))).obj A) →ₗ[repRing ℂ G]
      reducedContinuousK ((suspension (TrivialRep G n)).obj Q) :=
  cofibreBoundary (hA.suspension n) (hY.suspension n) (hQ.suspension n)
    (isClosedEmbedding_suspension n hA hY hj) (isCollapse_suspension n hY hQ hc) ∘ₗ
      (lineSuspensionK n A).toLinearMap

end Pointed

/-! ### The Thom isomorphism in the degree `-n` -/

section Degree

variable [Finite G] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [IsIsometricSMul G V]
  (n : ℕ) {A Y Q : PointedGSpace.{v} G}

/-- **The Thom isomorphism in the degree `-n`**, `K̃_G^{-n}(Y) ≅ K̃_G^{-n}(S^V ∧ Y)`. -/
def degreeThom (hY : IsCompactT2 Y) :
    reducedContinuousK ((suspension (TrivialRep G n)).obj Y) ≃ₗ[repRing ℂ G]
      reducedContinuousK ((suspension (TrivialRep G n)).obj ((suspension V).obj Y)) :=
  (thomEquiv V (hY.suspension n)).trans (repTwistK (TrivialRep G n) V Y)

theorem degreeThom_apply (hY : IsCompactT2 Y) (y) : degreeThom V n hY y =
    reducedKMap (repTwist (TrivialRep G n) V Y) (thomEquiv V (hY.suspension n) y) := rfl

/-- The Thom isomorphisms in the degree `-n` are natural. -/
theorem degreeThom_natural (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q) (f : Y ⟶ Q) (y) :
    degreeThom V n hY (reducedKMap ((suspension (TrivialRep G n)).map f) y) =
      reducedKMap ((suspension (TrivialRep G n)).map ((suspension V).map f))
        (degreeThom V n hQ y) := by
  rw [degreeThom_apply, degreeThom_apply, thomEquiv_natural V _ (hQ.suspension n),
    reducedKMap_comp_apply, reducedKMap_comp_apply, repTwist_naturality]

/-- The Thom isomorphism commutes with the periodicity isomorphism. -/
theorem thomEquiv_bottEquiv (hY : IsCompactT2 Y) (y : reducedContinuousK Y) :
    reducedKMap (repTwist (TrivialRep G 2) V Y) (thomEquiv V (hY.suspension 2) (bottEquiv hY y)) =
      bottEquiv (isCompactT2_suspension V hY) (thomEquiv V hY y) := by
  have hX := (hY.suspension 2).compactSpace
  have hY1 := hY.compactSpace
  let S := (suspension (TrivialRep G 2)).obj Y
  let T := (suspension V).obj Y
  let w := bottEquiv (isCompactT2_suspension V hY) (thomEquiv V hY y)
  let w' := reducedKMap (repTwist V (TrivialRep G 2) Y) w
  -- it is enough to compute the index of the element `w'` of `K̃_G(S^V ∧ S² ∧ Y)`
  obtain ⟨c, hc⟩ := (thomEquiv V (hY.suspension 2)).surjective w'
  suffices h : c = bottEquiv hY y by
    rw [← h, hc, reducedKMap_comp_apply, repTwist_comp, reducedKMap_id]
    rfl
  refine pull_sphereQuot_injective hY ?_
  rw [pull_bottEquiv]
  have hq := continuous_sphereQuot Y
  -- the pullback of `w'` to `(Y × S²) × S^V` is the external product `(y × b) × b_V`
  let e : SphereProd G Y × OnePoint V →[G] SphereProd G (Y × OnePoint V) :=
    ⟨fun p ↦ ((p.1.1, p.2), p.1.2), fun _ _ ↦ rfl⟩
  have he : Continuous e := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
    (continuous_snd.comp continuous_fst)
  have h1 : pullContinuousK (prodMap (OnePoint V) (sphereQuot Y)) (continuous_prodMap _ hq)
      (pullContinuousK (repQuot V S) (continuous_repQuot V S) w'.1) =
        thomProd G V (SphereProd G Y) (bottProd G Y y.1) := by
    have h2 : pullContinuousK (sphereMap (repQuot V Y)) (continuous_sphereMap _
        (continuous_repQuot V Y)) (pullContinuousK (sphereQuot T) (continuous_sphereQuot T) w.1) =
          bottProd G (Y × OnePoint V) (thomProd G V Y y.1) := by
      rw [pull_bottEquiv, pull_sphereMap_bottProd (repQuot V Y) (continuous_repQuot V Y),
        pull_thomEquiv]
    have h3 : (sphereQuot T).comp ((sphereMap (repQuot V Y)).comp e) =
        ((underlyingHom (repTwist V (TrivialRep G 2) Y)).comp (repQuot V S)).comp
          (prodMap (OnePoint V) (sphereQuot Y)) :=
      MulActionHom.ext fun p ↦ (repTwist_mk V (TrivialRep G 2) Y _ _ _).symm
    have h4 := congrArg (pullContinuousK e he) h2
    rw [← pullContinuousK_comp, ← pullContinuousK_comp] at h4
    refine Eq.trans ?_ (h4.trans ?_)
    · have h5 := pullContinuousK_comp (repQuot V S) (continuous_repQuot V S)
        (underlyingHom (repTwist V (TrivialRep G 2) Y)) (continuous_underlyingHom _) w.1
      refine (congrArg _ h5.symm).trans ?_
      refine (pullContinuousK_comp (prodMap (OnePoint V) (sphereQuot Y)) (continuous_prodMap _ hq)
        ((underlyingHom (repTwist V (TrivialRep G 2) Y)).comp (repQuot V S)) _ w.1).symm.trans ?_
      simp only [h3]
    · rw [bottProd_apply, thomProd_apply, thomProd_apply, bottProd_apply, map_mul, map_mul, map_mul,
        map_mul, mul_right_comm]
      congr 1
      · congr 1
        · refine (congrArg _ (pullContinuousK_comp _ _ _ _ _).symm).trans ?_
          refine (pullContinuousK_comp _ _ _ _ _).symm.trans ?_
          exact pullContinuousK_comp (baseFst G (SphereProd G Y) (OnePoint V)) continuous_baseFst
            (sphereFst G Y) continuous_sphereFst y.1
        · have h6 := pull_sphereMap_bottClass (baseFst G Y (OnePoint V)) continuous_baseFst
          refine (congrArg _ h6.symm).trans ?_
          refine (pullContinuousK_comp _ _ _ _ _).symm.trans ?_
          rfl
      · refine (congrArg _ (pullContinuousK_comp _ _ _ _ _).symm).trans ?_
        exact (pullContinuousK_comp _ _ _ _ _).symm
  have h7 := thomIndex_pull V (sphereQuot Y) hq
    (pullContinuousK (repQuot V S) (continuous_repQuot V S) w'.1)
  rw [h1, thomIndex_thomProd, ← hc, pull_thomEquiv, thomIndex_thomProd] at h7
  exact (Filter.Germ.const_inj.1 h7).symm

/-- **The Thom isomorphisms commute with the periodicity isomorphisms.** -/
theorem pointedBott_degreeThom (hY : IsCompactT2 Y) (y) :
    pointedBott n (isCompactT2_suspension V hY) (degreeThom V n hY y) =
      degreeThom V (n + 2) hY (pointedBott n hY y) := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  have h1 : planeSuspensionK n Y (pointedBott n hY y) = bottEquiv (hY.suspension n) y :=
    LinearEquiv.apply_symm_apply _ _
  have h2 := repTwist_sum (TrivialRep G 2) V Y (joinCoord G (Nat.add_comm 2 n)) (fun _ _ ↦ rfl)
    (planeSuspension n) fun _ ↦ rfl
  rw [planeSuspensionK_apply, degreeThom_apply, degreeThom_apply, reducedKMap_comp_apply, ← h2,
    ← reducedKMap_comp_apply, ← reducedKMap_comp_apply,
    ← thomEquiv_natural V ((hY.suspension n).suspension 2), ← planeSuspensionK_apply, h1,
    thomEquiv_bottEquiv V (hY.suspension n)]
  exact bottEquiv_natural _ _ _ _

variable {V} in
omit [Finite G] [SMulCommClass G ℂ V] in
theorem isClosedEmbedding_repMap {j : A ⟶ Y} (hA : IsCompactT2 A) (hY : IsCompactT2 Y)
    (hj : IsClosedEmbedding (map j).1) : IsClosedEmbedding (map ((suspension V).map j)).1 :=
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : ContinuousConstSMul G V := continuousConstSMul_rep
  isClosedEmbedding_repSuspension V hA hY hj

variable {V} in
omit [Finite G] [SMulCommClass G ℂ V] in
theorem isCollapse_repMap {j : A ⟶ Y} {c : Y ⟶ Q} (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q)
    (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) :
    IsCollapse (map ((suspension V).map c)).1 (range (map ((suspension V).map j)).1)
      ((suspension V).obj Q).pt :=
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : ContinuousConstSMul G V := continuousConstSMul_rep
  isCollapse_repSuspension V hY hQ hc

variable {j : A ⟶ Y} {c : Y ⟶ Q} (hA : IsCompactT2 A) (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q)
  (hj : IsClosedEmbedding (map j).1) (hc : IsCollapse (map c).1 (range (map j).1) Q.pt)

/-- The Thom isomorphisms commute with the connecting homomorphism of a closed embedding. -/
theorem cofibreBoundary_thomEquiv (z) :
    cofibreBoundary (isCompactT2_suspension V hA) (isCompactT2_suspension V hY)
        (isCompactT2_suspension V hQ) (isClosedEmbedding_repMap hA hY hj)
        (isCollapse_repMap hY hQ hc)
        (reducedKMap (repTwist (TrivialRep G 1) V A) (thomEquiv V (hA.suspension 1) z)) =
      thomEquiv V hQ (cofibreBoundary hA hY hQ hj hc z) := by
  have hcj (a : A) : (map c).1 ((map j).1 a) = Q.pt := hc.map_eq _ ⟨a, rfl⟩
  have hC := hA.cone hY j
  rw [cofibreBoundary_eq_iff, reducedKMap_comp_apply, ← repConeSuspension_comp_coneToLine,
    ← reducedKMap_comp_apply, ← thomEquiv_natural V hC,
    ← reducedKMap_cofibreBoundary hA hY hQ hj hc, thomEquiv_natural V hC hQ, reducedKMap_comp_apply,
    repConeSuspension_comp_coneToCofibre]

/-- **The Thom isomorphisms commute with the connecting homomorphisms** `K̃_G^{-n-1}(A) →
K̃_G^{-n}(Q)` of a closed embedding `A → Y` with quotient `Q`. -/
theorem pointedBoundary_degreeThom (z) :
    pointedBoundary n (isCompactT2_suspension V hA) (isCompactT2_suspension V hY)
        (isCompactT2_suspension V hQ) (isClosedEmbedding_repMap hA hY hj)
        (isCollapse_repMap hY hQ hc) (degreeThom V (n + 1) hA z) =
      degreeThom V n hQ (pointedBoundary n hA hY hQ hj hc z) := by
  have h2 := repTwist_sum (TrivialRep G 1) V A (trivialSum' G n) (fun _ _ ↦ rfl)
    (lineSuspension n) fun _ ↦ rfl
  have h1 : lineSuspensionK n ((suspension V).obj A) (degreeThom V (n + 1) hA z) =
      reducedKMap ((suspension (TrivialRep G 1)).map (repTwist (TrivialRep G n) V A))
        (reducedKMap (repTwist (TrivialRep G 1) V ((suspension (TrivialRep G n)).obj A))
          (thomEquiv V ((hA.suspension n).suspension 1) (lineSuspensionK n A z))) := by
    refine (reducedKMap_comp_apply (lineSuspension n _) _ _).trans ?_
    rw [← h2, ← reducedKMap_comp_apply, ← reducedKMap_comp_apply]
    exact congrArg _ (congrArg _ (thomEquiv_natural V ((hA.suspension n).suspension 1) _
      (lineSuspension n A) z).symm)
  have hA' := isCompactT2_suspension V hA
  have hY' := isCompactT2_suspension V hY
  have hQ' := isCompactT2_suspension V hQ
  have hj' := isClosedEmbedding_suspension n hA' hY' (isClosedEmbedding_repMap hA hY hj)
  have hc' := isCollapse_suspension n hY' hQ' (isCollapse_repMap hY hQ hc)
  refine (congrArg (cofibreBoundary (hA'.suspension n) (hY'.suspension n) (hQ'.suspension n)
    hj' hc') h1).trans ?_
  refine (cofibreBoundary_natural (hA'.suspension n) (hY'.suspension n) (hQ'.suspension n)
    hj' hc' (isCompactT2_suspension V (hA.suspension n))
    (isCompactT2_suspension V (hY.suspension n)) (isCompactT2_suspension V (hQ.suspension n))
    (isClosedEmbedding_repMap (hA.suspension n) (hY.suspension n)
      (isClosedEmbedding_suspension n hA hY hj))
    (isCollapse_repMap (hY.suspension n) (hQ.suspension n) (isCollapse_suspension n hY hQ hc))
    (repTwist (TrivialRep G n) V A) (repTwist (TrivialRep G n) V Y)
    (repTwist (TrivialRep G n) V Q) (repTwist_naturality _ V j).symm
    (repTwist_naturality _ V c).symm _).trans ?_
  exact congrArg _ (cofibreBoundary_thomEquiv V (hA.suspension n) (hY.suspension n)
    (hQ.suspension n) (isClosedEmbedding_suspension n hA hY hj)
    (isCollapse_suspension n hY hQ hc) (lineSuspensionK n A z))

end Degree

end TopComb.EquivariantThom
