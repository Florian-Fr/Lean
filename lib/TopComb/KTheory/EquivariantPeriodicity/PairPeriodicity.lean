module

public import TopComb.KTheory.EquivariantPeriodicity.ReducedPeriodicity

/-!
# Bott periodicity for the groups `K_G^{-n}(X, A)`

Let `G` be a finite group and let `(X, A)` be a pair of a compact Hausdorff `G`-space and a closed
`G`-subspace. The external product with the Bott class of the 2-sphere gives isomorphisms
`K_G^{-n}(X, A) ≅ K_G^{-n-2}(X, A)`, `n ≥ 0`, of `R(G)`-modules
(`TopComb.degreeKBott`). They are natural for maps of pairs (`TopComb.degreeKBott_natural`) and
commute with the connecting homomorphisms of the long exact sequence
(`TopComb.degreeKBoundary_degreeKBott`).

The sphere `Sⁿ⁺²` is identified with `S² ∧ Sⁿ`, with the coordinates of `S²` first; the suspension
coordinate of the connecting homomorphism is the last coordinate, and no sign appears.

* `TopComb.cofibreBoundary_bottEquiv`: the periodicity isomorphisms commute with the connecting
  homomorphism of a closed embedding.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set unitInterval

universe u v

namespace TopComb

open BurnsideRing PointedGSpace GTopPair

variable {G : Type u} [Group G]

/-! ### Suspensions with the 2-sphere -/

section Plane

/-- The homeomorphism `S² ∧ (Sⁿ ∧ Y) ≅ Sⁿ⁺² ∧ Y`, with the coordinates of `S²` first. -/
def planeSuspension (n : ℕ) (Y : PointedGSpace.{v} G) :
    (suspension (TrivialRep G 2)).obj ((suspension (TrivialRep G n)).obj Y) ⟶
      (suspension (TrivialRep G (n + 2))).obj Y :=
  sphereSumMap Y.smul_pt (joinCoord G (Nat.add_comm 2 n)) fun _ _ ↦ rfl

/-- The inverse homeomorphism `Sⁿ⁺² ∧ Y ≅ S² ∧ (Sⁿ ∧ Y)`. -/
def planeSuspensionInv (n : ℕ) (Y : PointedGSpace.{v} G) :
    (suspension (TrivialRep G (n + 2))).obj Y ⟶
      (suspension (TrivialRep G 2)).obj ((suspension (TrivialRep G n)).obj Y) :=
  sphereSumInv Y.smul_pt (joinCoord G (Nat.add_comm 2 n)) fun _ _ ↦ rfl

theorem planeSuspension_mk (n : ℕ) (Y : PointedGSpace.{v} G) (s : OnePoint (TrivialRep G 2))
    (t : OnePoint (TrivialRep G n)) (y : Y) :
    (map (planeSuspension n Y)).1 (Smash.mk s (Smash.mk t y)) =
      Smash.mk (sphereAdd (joinCoord G (Nat.add_comm 2 n)) (s, t)) y :=
  sphereSumHomeomorph_mk Y.smul_pt _ s t y

theorem lineSuspension_mk (n : ℕ) (Y : PointedGSpace.{v} G) (s : OnePoint (TrivialRep G 1))
    (t : OnePoint (TrivialRep G n)) (y : Y) :
    (map (lineSuspension n Y)).1 (Smash.mk s (Smash.mk t y)) =
      Smash.mk (sphereAdd (trivialSum' G n) (s, t)) y :=
  sphereSumHomeomorph_mk Y.smul_pt _ s t y

theorem planeSuspension_naturality (n : ℕ) {Y Y' : PointedGSpace.{v} G} (f : Y ⟶ Y') :
    (suspension (TrivialRep G 2)).map ((suspension (TrivialRep G n)).map f) ≫
        planeSuspension n Y' =
      planeSuspension n Y ≫ (suspension (TrivialRep G (n + 2))).map f :=
  (sphereSumMap_naturality (joinCoord G (Nat.add_comm 2 n)) (fun _ _ ↦ rfl) (map f)).symm

/-- The isomorphism `K̃_G(Sⁿ⁺² ∧ Y) ≅ K̃_G(S² ∧ (Sⁿ ∧ Y))`. -/
def planeSuspensionK (n : ℕ) (Y : PointedGSpace.{v} G) :
    reducedContinuousK ((suspension (TrivialRep G (n + 2))).obj Y) ≃ₗ[repRing ℂ G]
      reducedContinuousK ((suspension (TrivialRep G 2)).obj
        ((suspension (TrivialRep G n)).obj Y)) :=
  reducedKEquiv (planeSuspension n Y) (planeSuspensionInv n Y)
    (hom_ext_apply fun z ↦ (sphereSumHomeomorph Y.smul_pt _).symm_apply_apply z)
    (hom_ext_apply fun z ↦ (sphereSumHomeomorph Y.smul_pt _).apply_symm_apply z)

theorem planeSuspensionK_apply (n : ℕ) (Y : PointedGSpace.{v} G) (z) :
    planeSuspensionK n Y z = reducedKMap (planeSuspension n Y) z := rfl

theorem reducedKMap_comp_apply {Y Y' Y'' : PointedGSpace.{v} G} (f : Y ⟶ Y') (g : Y' ⟶ Y'') (z) :
    reducedKMap f (reducedKMap g z) = reducedKMap (f ≫ g) z := by
  rw [reducedKMap_comp]
  rfl

theorem planeSuspensionK_natural (n : ℕ) {Y Y' : PointedGSpace.{v} G} (f : Y ⟶ Y') (z) :
    planeSuspensionK n Y (reducedKMap ((suspension (TrivialRep G (n + 2))).map f) z) =
      reducedKMap ((suspension (TrivialRep G 2)).map ((suspension (TrivialRep G n)).map f))
        (planeSuspensionK n Y' z) := by
  rw [planeSuspensionK_apply, planeSuspensionK_apply, reducedKMap_comp_apply,
    reducedKMap_comp_apply, planeSuspension_naturality]

/-- The exchange `S¹ ∧ S² ∧ Y → S² ∧ S¹ ∧ Y`. -/
def linePlaneExchange (Y : PointedGSpace.{v} G) :
    (suspension (TrivialRep G 1)).obj ((suspension (TrivialRep G 2)).obj Y) ⟶
      (suspension (TrivialRep G 2)).obj ((suspension (TrivialRep G 1)).obj Y) :=
  twistMap Y.smul_pt (TrivialRep G 1) (TrivialRep G 2)

theorem linePlaneExchange_mk (Y : PointedGSpace.{v} G) (s : OnePoint (TrivialRep G 1))
    (t : OnePoint (TrivialRep G 2)) (y : Y) :
    (map (linePlaneExchange Y)).1 (Smash.mk s (Smash.mk t y)) = Smash.mk t (Smash.mk s y) :=
  twistMap_mk Y.smul_pt s t y

/-- The identifications of the suspension coordinates are compatible. -/
theorem lineSuspension_planeSuspension (n : ℕ) (Y : PointedGSpace.{v} G) :
    (suspension (TrivialRep G 1)).map (planeSuspension n Y) ≫ lineSuspension (n + 2) Y =
      linePlaneExchange ((suspension (TrivialRep G n)).obj Y) ≫
        (suspension (TrivialRep G 2)).map (lineSuspension n Y) ≫ planeSuspension (n + 1) Y := by
  refine Smash.map_ext fun t z ↦ ?_
  induction z using smash₂_induction with
  | h s v y =>
    have h1 : (map (lineSuspension (n + 2) Y)).1
        (Smash.mk t ((map (planeSuspension n Y)).1 (Smash.mk s (Smash.mk v y)))) =
          Smash.mk (sphereAdd (trivialSum' G (n + 2))
            (t, sphereAdd (joinCoord G (Nat.add_comm 2 n)) (s, v))) y :=
      (congrArg (fun w ↦ (map (lineSuspension (n + 2) Y)).1 (Smash.mk t w))
        (planeSuspension_mk n Y s v y)).trans (lineSuspension_mk (n + 2) Y t _ y)
    have h2 : (map (planeSuspension (n + 1) Y)).1
        ((map ((suspension (TrivialRep G 2)).map (lineSuspension n Y))).1
          ((map (linePlaneExchange ((suspension (TrivialRep G n)).obj Y))).1
            (Smash.mk t (Smash.mk s (Smash.mk v y))))) =
          Smash.mk (sphereAdd (joinCoord G (Nat.add_comm 2 (n + 1)))
            (s, sphereAdd (trivialSum' G n) (t, v))) y := by
      have h3 := linePlaneExchange_mk ((suspension (TrivialRep G n)).obj Y) t s (Smash.mk v y)
      have h4 := lineSuspension_mk n Y t v y
      have h5 := planeSuspension_mk (n + 1) Y s (sphereAdd (trivialSum' G n) (t, v)) y
      refine Eq.trans ?_ h5
      refine congrArg (map (planeSuspension (n + 1) Y)).1 ?_
      refine Eq.trans ?_ (congrArg (Smash.mk s) h4)
      exact congrArg (map ((suspension (TrivialRep G 2)).map (lineSuspension n Y))).1 h3
    refine h1.trans (Eq.trans ?_ h2.symm)
    refine congrArg (Smash.mk · y) ?_
    cases t with
    | infty => cases s <;> rfl
    | coe t =>
      cases s with
      | infty => rfl
      | coe s =>
        cases v with
        | infty => rfl
        | coe v =>
          exact congrArg OnePoint.some (joinCoord_assoc (a := 2) (b := n) (c := 1) rfl
            (Nat.add_comm 2 (n + 1)) (Nat.add_comm 2 n) rfl s v t)

end Plane

/-! ### Mapping cones and suspensions -/

section Cone

variable {A Y Q : PointedGSpace.{v} G}

/-- The map `A → C(j)`, `a ↦ [a, t]`, for `t ∈ [0, 1]`. -/
def coneSlice (j : A ⟶ Y) (hA : ∀ t, conePoint j A.pt t = (cone j).pt) (t : I) : A ⟶ cone j :=
  ⟨⟨⟨fun a ↦ conePoint j a t, (continuous_conePoint j).comp
    (continuous_id.prodMk continuous_const)⟩, fun _ _ ↦ rfl⟩, hA t⟩

/-- The map `C(S² ∧ j) → S² ∧ C(j)`, `[s ∧ a, t] ↦ s ∧ [a, t]`. -/
def coneSuspension (j : A ⟶ Y) : cone ((suspension (TrivialRep G 2)).map j) ⟶
    (suspension (TrivialRep G 2)).obj (cone j) :=
  MappingCone.desc ((suspension (TrivialRep G 2)).obj A).smul_pt _
    (fun z t ↦ (map ((suspension (TrivialRep G 2)).map (coneSlice j (conePoint_pt j) t))).1 z)
    (map ((suspension (TrivialRep G 2)).map (coneIncl j))).1
    (fun z ↦ by
      refine Eq.trans ?_ (map ((suspension (TrivialRep G 2)).map (coneIncl j))).2.symm
      induction z using Smash.mk_induction with
      | h s a => exact (congrArg (Smash.mk s) (conePoint_zero j a)).trans (Smash.mk_right s))
    (fun t ↦ (map ((suspension (TrivialRep G 2)).map (coneSlice j (conePoint_pt j) t))).2.trans
      (map ((suspension (TrivialRep G 2)).map (coneIncl j))).2.symm)
    (fun z ↦ by
      induction z using Smash.mk_induction with
      | h s a => exact congrArg (Smash.mk s) (conePoint_one j a))
    (by
      have h : Continuous fun p : I × (suspension (TrivialRep G 2)).obj A ↦
          (map ((suspension (TrivialRep G 2)).map (coneSlice j (conePoint_pt j) p.1))).1 p.2 := by
        refine Smash.continuous_prod (Collapse.continuous_mk.comp
          ((continuous_fst.comp continuous_snd).prodMk ((continuous_conePoint j).comp
            ((continuous_snd.comp continuous_snd).prodMk continuous_fst))))
      exact h.comp continuous_swap)
    (map ((suspension (TrivialRep G 2)).map (coneIncl j))).1.continuous
    (fun g z t ↦ (map ((suspension (TrivialRep G 2)).map
      (coneSlice j (conePoint_pt j) t))).1.map_smul g z)
    (map ((suspension (TrivialRep G 2)).map (coneIncl j))).1.map_smul
    (map ((suspension (TrivialRep G 2)).map (coneIncl j))).2

theorem coneSuspension_conePoint (j : A ⟶ Y) (s : OnePoint (TrivialRep G 2)) (a : A) (t : I) :
    (map (coneSuspension j)).1 (conePoint ((suspension (TrivialRep G 2)).map j)
      (Smash.mk s a) t) = Smash.mk s (conePoint j a t) := rfl

theorem coneSuspension_comp_coneToLine (j : A ⟶ Y) :
    coneSuspension j ≫ (suspension (TrivialRep G 2)).map (coneToLine j) =
      coneToLine ((suspension (TrivialRep G 2)).map j) ≫ linePlaneExchange A := by
  refine cone_hom_ext _ (fun z t ↦ ?_) fun z ↦ ?_
  · induction z using Smash.mk_induction with
    | h s a => exact (linePlaneExchange_mk A (lineCoord G t) s a).symm
  · refine Eq.trans ?_ (map (linePlaneExchange A)).2.symm
    induction z using Smash.mk_induction with
    | h s y => exact Smash.mk_right s

theorem coneSuspension_comp_coneToCofibre {j : A ⟶ Y} {c : Y ⟶ Q}
    (h : ∀ a, (map c).1 ((map j).1 a) = Q.pt)
    (h' : ∀ z, (map ((suspension (TrivialRep G 2)).map c)).1
      ((map ((suspension (TrivialRep G 2)).map j)).1 z) =
        ((suspension (TrivialRep G 2)).obj Q).pt) :
    coneSuspension j ≫ (suspension (TrivialRep G 2)).map (coneToCofibre j c h) =
      coneToCofibre ((suspension (TrivialRep G 2)).map j) ((suspension (TrivialRep G 2)).map c)
        h' := by
  refine cone_hom_ext _ (fun z t ↦ ?_) fun z ↦ ?_
  · induction z using Smash.mk_induction with
    | h s a => exact Smash.mk_right s
  · induction z using Smash.mk_induction with
    | h s y => rfl

variable [Finite G] {j : A ⟶ Y} {c : Y ⟶ Q} (hA : IsCompactT2 A) (hY : IsCompactT2 Y)
  (hQ : IsCompactT2 Q) (hj : IsClosedEmbedding (map j).1)
  (hc : IsCollapse (map c).1 (range (map j).1) Q.pt)

/-- **The periodicity isomorphisms commute with the connecting homomorphism** of a closed
embedding `A → Y` with quotient `Q`. -/
theorem cofibreBoundary_bottEquiv (z) :
    cofibreBoundary (hA.suspension 2) (hY.suspension 2) (hQ.suspension 2)
        (isClosedEmbedding_suspension 2 hA hY hj) (isCollapse_suspension 2 hY hQ hc)
        (reducedKMap (linePlaneExchange A) (bottEquiv (hA.suspension 1) z)) =
      bottEquiv hQ (cofibreBoundary hA hY hQ hj hc z) := by
  have hcj (a : A) : (map c).1 ((map j).1 a) = Q.pt := hc.map_eq _ ⟨a, rfl⟩
  have hC := hA.cone hY j
  rw [cofibreBoundary_eq_iff, reducedKMap_comp_apply, ← coneSuspension_comp_coneToLine,
    ← reducedKMap_comp_apply, ← bottEquiv_natural hC, ← reducedKMap_cofibreBoundary hA hY hQ hj hc,
    bottEquiv_natural hC hQ, reducedKMap_comp_apply, coneSuspension_comp_coneToCofibre]

end Cone

/-! ### The groups of pairs -/

section Pairs

variable [TopologicalSpace G] [Finite G] (n : ℕ)

/-- **Bott periodicity** `K_G^{-n}(X, A) ≅ K_G^{-n-2}(X, A)`, `n ≥ 0`, for a compact Hausdorff
`G`-space `X` and a closed `G`-subspace `A`: the external product with the Bott class of the
2-sphere. -/
def degreeKBott (P : GTopPair G) [CompactSpace P.carrier] [T2Space P.carrier]
    (hP : IsClosed (P.sub : Set P.carrier)) : degreeK n P ≃ₗ[repRing ℂ G] degreeK (n + 2) P :=
  (bottEquiv (isCompactT2_suspendedPair n P hP)).trans (planeSuspensionK n P.quotSpace).symm

variable {P Q : GTopPair G} [CompactSpace P.carrier] [T2Space P.carrier]
  (hP : IsClosed (P.sub : Set P.carrier)) [CompactSpace Q.carrier] [T2Space Q.carrier]
  (hQ : IsClosed (Q.sub : Set Q.carrier))

theorem planeSuspensionK_degreeKBott (y : degreeK n P) :
    planeSuspensionK n P.quotSpace (degreeKBott n P hP y) =
      bottEquiv (isCompactT2_suspendedPair n P hP) y := LinearEquiv.apply_symm_apply _ _

/-- The periodicity isomorphism is the external product with the Bott class: the pullback of the
image of `y` along `(Sⁿ ∧ X/A) × S² → Sⁿ⁺² ∧ X/A` is `y × b`. -/
theorem pull_degreeKBott (y : degreeK n P) :
    pullContinuousK (sphereQuot (suspendedPair n P)) (continuous_sphereQuot _)
      (planeSuspensionK n P.quotSpace (degreeKBott n P hP y)).1 =
        bottProd G (suspendedPair n P) y.1 := by
  rw [planeSuspensionK_degreeKBott, pull_bottEquiv]

/-- The periodicity isomorphisms are natural for maps of pairs. -/
theorem degreeKBott_natural (f : P ⟶ Q) (y : degreeK n Q) :
    degreeKBott n P hP (degreeKMap n f y) = degreeKMap (n + 2) f (degreeKBott n Q hQ y) := by
  refine (planeSuspensionK n P.quotSpace).injective ?_
  rw [planeSuspensionK_degreeKBott]
  refine Eq.trans ?_ (planeSuspensionK_natural n (quotSpaceMap f) _).symm
  rw [planeSuspensionK_degreeKBott]
  exact bottEquiv_natural _ _ _ y

/-- **The periodicity isomorphisms commute with the connecting homomorphisms**
`K_G^{-n-1}(A) → K_G^{-n}(X, A)` of the long exact sequence. -/
theorem degreeKBoundary_degreeKBott [CompactSpace P.sub]
    (z : degreeK (n + 1) (ofSpace P.sub : GTopPair G)) :
    degreeKBoundary (n + 2) P hP (degreeKBott (n + 1) (ofSpace P.sub) isClosed_empty z) =
      degreeKBott n P hP (degreeKBoundary n P hP z) := by
  let A := (ofSpace P.sub : GTopPair G).quotSpace
  let w := degreeKBott (n + 1) (ofSpace P.sub : GTopPair G) isClosed_empty z
  have hA := isCompactT2_suspendedPair_sub n P hP
  have hX := isCompactT2_suspendedPair_space n P
  have hQ := isCompactT2_suspendedPair n P hP
  have hj := isClosedEmbedding_suspendedPairMap n P hP
  have hc := isCollapse_suspendedPairMap n P hP
  -- the coordinates of the suspensions
  have h1 : reducedKMap ((suspension (TrivialRep G 1)).map (planeSuspension n A))
      (lineSuspensionK (n + 2) A w) = reducedKMap (linePlaneExchange _)
        (bottEquiv (hA.suspension 1) (lineSuspensionK n A z)) := by
    refine (reducedKMap_comp_apply _ (lineSuspension (n + 2) A) w).trans ?_
    rw [lineSuspension_planeSuspension, ← reducedKMap_comp_apply, ← reducedKMap_comp_apply]
    refine congrArg _ ((congrArg _ (planeSuspensionK_degreeKBott (n + 1) _ z)).trans ?_)
    exact (bottEquiv_natural (hA.suspension 1) _ (lineSuspension n A) z).symm
  refine (planeSuspensionK n P.quotSpace).injective ?_
  rw [planeSuspensionK_degreeKBott]
  refine Eq.trans ?_ (cofibreBoundary_bottEquiv hA hX hQ hj hc (lineSuspensionK n A z))
  rw [← h1]
  exact (cofibreBoundary_natural _ _ _ _ _ (isCompactT2_suspendedPair_sub (n + 2) P hP)
    (isCompactT2_suspendedPair_space (n + 2) P) (isCompactT2_suspendedPair (n + 2) P hP)
    (isClosedEmbedding_suspendedPairMap (n + 2) P hP) (isCollapse_suspendedPairMap (n + 2) P hP)
    (planeSuspension n A) (planeSuspension n _) (planeSuspension n P.quotSpace)
    (planeSuspension_naturality n _).symm (planeSuspension_naturality n _).symm _).symm

end Pairs

end TopComb
