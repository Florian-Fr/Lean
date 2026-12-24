module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.RealGradings
public import TopComb.EquivariantHomotopy.StableCohomotopy.CohomotopyTheory
public import TopComb.EquivariantHomotopy.StableComplexes.FixedPointsAdd
public import TopComb.EquivariantHomotopy.StableComplexes.ComponentDegree
public import TopComb.EquivariantHomotopy.StableComplexes.Vanishing
public import TopComb.EquivariantHomotopy.Suspension.SuspensionClasses
public import TopComb.KTheory.EquivariantMapDegrees.IntegerGradings

/-!
# Stable cohomotopy and gradings over `ℤ`

Let `G` be a finite group. Stable equivariant cohomotopy `ω_Gᵃ(X)`, `a ∈ R(G) × ℤ`, has the same
groups as a theory graded over `ℤ`, along the augmentation `(V, n) ↦ dim_ℝ V + n`, if and only if
`G` is trivial (`TopComb.exists_integerGrading_stableCohomotopy_iff`).

If `G` is not trivial, then there is a complex representation `V ≠ 0` without fixed vectors `v ≠ 0`.
The degrees `(V, 0)` and `(0, 2|V|)`, `|V| = dim_ℂ V`, have the same image in `ℤ`, but

* the group `ω_G^{(V, 0)}(S⁰) = {S⁰, S^V}_G` contains the class of the inclusion `S⁰ → S^V`, which
  is not zero, since on the fixed points of `G` it is the identity of `S⁰`
  (`TopComb.StableClasses.classOfMap_ne_zero`);
* the group `ω_G^{(0, 2|V|)}(S⁰) = {S⁰, S^{2|V|}}_G` is zero
  (`TopComb.StableClasses.eq_zero_of_trivialRep`).

Hence these two groups are not isomorphic. Compare T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, II §6, p. 145.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Module OnePoint

universe u

namespace TopComb

/-! ### Representations without fixed vectors -/

/-- A finite group which is not trivial has a complex representation `V ≠ 0` without fixed vectors
`v ≠ 0`: the functions on `G` with the sum `0`. -/
theorem exists_rep_without_fixed (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    ∃ V : ComplexRep G, 0 < finrank ℂ V ∧ ∀ v : V, (∀ g : G, g • v = v) → v = 0 := by
  classical
  have := Fintype.ofFinite G
  let W : Submodule ℂ (G → ℂ) := LinearMap.ker (∑ g, LinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) g)
  have hW : ∀ f : G → ℂ, f ∈ W ↔ ∑ g, f g = 0 := fun f ↦ by
    rw [LinearMap.mem_ker, LinearMap.sum_apply]
    rfl
  let _ : DistribMulAction G W :=
    { smul := fun g f ↦ ⟨fun x ↦ f.1 (g⁻¹ * x), (hW _).2
        ((Equiv.sum_comp (Equiv.mulLeft g⁻¹) f.1).trans ((hW _).1 f.2))⟩
      one_smul := fun f ↦ Subtype.ext (funext fun x ↦ by
        change f.1 (1⁻¹ * x) = f.1 x
        rw [inv_one, one_mul])
      mul_smul := fun g h f ↦ Subtype.ext (funext fun x ↦ by
        change f.1 ((g * h)⁻¹ * x) = f.1 (h⁻¹ * (g⁻¹ * x))
        rw [mul_inv_rev, mul_assoc])
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ rfl }
  have : SMulCommClass G ℂ W := ⟨fun _ _ _ ↦ rfl⟩
  obtain ⟨M, e, he⟩ := exists_complexModule G W
  refine ⟨⟨M.Space⟩, ?_, fun v hv ↦ ?_⟩
  · obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have h1 : (Pi.single g 1 - Pi.single 1 1 : G → ℂ) ∈ W := (hW _).2 (by simp)
    have h2 : (⟨_, h1⟩ : W) ≠ 0 := fun h ↦ by
      have h3 := congrFun (congrArg Subtype.val h) g
      change (Pi.single g 1 : G → ℂ) g - (Pi.single 1 1 : G → ℂ) g = 0 at h3
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hg, sub_zero] at h3
      exact one_ne_zero h3
    have h3 : Nontrivial M.Space :=
      ⟨e ⟨_, h1⟩, 0, fun h ↦ h2 (e.injective (h.trans e.map_zero.symm))⟩
    exact finrank_pos
  · obtain ⟨f, rfl⟩ := e.surjective v
    have h1 : ∀ g : G, g • f = f := fun g ↦ e.injective ((he g f).trans (hv g))
    have h2 : ∀ x, f.1 x = f.1 1 := fun x ↦ by
      have h3 := congrFun (congrArg Subtype.val (h1 x)) x
      change f.1 (x⁻¹ * x) = f.1 x at h3
      rw [← h3, inv_mul_cancel]
    have h3 := (hW _).1 f.2
    simp only [h2, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at h3
    have h4 : f.1 1 = 0 := h3.resolve_left (Finset.card_pos.2 Finset.univ_nonempty).ne'
    have h5 : f = 0 := Subtype.ext (funext fun x ↦ (h2 x).trans h4)
    rw [h5]
    exact e.map_zero

/-! ### The inclusion `S⁰ → S^V` -/

namespace StableClasses

section Fixed

variable {G : Type*} [Group G] {T Y : Type*} [TopologicalSpace T] [MulAction G T] {t₀ : T}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} {ht₀ : ∀ g : G, g • t₀ = t₀}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- **A pointed `G`-map `f : T → Y` whose restriction to the fixed points of `G` is the identity of
`S⁰`** has a stable class different from zero. -/
theorem classOfMap_ne_zero
    (j : FixedModel (1 : G →* OneGroup) (Sum.inr () : ZeroSphere.{0}) t₀)
    (i : FixedModel (1 : G →* OneGroup) (Sum.inr () : ZeroSphere.{0}) y₀)
    (f : PointedEquivariantMap G T Y t₀ y₀) (h : ∀ t, i.toMap t = f.1 (j.toMap t)) :
    classOfMap ht₀ hy₀ f ≠ 0 := by
  have hs : Function.Surjective (1 : G →* OneGroup) := fun _ ↦ ⟨1, Subsingleton.elim _ _⟩
  let Φ := fixedPointsHom (ZeroSphere.fix.{0} OneGroup) (ZeroSphere.fix.{0} OneGroup)
    (ht₀ := ht₀) (hy₀ := hy₀) hs j i
  have h1 : Φ (classOfMap ht₀ hy₀ f) = classOfMap _ _ (.id OneGroup _) :=
    fixedPoints_classOfMap hs j i f _ h
  intro h2
  rw [h2, map_zero] at h1
  have h3 := (congrArg unitDegree h1).symm.trans (map_zero unitDegree)
  rw [unitDegree_id] at h3
  exact one_ne_zero h3

variable (G) in
/-- The fixed points of `S^E ∧ S⁰` for a representation `E` without fixed vectors `v ≠ 0`. -/
def smashZeroModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DistribMulAction G E] (hE : ∀ v : E, (∀ g : G, g • v = v) → v = 0) :
    FixedModel (1 : G →* OneGroup) (Sum.inr () : ZeroSphere.{0})
      (Smash.base : RepSuspension G E (ZeroSphere.fix.{u} G)) where
  toMap := ⟨Sum.elim (fun _ ↦ smashZeroSphere.{u} G E (0 : E)) fun _ ↦ Smash.base,
    continuous_const.sumElim continuous_const⟩
  map_base := rfl
  isClosedEmbedding := by
    have : T2Space (RepSuspension G E (ZeroSphere.fix.{u} G)) := Smash.t2Space _ _
    refine Continuous.isClosedEmbedding (continuous_const.sumElim continuous_const) ?_
    have h0 : smashZeroSphere.{u} G E ∞ = Smash.base := Smash.mk_left _
    have h1 : smashZeroSphere.{u} G E (0 : E) ≠ Smash.base := fun h ↦
      OnePoint.coe_ne_infty (0 : E) ((smashZeroSphere.{u} G E).injective (h.trans h0.symm))
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
    exacts [rfl, (h1 h).elim, (h1 h.symm).elim, rfl]
  map_smul k y := by
    rcases y with ⟨⟩ | ⟨⟩
    · change _ = Smash.mk (k • ((0 : E) : OnePoint E)) (Sum.inl PUnit.unit)
      rw [show k • ((0 : E) : OnePoint E) = ((k • (0 : E) : E) : OnePoint E) from rfl, smul_zero]
      rfl
    · exact (Smash.smul_base k).symm
  exists_eq y hy := by
    obtain ⟨v, rfl⟩ := (smashZeroSphere.{u} G E).surjective y
    have h1 : ∀ k : G, k • v = v := fun k ↦ (smashZeroSphere.{u} G E).injective (hy k rfl)
    induction v using OnePoint.rec with
    | infty => exact ⟨Sum.inr (), (Smash.mk_left _).symm⟩
    | coe v => exact ⟨Sum.inl PUnit.unit, by rw [hE v fun g ↦ OnePoint.coe_injective (h1 g)]; rfl⟩
  isClosed_base := by
    have : T2Space (RepSuspension G E (ZeroSphere.fix.{u} G)) := Smash.t2Space _ _
    exact isClosed_singleton

end Fixed

/-! ### Stable maps `S⁰ → S^n` -/

section Vanishing

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- **The group** `ω₀ᴳ(S⁰; S^n)` **is zero** for `n ≥ 2` and the trivial action on `S^n`. -/
theorem eq_zero_of_trivialRep (n : ℕ) (hn : 2 ≤ n) (z : StableClasses (ZeroSphere.fix.{u} G)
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
  let α : PointedEquivariantMap G ZeroSphere.{0} ZeroSphere.{u} (Sum.inr ()) (Sum.inr ()) :=
    ⟨⟨⟨Sum.map (fun _ ↦ PUnit.unit) id, continuous_const.sumMap continuous_id⟩, fun g x ↦ by
      rcases x with x | x <;> rfl⟩, rfl⟩
  let α' : PointedEquivariantMap G ZeroSphere.{u} ZeroSphere.{0} (Sum.inr ()) (Sum.inr ()) :=
    ⟨⟨⟨Sum.map (fun _ ↦ PUnit.unit) id, continuous_const.sumMap continuous_id⟩, fun g x ↦ by
      rcases x with x | x <;> rfl⟩, rfl⟩
  have h1 : ∀ w : StableClasses (ZeroSphere.fix.{0} G) (onePoint_smul_infty (G := G) (X := E)),
      w = 0 := by
    have hfix : MulAction.fixedPoints G (OnePoint E) = Set.univ := Set.eq_univ_of_forall
      fun v g ↦ by cases v <;> rfl
    have : SMulCommClass G ℝ E := ⟨fun _ _ _ ↦ rfl⟩
    have : ContinuousConstSMul G E := ⟨fun _ ↦ continuous_id⟩
    have : ContinuousSMul G (OnePoint E) := continuousSMul_of_discreteTopology G _
    obtain ⟨K, -⟩ := RepSphere.exists_pointedGCWComplex_onePoint G E
    refine eq_zero_of_pathConnected _
      (K.hasHomotopyExtensionProperty_fixedPoints onePoint_smul_infty) fun H ↦ ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
    have h2 : PathConnectedSpace (OnePoint E) := by
      have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1) :=
        isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
          (Module.one_lt_rank_of_one_lt_finrank (by
            rw [finrank_euclideanSpace_fin]; omega)) _ zero_le_one)
      exact (onePointSphereHomeomorph (W := E) (hE.trans hm)).symm.surjective.pathConnectedSpace
        (onePointSphereHomeomorph (W := E) (hE.trans hm)).symm.continuous
    refine isPathConnected_iff_pathConnectedSpace.1 ?_
    have h3 : MulAction.fixedPoints H (OnePoint E) = Set.univ := Set.eq_univ_of_forall
      fun v g ↦ by cases v <;> rfl
    rw [h3]
    exact isPathConnected_univ
  let w : StableClasses (ZeroSphere.fix.{0} G) (onePoint_smul_infty (G := G) (X := E)) :=
    StableClasses.map α β z
  have h2 : (StableClasses.map α' β' w : StableClasses (ZeroSphere.fix.{u} G)
      (trivialBase n (ZeroSphere.fix.{u} G))) = z := by
    refine (map_map _ _ _ _ _).trans ?_
    have h3 : α.comp α' = .id G _ := Subtype.ext (EquivariantMap.ext fun x ↦ by
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl)
    have h4 : β'.comp β = .id G _ := Subtype.ext (EquivariantMap.ext e.apply_symm_apply)
    rw [h3, h4, map_id]
  rw [← h2, h1 w]
  exact map_zero (mapHom α' β')

end Vanishing

end StableClasses

/-! ### The theory -/

section Theory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)}

/-- **The group** `ω_G^{(0, n)}(S⁰)` **is zero** for `n ≥ 2`. -/
theorem stableCohomotopy_eq_zero (hS : C (pointedZeroSphere G)) (n : ℕ) (hn : 2 ≤ n)
    (z : ((stableCohomotopy C).h (0, (n : ℤ))).obj (.op ⟨_, hS⟩)) : z = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hn)
  let θ := stableCohomotopyTheoryIntEquiv (C := C) (pointedZeroSphere G) ((k + 1 : ℕ) : ℤ) ⟨_, hS⟩
  obtain ⟨w, hw⟩ := θ.surjective z
  have hw0 : w = 0 := StableClasses.eq_zero_of_trivialRep (k + 1) hn w
  rw [← hw, hw0]
  exact map_zero θ

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- **The class of the inclusion** `S⁰ → S^V`: the group `ω_G^{(V, 0)}(S⁰)` is not zero for a
representation `V` without fixed vectors `v ≠ 0`. -/
theorem nontrivial_stableCohomotopy (hS : C (pointedZeroSphere G)) (V : ComplexRep G)
    (hV : ∀ v : V, (∀ g : G, g • v = v) → v = 0) :
    Nontrivial (((stableCohomotopy C).h (V.repClass, 0)).obj (.op ⟨_, hS⟩)) := by
  let P : DegreePair G := (⟨.zero G, 0⟩, ⟨V, 0⟩)
  have hP : P.degree = -(V.repClass, 0) := by
    have h0 : (ComplexRep.zero G).repClass = 0 := map_zero ComplexRepClass.toRepRing
    change ((ComplexRep.zero G).repClass, ((0 : ℕ) : ℤ)) - (V.repClass, ((0 : ℕ) : ℤ)) = _
    rw [h0]
    exact zero_sub _
  let θ := stableCohomotopyTheoryEquiv (C := C) (pointedZeroSphere G) P hP ⟨_, hS⟩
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
  have h3 := StableClasses.classOfMap_ne_zero (ht₀ := fun g ↦ Smash.smul_base g)
    (hy₀ := fun g ↦ Smash.smul_base g) (StableClasses.smashZeroModel.{u} G h1)
    (StableClasses.smashZeroModel.{u} G h2)
    (smashLeft onePoint_smul_infty onePoint_smul_infty (ZeroSphere.fix.{u} G) f) fun t ↦ by
      rcases t with ⟨⟩ | ⟨⟩
      · rfl
      · exact (smashLeft onePoint_smul_infty onePoint_smul_infty (ZeroSphere.fix.{u} G) f).2.symm
  exact ⟨θ.symm (StableClasses.classOfMap _ _ (smashLeft onePoint_smul_infty onePoint_smul_infty
    (ZeroSphere.fix.{u} G) f)), 0, fun h ↦ h3 ((θ.symm_apply_eq.1 h).trans (map_zero θ))⟩

/-- **Two degrees with the same dimension and different groups**: for a finite group `G ≠ 1` there
are degrees `a` and `b` in `R(G) × ℤ` with the same image in `ℤ` such that the stable cohomotopy
groups `ω_Gᵃ(S⁰)` and `ω_Gᵇ(S⁰)` are not isomorphic. -/
theorem exists_stableCohomotopy_not_iso [Nontrivial G] (hS : C (pointedZeroSphere G)) :
    ∃ a b : repRing ℂ G × ℤ, gradingToInt G a = gradingToInt G b ∧
      IsEmpty (((stableCohomotopy C).h a).obj (.op ⟨_, hS⟩) ≃+
        ((stableCohomotopy C).h b).obj (.op ⟨_, hS⟩)) := by
  obtain ⟨V, hV0, hV⟩ := exists_rep_without_fixed G
  refine ⟨(V.repClass, 0), (0, ((2 * finrank ℂ V : ℕ) : ℤ)), ?_, ⟨fun e ↦ ?_⟩⟩
  · rw [gradingToInt_repClass, gradingToInt_int, Nat.cast_mul, Nat.cast_ofNat]
  · have := nontrivial_stableCohomotopy hS V hV
    obtain ⟨x, hx⟩ := exists_ne
      (0 : ((stableCohomotopy C).h (V.repClass, 0)).obj (.op ⟨_, hS⟩))
    refine hx (e.injective ?_)
    rw [stableCohomotopy_eq_zero hS _ (by omega) (e x), map_zero]

/-- For the trivial group the kernel of `R(G) × ℤ → ℤ` is the kernel of `R(G) × ℤ → RO(G)`. -/
theorem ker_gradingToInt_of_subsingleton (G : Type u) [Group G] [Finite G] [Subsingleton G] :
    (gradingToInt G).ker = (gradingToReal G).ker := by
  have key : ∀ x : repRing ℝ G, repRingCharacter ℝ G x 1 = realDimension G x := fun x ↦ by
    obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
    have h : ∀ V : FDRep ℝ G, repRingCharacter ℝ G (SplitK0.of V) 1 =
        realDimension G (SplitK0.of V) := fun V ↦ by
      rw [repRingCharacter_of, FDRep.char_one]
      have h1 : realDimension G (SplitK0.of V) = finrank ℝ V := SplitK0.lift_of _ _
      rw [h1, Int.cast_natCast]
    rw [map_sub, map_sub, Pi.sub_apply, h, h, Int.cast_sub]
  ext a
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← realDimension_gradingToReal]
  refine ⟨fun h ↦ repRingCharacter_injective (funext fun g ↦ ?_), fun h ↦ by rw [h, map_zero]⟩
  rw [Subsingleton.elim g 1, key, h, map_zero, Int.cast_zero, Pi.zero_apply]

/-- **Stable cohomotopy and gradings over `ℤ`**: for a class `C` of pointed `G`-spaces with transfer
maps which contains `S⁰` there is a theory graded over `ℤ` with the same groups as `ω_G^*`, along
`(V, n) ↦ dim_ℝ V + n`, if and only if `G` is trivial. -/
theorem exists_integerGrading_stableCohomotopy_iff [C.IsClosedUnderIsomorphisms]
    (hC : IsTransferStable C) (hS : C (pointedZeroSphere G)) :
    (∃ T' : StableCohomologyTheory.{u, u, u} C ℤ,
      Nonempty ((stableCohomotopy C).Comparison T' (gradingToInt G))) ↔ Subsingleton G := by
  constructor
  · rintro ⟨T', ⟨Φ⟩⟩
    by_contra h
    have := not_subsingleton_iff_nontrivial.1 h
    obtain ⟨a, b, hab, ⟨he⟩⟩ := exists_stableCohomotopy_not_iso (C := C) hS
    let i := Φ.θ a ≪≫ eqToIso (congrArg T'.h hab) ≪≫ (Φ.θ b).symm
    exact he (i.app (.op ⟨_, hS⟩)).addCommGroupIsoToAddEquiv
  · intro h
    have hT : (stableCohomotopy C).degreeHom = .id _ := AddMonoidHom.coprod_inl_inr
    rw [StableCohomologyTheory.exists_comparison_iff, ker_gradingToInt_of_subsingleton]
    exact ⟨(stableCohomotopy C).realTransitions hC hT⟩

end Theory

end TopComb
