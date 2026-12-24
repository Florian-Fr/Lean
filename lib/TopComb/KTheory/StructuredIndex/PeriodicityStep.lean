module

public import TopComb.KTheory.StructuredIndex.HopfCharacterFormula
public import TopComb.KTheory.StructuredIndex.IndexPresentation
public import TopComb.KTheory.StructuredIndex.SymmetricFamilies

/-!
# Periodicity for symmetric families on spheres

Let `V = ℂ²` with the involution `y ↦ -y`. If the differences of the traces at the poles are
divisible by `2ᵐ` for the symmetric families of type `-ε` on the sphere for `E`, then they are
divisible by `4 · 2ᵐ` for the symmetric families of type `ε` on the sphere for `E × V`
(`TopComb.PoleDivisible.periodicity`).

For the proof a family over the sphere for `E × V` is pulled back along the join of the identity
and the equivariant quaternionic Hopf map. The index bundles in degree `n` are given by symmetric
families of type `(-1)ⁿ ε` over the sphere for `E` (`TopComb.SymmetricFamily.indexFamily`), and
their characters are determined by the characters of the given family at the poles.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Filter
open scoped Classical ComplexConjugate

namespace TopComb

open EquivariantThom BurnsideRing Quantization ConjSymmetry

namespace SymmetricFamily

section Index

variable {X : Type*} [TopologicalSpace X] [MulAction TwoGroup X] {ε : ℂ}

/-- The coordinates of the space of a family. -/
def coordCLE (A : SymmetricFamily X ε) :
    A.space ≃L[ℂ] CoordSpace (FDRep.of A.rep).V :=
  LinearEquiv.toContinuousLinearEquiv (E := A.space) (coordEquiv (FGModuleCat.of ℂ A.space))

/-- The conjugate-linear map of a family in coordinates. -/
def coordStruct (A : SymmetricFamily X ε) :
    CoordSpace (FDRep.of A.rep).V →L⋆[ℂ] CoordSpace (FDRep.of A.rep).V :=
  (A.coordCLE : A.space →L[ℂ] _).comp (A.struct.comp (A.coordCLE.symm : _ →L[ℂ] A.space))

theorem coordStruct_coordCLE (A : SymmetricFamily X ε) (v : A.space) :
    A.coordStruct (A.coordCLE v) = A.coordCLE (A.struct v) :=
  congrArg (fun w ↦ A.coordCLE (A.struct w)) (A.coordCLE.symm_apply_apply v)

theorem coordStruct_coordStruct (A : SymmetricFamily X ε) (v) :
    A.coordStruct (A.coordStruct v) = ε • v := by
  obtain ⟨v, rfl⟩ := A.coordCLE.surjective v
  rw [coordStruct_coordCLE, coordStruct_coordCLE, struct_struct, map_smul]

theorem coordAction_coordCLE (A : SymmetricFamily X ε) (v : A.space) :
    coordAction (FDRep.of A.rep) TwoGroup.gen (A.coordCLE v) = A.coordCLE (A.invol v) :=
  (homOp_apply (V := FGModuleCat.of ℂ A.space) (W := FGModuleCat.of ℂ A.space)
    (FGModuleCat.ofHom (A.rep TwoGroup.gen)) v).trans (congrArg A.coordCLE (A.rep_gen v))

theorem coordStruct_coordAction (A : SymmetricFamily X ε)
    (v : CoordSpace (FDRep.of A.rep).V) :
    A.coordStruct (coordAction (FDRep.of A.rep) TwoGroup.gen v) =
      coordAction (FDRep.of A.rep) TwoGroup.gen (A.coordStruct v) := by
  obtain ⟨v, rfl⟩ := A.coordCLE.surjective v
  rw [coordStruct_coordCLE, coordAction_coordCLE, coordAction_coordCLE, coordStruct_coordCLE,
    struct_invol]

variable {P S : Type} [TopologicalSpace P] [MeasureTheory.MeasureSpace P] [TopologicalSpace S]
  [Quantization P S] [CompactProbabilitySpace P] [MulAction TwoGroup P] [MulAction TwoGroup S]
  [Invariant TwoGroup P] [CompactSpace X]
  (A : SymmetricFamily (X × S) ε) (τ : ConjSymmetry P)
  (hτ : ∀ (g : TwoGroup) s, τ.toHomeomorph (g • s) = g • τ.toHomeomorph s)
  (hA : ∀ x s, A.idem (x, proj (τ.toHomeomorph s)) = A.idem (x, proj s))
  (hε : ε = 1 ∨ ε = -1)
  {n : ℕ} {δ : ℝ} (hδ : ∀ x, ‖idemCommutator P A.bundle n x‖ ≤ δ)
  (hs : 100 * idemBound P A.bundle ^ 11 * δ ≤ 1)

omit [CompactProbabilitySpace P] [MulAction TwoGroup P] [Invariant TwoGroup P] [CompactSpace X] in
theorem idemOp_bundle_coordCLE (x : X) (s : P) (v : A.space) :
    idemOp P A.bundle (x, s) (A.coordCLE v) = A.coordCLE (A.idem (x, proj s) v) := by
  have h : idemFun A.bundle (basePt x s) = ofOp (A.idem (basePt x s)) :=
    idemFun_opBundle A.rep A.idem A.continuous_idem A.idem_idem A.idem_smul _
  rw [EquivariantThom.idemOp_apply, h]
  exact homOp_apply (V := FGModuleCat.of ℂ A.space) (W := FGModuleCat.of ℂ A.space)
    (ofOp (A.idem (basePt x s))) v

variable (n) in
theorem polyAction_gen_gen (V : FDRep ℂ TwoGroup) (v : Idx P n → CoordSpace V.V) :
    polyAction P V n TwoGroup.gen (polyAction P V n TwoGroup.gen v) = v := by
  have h := EquivariantThom.polyAction_mul (P := P) V n TwoGroup.gen TwoGroup.gen
  rw [TwoGroup.gen_mul_gen, EquivariantThom.polyAction_one] at h
  exact (DFunLike.congr_fun h v).symm

omit [MulAction TwoGroup P] [Invariant TwoGroup P] in
include hA hε hδ hs in
theorem polyConj_polyIdem_bundle (x : X) (v : Idx P n → CoordSpace (FDRep.of A.rep).V) :
    polyConj τ A.coordStruct n (polyIdem P A.bundle n x v) =
      polyIdem P A.bundle n x (polyConj τ A.coordStruct n v) := by
  have h1 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h2 : conj ε = ε := by rcases hε with rfl | rfl <;> simp
  have h3 (v : CoordSpace (FDRep.of A.rep).V) : A.coordStruct ((ε • A.coordStruct) v) = v := by
    change A.coordStruct (ε • A.coordStruct v) = v
    rw [map_smulₛₗ, h2, coordStruct_coordStruct, smul_smul, h1, one_smul]
  have h4 (v : CoordSpace (FDRep.of A.rep).V) : (ε • A.coordStruct) (A.coordStruct v) = v := by
    change ε • A.coordStruct (A.coordStruct v) = v
    rw [coordStruct_coordStruct, smul_smul, h1, one_smul]
  have h5 (s : P) (v : CoordSpace (FDRep.of A.rep).V) :
      A.coordStruct (EquivariantThom.idemOp P A.bundle (x, s) v) =
        EquivariantThom.idemOp P A.bundle (x, τ.toHomeomorph s) (A.coordStruct v) := by
    obtain ⟨v, rfl⟩ := A.coordCLE.surjective v
    refine (congrArg A.coordStruct (A.idemOp_bundle_coordCLE x s v)).trans ?_
    refine Eq.trans ?_ (congrArg (EquivariantThom.idemOp P A.bundle (x, τ.toHomeomorph s))
      (coordStruct_coordCLE A v).symm)
    refine Eq.trans ?_ (A.idemOp_bundle_coordCLE x _ _).symm
    rw [coordStruct_coordCLE, struct_idem, hA]
  exact polyConj_polyIdem (E := A.bundle) τ hδ hs (J := A.coordStruct) (J' := ε • A.coordStruct)
    h3 h4 x h5 v

include hδ hs in
theorem polyIdem_gen_smul (x : X) (v : Idx P n → CoordSpace (FDRep.of A.rep).V) :
    polyIdem P A.bundle n (TwoGroup.gen • x)
      (EquivariantThom.polyAction P (FDRep.of A.rep) n TwoGroup.gen v) =
        EquivariantThom.polyAction P (FDRep.of A.rep) n TwoGroup.gen (polyIdem P A.bundle n x v) :=
  DFunLike.congr_fun (EquivariantThom.polyIdem_naturality (E := A.bundle) hδ hs TwoGroup.gen x) v

include hδ hs in
omit [MulAction TwoGroup P] [Invariant TwoGroup P] in
theorem polyIdem_polyIdem (x : X) (v : Idx P n → CoordSpace (FDRep.of A.rep).V) :
    polyIdem P A.bundle n x (polyIdem P A.bundle n x v) = polyIdem P A.bundle n x v :=
  DFunLike.congr_fun (EquivariantThom.polyIdem_comp_self (E := A.bundle) hδ hs x) v

omit [CompactSpace X] in
include hτ in
theorem polyConj_gen (v : Idx P n → CoordSpace (FDRep.of A.rep).V) :
    polyConj τ A.coordStruct n (EquivariantThom.polyAction P (FDRep.of A.rep) n TwoGroup.gen v) =
      EquivariantThom.polyAction P (FDRep.of A.rep) n TwoGroup.gen (polyConj τ A.coordStruct n v) :=
  polyConj_polyAction τ (V := FDRep.of A.rep) TwoGroup.gen (hτ _) A.coordStruct_coordAction n v

/-- **The index bundle of a symmetric family** in degree `n` is given by a symmetric family of type
`(-1)ⁿ ε`. -/
def indexFamily : SymmetricFamily X ((-1) ^ n * ε) where
  space := Idx P n → CoordSpace (FDRep.of A.rep).V
  invol := polyAction P (FDRep.of A.rep) n TwoGroup.gen
  struct := polyConj τ A.coordStruct n
  idem := polyIdem P A.bundle n
  invol_invol := polyAction_gen_gen n (FDRep.of A.rep)
  struct_struct := polyConj_polyConj τ A.coordStruct A.coordStruct_coordStruct n
  struct_invol := A.polyConj_gen τ hτ
  continuous_idem := continuous_polyIdem hδ hs
  idem_idem := A.polyIdem_polyIdem hδ hs
  idem_gen_smul := A.polyIdem_gen_smul hδ hs
  struct_idem := A.polyConj_polyIdem_bundle τ hA hε hδ hs

theorem fixedTrace_indexFamily (x : X) (hx : TwoGroup.gen • x = x) :
    (A.indexFamily τ hτ hA hε hδ hs).fixedTrace x =
      fixedCharacter TwoGroup.gen x hx (SplitK0.of (polyBundle hδ hs)) :=
  (fixedCharacter_polyBundle hδ hs TwoGroup.gen x hx).symm

end Index

end SymmetricFamily

/-! ### The join with the Hopf map -/

open HopfSpace PoleSphere UnitSphere

section Join

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The join of the identity of the sphere for `E` and the Hopf map. -/
def hopfJoinFun (z : PoleSphere E × ProjSpace HopfSpace) : PoleSphere (E × SignSpace) :=
  joinMap z.1 (hopfMap z.2)

omit [FiniteDimensional ℝ E] in
theorem continuous_hopfJoinFun : Continuous (hopfJoinFun E) :=
  have h : Continuous fun z : PoleSphere E × ProjSpace HopfSpace ↦ (z.1, hopfMap z.2) :=
    continuous_fst.prodMk (continuous_hopfMap.comp continuous_snd)
  (continuous_joinMap (E := E) (V := SignSpace)).comp h

omit [FiniteDimensional ℝ E] in
theorem hopfJoinFun_smul (g : TwoGroup) (z : PoleSphere E × ProjSpace HopfSpace) :
    hopfJoinFun E (g • z) = g • hopfJoinFun E z :=
  (congrArg (joinMap (g • z.1)) (map_smul hopfMap g z.2)).trans
    (smul_joinMap g.sign z.1 (hopfMap z.2))

/-- The join of the identity of the sphere for `E` and the Hopf map as an equivariant map. -/
def hopfJoin : PoleSphere E × ProjSpace HopfSpace →[TwoGroup] PoleSphere (E × SignSpace) where
  toFun := hopfJoinFun E
  map_smul' := hopfJoinFun_smul E

omit [FiniteDimensional ℝ E] in
theorem continuous_hopfJoin : Continuous (hopfJoin E) := continuous_hopfJoinFun E

/-- The inclusion of the sphere for `ℂ²`. -/
def inclSign : PoleSphere SignSpace →[TwoGroup] PoleSphere (E × SignSpace) where
  toFun := inclRight E
  map_smul' g q := smul_inclRight g.sign q

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem continuous_inclSign : Continuous (inclSign E) := continuous_inclRight

/-- The inclusion of a point which is fixed by the involution. -/
def fixedIncl {X : Type*} [MulAction TwoGroup X] (x : X) (hx : TwoGroup.gen • x = x) :
    PUnit.{1} →[TwoGroup] X :=
  ⟨fun _ ↦ x, fun g _ ↦ by
    rcases g.eq_one_or with rfl | rfl
    · exact (one_smul _ x).symm
    · exact hx.symm⟩

variable {E}

/-- The character of the index of a class on the sphere for `E × ℂ²` at a pole of the sphere for
`E`. -/
theorem character_indexK_hopfJoin (ξ : ContinuousK TwoGroup (PoleSphere (E × SignSpace)))
    (x : PoleSphere E) (hx : TwoGroup.gen • x = x)
    (f : ProjSpace HopfSpace →[TwoGroup] PoleSphere (E × SignSpace)) (hf : Continuous f)
    (h : ∀ y, hopfJoin E (x, y) = f y) :
    (EquivariantThom.indexK (UnitSphere HopfSpace)
      (pullContinuousK (hopfJoin E) (continuous_hopfJoin E) ξ)).map
        (fixedCharacter TwoGroup.gen x hx) = lineCharacter (pullContinuousK f hf ξ) := by
  let i := fixedIncl x hx
  have hi : Continuous i := continuous_const
  have h1 : pullContinuousK (baseSnd TwoGroup PUnit.{1} (ProjSpace HopfSpace)) continuous_baseSnd
      (pullContinuousK f hf ξ) =
        pullContinuousK (EquivariantThom.prodMap (ProjSpace HopfSpace) i)
          (continuous_prodMap i hi) (pullContinuousK (hopfJoin E) (continuous_hopfJoin E) ξ) := by
    rw [← pullContinuousK_comp, ← pullContinuousK_comp]
    congr 2
    exact MulActionHom.ext fun z ↦ (h z.2).symm
  rw [lineCharacter_apply, h1, EquivariantThom.indexK_pull]
  generalize EquivariantThom.indexK (UnitSphere HopfSpace) (pullContinuousK (hopfJoin E) _ ξ) = a
  induction a using Germ.inductionOn with | _ a
  refine congrArg (Germ.ofFun (l := (atTop : Filter ℕ))) (funext fun n ↦ ?_)
  exact (fixedCharacter_pull TwoGroup.gen PUnit.unit gen_smul_unit i hi (a n)).symm

/-- The difference of the characters of the index at the poles is given by the character of the
index for the Hopf map. -/
theorem character_indexK_hopfJoin_sub (ξ : ContinuousK TwoGroup (PoleSphere (E × SignSpace))) :
    (EquivariantThom.indexK (UnitSphere HopfSpace)
        (pullContinuousK (hopfJoin E) (continuous_hopfJoin E) ξ)).map
          (fixedCharacter TwoGroup.gen (minusPole E) (twoGroup_smul_minusPole _)) -
      (EquivariantThom.indexK (UnitSphere HopfSpace)
        (pullContinuousK (hopfJoin E) (continuous_hopfJoin E) ξ)).map
          (fixedCharacter TwoGroup.gen (plusPole E) (twoGroup_smul_plusPole _)) =
      hopfCharacter (pullContinuousK (inclSign E) (continuous_inclSign E) ξ) := by
  rw [hopfCharacter_eq, ← pullContinuousK_comp, ← pullContinuousK_comp]
  congr 1
  · exact character_indexK_hopfJoin ξ _ _ _ _ fun y ↦ joinMap_minusPole _
  · exact character_indexK_hopfJoin ξ _ _ _ _ fun y ↦
      (joinMap_plusPole _).trans (inclRight_plusPole (E := E) (V := SignSpace)).symm

/-- **Periodicity.** If the differences of the traces at the poles are divisible by `2ᵐ` for the
symmetric families of type `-ε` on the sphere for `E`, then they are divisible by `4 · 2ᵐ` for the
symmetric families of type `ε` on the sphere for `E × ℂ²`. -/
theorem PoleDivisible.periodicity {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {m : ℕ}
    (h : PoleDivisible E (-ε) (2 ^ m)) : PoleDivisible (E × SignSpace) ε (4 * 2 ^ m) := fun A ↦ by
  let B := A.pull (hopfJoin E) (continuous_hopfJoin E)
  let ξ : ContinuousK TwoGroup (PoleSphere (E × SignSpace)) := SplitK0.of A.bundle
  obtain ⟨F, hF, hF'⟩ := exists_isIndex_polyBundle (UnitSphere HopfSpace) B.bundle
  have hB (x : PoleSphere E) (s : UnitSphere HopfSpace) :
      B.idem (x, proj (symmetry.toHomeomorph s)) = B.idem (x, proj s) :=
    congrArg (fun q ↦ A.idem (joinMap x q)) (hopfMap_quat s)
  let β : ContinuousK TwoGroup (PoleSphere E × ProjSpace HopfSpace) := SplitK0.of B.bundle
  have h1 : pullContinuousK (hopfJoin E) (continuous_hopfJoin E) ξ = β :=
    pull_opBundle A.rep A.idem _ _ _ _ _
  have h2 := character_indexK_hopfJoin_sub ξ
  rw [h1, indexK_of hF] at h2
  let a (n : ℕ) : ℂ :=
    fixedCharacter TwoGroup.gen (minusPole E) (twoGroup_smul_minusPole _) (SplitK0.of (F n)) -
      fixedCharacter TwoGroup.gen (plusPole E) (twoGroup_smul_plusPole _) (SplitK0.of (F n))
  have h3 := neg_four_mul_hopfCharacter _ a h2.symm
  have h4 : poleDifference (pullContinuousK (inclSign E) (continuous_inclSign E) ξ) =
      A.poleTrace := by
    rw [poleDifference, fixedCharacter_pull, fixedCharacter_pull]
    exact congrArg₂ (· - ·) (A.fixedCharacter_bundle _ _) (A.fixedCharacter_bundle _ _)
  rw [h4] at h3
  obtain ⟨d, hd⟩ := A.exists_poleTrace_eq
  obtain ⟨n, ⟨hn, δ, hδ, hs, hFn⟩, hodd⟩ :=
    ((h3.and hF').and_frequently Nat.frequently_odd).exists
  have h5 : (-1 : ℂ) ^ n * ε = -ε := by rw [hodd.neg_one_pow, neg_one_mul]
  obtain ⟨z, hz⟩ := (h5.symm ▸ h : PoleDivisible E ((-1) ^ n * ε) (2 ^ m))
    (B.indexFamily symmetry symmetry_smul hB hε hδ hs)
  have h6 : a n = ((2 ^ m : ℕ) : ℂ) * z := by
    rw [← hz, SymmetricFamily.poleTrace, B.fixedTrace_indexFamily symmetry symmetry_smul hB hε hδ hs
      _ (twoGroup_smul_minusPole _), B.fixedTrace_indexFamily symmetry symmetry_smul hB hε hδ hs
      _ (twoGroup_smul_plusPole _), ← hFn]
  have h7 : -4 * (2 ^ m * z) = d * (n + 2) := by
    have h8 := hn hodd
    rw [h6, hd] at h8
    exact_mod_cast h8
  have h9 : (4 * 2 ^ m : ℤ) ∣ d := by
    have h10 : IsCoprime (4 * 2 ^ m : ℤ) (n + 2) := by
      have h11 : IsCoprime (2 : ℤ) (n + 2) := by
        obtain ⟨k, rfl⟩ := hodd
        exact ⟨-(k + 1), 1, by push_cast; ring⟩
      rw [show (4 * 2 ^ m : ℤ) = 2 ^ (m + 2) by ring]
      exact h11.pow_left
    refine h10.dvd_of_dvd_mul_right (Dvd.intro (-z) ?_)
    rw [← h7]
    ring
  obtain ⟨w, hw⟩ := h9
  refine ⟨w, ?_⟩
  rw [hd, hw]
  push_cast
  rfl

end Join

end TopComb
