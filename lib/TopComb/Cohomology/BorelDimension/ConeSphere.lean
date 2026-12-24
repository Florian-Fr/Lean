module

public import TopComb.Cohomology.BorelDimension.BorelThom
public import TopComb.Cohomology.BorelEulerReduced
public import TopComb.EquivariantHomotopy.LocalizationFamilies.ConePair

/-!
# Cohomology spheres and the cone pair

For a space `X` let `CX` be the join of `X` with a point. A space `X` has the mod `p` cohomology of
an `n`-sphere if and only if `H^*(CX, X; 𝔽_p)` is one-dimensional in degree `n + 1` and zero in the
other degrees; for `X = ∅` the pair is a point and the degree is `0`, in agreement with the
convention that the empty set is a sphere of dimension `-1`. The Thom class of the pair `(CX, X)`
over the Borel construction therefore treats the empty set and the nonempty spheres at once.

* `TopComb.BorelDimension.Cone`, `coneBase`: the pair `(CX, X)`, with its action;
* `TopComb.BorelDimension.reducedEquiv`: `H^j(X) / constants ≃ H^{j+1}(CX, X)`;
* `TopComb.BorelDimension.exists_isGenerator_of_isSphere`,
  `TopComb.BorelDimension.exists_isGenerator_of_isEmpty`: the generator.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set TopCat Topology TauCeti AlgebraicTopology
open scoped unitInterval

namespace TopComb.BorelDimension

/-! ### The cone pair -/

section Pair

variable (G : Type) [Group G] (X : Type) [TopologicalSpace X] [MulAction G X]

/-- The cone on `X`, the join of `X` with a point. -/
abbrev Cone (X : Type) : Type := MilnorJoinPair X PUnit.{1}

/-- The base `X` of the cone on `X`, an invariant subset. -/
abbrev coneBase : SubMulAction G (Cone X) := joinLeft G X PUnit.{1}

/-- The pair `(CX, X)`. -/
abbrev conePairTop : TopPair := TopPair.ofSubset (X := of (Cone X)) (coneBase G X : Set (Cone X))

instance [ContinuousConstSMul G X] : ContinuousConstSMul G (Cone X) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : ContinuousSMul G X := ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩
  infer_instance

/-- The cone contracts through equivariant maps to its apex, which is a stationary point. -/
theorem exists_cone_contraction [ContinuousConstSMul G X] :
    ∃ a : Cone X, a ∈ MulAction.fixedPoints G (Cone X) ∧
      ∃ K : C(I × Cone X, Cone X), (∀ z, K (0, z) = a) ∧ (∀ z, K (1, z) = z) ∧
        ∀ t (g : G) z, K (t, g • z) = g • K (t, z) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : ContinuousSMul G X := ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩
  exact ⟨conePair.apex X, fun g ↦ conePair.smul_apex X g, conePair.exists_contraction⟩

/-- The apex of the cone. -/
def coneApex [ContinuousConstSMul G X] : Cone X := (exists_cone_contraction G X).choose

theorem coneApex_mem [ContinuousConstSMul G X] :
    coneApex G X ∈ MulAction.fixedPoints G (Cone X) :=
  (exists_cone_contraction G X).choose_spec.1

/-- The constant map to the apex is homotopic to the identity through equivariant maps. -/
theorem equivariantHomotopic_coneApex [ContinuousConstSMul G X] : EquivariantHomotopic
    (EquivariantMap.constOfFixed G (Cone X) (coneApex G X) (coneApex_mem G X))
      (EquivariantMap.id G (Cone X)) := by
  obtain ⟨K, h0, h1, hG⟩ := (exists_cone_contraction G X).choose_spec.2
  exact ⟨⟨⟨K, h0, h1⟩, hG⟩⟩

instance : ContractibleSpace (Cone X) := by
  let _ : MulAction PUnit.{1} X :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have : ContinuousConstSMul PUnit.{1} X := ⟨fun _ ↦ continuous_id⟩
  obtain ⟨a, -, K, h0, h1, -⟩ := exists_cone_contraction PUnit.{1} X
  exact (contractible_iff_id_nullhomotopic _).2 ⟨a, ContinuousMap.Homotopic.symm ⟨⟨K, h0, h1⟩⟩⟩

/-- The base of the cone is `X`. -/
def coneBaseIso : (conePairTop G X).snd ≅ TopCat.of X where
  hom := ofHom (joinLeftFst G X PUnit).toContinuousMap
  inv := ofHom (joinLeftIncl G X PUnit).toContinuousMap
  hom_inv_id := TopCat.ext fun z ↦ Subtype.ext (MilnorJoinPair.ext' (show (0 : ℝ) = _ from
    z.2.symm) (fun _ _ ↦ rfl) fun h ↦ absurd h (lt_irrefl _))
  inv_hom_id := TopCat.ext fun _ ↦ rfl

end Pair

/-! ### Ordinary cohomology -/

section Ordinary

variable (G : Type) [Group G] (X : Type) [TopologicalSpace X] [MulAction G X] {k : Type} [Field k]

local notation "kk" => ModuleCat.of k k

theorem bijective_of_iso {Y Z : TopCat.{0}} (e : Y ≅ Z) (j : ℕ) : Function.Bijective
    (TopCat.singularCohomologyMap (R := kk) (k := k) (M := kk) e.hom j) := by
  refine Function.bijective_iff_has_inverse.2 ⟨TopCat.singularCohomologyMap e.inv j,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, e.inv_hom_id,
      TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply]
  · rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, e.hom_inv_id,
      TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply]

/-- The degree zero cohomology of a contractible space consists of the multiples of the unit. -/
theorem exists_smul_one {Y : TopCat.{0}} [ContractibleSpace Y]
    (u : Y.singularCohomology kk k kk 0) :
    ∃ c : k, c • Y.singularCohomologyZeroOne (k := k) = u := by
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  refine ⟨singularCohomologyZeroEval y u, singularCohomologyZero_ext fun x ↦ ?_⟩
  rw [map_smul, singularCohomologyZeroEval_singularCohomologyZeroOne, smul_eq_mul, mul_one]
  exact singularCohomologyZeroEval_eq_of_joined (PathConnectedSpace.joined y x) u

theorem singularCohomologyMap_smul_one {Y Z : TopCat.{0}} (f : Y ⟶ Z) (c : k) :
    TopCat.singularCohomologyMap f 0 (c • Z.singularCohomologyZeroOne (k := k)) =
      c • Y.singularCohomologyZeroOne (k := k) := by
  rw [map_smul]
  exact congrArg (c • ·) (singularCohomologyMap_singularCohomologyZeroOne f)

theorem eq_zero_of_smul_one {Y : TopCat.{0}} (y : Y) {c : k}
    (h : c • Y.singularCohomologyZeroOne (k := k) = 0) : c = 0 := by
  have h' := congrArg (singularCohomologyZeroEval y) h
  rwa [map_smul, singularCohomologyZeroEval_singularCohomologyZeroOne, smul_eq_mul, mul_one,
    map_zero] at h'

theorem subsingleton_cone (j : ℕ) (hj : j ≠ 0) :
    Subsingleton ((of (Cone X)).singularCohomology kk k kk j) :=
  ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace _ _ _ _ hj)

/-- `H^j(X) → H^{j+1}(CX, X)`. -/
def coneConnecting (j : ℕ) : (of X).singularCohomology kk k kk j →ₗ[k]
    (conePairTop G X).singularCohomology kk k kk (j + 1) :=
  ((conePairTop G X).singularCohomologyδ kk k kk j (j + 1) rfl).hom ∘ₗ
    (TopCat.singularCohomologyMap (coneBaseIso G X).hom j).hom

theorem coneConnecting_surjective (j : ℕ) :
    Function.Surjective (coneConnecting (k := k) G X j) := by
  have := subsingleton_cone (k := k) X (j + 1) j.succ_ne_zero
  refine Function.Surjective.comp (g := (conePairTop G X).singularCohomologyδ kk k kk j (j + 1) rfl)
    (fun y ↦ ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((conePairTop G X).singularCohomology_exact_relative kk k kk j (j + 1) rfl) y).1
        (Subsingleton.elim (α := (of (Cone X)).singularCohomology kk k kk (j + 1)) _ _))
    (bijective_of_iso (coneBaseIso G X) j).2

theorem coneConnecting_eq_zero_iff {j : ℕ} {x : (of X).singularCohomology kk k kk j} :
    coneConnecting G X j x = 0 ↔ ∃ y : (of (Cone X)).singularCohomology kk k kk j,
      TopCat.singularCohomologyMap ((coneBaseIso G X).inv ≫ (conePairTop G X).map) j y = x := by
  have hb := bijective_of_iso (k := k) (coneBaseIso G X).symm j
  have hx : TopCat.singularCohomologyMap (coneBaseIso G X).inv j
      (TopCat.singularCohomologyMap (coneBaseIso G X).hom j x) = x := by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, Iso.inv_hom_id,
      TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply]
  refine ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((conePairTop G X).singularCohomology_exact_subspace kk k kk j (j + 1) rfl) _).trans
    (exists_congr fun y ↦ ?_)
  have h2 : TopCat.singularCohomologyMap ((coneBaseIso G X).inv ≫ (conePairTop G X).map) j y =
      TopCat.singularCohomologyMap (coneBaseIso G X).inv j
        (TopCat.singularCohomologyMap (conePairTop G X).map j y) := by
    rw [TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
  rw [h2]
  exact hb.1.eq_iff.symm.trans (Eq.congr rfl hx)

/-- `H^0(CX, X) = 0` for a nonempty space `X`. -/
theorem subsingleton_conePair_zero [Nonempty X] :
    Subsingleton ((conePairTop G X).singularCohomology kk k kk 0) := by
  have hi : Function.Injective ((conePairTop G X).singularCohomologyπ kk k kk 0) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  refine subsingleton_of_forall_eq 0 fun u ↦ hi ?_
  rw [map_zero]
  obtain ⟨c, hc⟩ := exists_smul_one (k := k) (Y := of (Cone X))
    ((conePairTop G X).singularCohomologyπ kk k kk 0 u)
  have h : TopCat.singularCohomologyMap (conePairTop G X).map 0
      ((conePairTop G X).singularCohomologyπ kk k kk 0 u) = 0 := ConcreteCategory.congr_hom
    ((conePairTop G X).singularCohomologyπ_comp_singularCohomologyMap kk k kk 0) u
  rw [← hc] at h
  rw [← hc, eq_zero_of_smul_one (joinLeftIncl G X PUnit (Classical.arbitrary X))
    ((singularCohomologyMap_smul_one (conePairTop G X).map c).symm.trans h)]
  exact zero_smul _ _

/-- The empty set is a cohomology sphere of dimension `-1`. -/
theorem exists_isGenerator_of_isEmpty [IsEmpty X] :
    ∃ u : (conePairTop G X).singularCohomology kk k kk 0, IsGenerator (k := k) u := by
  have h0 (j : ℕ) : Subsingleton ((of X).singularCohomology kk k kk j) :=
    ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty _ _ _ _ j)
  have hi : Function.Injective ((conePairTop G X).singularCohomologyπ kk k kk 0) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hb := bijective_of_iso (k := k) (coneBaseIso G X).symm 0
  obtain ⟨u, hu⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((conePairTop G X).singularCohomology_exact_space kk k kk 0)
      ((of (Cone X)).singularCohomologyZeroOne (k := k))).1 (hb.1 (Subsingleton.elim _ _))
  have hu' : (conePairTop G X).singularCohomologyπ kk k kk 0 u =
      (of (Cone X)).singularCohomologyZeroOne (k := k) := hu
  refine ⟨u, isGenerator_of (fun h ↦ ?_) (fun v ↦ ?_) fun j hj ↦ ?_⟩
  · rw [h, map_zero] at hu'
    obtain ⟨y⟩ : Nonempty (Cone X) := inferInstance
    exact one_ne_zero (eq_zero_of_smul_one (Y := of (Cone X)) y ((one_smul k _).trans hu'.symm))
  · obtain ⟨c, hc⟩ := exists_smul_one (k := k) (Y := of (Cone X))
      ((conePairTop G X).singularCohomologyπ kk k kk 0 v)
    refine ⟨c, hi ?_⟩
    rw [map_smul, hu']
    exact hc
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact (coneConnecting_surjective G X j).subsingleton

end Ordinary

section Sphere

open BorelEuler

variable (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (X : Type) [TopologicalSpace X]
  [MulAction G X]

local notation "Fp" => ModuleCat.of (ZMod p) (ZMod p)

theorem ker_coneConnecting (j : ℕ) :
    LinearMap.ker (coneConnecting (k := ZMod p) G X j) = constants p X j := by
  ext x
  rw [LinearMap.mem_ker, coneConnecting_eq_zero_iff]
  let f : of X ⟶ of (Cone X) := (coneBaseIso G X).inv ≫ (conePairTop G X).map
  change (∃ y, TopCat.singularCohomologyMap f j y = x) ↔ _
  cases j with
  | zero =>
    rw [constants, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨c, rfl⟩ := exists_smul_one (k := ZMod p) y
      exact ⟨c, (singularCohomologyMap_smul_one f c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c • (of (Cone X)).singularCohomologyZeroOne, singularCohomologyMap_smul_one f c⟩
  | succ j =>
    have := subsingleton_cone (k := ZMod p) X (j + 1) j.succ_ne_zero
    rw [constants, Submodule.mem_bot]
    constructor
    · rintro ⟨y, rfl⟩
      rw [Subsingleton.elim y 0, map_zero]
    · rintro rfl
      exact ⟨0, map_zero _⟩

/-- `H^j(X) / constants ≃ H^{j+1}(CX, X)`. -/
def reducedEquiv (j : ℕ) : Reduced p X j ≃ₗ[ZMod p]
    (conePairTop G X).singularCohomology Fp (ZMod p) Fp (j + 1) :=
  (Submodule.quotEquivOfEq _ _ (ker_coneConnecting p G X j).symm).trans
    ((coneConnecting (k := ZMod p) G X j).quotKerEquivOfSurjective
      (coneConnecting_surjective G X j))

theorem reducedEquiv_reduce (j : ℕ) (x : (of X).singularCohomology Fp (ZMod p) Fp j) :
    reducedEquiv p G X j (reduce p X j x) = coneConnecting G X j x := rfl

variable {p X}

/-- A cohomology sphere of dimension `n ≥ 0`: the group `H^{n+1}(CX, X)` is generated by one
class, and the other groups vanish. -/
theorem exists_isGenerator_of_isSphere {n : ℕ} (h : IsSphere p X n) :
    ∃ u : (conePairTop G X).singularCohomology Fp (ZMod p) Fp (n + 1),
      IsGenerator (k := ZMod p) u := by
  have := h.nonempty
  obtain ⟨u, hu⟩ := h.exists_orientation
  refine ⟨reducedEquiv p G X n u, isGenerator_of
    ((map_ne_zero_iff _ (reducedEquiv p G X n).injective).2 hu) (fun v ↦ ?_) fun j hj ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' u hu).1 h.rank_reduced
      ((reducedEquiv p G X n).symm v)
    exact ⟨c, by rw [← map_smul, hc, LinearEquiv.apply_symm_apply]⟩
  · cases j with
    | zero => exact subsingleton_conePair_zero G X
    | succ j =>
      have hs : Subsingleton (Reduced p X j) := by
        have h1 := h.finite j
        have hj' : j ≠ n := fun h ↦ hj (h ▸ rfl)
        cases j with
        | zero =>
          have hu1 : BorelEuler.unitClass p X ≠ 0 := Volovikov.singularCohomologyZeroOne_ne_zero
            (F := ZMod p) (X := TopCat.of X) h.nonempty.some
          have h2 := h.1
          rw [ite_eq_right hj'.symm] at h2
          refine (Submodule.Quotient.subsingleton_iff).2 (eq_top_iff.2 fun x _ ↦ ?_)
          exact Submodule.mem_span_singleton.2 ((finrank_eq_one_iff_of_ne_zero' _ hu1).1 h2 x)
        | succ j =>
          have := h.2.2 (j + 1) j.succ_pos hj'
          exact (Submodule.mkQ_surjective _).subsingleton
      exact (reducedEquiv p G X j).symm.injective.subsingleton

end Sphere

end TopComb.BorelDimension
