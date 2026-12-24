module

public import TopComb.BurnsideRingLie.NormalExtensions
public import TopComb.Cech.Acyclic
public import TopComb.Cech.FloydPGroup
public import TopComb.EquivariantRetracts.FiniteComplex
public import TopComb.GCW.LefschetzCompact.SingularLefschetz
public import TopComb.Smith.Singular
public import TopComb.TransformationGroups.PGroupNormalizer
public import TopComb.BurnsideRingLie.FiniteGroups

/-!
# Fixed points of extensions of `p`-groups by cyclic groups

Let `G` be a finite group with a normal `p`-subgroup `H` such that `G/H` is cyclic, and let `G` act
on a compact space `X` that is a `G`-ENR (for example a finite `G`-CW complex) and is acyclic with
coefficients in `𝔽_p`. Then `χ(X^G) = 1`; in particular `G` has a fixed point (R. Oliver,
*Fixed-point sets of group actions on finite acyclic complexes*, Comment. Math. Helv. 50, 1975).

The proof: by the theorem of P. A. Smith the set `X^H` is acyclic mod `p`. Since its cohomology is
finitely generated, it is also acyclic with rational coefficients, so that every self-map of `X^H`
has the Lefschetz number `1`. An element `g` that generates `G` modulo `H` acts on `X^H` with fixed
point set `X^G`, and the Lefschetz number of a translation is the Euler characteristic of its fixed
point set.

* `Cech.finrank_cohomology_int_le`: the rank of `Ȟⁱ(X; ℤ)` is at most the dimension of
  `Ȟⁱ(X; 𝔽_p)`;
* `Cech.lefschetzNumber_eq_one_of_isModCohomologyDisk`: the Lefschetz number of a self-map of a
  compact mod `p` acyclic space of finite type is `1`;
* `IsENR.isModCohomologyDisk_iff_isSingularModAcyclic`: acyclicity in Čech cohomology and in
  singular homology;
* `IsGENR.eulerChar_fixedPoints_eq_one`: the theorem for compact `G`-ENRs;
* `FiniteGComplex.eulerChar_fixedPoints_eq_one`: the theorem for finite `G`-CW complexes.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory MulAction Module

universe u

namespace TopComb

namespace Cech

variable {X : Type u} [TopologicalSpace X] {A : Set X} (p : ℕ) [Fact p.Prime]

/-- **Ranks and dimensions mod `p`**: for a pair of finite type the rank of `Ȟⁱ(X, A; ℤ)` is at most
the dimension of `Ȟⁱ(X, A; 𝔽_p)`. -/
theorem finrank_cohomology_int_le (h : CohomologyFG X A intCoeff.{u}) (i : ℕ) :
    finrank ℤ (cohomology PUnit.{1} X A intCoeff.{u} i) ≤
      finrank (ZMod p) (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) i) := by
  have := (gradedFG_cohomology_mod p h).1 i
  have key := card_cohomology_mod p h i
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, mul_assoc] at key
  exact (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).1 (Dvd.intro _ key.symm)

variable {p}

/-- The Euler characteristic of a mod `p` acyclic space of finite type is `1`. -/
theorem eulerChar_eq_one_of_isModCohomologyDisk (hfg : CohomologyFG X ∅ intCoeff.{u})
    (h : IsModCohomologyDisk p X ∅ 0) : eulerChar X ∅ = 1 := by
  rw [eulerChar_eq_mod p hfg, gradedEulerChar_of_isModCohomologyDisk_zero h]

/-- **A mod `p` acyclic space of finite type is rationally acyclic**, for compact spaces:
`Ȟⁱ(X; ℚ) = 0` for `i > 0` and `Ȟ⁰(X; ℚ) ≅ ℚ`. -/
theorem finrank_cohomology_rat_of_isModCohomologyDisk [CompactSpace X]
    (hfg : CohomologyFG X ∅ intCoeff.{u}) (h : IsModCohomologyDisk p X ∅ 0) (i : ℕ) :
    finrank ℚ (cohomology PUnit.{1} X ∅ ratCoeff.{u} i) = if i = 0 then 1 else 0 := by
  have hpos : ∀ j, j ≠ 0 → finrank ℤ (cohomology PUnit.{1} X ∅ intCoeff.{u} j) = 0 := by
    intro j hj
    refine Nat.le_zero.1 ((finrank_cohomology_int_le p hfg j).trans (Nat.le_zero.2 ?_))
    have := (gradedFG_cohomology_mod p hfg).1 j
    have hr := h j
    rw [rankENat_eq_finrank, ite_eq_right hj] at hr
    exact_mod_cast hr
  rw [finrank_cohomology_rat]
  split_ifs with hi
  · subst hi
    have hχ := eulerChar_eq_one_of_isModCohomologyDisk hfg h
    rw [eulerChar, finsum_eq_single _ 0 fun j hj => by rw [hpos j hj]; simp] at hχ
    simpa using hχ
  · exact hpos i hi

/-- **Self-maps of acyclic spaces have Lefschetz number `1`**: this holds for every compact mod `p`
acyclic space whose integral cohomology is finitely generated. -/
theorem lefschetzNumber_eq_one_of_isModCohomologyDisk [CompactSpace X]
    (hfg : CohomologyFG X ∅ intCoeff.{u}) (h : IsModCohomologyDisk p X ∅ 0) (f : C(X, X)) :
    lefschetzNumber ∅ f (empty_subset _) = 1 := by
  obtain ⟨x₀⟩ := nonempty_of_isModCohomologyDisk h
  have hrk := finrank_cohomology_rat_of_isModCohomologyDisk hfg h
  have hfin := (gradedFG_cohomology_rat hfg).1
  rw [lefschetzNumber, finsum_eq_single _ 0 fun i hi => ?_]
  · -- in degree `0` everything comes from a point
    have hrk' := finrank_cohomology_rat_of_isModCohomologyDisk (X := PUnit.{u + 1})
      (cohomologyFG_of_contractibleSpace _) (isModCohomologyDisk_of_subsingleton (p := p)) 0
    let c := (cohomologyMap (G := PUnit.{1}) .rel ratCoeff.{u} 0
      (continuous_const (y := PUnit.unit.{u + 1}) (X := X)) (fun _ _ => rfl)
      (empty_subset _ : (∅ : Set X) ⊆ _ ⁻¹' ∅)).hom
    let s := (cohomologyMap (G := PUnit.{1}) .rel ratCoeff.{u} 0
      (continuous_const (y := x₀) (X := PUnit.{u + 1})) (fun _ _ => rfl)
      (empty_subset _ : (∅ : Set PUnit.{u + 1}) ⊆ _ ⁻¹' ∅)).hom
    have hsc : ∀ y, s (c y) = y := fun y => by
      refine (cohomologyMap_apply_comp (f := fun _ : PUnit.{u + 1} => x₀)
        (g := fun _ : X => PUnit.unit.{u + 1}) (h := id) continuous_const continuous_const
        continuous_id (fun _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _) y).trans ?_
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_id (G := PUnit.{1})
        (k := .rel) (A := (∅ : Set PUnit.{u + 1})) (M := ratCoeff.{u}) (n := 0) continuous_id
          (fun _ _ => rfl) (empty_subset _))) y
    have := hfin 0
    have hc : Function.Surjective c := by
      have := (gradedFG_cohomology_rat (cohomologyFG_of_contractibleSpace PUnit.{u + 1})).1 0
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
        (Function.LeftInverse.injective hsc)
      exact hrk'.trans (hrk 0).symm
    have hid : (cohomologyMap (G := PUnit.{1}) .rel ratCoeff.{u} 0 f.continuous (fun _ _ => rfl)
        (empty_subset _ : (∅ : Set X) ⊆ f ⁻¹' ∅)).hom = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      obtain ⟨y, rfl⟩ := hc x
      exact cohomologyMap_apply_comp (f := f) (g := fun _ : X => PUnit.unit.{u + 1})
        (h := fun _ => PUnit.unit) f.continuous continuous_const continuous_const (fun _ => rfl)
        (empty_subset _) (empty_subset _) (empty_subset _) y
    rw [hid, LinearMap.trace_id, hrk 0]
    simp
  · have := hfin i
    have : Subsingleton (cohomology PUnit.{1} X ∅ ratCoeff.{u} i) :=
      finrank_zero_iff.1 ((hrk i).trans (ite_eq_right hi))
    rw [Subsingleton.elim (cohomologyMap (G := PUnit.{1}) .rel ratCoeff.{u} i f.continuous
      (fun _ _ => rfl) (empty_subset _ : (∅ : Set X) ⊆ f ⁻¹' ∅)).hom 0, map_zero, mul_zero]

/-- Contractible paracompact Hausdorff spaces are mod `p` acyclic. -/
theorem isModCohomologyDisk_of_contractibleSpace [T2Space X] [ParacompactSpace X]
    [ContractibleSpace X] : IsModCohomologyDisk p X ∅ 0 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit' (X := X)
  let e' : ContinuousMap.HomotopyEquiv X PUnit.{u + 1} :=
    e.trans (Homeomorph.homeomorphOfUnique Unit PUnit.{u + 1}).toHomotopyEquiv
  intro i
  rw [← isModCohomologyDisk_of_subsingleton (p := p) (X := PUnit.{u + 1}) i]
  exact (rankENat_congr (cohomologyIsoOfHomotopyEquiv .rel (Smith.fieldCoeff.{0, u} (ZMod p)) i
    e').toLinearEquiv).symm

end Cech

open Cech

/-- **Acyclicity mod `p` in singular homology and in Čech cohomology** is the same condition for a
compact Euclidean neighbourhood retract. -/
theorem IsENR.isModCohomologyDisk_iff_isSingularModAcyclic {X : Type} [TopologicalSpace X]
    [CompactSpace X] (h : IsENR X) {p : ℕ} [Fact p.Prime] :
    IsModCohomologyDisk p X ∅ 0 ↔ Smith.IsSingularModAcyclic p X := by
  refine forall_congr' fun j => ?_
  have h₁ := (gradedFG_cohomology_mod p h.cohomologyFG).1 j
  have := h.isIso_cechToSingular (ZMod p) (Smith.fieldCoeff.{0, 0} (ZMod p)) j
  let e := (asIso (cechToSingular (TopCat.of X) (ZMod p) (Smith.fieldCoeff.{0, 0} (ZMod p))
    j)).toLinearEquiv.trans (Smith.cohomologyDualEquiv.{0, 0} _ j)
  have h₂ := Module.Finite.equiv e
  have h₃ : Module.Finite (ZMod p) (Smith.singularHomologyModule (ZMod p) X j) :=
    Module.finite_dual_iff (ZMod p) |>.1 h₂
  rw [rankENat_eq_finrank, rankENat_eq_finrank, e.finrank_eq]
  exact iff_of_eq (congrArg (fun d : ℕ => (d : ℕ∞) = _) Subspace.dual_finrank_eq)

section Extension

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] {p : ℕ}
  [Fact p.Prime]

/-- **Fixed points of extensions of `p`-groups by cyclic groups** (R. Oliver). Let `G` be a finite
group with a normal `p`-subgroup `H` such that `G/H` is cyclic. If `G` acts on a compact `G`-ENR `X`
that is acyclic mod `p`, then the fixed point set `X^G` has the Euler characteristic `1`. -/
theorem IsGENR.eulerChar_fixedPoints_eq_one {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] (h : IsGENR G X) (H : Subgroup G) [H.Normal] (hH : IsPGroup p H)
    [IsCyclic (G ⧸ H)] (hX : IsModCohomologyDisk p X ∅ 0) :
    Cech.eulerChar (MulAction.fixedPoints G X) ∅ = 1 := by
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  -- the theorem of Smith for `H`
  obtain ⟨r, hr, hY, -⟩ := fixed_isModCohomologyDisk (G := H) (X := X) hH finitistic_of_compactSpace
    isClosed_empty (fun _ => by simp) hX
  obtain rfl : r = 0 := Nat.le_zero.1 hr
  -- the group `G`, written as a subgroup of `G`, acts on `X^H`
  obtain ⟨_, hK, _, hval, hχ⟩ := h.exists_action_fixedPoints (H := H) (K := ⊤) le_top
    (fun g _ => by rw [Subgroup.normalizer_eq_top]; trivial)
  have hY' : IsModCohomologyDisk p (fixedSubMulAction H X) ∅ 0 :=
    hY.of_homeomorph
      { toFun := fun x => ⟨x.1, fun k hk => x.2 ⟨k, hk⟩⟩
        invFun := fun x => ⟨x.1, fun k => x.2 k k.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop } (by simp)
  have := hK.continuousSMul
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := G ⧸ H)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  -- the fixed point set of a generator modulo `H`
  have hfix : fixedBy (fixedSubMulAction H X) (⟨g, trivial⟩ : (⊤ : Subgroup G)) =
      MulAction.fixedPoints (⊤ : Subgroup G) (fixedSubMulAction H X) := by
    refine Subset.antisymm (fun x hx k => Subtype.ext ?_) fun x hx => hx _
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hq (k : G))
    have hmem : (g ^ n)⁻¹ * (k : G) ∈ H := QuotientGroup.eq.1 (by simpa using hn)
    have hg : g ∈ stabilizer G (x : X) := (hval ⟨g, trivial⟩ x).symm.trans (congrArg Subtype.val hx)
    refine (hval k x).trans ?_
    rw [← mul_inv_cancel_left (g ^ n) (k : G), mul_smul, x.2 _ hmem]
    exact (stabilizer G (x : X)).zpow_mem hg n
  have hL := hK.lefschetzNumber_smul ⟨g, trivial⟩
  rw [lefschetzNumber_eq_one_of_isModCohomologyDisk hK.isENR.cohomologyFG hY', hfix] at hL
  have hL' : Cech.eulerChar
      (MulAction.fixedPoints (⊤ : Subgroup G) (fixedSubMulAction H X)) ∅ = 1 := by
    exact_mod_cast hL.symm
  rw [← hL', hχ]
  exact eulerChar_eq_of_homeomorph (B := ∅)
    { toFun := fun x => ⟨x.1, fun k _ => x.2 k⟩
      invFun := fun x => ⟨x.1, fun k => x.2 k trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } preimage_empty

/-- **Existence of fixed points**: under the hypotheses of `IsGENR.eulerChar_fixedPoints_eq_one`,
the group `G` has a fixed point. -/
theorem IsGENR.nonempty_fixedPoints_of_isCyclic_quotient {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [MulAction G X] (h : IsGENR G X) (H : Subgroup G) [H.Normal]
    (hH : IsPGroup p H) [IsCyclic (G ⧸ H)] (hX : IsModCohomologyDisk p X ∅ 0) :
    (MulAction.fixedPoints G X).Nonempty := by
  have h₁ := h.eulerChar_fixedPoints_eq_one H hH hX
  by_contra hne
  have : IsEmpty (MulAction.fixedPoints G X) := isEmpty_coe_sort.2 (not_nonempty_iff_eq_empty.1 hne)
  rw [Cech.eulerChar, finsum_eq_zero_of_forall_eq_zero fun j => ?_] at h₁
  · exact zero_ne_one h₁
  · have : Subsingleton (cohomology PUnit.{1} (MulAction.fixedPoints G X) ∅ intCoeff.{u} j) :=
      subsingleton_cohomology_of_isEmpty _ .rel _ j
    rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- **Fixed points on finite `G`-CW complexes** (R. Oliver). Let `G` be a finite group with a normal
`p`-subgroup `H` such that `G/H` is cyclic. If a finite `G`-CW complex `X` is acyclic mod `p`, then
`χ(X^G) = 1`. -/
theorem FiniteGComplex.eulerChar_fixedPoints_eq_one (X : FiniteGComplex G) (H : Subgroup G)
    [H.Normal] (hH : IsPGroup p H) [IsCyclic (G ⧸ H)]
    (hX : IsModCohomologyDisk p X.space ∅ 0) :
    Cech.eulerChar (MulAction.fixedPoints G X.space) ∅ = 1 := by
  have := X.finite
  have := isFiniteDimRealLieGroup_of_finite.isTopologicalGroup (G := G)
  have := (X.complex.compactSpace_metrizableSpace_of_finite isFiniteDimRealLieGroup_of_finite).1
  exact (X.isGENR isFiniteDimRealLieGroup_of_finite).eulerChar_fixedPoints_eq_one H hH hX

end Extension

end TopComb
