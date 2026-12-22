module

public import TopComb.Cohomology.BorelCyclicDimension

/-!
# The cyclic Borel dimension bound by invariant cohomology

In the cyclic covering calculation, odd columns of the periodic resolution contribute
subquotients of the coinvariants, even columns subspaces of the invariants. The two spaces
have the same dimension by rank-nullity applied to the endomorphism `g* - 1`. Alternating
the two estimates gives the intermediate inequality of tom Dieck, *Transformation Groups*,
III.(4.17), without a convergence hypothesis on a spectral sequence.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelCyclicDegrees

open Volovikov.Periodicity

section Invariants

variable {p : ℕ} [Fact p.Prime] (E : TopCat.{0}) [MulAction (Cg p) E]
  [ContinuousConstSMul (Cg p) E]

/-- The difference of the cohomological action of a generator and the identity. -/
def differenceH (i : ℕ) : H p E i →ₗ[ZMod p] H p E i :=
  coverPull (shift E (Multiplicative.ofAdd (1 : ZMod p))) i - LinearMap.id

/-- The invariant cohomology classes. -/
def invariants (p : ℕ) [Fact p.Prime] (E : TopCat.{0}) [MulAction (Cg p) E]
    [ContinuousConstSMul (Cg p) E] (i : ℕ) : Submodule (ZMod p) (H p E i) :=
  LinearMap.ker (differenceH E i)

lemma mem_invariants (i : ℕ) (x : H p E i) :
    x ∈ invariants p E i ↔ ∀ g : Cg p, coverPull (p := p) (shift E g) i x = x := by
  rw [invariants, LinearMap.mem_ker, differenceH, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  refine ⟨fun hx g => ?_, fun h => h _⟩
  have hg : ∀ n : ℕ, coverPull (p := p) (shift E (Multiplicative.ofAdd (n : ZMod p))) i x = x := by
    intro n
    induction n with
    | zero =>
      have e : shift E (Multiplicative.ofAdd ((0 : ℕ) : ZMod p)) = 𝟙 E := by
        refine TopCat.ext fun y => ?_
        rw [Nat.cast_zero]
        exact one_smul (Cg p) y
      rw [e, coverPull, TopCat.singularCohomologyMap_id]
      rfl
    | succ n ih =>
      have e : shift E (Multiplicative.ofAdd ((n + 1 : ℕ) : ZMod p)) =
          shift E (Multiplicative.ofAdd (1 : ZMod p)) ≫
            shift E (Multiplicative.ofAdd (n : ZMod p)) := by
        rw [Nat.cast_succ]
        refine TopCat.ext fun y => ?_
        exact mul_smul (Multiplicative.ofAdd (n : ZMod p)) (Multiplicative.ofAdd (1 : ZMod p)) y
      rw [e]
      unfold coverPull at *
      rw [TopCat.singularCohomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply, ih, hx]
  have e := hg g.toAdd.val
  rwa [ZMod.natCast_zmod_val] at e

/-- In an odd column we may subtract an arbitrary difference of cocycles. -/
def correctionC (a : Bool) (i : ℕ) : Cc p E i →ₗ[ZMod p] Cc p E i :=
  if a then 0 else cyclicOp true i

/-- The corresponding map on cycles. -/
def correctionZ (a : Bool) (i : ℕ) :
    (cochains p E).cycles i →ₗ[ZMod p] (cochains p E).cycles i :=
  if a then 0 else (HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap
    (shift E (Multiplicative.ofAdd (1 : ZMod p)))) i).hom - LinearMap.id

/-- On cohomology the correction is exactly the endomorphism defining coinvariants. -/
def correctionH (a : Bool) (i : ℕ) : H p E i →ₗ[ZMod p] H p E i :=
  if a then 0 else differenceH E i

lemma correctionZ_value (a : Bool) {i : ℕ} (z : (cochains p E).cycles i) :
    (cochains p E).iCycles i (correctionZ E a i z) =
      correctionC E a i ((cochains p E).iCycles i z) := by
  cases a
  · simp only [correctionZ, Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply,
      LinearMap.id_apply, map_sub]
    exact congrArg (· - (cochains p E).iCycles i z)
      (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ _ _ z)
  · simp only [correctionZ, correctionC, ↓reduceIte, LinearMap.zero_apply, map_zero]
    rfl

lemma correctionZ_class (a : Bool) {i : ℕ} (z : (cochains p E).cycles i) :
    (cochains p E).homologyπ i (correctionZ E a i z) =
      correctionH E a i ((cochains p E).homologyπ i z) := by
  cases a
  · simp only [correctionZ, correctionH, differenceH, Bool.false_eq_true, ↓reduceIte,
      LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    exact congrArg (· - (cochains p E).homologyπ i z)
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
        (TopCat.singularCochainComplexMap (R := Fp p) (M := Fp p) (k := ZMod p)
          (shift E (Multiplicative.ofAdd (1 : ZMod p)))) i).symm z)
  · simp only [correctionZ, correctionH, ↓reduceIte, LinearMap.zero_apply, map_zero]

lemma cyclicOp_correction (a : Bool) {i : ℕ} (x : Cc p E i) :
    cyclicOp a i (correctionC E a i x) = 0 := by
  cases a
  · exact cyclicOp_comp true x
  · exact map_zero _

variable {E} {V : Type} [AddCommGroup V] [Module (ZMod p) V]

/-- Project a family of classes to the coinvariants in the odd columns. -/
def columnMap {i : ℕ} (a : Bool) (f : V →ₗ[ZMod p] Cc p E i) (hf : ∀ v, dC (f v) = 0) :=
  (LinearMap.range (correctionH E a i)).mkQ.comp (classFamily f hf)

lemma invariant_of_difference {i : ℕ} (f : V →ₗ[ZMod p] Cc p E i) (hf : ∀ v, dC (f v) = 0)
    (ha : ∀ v, cyclicOp true i (f v) = 0) :
    LinearMap.range (classFamily f hf) ≤ invariants p E i := by
  rintro _ ⟨v, rfl⟩
  have h : correctionZ E false i (cycleFamily f hf v) = 0 := by
    apply (cochains p E).moduleCat_iCycles_injective
    rw [correctionZ_value, cycleFamily_apply, map_zero]
    exact ha v
  exact (correctionZ_class false (cycleFamily f hf v) (E := E)).symm.trans
    ((congrArg ((cochains p E).homologyπ i) h).trans (map_zero _))

lemma rank_columnMap {i : ℕ} [FiniteDimensional (ZMod p) (H p E i)]
    (a : Bool) (f : V →ₗ[ZMod p] Cc p E i) (hf : ∀ v, dC (f v) = 0)
    (ha : ∀ v, cyclicOp a i (f v) = 0) :
    Module.finrank (ZMod p) (LinearMap.range (columnMap a f hf)) ≤
      Module.finrank (ZMod p) (invariants p E i) := by
  cases a
  · refine (LinearMap.range (columnMap false f hf)).finrank_le.trans_eq ?_
    change Module.finrank (ZMod p) (H p E i ⧸ LinearMap.range (differenceH E i)) =
      Module.finrank (ZMod p) (LinearMap.ker (differenceH E i))
    have h₁ := (LinearMap.range (differenceH (p := p) E i)).finrank_quotient_add_finrank
    have h₂ := (differenceH (p := p) E i).finrank_range_add_finrank_ker
    exact Nat.add_right_cancel (h₁.trans (h₂.symm.trans (add_comm _ _)))
  · rw [columnMap, LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans
      (Submodule.finrank_mono (invariant_of_difference f hf ha))

/-- In the kernel of the column map, after subtracting a difference, the cocycles
are boundaries. The choice of correcting cocycle is linear in the class. -/
lemma column_correction {i : ℕ} (a : Bool) (f : V →ₗ[ZMod p] Cc p E i)
    (hf : ∀ v, dC (f v) = 0) :
    ∃ z : LinearMap.ker (columnMap a f hf) →ₗ[ZMod p] (cochains p E).cycles i,
      ∀ w : LinearMap.ker (columnMap a f hf), (cochains p E).homologyπ i (cycleFamily f hf w) =
        (cochains p E).homologyπ i (correctionZ E a i (z w)) := by
  let d := ((cochains p E).homologyπ i).hom.comp (correctionZ E a i)
  let g := (classFamily f hf).comp (LinearMap.ker (columnMap a f hf)).subtype
  have h : ∀ w, ∃ z, d z = g w := by
    intro w
    have hw : classFamily f hf w ∈ LinearMap.range (correctionH E a i) :=
      (Submodule.Quotient.mk_eq_zero _).mp w.property
    obtain ⟨u, hu⟩ := hw
    obtain ⟨z, rfl⟩ := (cochains p E).moduleCat_homologyπ_surjective i u
    exact ⟨z, (correctionZ_class E a z).trans hu⟩
  obtain ⟨z, hz⟩ := linear_lift d g h
  exact ⟨z, fun w => (hz w).symm⟩

variable {B : TopCat.{0}} {q : E ⟶ B} (hq : IsQuotientCoveringMap q (Cg p))
  {σ : Cc p E 0} (hσ : normC σ = one E)

include hq hσ in
lemma lift_corrected_boundary {i : ℕ} (a : Bool) (x : Cc p E i)
    (z : (cochains p E).cycles i)
    (h : cyclicBoundary (!a) i
      (cyclicOp a i x - correctionC E (!a) i ((cochains p E).iCycles i z))) :
    cyclicBoundary a (i + 1) (dC x) := by
  cases a
  · change cyclicBoundary true i (cyclicOp false i x - 0) at h
    rw [sub_zero] at h
    exact cyclicBoundary_lift hq hσ false x h
  · let y : Cc p E i := (cochains p E).iCycles i z
    have hy : dC y = 0 := (cochains p E).moduleCat_d_iCycles_apply i (i + 1) z
    have hh : cyclicBoundary false i (cyclicOp true i (x - y)) := by
      rw [map_sub]
      exact h
    have e := cyclicBoundary_lift hq hσ true (x - y) hh
    rwa [dC_sub, hy, sub_zero] at e

include hq hσ in
/-- A family independent modulo boundaries and the preceding horizontal image has dimension
bounded by the sum of the invariant dimensions. The alternating resolution supplies the
induction step on passing to primitives of a linearly corrected family. -/
theorem rank_invariant_kernel (i : ℕ) (hfin : ∀ j, FiniteDimensional (ZMod p) (H p E j))
    [FiniteDimensional (ZMod p) V] (a : Bool) (f : V →ₗ[ZMod p] Cc p E i)
    (hf : ∀ v, dC (f v) = 0) (ha : ∀ v, cyclicOp a i (f v) = 0)
    (hind : ∀ v (z : (cochains p E).cycles i),
      cyclicBoundary a i (f v - correctionC E a i ((cochains p E).iCycles i z)) → v = 0) :
    Module.finrank (ZMod p) V ≤
      ∑ j ∈ Finset.range (i + 1), Module.finrank (ZMod p) (invariants p E j) := by
  induction i generalizing a V with
  | zero =>
    obtain ⟨z, hz⟩ := column_correction a f hf
    have hi : Function.Injective (columnMap a f hf) := by
      refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
      let w : LinearMap.ker (columnMap a f hf) := ⟨v, hv⟩
      have e : cycleFamily f hf v - correctionZ E a 0 (z w) = 0 :=
        (cochains p E).moduleCat_eq_zero_of_homologyπ_eq_zero (n := 0) (by simp) _
          (by rw [map_sub]; exact sub_eq_zero.mpr (hz w))
      have e' := congrArg ((cochains p E).iCycles 0) e
      rw [map_sub, cycleFamily_apply, correctionZ_value, map_zero] at e'
      exact hind v (z w) e'
    rw [Finset.sum_range_one, ← LinearMap.finrank_range_of_inj hi]
    exact rank_columnMap a f hf ha
  | succ i ih =>
    let L := columnMap a f hf
    obtain ⟨z, hz⟩ := column_correction a f hf
    let d : Cc p E i →ₗ[ZMod p] Cc p E (i + 1) := ((cochains p E).d i (i + 1)).hom
    let valZ : (cochains p E).cycles (i + 1) →ₗ[ZMod p] Cc p E (i + 1) :=
      ((cochains p E).iCycles (i + 1)).hom
    let g := f.comp (LinearMap.ker L).subtype - (correctionC E a (i + 1)).comp (valZ.comp z)
    have h : ∀ w, ∃ x, d x = g w := by
      intro w
      obtain ⟨x, hx⟩ := ((cochains p E).moduleCat_homologyπ_eq_iff
        (CochainComplex.prev_nat_succ i) _ _).mp (hz w)
      rw [cycleFamily_apply, correctionZ_value] at hx
      exact ⟨x, hx⟩
    obtain ⟨u, hu⟩ := linear_lift d g h
    have e (w : LinearMap.ker L) : dC (u w) = f w - correctionC E a (i + 1) (valZ (z w)) := hu w
    have hk := ih (!a) ((cyclicOp a i).comp u)
      (fun w => by rw [LinearMap.comp_apply, ← cyclicOp_dC, e, map_sub, ha, cyclicOp_correction,
        sub_zero])
      (fun w => cyclicOp_comp a (u w))
      (fun w c hw => Subtype.ext (hind w (z w) (by
        have he := lift_corrected_boundary hq hσ a (u w) c hw
        rw [e] at he
        exact he)))
    rw [← L.finrank_range_add_finrank_ker, Finset.sum_range_succ, add_comm]
    exact Nat.add_le_add hk (rank_columnMap a f hf ha)

include hq hσ in
/-- A cyclic cover with a cochain of norm one. Pull back linear representatives for the
cohomology of the base to the invariant cochains of the total space. -/
theorem rank_invariant_cover (i : ℕ) (hfin : ∀ j, FiniteDimensional (ZMod p) (H p E j)) :
    Module.finrank (ZMod p) (H p B i) ≤
      ∑ j ∈ Finset.range (i + 1), Module.finrank (ZMod p) (invariants p E j) := by
  have : FiniteDimensional (ZMod p) (H p B i) := (dimension_cover hq hσ i hfin).1
  let π : (cochains p B).cycles i →ₗ[ZMod p] H p B i := ((cochains p B).homologyπ i).hom
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((cochains p B).moduleCat_homologyπ_surjective i))
  let f : H p B i →ₗ[ZMod p] Cc p B i := ((cochains p B).iCycles i).hom.comp s
  refine rank_invariant_kernel hq hσ i hfin true ((pullC q i).comp f) ?_ ?_ ?_
  · intro v
    have e : dC (f v) = 0 := (cochains p B).moduleCat_d_iCycles_apply i (i + 1) (s v)
    change dC (pbC q (f v)) = 0
    rw [← pbC_dC, e, pbC_zero]
  · exact fun v => diff_pbC hq (f v)
  · intro v z hv
    change cyclicBoundary true i (pbC q (f v) - 0) at hv
    rw [sub_zero] at hv
    have e : π (s v) = v := LinearMap.congr_fun hs v
    rw [← e]
    cases i with
    | zero =>
      have e' : s v = 0 := (cochains p B).moduleCat_iCycles_injective _ (injective_pbC hq
        (hv.trans (by rw [map_zero]; exact (pbC_zero q).symm)))
      rw [e', map_zero]
    | succ i =>
      obtain ⟨y, hy, he⟩ := hv
      obtain ⟨x, rfl⟩ := exists_pbC hq y hy
      refine ((cochains p B).moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ i)
        (s v)).mpr ⟨x, (cochains p B).moduleCat_iCycles_injective _ ?_⟩
      refine (HomologicalComplex.moduleCat_iCycles_toCycles_apply ..).trans ?_
      exact injective_pbC hq ((pbC_dC q x).trans he)

end Invariants

section Borel

variable (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X]
  [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]

/-- The projection from `EG × X` to `X` induces an equivalence on cohomology. -/
def projXEquiv (i : ℕ) : H p (TopCat.of X) i ≃ₗ[ZMod p] H p (Total p X) i :=
  let a := (Homeomorph.prodComm (universalGSpace (Cg p)) X).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible X (universalGSpace (Cg p)))
  let f : Total p X ⟶ TopCat.of X := TopCat.ofHom ContinuousMap.snd
  LinearEquiv.ofBijective (coverPull f i) (by
    have : IsIso (TopCat.singularCohomologyMap (R := Fp p) (k := ZMod p) (M := Fp p) f i) := by
      have hf : f = TopCat.ofHom a.toFun := by
        exact TopCat.ext fun x => by simp [a, f]
      rw [hf]
      exact a.isIso_singularCohomologyMap (Fp p) (ZMod p) (Fp p) i
    exact ConcreteCategory.bijective_of_isIso _)

lemma projXEquiv_shift (i : ℕ) (g : Cg p) (x : H p (TopCat.of X) i) :
    coverPull (p := p) (shift (Total p X) g) i (projXEquiv p X i x) =
      projXEquiv p X i (coverPull (p := p) (shift (TopCat.of X) g) i x) := by
  let f : Total p X ⟶ TopCat.of X := TopCat.ofHom ContinuousMap.snd
  have he : shift (Total p X) g ≫ f = f ≫ shift (TopCat.of X) g := rfl
  change TopCat.singularCohomologyMap (R := Fp p) (M := Fp p) (k := ZMod p)
    (shift (Total p X) g) i
    (TopCat.singularCohomologyMap f i x) =
      TopCat.singularCohomologyMap f i (TopCat.singularCohomologyMap (shift (TopCat.of X) g) i x)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp, he]

/-- Restriction of the equivariant cohomology isomorphism of the projection to invariants. -/
def projXInvariantEquiv (i : ℕ) : invariants p (TopCat.of X) i ≃ₗ[ZMod p]
    invariants p (Total p X) i :=
  (projXEquiv p X i).ofSubmodules _ _ (by
    ext y
    obtain ⟨x, rfl⟩ := (projXEquiv p X i).surjective y
    rw [Submodule.mem_map, mem_invariants]
    constructor
    · rintro ⟨u, hu, e⟩
      obtain rfl : u = x := (projXEquiv p X i).injective e
      intro g
      rw [projXEquiv_shift, (mem_invariants _ _ _).mp hu g]
    · intro h
      refine ⟨x, (mem_invariants _ _ _).mpr fun g => ?_, rfl⟩
      apply (projXEquiv p X i).injective
      rw [← projXEquiv_shift, h])

/-- The sum of dimensions of the invariant subspaces through degree `r`. -/
def invariantBettiSum (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (r + 1), Module.finrank (ZMod p) (invariants p (TopCat.of X) i)

/-- **tom Dieck III.(4.17)** for `G = ℤ/p` with coefficients in `𝔽_p`, truncated at
the Borel degree. -/
theorem dimension_borel_invariants
    (hfd : ∀ i, FiniteDimensional (ZMod p) (H p (TopCat.of X) i)) (r : ℕ) :
    Module.finrank (ZMod p) (H p (Base p X) r) ≤ invariantBettiSum p X r ∧
      invariantBettiSum p X r ≤ bettiSum p X r := by
  have h := rank_invariant_cover (isCovering p X) (normC_section p X) r
    (fun i => Module.Finite.equiv (projXEquiv p X i))
  exact ⟨h.trans_eq (Finset.sum_congr rfl fun i _ => (projXInvariantEquiv p X i).finrank_eq.symm),
    Finset.sum_le_sum fun _ _ => Submodule.finrank_le _⟩

lemma invariantBettiSum_stable {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i)) {r : ℕ} (hr : n ≤ r) :
    invariantBettiSum p X r = invariantBettiSum p X n := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    have : Subsingleton (H p (TopCat.of X) (r + 1)) := hX _ (by omega)
    unfold invariantBettiSum at *
    rw [Finset.sum_range_succ, Module.finrank_zero_of_subsingleton
      (M := ↥(invariants p (TopCat.of X) (r + 1))), add_zero, ih]

/-- **tom Dieck III.(4.17)**, expressed using the total dimensions when `Hⁱ(X)` vanishes
above `n`. The Borel degree `r` is arbitrary. -/
theorem dimension_borel_total_invariants {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i))
    (hfd : ∀ i, FiniteDimensional (ZMod p) (H p (TopCat.of X) i)) (r : ℕ) :
    Module.finrank (ZMod p) (H p (Base p X) r) ≤ invariantBettiSum p X n ∧
      invariantBettiSum p X n ≤ bettiSum p X n := by
  refine ⟨(dimension_borel_invariants p X hfd r).1.trans ?_,
    (dimension_borel_invariants p X hfd n).2⟩
  rcases le_total n r with h | h
  · exact (invariantBettiSum_stable p X hX h).le
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

/-- The total Betti number of the fixed set is bounded by that of the invariant cohomology
of `X`, using the stable dimension formula. -/
theorem dimension_fixed_invariants [T2Space X] {t : CyclicCohomologyRing.Coh p 2}
    (ht : t ≠ 0) {n : ℕ} (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i))
    (hfd : ∀ i, FiniteDimensional (ZMod p) (H p (TopCat.of X) i))
    (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X))) :
    bettiSum p (fixedSetSubMulAction (Cg p) X) n ≤ invariantBettiSum p X n := by
  rw [← stable_dimension p X ht hX hfd htaut hfin (Nat.lt_succ_self n)]
  exact (dimension_borel_total_invariants p X hX hfd (n + 1)).1

end Borel

end TopComb.BorelCyclicDegrees
