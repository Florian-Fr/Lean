module

public import TopComb.Cohomology.BorelInvariantDimension

/-!
# The collapse criterion in the periodic cyclic resolution

Use the double complex of cochains of the principal cover `E → B` with horizontal maps
alternately `g* - 1` and the norm. A vertical cocycle `x` represents a cycle on the second
page when its horizontal image is a vertical boundary. On the higher pages we successively
solve `d y = (g* - 1) x`, `d z = N y`, and so on. Signs in the total differential are absorbed
by the choices of successive primitives.

The proofs work directly with these cochain equations. Exactness of the horizontal rows
converts a full sequence of lifts into a representative in the kernel of the original
horizontal operator. In column zero this means a cocycle pulled back from the base. Conversely,
a pulled-back cocycle is killed by both operators. This gives the periodic-resolution form
of the collapse condition in tom Dieck III.(4.16).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelCyclicDegrees

open Volovikov.Periodicity

section Cochains

variable {p : ℕ} [Fact p.Prime] {E : TopCat.{0}}

/-- The vertical boundaries of the double complex, including the zero subspace in row zero. -/
def verticalBoundary : ∀ i, Cc p E i → Prop
  | 0, x => x = 0
  | i + 1, x => ∃ y : Cc p E i, dC y = x

omit [Fact p.Prime] in
lemma verticalBoundary_dC {i : ℕ} {x : Cc p E i} (h : verticalBoundary i x) : dC x = 0 := by
  cases i with
  | zero => change x = 0 at h; rw [h, dC_zero]
  | succ i => obtain ⟨y, rfl⟩ := h; exact dC_dC y

omit [Fact p.Prime] in
lemma verticalBoundary_iff {i : ℕ} (z : (cochains p E).cycles i) :
    verticalBoundary i ((cochains p E).iCycles i z) ↔ (cochains p E).homologyπ i z = 0 := by
  cases i with
  | zero =>
    constructor
    · intro h
      have e : z = 0 := (cochains p E).moduleCat_iCycles_injective _
        (h.trans (map_zero _).symm)
      rw [e, map_zero]
    · intro h
      have e := (cochains p E).moduleCat_eq_zero_of_homologyπ_eq_zero (by simp) z h
      rw [e]
      exact map_zero _
  | succ i =>
    rw [(cochains p E).moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ i)]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, (cochains p E).moduleCat_iCycles_injective _
        ((HomologicalComplex.moduleCat_iCycles_toCycles_apply ..).trans hy)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, (HomologicalComplex.moduleCat_iCycles_toCycles_apply (cochains p E) (i + 1) i y).symm⟩

omit [Fact p.Prime] in
lemma verticalBoundary_sub_iff {i : ℕ} (z w : (cochains p E).cycles i) :
    verticalBoundary i ((cochains p E).iCycles i z - (cochains p E).iCycles i w) ↔
      (cochains p E).homologyπ i z = (cochains p E).homologyπ i w := by
  have h := verticalBoundary_iff (z - w)
  rw [map_sub, map_sub, sub_eq_zero] at h
  exact h

variable [MulAction (Cg p) E] [ContinuousConstSMul (Cg p) E]

/-- The first `r` equations of a lift through the horizontal filtration. The initial operator
is `g* - 1` for `a = true` and the norm for `a = false`. At the bottom row the last horizontal
image must vanish. -/
def extendsAcross : ℕ → Bool → ∀ i, Cc p E i → Prop
  | 0, _, _, _ => True
  | _ + 1, a, 0, x => cyclicOp a 0 x = 0
  | r + 1, a, i + 1, x => ∃ y : Cc p E i,
      dC y = cyclicOp a (i + 1) x ∧ extendsAcross r (!a) i y

lemma extendsAcross_one (a : Bool) {i : ℕ} (x : Cc p E i) :
    extendsAcross 1 a i x ↔ verticalBoundary i (cyclicOp a i x) := by
  cases i with
  | zero => rfl
  | succ i => simp only [extendsAcross, verticalBoundary, and_true]

lemma extendsAcross_of_zero (r : ℕ) (a : Bool) {i : ℕ} (x : Cc p E i) (hx : cyclicOp a i x = 0) :
    extendsAcross r a i x := by
  induction r generalizing a i with
  | zero => trivial
  | succ r ih =>
    cases i with
    | zero => exact hx
    | succ i => exact ⟨0, dC_zero.trans hx.symm, ih (!a) 0 (map_zero _)⟩

/-- Collapse at the second page, expressed on representatives. Every vertical cocycle
solving the first `r ≥ 1` equations can be lifted through the next equation. The earlier
primitives are allowed to change. -/
def CyclicCollapse (p : ℕ) [Fact p.Prime] (E : TopCat.{0}) [MulAction (Cg p) E]
    [ContinuousConstSMul (Cg p) E] : Prop :=
  ∀ (r : ℕ), 1 ≤ r → ∀ (a : Bool) (i : ℕ) (x : Cc p E i),
    dC x = 0 → extendsAcross r a i x → extendsAcross (r + 1) a i x

lemma CyclicCollapse.full (hc : CyclicCollapse p E) {a : Bool} {i : ℕ} {x : Cc p E i}
    (hx : dC x = 0) (h : verticalBoundary i (cyclicOp a i x)) :
    extendsAcross (i + 1) a i x := by
  suffices ∀ r, extendsAcross (r + 1) a i x from this i
  intro r
  induction r with
  | zero => exact (extendsAcross_one a x).mpr h
  | succ r ih => exact hc (r + 1) (by omega) a i x hx ih

variable {B : TopCat.{0}} {q : E ⟶ B} (hq : IsQuotientCoveringMap q (Cg p))
  {σ : Cc p E 0} (hσ : normC σ = one E)

include hq hσ in
/-- A full lift can be straightened to a cohomologous cochain with zero horizontal image. -/
theorem strict_of_extendsAcross (a : Bool) (i : ℕ) (x : Cc p E i)
    (h : extendsAcross (i + 1) a i x) :
    ∃ y : Cc p E i, cyclicOp a i y = 0 ∧ verticalBoundary i (x - y) := by
  induction i generalizing a with
  | zero => exact ⟨x, h, sub_self x⟩
  | succ i ih =>
    obtain ⟨z, hz, hz'⟩ := h
    obtain ⟨u, hu, he⟩ := ih (!a) z hz'
    have hd := verticalBoundary_dC he
    rw [dC_sub, sub_eq_zero] at hd
    obtain ⟨w, hw⟩ := cyclicOp_exact hq hσ a u hu
    refine ⟨x - dC w, ?_, w, by abel⟩
    rw [map_sub, cyclicOp_dC, hw, ← hd, hz, sub_self]

include hq in
lemma cyclicOp_pullback (a : Bool) {i : ℕ} (x : Cc p B i) :
    cyclicOp a i (pbC q x) = 0 := by
  cases a
  · rw [cyclicOp_false, normC]
    simp only [shift_pbC hq, Finset.sum_const, Finset.card_univ]
    change Fintype.card (Multiplicative (ZMod p)) • pbC q x = 0
    rw [Fintype.card_multiplicative, ZMod.card, ← Nat.cast_smul_eq_nsmul (ZMod p),
      ZMod.natCast_self, zero_smul]
  · exact diff_pbC hq _

include hq in
lemma extendsAcross_of_pullback (r : ℕ) (a : Bool) {i : ℕ} (x : Cc p E i) (y : Cc p B i)
    (he : verticalBoundary i (x - pbC q y)) : extendsAcross r a i x := by
  cases i with
  | zero =>
    obtain rfl := sub_eq_zero.mp (show x - pbC q y = 0 from he)
    exact extendsAcross_of_zero r a _ (cyclicOp_pullback hq _ _)
  | succ i =>
    obtain ⟨z, hz⟩ := he
    cases r with
    | zero => trivial
    | succ r =>
      refine ⟨cyclicOp a i z, ?_, extendsAcross_of_zero r (!a) _ (cyclicOp_comp a z)⟩
      rw [← cyclicOp_dC, hz, map_sub, cyclicOp_pullback hq, sub_zero]

omit [MulAction (Cg p) E] [ContinuousConstSMul (Cg p) E] in
lemma verticalBoundary_pullback_iff {i : ℕ} (z : (cochains p E).cycles i)
    (w : (cochains p B).cycles i) :
    verticalBoundary i ((show Cc p E i from (cochains p E).iCycles i z) - pbC q ((cochains p B).iCycles i w)) ↔
      (cochains p E).homologyπ i z = coverPull (p := p) q i ((cochains p B).homologyπ i w) := by
  let c := HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap q) i w
  have h₁ : (cochains p E).iCycles i c = pbC q ((cochains p B).iCycles i w) := by
    unfold c
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    rfl
  have h₂ : (cochains p E).homologyπ i c =
      coverPull (p := p) q i ((cochains p B).homologyπ i w) := by
    change (cochains p E).homologyπ i
      (HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap q) i w) =
        TopCat.singularCohomologyMap q i ((cochains p B).homologyπ i w)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      HomologicalComplex.homologyπ_naturality]
  rw [← h₁, ← h₂]
  exact verticalBoundary_sub_iff z c

include hq in
theorem collapse_of_surjective_coverPull
    (hs : ∀ i, Function.Surjective (coverPull (p := p) q i)) : CyclicCollapse p E := by
  intro r _ a i x hx _
  let z := (cochains p E).moduleCatCyclesMk x (i + 1) (by simp) hx
  have hz : (cochains p E).iCycles i z = x := HomologicalComplex.iCycles_moduleCatCyclesMk ..
  obtain ⟨y, hy⟩ := hs i ((cochains p E).homologyπ i z)
  obtain ⟨w, rfl⟩ := (cochains p B).moduleCat_homologyπ_surjective i y
  have h := (verticalBoundary_pullback_iff (q := q) z w).mpr hy.symm
  rw [hz] at h
  exact extendsAcross_of_pullback hq _ _ x _ h

include hq hσ in
/-- If the cohomological action is trivial and all second-page representatives survive,
then restriction onto the total space of the cover is surjective. -/
theorem surjective_coverPull_of_collapse
    (htr : ∀ i, invariants p E i = ⊤) (hc : CyclicCollapse p E) (i : ℕ) :
    Function.Surjective (coverPull (p := p) q i) := by
  intro x
  obtain ⟨z, rfl⟩ := (cochains p E).moduleCat_homologyπ_surjective i x
  let u : Cc p E i := (cochains p E).iCycles i z
  have hu : dC u = 0 := (cochains p E).moduleCat_d_iCycles_apply i (i + 1) z
  have hz : (cochains p E).homologyπ i z ∈ invariants p E i := by rw [htr]; trivial
  have he : verticalBoundary i (cyclicOp true i u) := by
    have h' := (verticalBoundary_iff (correctionZ E false i z)).mpr
      ((correctionZ_class E false z).trans hz)
    rw [correctionZ_value] at h'
    exact h'
  obtain ⟨y, hy, hy'⟩ := strict_of_extendsAcross hq hσ true i u (hc.full hu he)
  obtain ⟨w, rfl⟩ := exists_pbC hq y hy
  have hdy := verticalBoundary_dC hy'
  rw [dC_sub, hu, zero_sub, neg_eq_zero] at hdy
  have hw : dC w = 0 := injective_pbC hq (by rw [pbC_dC, hdy, pbC_zero])
  let c := (cochains p B).moduleCatCyclesMk w (i + 1) (by simp) hw
  have hc' : (cochains p B).iCycles i c = w := HomologicalComplex.iCycles_moduleCatCyclesMk ..
  refine ⟨(cochains p B).homologyπ i c, ((verticalBoundary_pullback_iff z c).mp ?_).symm⟩
  rw [hc']
  exact hy'

end Cochains

section Borel

variable (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X]
  [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]

lemma coverPull_of_surjective_fiber {i : ℕ}
    (hs : Function.Surjective (fiberRestriction p X i)) :
    Function.Surjective (coverPull (p := p) (quotientMap p X) i) := by
  let u : TopCat.of X ⟶ Total p X :=
    TopCat.ofHom ⟨fun x => (universalGSpaceBasepoint (Cg p), x), continuous_const.prodMk continuous_id⟩
  let v : Total p X ⟶ TopCat.of X := TopCat.ofHom ContinuousMap.snd
  have e : u ≫ quotientMap p X = TopCat.ofHom (borelFiberIncl (Cg p) X) := rfl
  have e' : u ≫ v = 𝟙 _ := rfl
  have h : ∀ x, coverPull (p := p) u i (projXEquiv p X i x) = x := by
    intro x
    change TopCat.singularCohomologyMap (R := Fp p) (M := Fp p) (k := ZMod p) u i
      (TopCat.singularCohomologyMap v i x) = x
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, e',
      TopCat.singularCohomologyMap_id]
    rfl
  have hi : Function.Injective (coverPull (p := p) u i) := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := (projXEquiv p X i).surjective x
    obtain ⟨y, rfl⟩ := (projXEquiv p X i).surjective y
    rw [h, h] at hxy
    rw [hxy]
  intro x
  obtain ⟨y, hy⟩ := hs (coverPull (p := p) u i x)
  refine ⟨y, hi ?_⟩
  change TopCat.singularCohomologyMap (R := Fp p) (M := Fp p) (k := ZMod p) u i
    (TopCat.singularCohomologyMap (quotientMap p X) i y) = _
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, e]
  exact hy

/-- The periodic-resolution collapse criterion for total nonhomology to zero. -/
theorem surjective_iff_cyclicCollapse :
    (∀ i, Function.Surjective (fiberRestriction p X i)) ↔
      (∀ i, invariants p (TopCat.of X) i = ⊤) ∧ CyclicCollapse p (Total p X) := by
  constructor
  · intro h
    refine ⟨fun i => eq_top_iff.mpr fun x _ => (mem_invariants _ _ _).mpr fun g => ?_,
      collapse_of_surjective_coverPull (isCovering p X)
        (fun i => coverPull_of_surjective_fiber p X (h i))⟩
    exact ConcreteCategory.congr_hom (singularCohomologyMap_smulMap_eq_id_of_surjective
      (G := Cg p) (X := X) (Fp p) (ZMod p) (Fp p) i (h i) g) x
  · rintro ⟨h, hc⟩ i
    have ht (j : ℕ) : invariants p (Total p X) j = ⊤ := by
      refine eq_top_iff.mpr fun y _ => ?_
      obtain ⟨x, rfl⟩ := (projXEquiv p X j).surjective y
      refine (mem_invariants _ _ _).mpr fun g => ?_
      have hx : x ∈ invariants p (TopCat.of X) j := by rw [h]; trivial
      rw [projXEquiv_shift, (mem_invariants _ _ _).mp hx g]
    exact surjective_fiberRestriction p X
      (surjective_coverPull_of_collapse (isCovering p X) (normC_section p X) ht hc i)

/-- **tom Dieck III.(4.16)** in the cochain model of the cyclic resolution. -/
theorem betti_eq_iff_cyclicCollapse [T2Space X] {t : CyclicCohomologyRing.Coh p 2}
    (ht : t ≠ 0) {n : ℕ} (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i))
    (hfd : ∀ i, FiniteDimensional (ZMod p) (H p (TopCat.of X) i))
    (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X))) :
    bettiSum p (fixedSetSubMulAction (Cg p) X) n = bettiSum p X n ↔
      (∀ i, invariants p (TopCat.of X) i = ⊤) ∧ CyclicCollapse p (Total p X) :=
  (betti_eq_iff_surjective p X ht hX hfd htaut hfin).trans (surjective_iff_cyclicCollapse p X)

end Borel

end TopComb.BorelCyclicDegrees
