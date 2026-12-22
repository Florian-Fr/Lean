module

public import TopComb.Cohomology.BorelInvariantPages

/-!
# Successive pages in the periodic cyclic resolution

Taking cohomology with respect to `d_{r+1}` gives the next page. We check the kernel and image
on representatives, including the two edges at which a source or target bidegree falls outside
the first quadrant. The comparison is induced by the identity on surviving cocycles.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelCyclicDegrees

open Volovikov.Periodicity

variable {p : ℕ} [Fact p.Prime] {E : TopCat.{0}} [MulAction (Cg p) E]
  [ContinuousConstSMul (Cg p) E]

lemma extendsAcross.prev {r i : ℕ} {a : Bool} {x : Cc p E i}
    (h : extendsAcross (r + 1) a i x) : extendsAcross r a i x := by
  induction r generalizing a i with
  | zero => trivial
  | succ r ih =>
    cases i with
    | zero => exact h
    | succ i =>
      obtain ⟨y, hy, hy'⟩ := h
      exact ⟨y, hy, ih hy'⟩

lemma pageCycles_step (r k i : ℕ) :
    pageCycles (p := p) (E := E) (r + 1) k i ≤ pageCycles r k i :=
  fun _ h => ⟨h.1, h.2.prev⟩

lemma pageBoundaries_step (r k i : ℕ) :
    pageBoundaries (p := p) (E := E) r k i ≤ pageBoundaries (r + 1) k i := by
  by_cases hk : k ≤ r
  · rw [pageBoundaries, pageBoundaries, min_eq_right hk, min_eq_right (by omega)]
  · rw [pageBoundaries, pageBoundaries, min_eq_left (by omega), min_eq_left (by omega)]
    rintro x ⟨w, hw, he⟩
    refine ⟨w, (connects_from_zero _ _ _ _).mpr ⟨0, dC_zero, ?_⟩, he⟩
    rw [← columnOp_succ, show k + 1 - (r + 1) + 1 = k + 1 - r by omega]
    exact hw

/-- The subspace represented by a submodule of vertical cochains. -/
def pagePart (r k i : ℕ) (U : Submodule (ZMod p) (Cc p E i)) :
    Submodule (ZMod p) (CyclicPage (p := p) (E := E) r k i) :=
  (U.comap (pageCycles r k i).subtype).map (pageClass r k i)

lemma pageClass_mem_part {r k i : ℕ} {U : Submodule (ZMod p) (Cc p E i)}
    (h : pageBoundaries r k i ≤ U) (x : pageCycles (p := p) (E := E) r k i) :
    pageClass r k i x ∈ pagePart r k i U ↔ x.val ∈ U := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hd : x.val - y.val ∈ pageBoundaries r k i := (pageClass_eq_zero (x - y)).mp
      (by rw [map_sub, he, sub_self])
    have := U.add_mem (h hd) (show y.val ∈ U from hy)
    rwa [sub_add_cancel] at this
  · exact fun hx => ⟨x, hx, rfl⟩

/-- The kernel of the outgoing differential, including the rows with no outgoing map. -/
def outgoingKernel (r k i : ℕ) : Submodule (ZMod p) (CyclicPage (p := p) (E := E) r k i) :=
  pagePart r k i (pageCycles (r + 1) k i)

/-- The image of the incoming differential, including the columns with no incoming map. -/
def incomingImage (r k i : ℕ) : Submodule (ZMod p) (CyclicPage (p := p) (E := E) r k i) :=
  pagePart r k i (pageBoundaries (r + 1) k i)

lemma outgoingKernel_eq_ker (r k j : ℕ) :
    outgoingKernel (p := p) (E := E) r k (j + r) =
      LinearMap.ker (cyclicDifferential r k j) := by
  ext w
  obtain ⟨x, rfl⟩ := (show Function.Surjective
    (pageClass (p := p) (E := E) r k (j + r)) from Submodule.mkQ_surjective _) w
  rw [outgoingKernel, pageClass_mem_part (pageBoundaries_le_cycles _ _ _ _), LinearMap.mem_ker,
    cyclicDifferential_eq_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨x.property.1, h⟩⟩

lemma outgoingKernel_eq_top {r i : ℕ} (k : ℕ) (hi : i < r) :
    outgoingKernel (p := p) (E := E) r k i = ⊤ := by
  refine eq_top_iff.mpr fun w _ => ?_
  obtain ⟨x, rfl⟩ := (show Function.Surjective
    (pageClass (p := p) (E := E) r k i) from Submodule.mkQ_surjective _) w
  exact ⟨x, ⟨x.property.1, extendsAcross_below hi x.property.2⟩, rfl⟩

lemma incomingImage_eq_bot {r k : ℕ} (i : ℕ) (hk : k ≤ r) :
    incomingImage (p := p) (E := E) r k i = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  apply (pageClass_eq_zero _).mpr
  change x.val ∈ pageBoundaries (r + 1) k i at hx
  rw [pageBoundaries, min_eq_right hk]
  rwa [pageBoundaries, min_eq_right (by omega)] at hx

lemma pageBoundaries_next_iff {r k j : ℕ} (x : Cc p E j) :
    x ∈ pageBoundaries (r + 1) (k + r + 1) j ↔
      ∃ (w : Cc p E j), (∃ y : Cc p E (j + r), dC y = 0 ∧ connects r (columnOp k) j y w) ∧
        verticalBoundary j (x - w) := by
  rw [pageBoundaries, min_eq_left (by omega), show k + r + 1 + 1 - (r + 1) = k + 1 by omega]
  change (∃ w, connects (r + 1) (columnOp (k + 1)) j 0 w ∧ verticalBoundary j (x - w)) ↔ _
  simp only [connects_from_zero, columnOp_succ, Bool.not_not]

lemma incomingImage_eq_range (r k j : ℕ) :
    incomingImage (p := p) (E := E) r (k + r + 1) j =
      LinearMap.range (cyclicDifferential r k j) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, ⟨y, hy, e⟩, he⟩ := (pageBoundaries_next_iff (r := r) (k := k) x.val).mp hx
    let u : pageCycles (p := p) (E := E) r k (j + r) :=
      ⟨y, hy, (extendsAcross_iff_connects _ _ _ _).mpr ⟨w, e⟩⟩
    refine ⟨pageClass _ _ _ u, ?_⟩
    rw [cyclicDifferential_apply u e]
    symm
    apply (Submodule.Quotient.eq _).mpr
    change x.val - w ∈ pageBoundaries r (k + r + 1) j
    rw [pageBoundaries_target]
    exact ⟨0, connects_zero _ _ _, by rw [sub_zero]; exact he⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := (show Function.Surjective
      (pageClass (p := p) (E := E) r k (j + r)) from Submodule.mkQ_surjective _) x
    obtain ⟨w, hw⟩ := pageCycles_output u
    rw [cyclicDifferential_apply u hw, outputClass, incomingImage,
      pageClass_mem_part (pageBoundaries_step _ _ _), pageBoundaries_next_iff]
    refine ⟨w, ⟨u, u.property.1, hw⟩, ?_⟩
    change verticalBoundary j (w - w)
    rw [sub_self]
    cases j with
    | zero => rfl
    | succ j => exact ⟨0, dC_zero⟩

/-- The image lies in the kernel at every bidegree, also at the two edges. -/
lemma incomingImage_le_kernel (r k i : ℕ) :
    incomingImage (p := p) (E := E) r k i ≤ outgoingKernel r k i := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, pageBoundaries_le_cycles _ _ _ _ hx, rfl⟩

/-- Cohomology of the page in bidegree `(k,i)`. -/
abbrev PageCohomology (r k i : ℕ) :=
  ↥(outgoingKernel (p := p) (E := E) r k i) ⧸
    (incomingImage (p := p) (E := E) r k i).comap (outgoingKernel (p := p) (E := E) r k i).subtype

/-- A surviving representative determines a cohomology class of the current page. -/
def nextClass (r k i : ℕ) :
    pageCycles (p := p) (E := E) (r + 1) k i →ₗ[ZMod p]
      PageCohomology (p := p) (E := E) r k i :=
  let f := Submodule.inclusion (pageCycles_step (p := p) (E := E) r k i)
  let Z := outgoingKernel (p := p) (E := E) r k i
  ((incomingImage (p := p) (E := E) r k i).comap Z.subtype).mkQ.comp
    (((pageClass r k i).comp f).codRestrict Z (fun x => ⟨f x, x.property, rfl⟩))

lemma nextClass_surjective (r k i : ℕ) :
    Function.Surjective (nextClass (p := p) (E := E) r k i) := by
  intro x
  obtain ⟨⟨y, hy⟩, rfl⟩ := ((incomingImage (p := p) (E := E) r k i).comap
    (outgoingKernel (p := p) (E := E) r k i).subtype).mkQ_surjective x
  obtain ⟨u, hu, rfl⟩ := hy
  exact ⟨⟨u, hu⟩, rfl⟩

lemma ker_nextClass (r k i : ℕ) :
    LinearMap.ker (nextClass (p := p) (E := E) r k i) =
      (pageBoundaries (r + 1) k i).comap (pageCycles (r + 1) k i).subtype := by
  ext x
  unfold nextClass
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  let y := Submodule.inclusion (pageCycles_step (p := p) (E := E) r k i) x
  exact pageClass_mem_part (pageBoundaries_step (p := p) (E := E) r k i) y

/-- The next page is the cohomology of the current page, with the kernel and image
identified by `outgoingKernel_eq_ker`, `incomingImage_eq_range` and their edge cases. -/
def nextPageEquiv (r k i : ℕ) :
    CyclicPage (p := p) (E := E) (r + 1) k i ≃ₗ[ZMod p]
      PageCohomology (p := p) (E := E) r k i :=
  (Submodule.quotEquivOfEq _ _ (ker_nextClass (p := p) (E := E) r k i).symm).trans
    ((nextClass (p := p) (E := E) r k i).quotKerEquivOfSurjective (nextClass_surjective r k i))

theorem nextPageEquiv_apply {r k i : ℕ}
    (x : pageCycles (p := p) (E := E) (r + 1) k i) :
    nextPageEquiv r k i (pageClass (r + 1) k i x) = nextClass (p := p) (E := E) r k i x := by
  rw [nextPageEquiv, LinearEquiv.trans_apply, pageClass, Submodule.mkQ_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-! ## The edge of the resolution -/

/-- Read a class in column zero as ordinary cohomology of the total space. -/
def edgeMap (r i : ℕ) : pageCycles (p := p) (E := E) r 0 i →ₗ[ZMod p] H p E i :=
  classFamily (pageCycles r 0 i).subtype (fun x => x.property.1)

/-- The column-zero boundaries are precisely the vertical boundaries on every page. -/
lemma mem_edge_boundaries (r i : ℕ) (x : Cc p E i) :
    x ∈ pageBoundaries r 0 i ↔ verticalBoundary i x := by
  rw [pageBoundaries, min_eq_right (Nat.zero_le r)]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [connects, map_zero] at hw
    rwa [← hw, sub_zero] at h
  · exact fun h => ⟨0, connects_zero _ _ _, by rwa [sub_zero]⟩

lemma edgeMap_cycle {r i : ℕ} (x : pageCycles (p := p) (E := E) r 0 i)
    (z : (cochains p E).cycles i) (hz : (cochains p E).iCycles i z = x.val) :
    edgeMap r i x = (cochains p E).homologyπ i z := by
  unfold edgeMap classFamily
  rw [LinearMap.comp_apply]
  exact congrArg ((cochains p E).homologyπ i) ((cochains p E).moduleCat_iCycles_injective _
    ((cycleFamily_apply _ _ x).trans hz.symm))

lemma edgeMap_ker (r i : ℕ) :
    LinearMap.ker (edgeMap (p := p) (E := E) r i) =
      (pageBoundaries r 0 i).comap (pageCycles r 0 i).subtype := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_comap, mem_edge_boundaries]
  let z := (cochains p E).moduleCatCyclesMk x.val (i + 1) (by simp) x.property.1
  have hz : (cochains p E).iCycles i z = x.val := HomologicalComplex.iCycles_moduleCatCyclesMk ..
  rw [edgeMap_cycle x z hz]
  have h := verticalBoundary_iff z
  rw [hz] at h
  exact h.symm

/-- The edge at any stage identifies with a subspace of ordinary cohomology. -/
def edgeEquiv (r i : ℕ) :
    CyclicPage (p := p) (E := E) r 0 i ≃ₗ[ZMod p]
      LinearMap.range (edgeMap (p := p) (E := E) r i) :=
  (Submodule.quotEquivOfEq _ _ (edgeMap_ker (p := p) (E := E) r i).symm).trans
    (edgeMap r i).quotKerEquivRange

lemma edgeMap_mem_iff (r i : ℕ) (z : (cochains p E).cycles i) :
    (cochains p E).homologyπ i z ∈ LinearMap.range (edgeMap r i) ↔
      extendsAcross r true i ((cochains p E).iCycles i z) := by
  constructor
  · rintro ⟨x, h⟩
    let w := (cochains p E).moduleCatCyclesMk x.val (i + 1) (by simp) x.property.1
    have hw : (cochains p E).iCycles i w = x.val := HomologicalComplex.iCycles_moduleCatCyclesMk ..
    have he := (verticalBoundary_sub_iff z w).mpr (h.symm.trans (edgeMap_cycle x w hw))
    rw [hw] at he
    have h' := (extendsAcross_of_boundary r true he).add x.property.2
    erw [sub_add_cancel] at h'
    exact h'
  · intro h
    let x : pageCycles (p := p) (E := E) r 0 i :=
      ⟨(cochains p E).iCycles i z, (cochains p E).moduleCat_d_iCycles_apply _ (i + 1) z, h⟩
    exact ⟨x, edgeMap_cycle x z rfl⟩

/-- The second-page edge is the invariant subspace. -/
theorem secondPage_edge (i : ℕ) :
    LinearMap.range (edgeMap (p := p) (E := E) 1 i) = invariants p E i := by
  ext y
  obtain ⟨z, rfl⟩ := (cochains p E).moduleCat_homologyπ_surjective i y
  erw [edgeMap_mem_iff, extendsAcross_one]
  have h := verticalBoundary_iff (correctionZ E false i z)
  rw [correctionZ_value, correctionZ_class] at h
  exact h

/-- The limiting edge is the image of pullback from the quotient. -/
theorem stablePage_edge {B : TopCat.{0}} {q : E ⟶ B} (hq : IsQuotientCoveringMap q (Cg p))
    {σ : Cc p E 0} (hσ : normC σ = one E) (i : ℕ) :
    LinearMap.range (edgeMap (p := p) (E := E) (i + 1) i) =
      LinearMap.range (coverPull (p := p) q i) := by
  ext y
  obtain ⟨z, rfl⟩ := (cochains p E).moduleCat_homologyπ_surjective i y
  rw [edgeMap_mem_iff]
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := strict_of_extendsAcross hq hσ true i _ h
    obtain ⟨x, rfl⟩ := exists_pbC hq u hu
    have hd := verticalBoundary_dC he
    have hz : dC ((cochains p E).iCycles i z) = 0 :=
      (cochains p E).moduleCat_d_iCycles_apply i (i + 1) z
    erw [dC_sub, hz, zero_sub, neg_eq_zero] at hd
    have hx : dC x = 0 := injective_pbC hq (by rw [pbC_dC, hd, pbC_zero])
    let w := (cochains p B).moduleCatCyclesMk x (i + 1) (by simp) hx
    have hw : (cochains p B).iCycles i w = x := HomologicalComplex.iCycles_moduleCatCyclesMk ..
    refine ⟨(cochains p B).homologyπ i w, ((verticalBoundary_pullback_iff z w).mp ?_).symm⟩
    rw [hw]
    exact he
  · rintro ⟨x, hx⟩
    obtain ⟨w, rfl⟩ := (cochains p B).moduleCat_homologyπ_surjective i x
    exact extendsAcross_of_pullback hq _ _ _ _ ((verticalBoundary_pullback_iff z w).mpr hx.symm)

end TopComb.BorelCyclicDegrees
