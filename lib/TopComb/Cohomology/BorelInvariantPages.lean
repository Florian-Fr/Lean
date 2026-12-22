module

public import TopComb.Cohomology.BorelInvariantDifferentials

/-!
# Page subquotients of the cyclic double complex

We pass from cycle representatives to the actual page subquotients of the first-quadrant
periodic resolution. In column `k` the incoming boundaries use at most `k` preceding columns.
The outgoing differential `d_{r+1}` sends a class in bidegree `(k,j+r)` to one in
`(k+r+1,j)` by successive lifts. We verify independence of the representative and the
square-zero law.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelCyclicDegrees

open Volovikov.Periodicity

variable {p : ℕ} [Fact p.Prime] {E : TopCat.{0}} [MulAction (Cg p) E]
  [ContinuousConstSMul (Cg p) E]

/-- The horizontal operator is `g* - 1` in even columns and the norm in odd columns. -/
def columnOp (k : ℕ) : Bool := decide (k % 2 = 0)

lemma columnOp_succ (k : ℕ) : columnOp (k + 1) = !columnOp k := by
  unfold columnOp
  by_cases h : k % 2 = 0
  · simp [h, show (k + 1) % 2 ≠ 0 by omega]
  · simp [h, show (k + 1) % 2 = 0 by omega]

lemma columnOp_two (k : ℕ) : columnOp (k + 2) = columnOp k := by
  rw [columnOp_succ, columnOp_succ, Bool.not_not]

lemma connects.killed {r k j : ℕ} {x : Cc p E (j + r)} {z : Cc p E j}
    (h : connects r (columnOp k) j x z) :
    cyclicOp (columnOp (k + r + 1)) j z = 0 := by
  induction r generalizing k with
  | zero =>
    rw [connects] at h
    rw [← h, Nat.add_zero, columnOp_succ, cyclicOp_comp]
  | succ r ih =>
    obtain ⟨y, _, hy⟩ := h
    rw [← columnOp_succ] at hy
    rw [show k + (r + 1) + 1 = k + 1 + r + 1 by omega]
    exact ih hy

variable {r k i : ℕ} {a : Bool} {x y : Cc p E i}

lemma extendsAcross.add (h : extendsAcross r a i x) (h' : extendsAcross r a i y) :
    extendsAcross r a i (x + y) := by
  induction r generalizing a i with
  | zero => trivial
  | succ r ih =>
    cases i with
    | zero =>
      rw [extendsAcross] at h h' ⊢
      rw [map_add, h, h', add_zero]
    | succ i =>
      obtain ⟨u, hu, hu'⟩ := h
      obtain ⟨v, hv, hv'⟩ := h'
      exact ⟨u + v, by rw [dC_add, hu, hv, map_add], ih hu' hv'⟩

lemma extendsAcross.smul (h : extendsAcross r a i x) (c : ZMod p) :
    extendsAcross r a i (c • x) := by
  induction r generalizing a i with
  | zero => trivial
  | succ r ih =>
    cases i with
    | zero =>
      rw [extendsAcross] at h ⊢
      rw [map_smul, h, smul_zero]
    | succ i =>
      obtain ⟨u, hu, hu'⟩ := h
      refine ⟨c • u, ?_, ih hu'⟩
      rw [map_smul, ← hu]
      exact Linear.comp_smul _ _ _ _ _ _

/-- The vertical cocycles with `r` lifts in column `k`, at vertical degree `i`. -/
def pageCycles (r k i : ℕ) : Submodule (ZMod p) (Cc p E i) where
  carrier := {x | dC x = 0 ∧ extendsAcross r (columnOp k) i x}
  zero_mem' := ⟨dC_zero, extendsAcross_of_zero _ _ _ (map_zero _)⟩
  add_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, h'⟩
    exact ⟨by rw [dC_add, hx, hy, add_zero], h.add h'⟩
  smul_mem' := by
    rintro c x ⟨hx, h⟩
    exact ⟨(show dC (c • x) = c • dC x from Linear.comp_smul _ _ _ _ _ _).trans
      (by rw [hx, smul_zero]), h.smul c⟩

/-- Incoming boundaries use the previous `r` columns, truncated at column zero. -/
def pageBoundaries (r k i : ℕ) : Submodule (ZMod p) (Cc p E i) :=
  pageIncoming (min r k) (columnOp (k + 1 - min r k)) i

lemma pageBoundaries_target (r k j : ℕ) :
    pageBoundaries (p := p) (E := E) r (k + r + 1) j = pageIncoming r (columnOp k) j := by
  rw [pageBoundaries, min_eq_left (by omega), show k + r + 1 + 1 - r = k + 2 by omega,
    columnOp_two]

lemma extendsAcross_of_boundary (r : ℕ) (a : Bool) (h : verticalBoundary i x) :
    extendsAcross r a i x := by
  cases i with
  | zero =>
    change x = 0 at h
    rw [h]
    exact extendsAcross_of_zero _ _ _ (map_zero _)
  | succ i =>
    obtain ⟨u, rfl⟩ := h
    cases r with
    | zero => trivial
    | succ r =>
      exact ⟨cyclicOp a i u, (cyclicOp_dC a u).symm,
        extendsAcross_of_zero r _ _ (cyclicOp_comp a u)⟩

/-- Incoming boundaries survive all further lifts. -/
lemma pageBoundaries_le_cycles (r k i s : ℕ) :
    pageBoundaries (p := p) (E := E) r k i ≤ pageCycles s k i := by
  rintro x ⟨w, h, he⟩
  have hw := h.closed dC_zero
  have ho := h.killed
  rw [show k + 1 - min r k + min r k + 1 = k + 2 by omega, columnOp_two] at ho
  have hd := verticalBoundary_dC he
  rw [dC_sub, hw, sub_zero] at hd
  refine ⟨hd, ?_⟩
  have hh := (extendsAcross_of_boundary s (columnOp k) he).add
    (extendsAcross_of_zero s _ _ ho)
  rwa [sub_add_cancel] at hh

/-- The `(r+1)`st page at bidegree `(k,i)`. -/
abbrev CyclicPage (r k i : ℕ) :=
  (pageCycles (p := p) (E := E) r k i) ⧸
    (pageBoundaries r k i).comap (pageCycles r k i).subtype

/-- The class of a cycle on the page. -/
def pageClass (r k i : ℕ) :
    pageCycles (p := p) (E := E) r k i →ₗ[ZMod p] CyclicPage (p := p) (E := E) r k i :=
  ((pageBoundaries r k i).comap (pageCycles r k i).subtype).mkQ

lemma pageClass_eq_zero (x : pageCycles (p := p) (E := E) r k i) :
    pageClass r k i x = 0 ↔ x.val ∈ pageBoundaries r k i :=
  Submodule.Quotient.mk_eq_zero _

variable {j : ℕ}

/-- Evaluate an output in the target page. -/
def outputClass (x : pageCycles (p := p) (E := E) r k (j + r)) {z : Cc p E j}
    (h : connects r (columnOp k) j x.val z) : CyclicPage (p := p) (E := E) r (k + r + 1) j :=
  pageClass _ _ _ ⟨z, h.closed x.property.1, extendsAcross_of_zero r _ _ h.killed⟩

lemma outputClass_eq (x : pageCycles (p := p) (E := E) r k (j + r)) {z z' : Cc p E j}
    (h : connects r (columnOp k) j x.val z) (h' : connects r (columnOp k) j x.val z') :
    outputClass x h = outputClass x h' := by
  apply (Submodule.Quotient.eq _).mpr
  change z - z' ∈ pageBoundaries r (k + r + 1) j
  rw [pageBoundaries_target]
  exact (Submodule.Quotient.eq _).mp (h.eq_mod_incoming h')

lemma pageCycles_output (x : pageCycles (p := p) (E := E) r k (j + r)) :
    ∃ z, connects r (columnOp k) j x.val z :=
  (extendsAcross_iff_connects r (columnOp k) j x.val).mp x.property.2

/-- Differential from cycle representatives into the target page. -/
def outputMap (r k j : ℕ) :
    pageCycles (p := p) (E := E) r k (j + r) →ₗ[ZMod p]
      CyclicPage (p := p) (E := E) r (k + r + 1) j where
  toFun x := outputClass x (pageCycles_output x).choose_spec
  map_add' x y := by
    refine (outputClass_eq _ _ ((pageCycles_output x).choose_spec.add
      (pageCycles_output y).choose_spec)).trans ?_
    unfold outputClass
    rw [← map_add]
    rfl
  map_smul' c x := by
    refine (outputClass_eq _ _ ((pageCycles_output x).choose_spec.smul c)).trans ?_
    unfold outputClass
    rw [RingHom.id_apply, ← map_smul]
    rfl

lemma outputMap_eq_zero_iff (x : pageCycles (p := p) (E := E) r k (j + r)) :
    outputMap r k j x = 0 ↔ extendsAcross (r + 1) (columnOp k) (j + r) x.val := by
  let w : pageSource (p := p) (E := E) r (columnOp k) j :=
    ⟨x, x.property.1, pageCycles_output x⟩
  have h := (pageCycles_output x).choose_spec
  change outputClass x h = 0 ↔ _
  unfold outputClass
  rw [pageClass_eq_zero, pageBoundaries_target]
  exact (Submodule.Quotient.mk_eq_zero _).symm.trans
    (Iff.trans (Iff.of_eq (congrArg (· = 0) (pageDifferential_apply w h).symm)) (pageDifferential_eq_zero_iff w))

/-- The differential `d_{r+1}` on the subquotients of the cyclic resolution. -/
def cyclicDifferential (r k j : ℕ) :
    CyclicPage (p := p) (E := E) r k (j + r) →ₗ[ZMod p]
      CyclicPage (p := p) (E := E) r (k + r + 1) j :=
  ((pageBoundaries r k (j + r)).comap (pageCycles r k (j + r)).subtype).liftQ
    (outputMap r k j) (by
      intro x hx
      exact (outputMap_eq_zero_iff x).mpr
        ((pageBoundaries_le_cycles r k (j + r) (r + 1)) hx).2)

theorem cyclicDifferential_apply (x : pageCycles (p := p) (E := E) r k (j + r))
    {z : Cc p E j} (h : connects r (columnOp k) j x.val z) :
    cyclicDifferential r k j (pageClass r k (j + r) x) = outputClass x h := by
  rw [cyclicDifferential, pageClass, Submodule.mkQ_apply, Submodule.liftQ_apply]
  exact outputClass_eq x (pageCycles_output x).choose_spec h

theorem cyclicDifferential_eq_zero_iff (x : pageCycles (p := p) (E := E) r k (j + r)) :
    cyclicDifferential r k j (pageClass r k (j + r) x) = 0 ↔
      extendsAcross (r + 1) (columnOp k) (j + r) x.val := by
  rw [cyclicDifferential, pageClass, Submodule.mkQ_apply, Submodule.liftQ_apply]
  exact outputMap_eq_zero_iff x

/-- Two consecutive differentials compose to zero. -/
theorem cyclicDifferential_comp (r k j : ℕ) :
    (cyclicDifferential (p := p) (E := E) r (k + r + 1) j).comp
      (cyclicDifferential r k (j + r)) = 0 := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨x, rfl⟩ := (show Function.Surjective
    (pageClass (p := p) (E := E) r k (j + r + r)) from Submodule.mkQ_surjective _) w
  obtain ⟨z, hz⟩ := pageCycles_output x
  rw [LinearMap.comp_apply, cyclicDifferential_apply x hz, LinearMap.zero_apply]
  unfold outputClass
  exact (cyclicDifferential_eq_zero_iff _).mpr (extendsAcross_of_zero _ _ _ hz.killed)

/-- Vanishing on all page subquotients is equivalent to the lift condition on cocycles. -/
theorem cyclicCollapse_iff_pages :
    CyclicCollapse p E ↔ ∀ r, 1 ≤ r → ∀ k j,
      cyclicDifferential (p := p) (E := E) r k j = 0 := by
  constructor
  · intro h r hr k j
    refine LinearMap.ext fun w => ?_
    obtain ⟨x, rfl⟩ := (show Function.Surjective
      (pageClass (p := p) (E := E) r k (j + r)) from Submodule.mkQ_surjective _) w
    exact (cyclicDifferential_eq_zero_iff x).mpr (h r hr _ _ _ x.property.1 x.property.2)
  · intro h
    refine cyclicCollapse_iff_differentials.mpr fun r hr a j => LinearMap.ext fun x => ?_
    obtain ⟨k, rfl⟩ : ∃ k, columnOp k = a := by
      cases a with
      | false => exact ⟨1, rfl⟩
      | true => exact ⟨0, rfl⟩
    let y : pageCycles (p := p) (E := E) r k (j + r) :=
      ⟨x, x.property.1, (extendsAcross_iff_connects _ _ _ _).mpr x.property.2⟩
    exact (pageDifferential_eq_zero_iff x).mpr ((cyclicDifferential_eq_zero_iff y).mp
      (LinearMap.congr_fun (h r hr k j) _))

/-- **tom Dieck III.(4.16)**, with collapse formulated on the page subquotients of the
periodic cyclic double complex. -/
theorem betti_eq_iff_pages (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X]
    [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X] [T2Space X]
    {t : CyclicCohomologyRing.Coh p 2} (ht : t ≠ 0) {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i))
    (hfd : ∀ i, FiniteDimensional (ZMod p) (H p (TopCat.of X) i))
    (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X))) :
    bettiSum p (fixedSetSubMulAction (Cg p) X) n = bettiSum p X n ↔
      (∀ i, invariants p (TopCat.of X) i = ⊤) ∧
      ∀ r, 1 ≤ r → ∀ k j, cyclicDifferential (p := p) (E := Total p X) r k j = 0 := by
  rw [betti_eq_iff_cyclicCollapse p X ht hX hfd htaut hfin, cyclicCollapse_iff_pages]

end TopComb.BorelCyclicDegrees
