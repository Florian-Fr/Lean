module

public import TopComb.Cohomology.BorelInvariantCollapse

/-!
# Higher differentials on representatives for the periodic cyclic resolution

For `r ≥ 1`, an `(r+1)`st-page differential starts with a vertical cocycle of degree
`j+r`, passes through `r` successive primitives, and ends in vertical degree `j`.
We define it as a linear map on representatives, taking values modulo vertical
boundaries and images of earlier differentials. Changing the primitives does not
change this value. Its vanishing is equivalent to lifting one step further.

This computes vanishing of the higher differentials without choosing identifications of
the page subquotients with any particular implementation of the Serre spectral sequence.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelCyclicDegrees

open Volovikov.Periodicity

variable {p : ℕ} [Fact p.Prime] {E : TopCat.{0}} [MulAction (Cg p) E]
  [ContinuousConstSMul (Cg p) E]

/-- A representative for a page differential, from a column with operator `a` and
vertical degree `j + r` to a column `r + 1` places to the right, in vertical degree `j`. -/
def connects : (r : ℕ) → Bool → (j : ℕ) → Cc p E (j + r) → Cc p E j → Prop
  | 0, a, j, x, z => cyclicOp a j x = z
  | r + 1, a, j, x, z => ∃ y : Cc p E (j + r),
    dC y = cyclicOp a (j + (r + 1)) x ∧ connects r (!a) j y z

lemma connects_zero (r : ℕ) (a : Bool) (j : ℕ) : connects (p := p) (E := E) r a j 0 0 := by
  induction r generalizing a with
  | zero => exact map_zero _
  | succ r ih => exact ⟨0, dC_zero.trans (map_zero _).symm, ih (!a)⟩

variable {r : ℕ} {a : Bool} {j : ℕ} {x x' : Cc p E (j + r)} {z z' : Cc p E j}

lemma connects.add (h : connects r a j x z) (h' : connects r a j x' z') :
    connects r a j (x + x') (z + z') := by
  induction r generalizing a with
  | zero =>
    rw [connects, map_add]
    exact congrArg₂ (· + ·) h h'
  | succ r ih =>
    obtain ⟨y, hy, hy'⟩ := h
    obtain ⟨w, hw, hw'⟩ := h'
    exact ⟨y + w, by rw [dC_add, hy, hw, map_add], ih hy' hw'⟩

lemma connects.sub (h : connects r a j x z) (h' : connects r a j x' z') :
    connects r a j (x - x') (z - z') := by
  induction r generalizing a with
  | zero =>
    rw [connects, map_sub]
    exact congrArg₂ (· - ·) h h'
  | succ r ih =>
    obtain ⟨y, hy, hy'⟩ := h
    obtain ⟨w, hw, hw'⟩ := h'
    exact ⟨y - w, by rw [dC_sub, hy, hw, map_sub], ih hy' hw'⟩

lemma connects.smul (h : connects r a j x z) (c : ZMod p) :
    connects r a j (c • x) (c • z) := by
  induction r generalizing a with
  | zero =>
    rw [connects, map_smul]
    exact congrArg (c • ·) h
  | succ r ih =>
    obtain ⟨y, hy, hy'⟩ := h
    refine ⟨c • y, ?_, ih hy'⟩
    rw [map_smul, ← hy]
    exact Linear.comp_smul _ _ _ _ _ _

/-- The output of the differential on a vertical cocycle is a vertical cocycle. -/
lemma connects.closed (h : connects r a j x z) (hx : dC x = 0) : dC z = 0 := by
  have hh : dC (cyclicOp a (j + r) x) = 0 := by rw [← cyclicOp_dC, hx, map_zero]
  clear hx
  induction r generalizing a with
  | zero => rw [connects] at h; rwa [← h]
  | succ r ih =>
    obtain ⟨y, hy, hy'⟩ := h
    apply ih hy'
    rw [← cyclicOp_dC, hy]
    exact cyclicOp_comp a x

/-- A lift through `r` equations supplies precisely the data needed to evaluate
the next obstruction. -/
theorem extendsAcross_iff_connects (r : ℕ) (a : Bool) (j : ℕ) (x : Cc p E (j + r)) :
    extendsAcross r a (j + r) x ↔ ∃ z, connects r a j x z := by
  induction r generalizing a with
  | zero => exact ⟨fun _ => ⟨_, rfl⟩, fun _ => trivial⟩
  | succ r ih =>
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨z, hz⟩ := (ih _ y).mp h
      exact ⟨z, y, hy, hz⟩
    · rintro ⟨z, y, hy, hz⟩
      exact ⟨y, hy, (ih _ y).mpr ⟨z, hz⟩⟩

/-- One further lift exists precisely when some choice of the output is a boundary. -/
theorem extendsAcross_succ_iff_connects (r : ℕ) (a : Bool) (j : ℕ) (x : Cc p E (j + r)) :
    extendsAcross (r + 1) a (j + r) x ↔ ∃ z, connects r a j x z ∧ verticalBoundary j z := by
  induction r generalizing a with
  | zero =>
    rw [extendsAcross_one]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => (show cyclicOp a j x = _ from e).symm ▸ h⟩
  | succ r ih =>
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨z, hz, hz'⟩ := (ih _ y).mp h
      exact ⟨z, ⟨y, hy, hz⟩, hz'⟩
    · rintro ⟨z, ⟨y, hy, hz⟩, hz'⟩
      exact ⟨y, hy, (ih _ y).mpr ⟨z, hz, hz'⟩⟩

omit [Fact p.Prime] [MulAction (Cg p) E] [ContinuousConstSMul (Cg p) E] in
lemma verticalBoundary.add (h : verticalBoundary j z) (h' : verticalBoundary j z') :
    verticalBoundary j (z + z') := by
  cases j with
  | zero =>
    change z = 0 at h
    change z' = 0 at h'
    change z + z' = 0
    rw [h, h', add_zero]
  | succ j =>
    obtain ⟨u, rfl⟩ := h
    obtain ⟨v, rfl⟩ := h'
    exact ⟨u + v, dC_add u v⟩

omit [MulAction (Cg p) E] [ContinuousConstSMul (Cg p) E] in
lemma verticalBoundary.smul (h : verticalBoundary j z) (c : ZMod p) :
    verticalBoundary j (c • z) := by
  cases j with
  | zero =>
    change z = 0 at h
    rw [h, smul_zero]
    rfl
  | succ j =>
    obtain ⟨u, rfl⟩ := h
    exact ⟨c • u, Linear.comp_smul _ _ _ _ _ _⟩

/-- Page cycles on representatives. -/
def pageSource (r : ℕ) (a : Bool) (j : ℕ) :
    Submodule (ZMod p) (Cc p E (j + r)) where
  carrier := {x | dC x = 0 ∧ ∃ z, connects r a j x z}
  zero_mem' := ⟨dC_zero, 0, connects_zero _ _ _⟩
  add_mem' := by
    rintro x x' ⟨hx, z, hz⟩ ⟨hx', z', hz'⟩
    exact ⟨by rw [dC_add, hx, hx', add_zero], z + z', hz.add hz'⟩
  smul_mem' := by
    rintro c x ⟨hx, z, hz⟩
    refine ⟨?_, c • z, hz.smul c⟩
    exact (show dC (c • x) = c • dC x from Linear.comp_smul _ _ _ _ _ _).trans
      (by rw [hx, smul_zero])

/-- The ambiguity of an output: a vertical boundary plus the output of a shorter
sequence starting one column later. -/
def pageIncoming (r : ℕ) (a : Bool) (j : ℕ) : Submodule (ZMod p) (Cc p E j) where
  carrier := {z | ∃ w, connects r a j 0 w ∧ verticalBoundary j (z - w)}
  zero_mem' := by
    refine ⟨0, connects_zero _ _ _, ?_⟩
    rw [sub_zero]
    cases j with
    | zero => rfl
    | succ j => exact ⟨0, dC_zero⟩
  add_mem' := by
    rintro z z' ⟨w, h, he⟩ ⟨w', h', he'⟩
    have e := h.add h'
    rw [add_zero] at e
    exact ⟨w + w', e, by rw [add_sub_add_comm]; exact he.add he'⟩
  smul_mem' := by
    rintro c z ⟨w, h, he⟩
    have e := h.smul c
    rw [smul_zero] at e
    exact ⟨c • w, e, by rw [← smul_sub]; exact he.smul c⟩

lemma connects_from_zero (r : ℕ) (a : Bool) (j : ℕ) (w : Cc p E j) :
    connects (r + 1) a j 0 w ↔ ∃ y : Cc p E (j + r), dC y = 0 ∧ connects r (!a) j y w := by
  rw [connects, map_zero]

lemma connects.eq_mod_incoming (h : connects r a j x z) (h' : connects r a j x z') :
    (pageIncoming r a j).mkQ z = (pageIncoming r a j).mkQ z' := by
  have e := h.sub h'
  rw [sub_self] at e
  refine (Submodule.Quotient.eq _).mpr ⟨z - z', e, ?_⟩
  rw [sub_self]
  cases j with
  | zero => rfl
  | succ j => exact ⟨0, dC_zero⟩

/-- The differential `d_{r+1}` on cycle representatives. Its values lie in cochains of
vertical degree `j` modulo incoming boundaries. -/
def pageDifferential (r : ℕ) (a : Bool) (j : ℕ) :
    pageSource (p := p) (E := E) r a j →ₗ[ZMod p] Cc p E j ⧸ pageIncoming r a j where
  toFun x := (pageIncoming r a j).mkQ x.property.2.choose
  map_add' x y := by
    rw [← map_add]
    exact connects.eq_mod_incoming (x + y).property.2.choose_spec
      (x.property.2.choose_spec.add y.property.2.choose_spec)
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    exact connects.eq_mod_incoming (c • x).property.2.choose_spec
      (x.property.2.choose_spec.smul c)

theorem pageDifferential_apply (w : pageSource (p := p) (E := E) r a j)
    (h : connects r a j w z) :
    pageDifferential r a j w = (pageIncoming r a j).mkQ z :=
  connects.eq_mod_incoming w.property.2.choose_spec h

theorem pageDifferential_eq_zero_iff (w : pageSource (p := p) (E := E) r a j) :
    pageDifferential r a j w = 0 ↔ extendsAcross (r + 1) a (j + r) w.val := by
  obtain ⟨z, hz⟩ := w.property.2
  rw [pageDifferential_apply w hz, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    extendsAcross_succ_iff_connects]
  constructor
  · rintro ⟨v, hv, h⟩
    have e := hz.sub hv
    rw [sub_zero] at e
    exact ⟨z - v, e, h⟩
  · rintro ⟨v, hv, h⟩
    have e := hz.sub hv
    rw [sub_self] at e
    exact ⟨z - v, e, by rw [sub_sub_cancel]; exact h⟩

/-- Once the bottom of the first quadrant is reached there are no further obstructions. -/
lemma extendsAcross_below {i : ℕ} (hi : i < r) {y : Cc p E i} (h : extendsAcross r a i y) :
    extendsAcross (r + 1) a i y := by
  induction i generalizing r a with
  | zero =>
    cases r with
    | zero => omega
    | succ r => exact h
  | succ i ih =>
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨u, hu, hu'⟩ := h
      exact ⟨u, hu, ih (by omega) hu'⟩

/-- Collapse at the second page means precisely that every higher differential vanishes
on every representative in the cyclic double complex. -/
theorem cyclicCollapse_iff_differentials :
    CyclicCollapse p E ↔ ∀ r, 1 ≤ r → ∀ a j,
      pageDifferential (p := p) (E := E) r a j = 0 := by
  constructor
  · intro hc r hr a j
    refine LinearMap.ext fun w => (pageDifferential_eq_zero_iff w).mpr ?_
    exact hc r hr a _ _ w.property.1 ((extendsAcross_iff_connects _ _ _ _).mpr w.property.2)
  · intro h r hr a i y hy he
    by_cases hi : i < r
    · exact extendsAcross_below hi he
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [add_comm] at hj
    subst i
    let w : pageSource (p := p) (E := E) r a j :=
      ⟨y, hy, (extendsAcross_iff_connects _ _ _ _).mp he⟩
    exact (pageDifferential_eq_zero_iff w).mp (LinearMap.congr_fun (h r hr a j) w)

section Borel

open Volovikov.Periodicity (Cg Fp)

variable (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X]
  [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]

/-- **tom Dieck III.(4.16)**. Equality in the fixed point dimension bound is equivalent
to trivial action on cohomology and vanishing of all higher differentials in the periodic
cyclic resolution. -/
theorem betti_eq_iff_differentials [T2Space X] {t : CyclicCohomologyRing.Coh p 2}
    (ht : t ≠ 0) {n : ℕ} (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i))
    (hfd : ∀ i, FiniteDimensional (ZMod p) (H p (TopCat.of X) i))
    (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X))) :
    bettiSum p (fixedSetSubMulAction (Cg p) X) n = bettiSum p X n ↔
      (∀ i, invariants p (TopCat.of X) i = ⊤) ∧
      ∀ r, 1 ≤ r → ∀ a j, pageDifferential (p := p) (E := Total p X) r a j = 0 := by
  rw [betti_eq_iff_cyclicCollapse p X ht hX hfd htaut hfin, cyclicCollapse_iff_differentials]

end Borel

end TopComb.BorelCyclicDegrees
