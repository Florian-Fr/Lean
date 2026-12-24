module

public import TopComb.ClassifyingSpaces.CircleActions.ReducedCohomology

/-!
# Cohomology spheres with circle action

Let `K` be a field and let the circle `G = S¹` act on a space `X` with the cohomology of `Sⁿ`. If
there is a fixed point, then the reduced Borel cohomology `H^*_G(X; K)/H^*(BG; K)` is a free
`H^*(BG; K)`-module on a class of degree `n` that restricts to a generator of the reduced group
`H^n(X; K)` of the fibre. This class is the Thom class of T. tom Dieck, *Transformation Groups*,
de Gruyter 1987, III.4, p. 203.

* `TopComb.CircleEuler.IsSphere`: the condition on the cohomology groups;
* `TopComb.CircleEuler.IsSphere.thom`: the Thom isomorphism `H̃^n(X; K) ≅ H̃^n_G(X; K)`;
* `TopComb.CircleEuler.baseAction`: the action of `H^*(BG; K)`;
* `TopComb.CircleEuler.IsSphere.bijective_baseAction`: the module is free on a Thom class;
* `TopComb.CircleEuler.IsSphere.thom_natural`: naturality;
* `TopComb.CircleEuler.IsSphere.degree`: degrees of maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti MulAction Topology Module

namespace TopComb.CircleEuler

open CircleBorel CircleNumeration

/-- The inclusion of a homogeneous part into the cohomology ring is injective. -/
theorem injective_cohomologyOf (K : Type) [CommRing K] (X : TopCat.{0}) (n : ℕ) :
    Function.Injective (cohomologyOf (K := K) (X := X) n) :=
  DirectSum.of_injective (β := CohomologyGroup K X) n

/-! ### The action of the cohomology of the classifying space -/

section Action

variable {K : Type} [CommRing K] {X Y : Type} [TopologicalSpace X] [MulAction Circle X]
  [TopologicalSpace Y] [MulAction Circle Y] {a b c : ℕ}

/-- The product of a class of `BG` with a reduced class of `X_G`. -/
def baseActionOf (h : a + b = c) (e : BaseGroup K a) :
    ReducedBorel K X b →ₗ[K] ReducedBorel K X c :=
  Submodule.mapQ _ _ (cohomologyCup h (basePull K X a e)) (by
    rintro _ ⟨w, rfl⟩
    exact ⟨cohomologyCup h e w, cohomologyMap_cup _ h e w⟩)

/-- **The action of** `H^*(BG; K)` on the reduced Borel cohomology `H^*_G(X; K)/H^*(BG; K)`. -/
def baseAction (h : a + b = c) :
    BaseGroup K a →ₗ[K] ReducedBorel K X b →ₗ[K] ReducedBorel K X c where
  toFun := baseActionOf h
  map_add' e e' := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    refine congrArg (Submodule.mkQ (LinearMap.range (basePull K X c))) ?_
    rw [map_add, map_add, LinearMap.add_apply]
  map_smul' s e := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    refine congrArg (Submodule.mkQ (LinearMap.range (basePull K X c))) ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- The action is natural for equivariant maps. -/
theorem baseAction_natural (f : EquivariantMap Circle X Y) (h : a + b = c) (e : BaseGroup K a)
    (y : ReducedBorel K Y b) :
    reducedBorelPull f c (baseAction h e y) = baseAction h e (reducedBorelPull f b y) := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  refine congrArg (Submodule.mkQ (LinearMap.range (basePull K X c))) ?_
  refine (cohomologyMap_cup (TopCat.ofHom (borelInduced f)) h (basePull K Y a e) y).trans ?_
  exact congrArg (fun z ↦ cohomologyCup h z (borelPull f b y)) (borelPull_basePull f e)

/-- The unit of `H^*(BG; K)` acts as the identity. -/
theorem baseAction_one (h : 0 + b = b) (y : ReducedBorel K X b) :
    baseAction h cohomologyOne y = y := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  refine congrArg (Submodule.mkQ (LinearMap.range (basePull K X b))) ?_
  rw [basePull_one, cohomologyCup_one_left]

/-- The action commutes with the multiplication by `t`. -/
theorem baseAction_baseChernCup (h : a + b = c) (e : BaseGroup K a) (y : ReducedBorel K X b) :
    baseAction (show a + 2 + b = c + 2 by omega) (baseChernCup K a e) y =
      reducedChernCup K X c (baseAction h e y) := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  refine congrArg (Submodule.mkQ (LinearMap.range (basePull K X (c + 2)))) ?_
  apply injective_cohomologyOf
  rw [← cohomologyOf_mul (show a + 2 + b = c + 2 by omega), cohomologyOf_chernCup,
    basePull_baseChernCup, cohomologyOf_chernCup, ← cohomologyOf_mul h, mul_assoc]

end Action

/-! ### Cohomology spheres -/

variable (K : Type) [Field K]

/-- The space `X` has the cohomology of the sphere `Sⁿ` with coefficients in the field `K`. -/
def IsSphere (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  finrank K (OrdinaryGroup K X 0) = (if n = 0 then 2 else 1) ∧
    (0 < n → finrank K (OrdinaryGroup K X n) = 1) ∧
      ∀ i, 0 < i → i ≠ n → Subsingleton (OrdinaryGroup K X i)

section FixedPoint

variable {X : Type} [TopologicalSpace X] [MulAction Circle X]

/-- If there is a fixed point, the pullback `H^*(BG; K) → H^*_G(X; K)` is injective. -/
theorem injective_basePull (hX : (fixedPoints Circle X).Nonempty) (i : ℕ) :
    Function.Injective (basePull K X i) := by
  obtain ⟨x, hx⟩ := hX
  let s : C(MilnorJoin.Base Circle, Base X) := MilnorJoin.onOrbits
    (⟨fun e ↦ (e, x), by fun_prop⟩ : C(MilnorJoin Circle, MilnorJoin Circle × X))
      fun g e ↦ Prod.ext rfl (hx g).symm
  have h : TopCat.ofHom s ≫ TopCat.ofHom (baseProj X) = 𝟙 _ :=
    TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
  refine Function.LeftInverse.injective (g := cohomologyMap (TopCat.ofHom s) i) fun w ↦ ?_
  refine (cohomologyMap_comp (TopCat.ofHom s) (TopCat.ofHom (baseProj X)) i w).symm.trans ?_
  rw [h]
  exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ i) w

end FixedPoint

section Exact

variable {K} {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]

omit [ContinuousSMul Circle X] in
/-- Constant classes come from `BG`. -/
theorem exists_toFiber_basePull {i : ℕ} {x : OrdinaryGroup K X i} (hx : x ∈ constants K X i) :
    ∃ w, toFiber K X i (basePull K X i w) = x := by
  by_cases hi : i = 0
  · subst hi
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨a • cohomologyOne, by rw [map_smul, map_smul, basePull_one, toFiber_one]⟩
  · exact ⟨0, by rw [map_zero, map_zero, (mem_constants_iff hi).1 hx]⟩

/-- In degrees zero and one the restriction to the fibre is injective on reduced groups. -/
theorem injective_reducedFiber {i : ℕ} (hi : i < 2) : Function.Injective (reducedFiber K X i) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨w, hw⟩ := exists_toFiber_basePull ((Submodule.Quotient.mk_eq_zero _).1 hx)
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨w, injective_toFiber K X hi hw⟩

/-- A reduced class that vanishes on the fibre is a multiple of `t`. -/
theorem exists_reducedChernCup_eq {i : ℕ} {x : ReducedBorel K X (i + 2)}
    (hx : reducedFiber K X (i + 2) x = 0) : ∃ y, reducedChernCup K X i y = x := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨w, hw⟩ := exists_toFiber_basePull ((Submodule.Quotient.mk_eq_zero _).1 hx)
  obtain ⟨y, hy⟩ := (exact_chernCup_toFiber K X i (x - basePull K X (i + 2) w)).1 (by
    rw [map_sub, hw, sub_self])
  refine ⟨Submodule.Quotient.mk y, (Submodule.Quotient.eq _).2 ⟨-w, ?_⟩⟩
  rw [hy, map_neg]
  abel

/-- If `H^{i+1}(X; K) = 0`, then the multiplication by `t` on `H^i_G(X; K)` is injective. -/
theorem injective_chernCup {i : ℕ} (hi : Subsingleton (OrdinaryGroup K X (i + 1))) :
    Function.Injective (chernCup K X i) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (exact_gysinDelta_chernCup K X i x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

/-- If the reduced group `H̃^{i+2}(X; K)` vanishes and `t` acts injectively on `H^i_G(X; K)`, then
`t : H̃^i_G(X; K) → H̃^{i+2}_G(X; K)` is bijective. -/
theorem bijective_reducedChernCup {i : ℕ} (hi : Subsingleton (Reduced K X (i + 2)))
    (hinj : Function.Injective (chernCup K X i)) :
    Function.Bijective (reducedChernCup K X i) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun x ↦
    exists_reducedChernCup_eq (Subsingleton.elim _ _)⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
  obtain ⟨w, rfl⟩ := (bijective_baseChernCup K i).2 w
  rw [basePull_baseChernCup] at hw
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨w, hinj hw⟩

end Exact

namespace IsSphere

variable {K} {X : Type} [TopologicalSpace X] {n : ℕ} (h : IsSphere K X n)

include h

/-- A cohomology sphere is nonempty. -/
theorem nonempty : Nonempty X := by
  by_contra he
  have := not_nonempty_iff.1 he
  have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty
    (ModuleCat.of K K) K (ModuleCat.of K K) (TopCat.of X) 0)
  have e := h.1
  rw [finrank_zero_of_subsingleton] at e
  split at e <;> omega

/-- The unit class is nonzero. -/
theorem one_ne_zero : (cohomologyOne : OrdinaryGroup K X 0) ≠ 0 :=
  Volovikov.singularCohomologyZeroOne_ne_zero (F := K) (X := TopCat.of X) h.nonempty.some

/-- The cohomology groups are finite dimensional. -/
theorem finiteDimensional (i : ℕ) : FiniteDimensional K (OrdinaryGroup K X i) := by
  by_cases hi : i = 0
  · subst hi
    exact Module.finite_of_finrank_pos (by rw [h.1]; split <;> omega)
  by_cases hn : i = n
  · subst hn
    exact Module.finite_of_finrank_pos (by rw [h.2.1 (by omega)]; exact one_pos)
  have := h.2.2 i (by omega) hn
  infer_instance

/-- The top reduced group has dimension one. -/
theorem finrank_reduced : finrank K (Reduced K X n) = 1 := by
  have := h.finiteDimensional n
  have e := (constants K X n).finrank_quotient_add_finrank
  cases n with
  | zero =>
    rw [h.1, constants, finrank_span_singleton h.one_ne_zero] at e
    exact Nat.add_right_cancel e
  | succ n =>
    rw [h.2.1 n.succ_pos, constants, finrank_bot, add_zero] at e
    exact e

/-- There is a nonzero reduced class of top degree. -/
theorem exists_ne_zero : ∃ x : Reduced K X n, x ≠ 0 := by
  by_contra! hx
  have : Subsingleton (Reduced K X n) := subsingleton_of_forall_eq 0 hx
  exact zero_ne_one ((finrank_zero_of_subsingleton (R := K)).symm.trans h.finrank_reduced)

/-- The other reduced groups vanish. -/
theorem subsingleton_reduced {i : ℕ} (hi : i ≠ n) : Subsingleton (Reduced K X i) := by
  cases i with
  | zero =>
    have h₁ := h.1
    rw [ite_eq_right hi.symm] at h₁
    have := h.finiteDimensional 0
    have : FiniteDimensional K (Reduced K X 0) := inferInstance
    have e := (constants K X 0).finrank_quotient_add_finrank
    have h₂ : finrank K (constants K X 0) = 1 := finrank_span_singleton h.one_ne_zero
    rw [h₁, h₂] at e
    exact finrank_zero_iff.1 (Nat.add_right_cancel (m := 1) e)
  | succ i =>
    have := h.2.2 _ i.succ_pos hi
    infer_instance

/-- Above the dimension the cohomology vanishes. -/
theorem subsingleton_above {i : ℕ} (hi : n < i) : Subsingleton (OrdinaryGroup K X i) :=
  h.2.2 i (by omega) (by omega)

variable [MulAction Circle X] [ContinuousSMul Circle X]

/-- Below the dimension the reduced Borel cohomology vanishes. -/
theorem subsingleton_reducedBorel {i : ℕ} (hi : i < n) : Subsingleton (ReducedBorel K X i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have := h.subsingleton_reduced hi.ne
    match i, ih, hi, this with
    | 0, _, _, _ => exact (injective_reducedFiber two_pos).subsingleton
    | 1, _, _, _ => exact (injective_reducedFiber one_lt_two).subsingleton
    | i + 2, ih, hi, _ =>
      have := ih i (by omega) (by omega)
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      obtain ⟨y, rfl⟩ := exists_reducedChernCup_eq (Subsingleton.elim (reducedFiber K X _ x) 0)
      rw [Subsingleton.elim y 0, map_zero]

/-- Below the dimension the Borel cohomology comes from `BG`. -/
theorem surjective_basePull {i : ℕ} (hi : i < n) : Function.Surjective (basePull K X i) := by
  have := h.subsingleton_reducedBorel hi
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 this)

/-- In the dimension of the sphere the restriction to the fibre is injective on reduced groups. -/
theorem injective_reducedFiber_top : Function.Injective (reducedFiber K X n) := by
  by_cases hn : n < 2
  · exact injective_reducedFiber hn
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
    have := h.subsingleton_reducedBorel (show m < m + 2 by omega)
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := exists_reducedChernCup_eq hx
    rw [Subsingleton.elim y 0, map_zero]

section Fixed

variable (hX : (fixedPoints Circle X).Nonempty)

include hX

/-- If there is a fixed point, multiplication by `t` is injective on the Borel cohomology. -/
theorem injective_chernCup (i : ℕ) : Function.Injective (chernCup K X i) := by
  by_cases hi : i < n
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨w, rfl⟩ := h.surjective_basePull hi x
    rw [← basePull_baseChernCup] at hx
    rw [(injective_iff_map_eq_zero _).1 (bijective_baseChernCup K i).1 w
      ((injective_iff_map_eq_zero _).1 (injective_basePull K hX (i + 2)) _ hx), map_zero]
  · exact CircleEuler.injective_chernCup (h.subsingleton_above (by omega))

/-- If there is a fixed point, a class annihilated by a power of `t` is zero. -/
theorem eq_zero_of_pow_mul (k : ℕ) {i : ℕ} (x : BorelGroup K X i)
    (hx : baseClass K X ^ k * cohomologyOf i x = 0) : x = 0 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, one_mul] at hx
    exact injective_cohomologyOf K _ i (hx.trans (map_zero _).symm)
  | succ k ih =>
    refine (injective_iff_map_eq_zero _).1 (h.injective_chernCup hX i) x (ih _ ?_)
    rw [cohomologyOf_chernCup, ← mul_assoc, ← pow_succ, hx]

/-- If there is a fixed point, the restriction to the fibre is bijective on the reduced groups in
the dimension of the sphere. -/
theorem bijective_reducedFiber : Function.Bijective (reducedFiber K X n) := by
  refine ⟨h.injective_reducedFiber_top, fun y ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  suffices hs : ∃ x, toFiber K X n x = y by
    obtain ⟨x, rfl⟩ := hs
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  by_cases hn : n = 0
  · subst hn
    exact surjective_toFiber_zero K X y
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    refine (exact_toFiber_gysinDelta K X (m + 1) m rfl y).1 ?_
    refine (injective_iff_map_eq_zero _).1 (h.injective_chernCup hX m) _ ?_
    exact (exact_gysinDelta_chernCup K X m _).2 ⟨y, rfl⟩

omit h hX in
/-- **The Thom isomorphism.** If the circle acts on a cohomology sphere `X` of dimension `n` with a
fixed point, every reduced class of degree `n` has a unique lift to `H^n_G(X; K)/H^n(BG; K)`. The
lifts of the nonzero classes are the Thom classes. -/
def thom (h : IsSphere K X n) (hX : (fixedPoints Circle X).Nonempty) :
    Reduced K X n ≃ₗ[K] ReducedBorel K X n :=
  (LinearEquiv.ofBijective _ (h.bijective_reducedFiber hX)).symm

/-- The Thom class restricts to the given class of the fibre. -/
theorem reducedFiber_thom (x : Reduced K X n) : reducedFiber K X n (h.thom hX x) = x :=
  (LinearEquiv.ofBijective _ (h.bijective_reducedFiber hX)).apply_symm_apply x

/-- The Thom class is the only class with the given restriction to the fibre. -/
theorem eq_thom {x : Reduced K X n} {z : ReducedBorel K X n} (hz : reducedFiber K X n z = x) :
    z = h.thom hX x :=
  h.injective_reducedFiber_top (hz.trans (h.reducedFiber_thom hX x).symm)

/-- Above the dimension of the sphere multiplication by `t` is bijective on reduced groups. -/
theorem bijective_reducedChernCup_above {i : ℕ} (hi : n ≤ i) :
    Function.Bijective (reducedChernCup K X i) :=
  bijective_reducedChernCup (h.subsingleton_reduced (by omega)) (h.injective_chernCup hX i)

omit hX in
/-- The reduced Borel cohomology vanishes in degree `n + 1`. -/
theorem subsingleton_reducedBorel_succ : Subsingleton (ReducedBorel K X (n + 1)) := by
  have := h.subsingleton_reduced (show n + 1 ≠ n by omega)
  match n, h, this with
  | 0, _, _ => exact (injective_reducedFiber one_lt_two).subsingleton
  | n + 1, h, _ =>
    have := h.subsingleton_reducedBorel (show n < n + 1 by omega)
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := exists_reducedChernCup_eq (Subsingleton.elim (reducedFiber K X _ x) 0)
    rw [Subsingleton.elim y 0, map_zero]

/-- **The reduced Borel cohomology is free on a Thom class.** For a nonzero class `y` of degree `n`
the map `H^a(BG; K) → H^{a+n}_G(X; K)/H^{a+n}(BG; K)`, `e ↦ e · y`, is bijective. -/
theorem bijective_baseAction {y : ReducedBorel K X n} (hy : y ≠ 0) {a c : ℕ} (hac : a + n = c) :
    Function.Bijective fun e : BaseGroup K a ↦ baseAction hac e y := by
  induction a using Nat.strong_induction_on generalizing c with
  | _ a ih =>
    match a, ih, hac with
    | 0, _, hac =>
      obtain rfl : n = c := by omega
      have hr : finrank K (ReducedBorel K X n) = 1 :=
        (h.thom hX).finrank_eq.symm.trans h.finrank_reduced
      have hs : Function.Bijective fun s : K ↦ s • y :=
        ⟨smul_left_injective K hy, (finrank_eq_one_iff_of_ne_zero' y hy).1 hr⟩
      refine (Function.Bijective.of_comp_iff _ (bijective_smul_circleChernPow K 0)).1 ?_
      convert hs using 1
      funext s
      change baseAction hac (s • cohomologyOne) y = s • y
      rw [map_smul, LinearMap.smul_apply, baseAction_one]
    | 1, _, hac =>
      obtain rfl : n + 1 = c := by omega
      have := subsingleton_cohomology_circle_of_odd K odd_one
      have := h.subsingleton_reducedBorel_succ
      exact ⟨fun _ _ _ ↦ Subsingleton.elim (α := BaseGroup K 1) _ _,
        fun z ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    | a + 2, ih, hac =>
      obtain ⟨c, rfl⟩ : ∃ d, c = d + 2 := ⟨a + n, by omega⟩
      have hac' : a + n = c := by omega
      refine (Function.Bijective.of_comp_iff _ (bijective_baseChernCup K a)).1 ?_
      convert (h.bijective_reducedChernCup_above hX (show n ≤ c by omega)).comp
        (ih a (by omega) hac') using 1
      exact funext fun e ↦ baseAction_baseChernCup hac' e y

end Fixed

end IsSphere

/-! ### Degrees -/

namespace IsSphere

variable {K} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction Circle X]
  [MulAction Circle Y] {n : ℕ}

omit [MulAction Circle X] in
/-- The coordinate with respect to a nonzero reduced class of top degree. -/
def orientation (h : IsSphere K X n) {x : Reduced K X n} (hx : x ≠ 0) : K ≃ₗ[K] Reduced K X n :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ x)
    ⟨smul_left_injective K hx, (finrank_eq_one_iff_of_ne_zero' x hx).1 h.finrank_reduced⟩

/-- **The degree** `d(f)` of an equivariant map of cohomology spheres with respect to a nonzero
class `x` of the source and a class `y` of the target: `f^* y = d(f) x`. -/
def degree (h : IsSphere K X n) {x : Reduced K X n} (hx : x ≠ 0) (y : Reduced K Y n)
    (f : EquivariantMap Circle X Y) : K :=
  (h.orientation hx).symm (reducedPull f n y)

/-- The defining property of the degree. -/
theorem degree_spec (h : IsSphere K X n) {x : Reduced K X n} (hx : x ≠ 0) (y : Reduced K Y n)
    (f : EquivariantMap Circle X Y) : reducedPull f n y = h.degree hx y f • x :=
  ((h.orientation hx).apply_symm_apply _).symm

/-- **Naturality of the Thom classes.** -/
theorem thom_natural [ContinuousSMul Circle X] [ContinuousSMul Circle Y] (h : IsSphere K X n)
    (hX : (fixedPoints Circle X).Nonempty) (h' : IsSphere K Y n)
    (hY : (fixedPoints Circle Y).Nonempty) (f : EquivariantMap Circle X Y) (y : Reduced K Y n) :
    reducedBorelPull f n (h'.thom hY y) = h.thom hX (reducedPull f n y) :=
  h.eq_thom hX ((reducedFiber_natural f _).trans (congrArg _ (h'.reducedFiber_thom hY y)))

end IsSphere

end TopComb.CircleEuler
