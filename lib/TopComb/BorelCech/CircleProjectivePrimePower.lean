module

public import TopComb.BorelCech.CircleProjectiveComponents

/-!
# Circle actions: fixed points of cyclic subgroups of prime power order

Let the circle act on `Y`, let the subgroup `C_q ⊂ S¹`, `q = pʲ`, act trivially, and let
`f : Y → Y'` be the projection to `Y' = Y/C_q` with the action of `S¹ = S¹/C_q`, so that
`f(w y) = w^q f(y)`.

* `BorelCech.exists_lift_sub_one`: if `Ȟ¹(Y; ℤ_p) = 0` and `Ȟ¹(Y; ℤ)` is finitely generated, then
  for every class `a ∈ Ȟ²(Y; ℤ)` there is a number `r ≡ 1` mod `p` such that `r a` is the
  restriction of an equivariant class.
* `BorelCech.mem_connectedComponentIn_iff_dvd_mul`: if `α ∈ Ȟ²_{S¹}(Y; ℤ)` restricts to a class `a`
  whose powers are a basis of `Ȟ^*(Y; ℤ_p)`, two fixed points `x`, `y` of the circle, at which `α`
  has the values `c(x) t`, `c(y) t`, lie in the same component of the fixed set of `C_{pq}` if and
  only if `c(x) ≡ c(y)` mod `pq`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.CechBorel TopComb.JoinStages
  DirectSum

namespace TopComb.BorelCech

/-- **Finitely generated modules with `p M = M`** are annihilated by an element `r ≡ 1` mod `p`. -/
theorem exists_sub_one_dvd_smul_eq_zero {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [Module.Finite S M] {p : S} (hp : ∀ d : M, ∃ d', p • d' = d) :
    ∃ r : S, p ∣ r - 1 ∧ ∀ d : M, r • d = 0 := by
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {p}) (⊤ : Submodule S M) Module.Finite.fg_top (fun d _ => by
      obtain ⟨d', rfl⟩ := hp d
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)
  exact ⟨r, Ideal.mem_span_singleton.1 hr, fun d => hr0 d trivial⟩

/-- Multiples of the difference `r x - x`. -/
theorem smul_smul_eq_smul_sub {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M] {p r s : S}
    (h : r - 1 = p * s) (x : M) : p • s • x = r • x - x := by
  rw [← mul_smul, ← h, sub_smul, one_smul]

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra

section Lift

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction Circle Y]
  [ContinuousSMul Circle Y]

/-- Equivariant classes of degree `1` are determined by their restriction to the fibre. -/
theorem injective_groupMap_fibreIncl_one (R : Type) [CommRing R] :
    Function.Injective (groupMap (R := R)
      (fibreIncl Circle Y (vertexPoint 0 (1 : Circle))).continuous 1) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => DirectSum.of_injective 1 ?_
  rw [map_zero]
  rcases exists_circleElement_mul x ((Cech.cohomologyRingMap_of _ 1 x).trans
    ((congrArg _ hx).trans (map_zero _))) with h | ⟨i, hi, -⟩
  · exact h
  · omega

/-- **Lifts of a multiple prime to** `p`: let `Ȟ¹(Y; ℤ_p) = 0` and let `Ȟ¹(Y; ℤ)` be finitely
generated. For every `a ∈ Ȟ²(Y; ℤ)` there is `r ≡ 1` mod `p` such that `r a` is the restriction of
a class of `Ȟ²_{S¹}(Y; ℤ)`. -/
theorem exists_lift_sub_one (p : ℕ) [Fact p.Prime]
    (hY : Subsingleton (Cech.CohomologyGroup (ZMod p) Y 1))
    (hfg : Module.Finite ℤ (Cech.CohomologyGroup ℤ Y 1)) (a : Cech.CohomologyGroup ℤ Y 2) :
    ∃ r : ℤ, (p : ℤ) ∣ r - 1 ∧
      ∃ α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) Y) 2,
        fibreRestriction ℤ Circle Y (of (Cech.CohomologyGroup ℤ _) 2 α) =
          of (Cech.CohomologyGroup ℤ Y) 2 (r • a) := by
  let D := Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) Y) 1
  have hD : Module.Finite ℤ D :=
    Module.Finite.of_injective _ (injective_groupMap_fibreIncl_one (Y := Y) ℤ)
  -- multiplication by `p` is onto
  have hp : ∀ d : D, ∃ d' : D, (p : ℤ) • d' = d := by
    intro d
    have h₀ : reduceHom p ∅ 1 d = 0 := by
      refine injective_groupMap_fibreIncl_one (Y := Y) (ZMod p) ?_
      exact Subsingleton.elim _ _
    obtain ⟨d', hd'⟩ := (reduceHom_eq_zero_iff p d).1 h₀
    exact ⟨d', (Nat.cast_smul_eq_nsmul ℤ p d').trans hd'⟩
  obtain ⟨r, hr, hr0⟩ := exists_sub_one_dvd_smul_eq_zero hp
  refine ⟨r, hr, ?_⟩
  have hS := isGysinSequence_circle (R := ℤ) (X := Y) (A := ⊥) isClosed_empty
    (Smith.fieldCoeff.{0, 0} ℤ)
  obtain ⟨y, hy⟩ : ∃ y : BorelCech.cohomology Circle Y ∅ (Smith.fieldCoeff.{0, 0} ℤ) 2,
      (fibreMap ∅ _ 2).hom y = r • a := by
    refine (hS.exact_π_δ (rfl : 2 + 1 = 2 + 1) (r • a)).1 ?_
    rw [map_smul]
    refine (groupEquiv Circle Y ℤ 1).injective ?_
    rw [map_smul, map_zero]
    exact hr0 _
  exact ⟨groupEquiv Circle Y ℤ 2 y, by rw [fibreRestriction_of, hy]⟩

end Lift

section Step

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction Circle Y]
  [ContinuousSMul Circle Y]

/-- **The values of the pullback along a map** `f` with `f(w y) = wᵐ f(y)`: let `r α` and `f^*α'`
have the same restriction to the fibre, `Y` connected. The values `c(x) t` of `α` and `c'(x) t` of
`α'` satisfy `r c(x) = κ_m c'(f(x)) + z` with a number `z` that does not depend on the fixed point
`x`. -/
theorem exists_coeffAt_eq_add [ConnectedSpace Y] {Y' : Type} [TopologicalSpace Y']
    [MulAction Circle Y'] {m : ℕ} (f : C(Y, Y')) (hf : ∀ g x, f (g • x) = circlePowHom m g • f x)
    (α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) Y) (2 * 1))
    (α' : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) Y') (2 * 1)) (r : ℤ)
    (h : Cech.cohomologyRingMap f.continuous
      (fibreRestriction ℤ Circle Y' (of (Cech.CohomologyGroup ℤ _) (2 * 1) α')) =
        algebraMap ℤ _ r * fibreRestriction ℤ Circle Y (of (Cech.CohomologyGroup ℤ _) (2 * 1) α)) :
    ∃ z : ℤ, ∀ (x : Y) (hx : ∀ g : Circle, g • x = x) (hx' : ∀ g : Circle, g • f x = f x),
      r * coeffAt x hx α = powCoeff m * coeffAt (f x) hx' α' + z := by
  let F := equivariantRingMap ℤ (circlePowHom m) f hf (of (Cech.CohomologyGroup ℤ _) (2 * 1) α')
  let β := groupMap (R := ℤ) (assocHom (circlePowHom m) f hf).continuous (2 * 1) α'
  have hF : F = of (Cech.CohomologyGroup ℤ _) (2 * 1) β := Cech.cohomologyRingMap_of _ _ α'
  let D : EquivariantRing ℤ Circle Y := algebraMap ℤ _ r
  have hres : fibreRestriction ℤ Circle _ (of (Cech.CohomologyGroup ℤ _) (2 * 1) (r • α - β)) =
      0 := by
    have h₁ : fibreRestriction ℤ Circle _ F = algebraMap ℤ _ r * fibreRestriction ℤ Circle _
        (of (Cech.CohomologyGroup ℤ _) (2 * 1) α) :=
      (fibreRestriction_equivariantRingMap ℤ _ f hf _).trans h
    rw [map_sub, map_sub, of_smul_eq, map_mul, AlgHom.commutes, ← hF, h₁, sub_self]
  obtain ⟨y, hy⟩ : ∃ y : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) Y) (2 * 0),
      D * of (Cech.CohomologyGroup ℤ _) (2 * 1) α =
        F + circleElement ℤ _ * of (Cech.CohomologyGroup ℤ _) (2 * 0) y := by
    have h₁ : D * of (Cech.CohomologyGroup ℤ _) (2 * 1) α =
        F + of (Cech.CohomologyGroup ℤ _) (2 * 1) (r • α - β) := by
      rw [map_sub, of_smul_eq, ← hF, add_sub_cancel]
    rcases exists_circleElement_mul _ hres with h | ⟨i, hi, y, hy⟩
    · exact ⟨0, by rw [map_zero, mul_zero, h₁, h]⟩
    · obtain rfl : i = 2 * 0 := by omega
      exact ⟨y, by rw [hy, ← h₁]⟩
  have hval : ∀ (x : Y) (hx : ∀ g : Circle, g • x = x) (hx' : ∀ g : Circle, g • f x = f x),
      r * coeffAt x hx α = powCoeff m * coeffAt (f x) hx' α' + coeffAt x hx y := by
    intro x hx hx'
    have h₁ := coeff_valueAt_powMap f hf hx hx' rfl α'
    have h₂ : Polynomial.C r * Polynomial.monomial 1 (coeffAt x hx α) =
        valueAt ℤ x hx F + Polynomial.X * Polynomial.monomial 0 (coeffAt x hx y) := by
      have h₃ := congrArg (valueAt ℤ x hx) hy
      rw [map_add, map_mul, map_mul, valueAt_circleElement, AlgHom.commutes, valueAt_of,
        valueAt_of] at h₃
      exact h₃
    have h₄ := congrArg (fun P : Polynomial ℤ => P.coeff 1) h₂
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_monomial_same,
      Polynomial.coeff_X_mul] at h₄
    exact h₄.trans (congrArg (· + coeffAt x hx y) h₁)
  by_cases hF₀ : ∃ x : Y, ∀ g : Circle, g • x = x
  · obtain ⟨x₀, hx₀⟩ := hF₀
    exact ⟨coeffAt x₀ hx₀ y, fun x hx hx' => by rw [hval x hx hx', coeffAt_zero_eq hx hx₀]⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hF₀⟩

/-- Homeomorphisms preserve bases of powers. -/
theorem bijective_powers_homeomorph {R : Type} [CommRing R] {Z W : Type} [TopologicalSpace Z]
    [TopologicalSpace W] (e : Z ≃ₜ W) {h n : ℕ} {b : Cech.CohomologyGroup R W n}
    (hb : Function.Bijective fun c : Fin (h + 1) → R =>
      ∑ j, c j • of (Cech.CohomologyGroup R W) n b ^ (j : ℕ)) :
    Function.Bijective fun c : Fin (h + 1) → R =>
      ∑ j, c j • of (Cech.CohomologyGroup R Z) n (groupMap e.continuous n b) ^ (j : ℕ) := by
  have h₁ : Function.Bijective (Cech.cohomologyRingMap (R := R) e.continuous) := by
    refine Function.bijective_iff_has_inverse.2 ⟨Cech.cohomologyRingMap e.symm.continuous,
      fun x => ?_, fun x => ?_⟩
    · exact (cohomologyRingMap_comp_eq _ _ continuous_id (fun z => e.apply_symm_apply z) x).trans
        (cohomologyRingMap_eq_self _ (fun _ => rfl) x)
    · exact (cohomologyRingMap_comp_eq _ _ continuous_id (fun z => e.symm_apply_apply z) x).trans
        (cohomologyRingMap_eq_self _ (fun _ => rfl) x)
  refine (congrArg Function.Bijective (funext fun c => ?_)).mp (h₁.comp hb)
  change Cech.cohomologyRingMap (R := R) e.continuous (∑ j, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_pow, Cech.cohomologyRingMap_of]

/-- If the subgroup `C_q` acts trivially, the projection `Y → Y/C_q` is a homeomorphism. -/
def rootsHomeomorph (q : ℕ) (hq : ∀ (g : Cech.circleRoots q) (y : Y), g • y = y) :
    Y ≃ₜ RootsQuot Y q where
  toFun := rootsMk
  invFun := Quotient.lift id fun x y h => by
    obtain ⟨g, rfl⟩ := h
    exact hq g y
  left_inv _ := rfl
  right_inv ξ := Quotient.inductionOn ξ fun _ => rfl
  continuous_toFun := rootsMk.continuous
  continuous_invFun := continuous_id.quotient_lift _

omit [T2Space Y] [ParacompactSpace Y] [ContinuousSMul Circle Y] in
/-- The fixed set of `C_{pq}` in `Y` and the fixed set of `C_p` in `Y/C_q`. -/
theorem rootsHomeomorph_mem_fixedPoints_iff {p q : ℕ} [NeZero q]
    (hq : ∀ (g : Cech.circleRoots q) (y : Y), g • y = y) (y : Y) :
    rootsHomeomorph q hq y ∈ fixedPoints (Cech.circleRoots p) (RootsQuot Y q) ↔
      y ∈ fixedPoints (Cech.circleRoots (p * q)) Y := by
  constructor
  · intro h g
    refine (rootsHomeomorph q hq).injective ?_
    have hg : (g : Circle) ^ q ∈ Cech.circleRoots p := by
      rw [Cech.mem_circleRoots, ← pow_mul]
      exact (congrArg ((g : Circle) ^ ·) (mul_comm q p)).trans (Cech.mem_circleRoots.1 g.2)
    exact (pow_smul_rootsMk (N := q) (g : Circle) y).symm.trans (h ⟨_, hg⟩)
  · rintro h ⟨g, hg⟩
    obtain ⟨w, rfl⟩ := exists_pow_eq_circle (Nat.pos_of_neZero q) g
    have hw : w ∈ Cech.circleRoots (p * q) := by
      rw [Cech.mem_circleRoots, mul_comm, pow_mul]
      exact Cech.mem_circleRoots.1 hg
    exact (pow_smul_rootsMk (N := q) w y).trans (congrArg _ (h ⟨w, hw⟩))

omit [T2Space Y] [ParacompactSpace Y] [ContinuousSMul Circle Y] in
/-- The components of the fixed set of `C_{pq}` in `Y` and of the fixed set of `C_p` in `Y/C_q`. -/
theorem mem_connectedComponentIn_rootsHomeomorph_iff {p q : ℕ} [NeZero q]
    (hq : ∀ (g : Cech.circleRoots q) (y : Y), g • y = y) {x y : Y}
    (hx : ∀ g : Circle, g • x = x) :
    y ∈ connectedComponentIn (fixedPoints (Cech.circleRoots (p * q)) Y) x ↔
      rootsHomeomorph q hq y ∈ connectedComponentIn (fixedPoints (Cech.circleRoots p)
        (RootsQuot Y q)) (rootsHomeomorph q hq x) := by
  let e := rootsHomeomorph q hq
  have himg : e '' fixedPoints (Cech.circleRoots (p * q)) Y =
      fixedPoints (Cech.circleRoots p) (RootsQuot Y q) := by
    ext ξ
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨w, hw, rfl⟩
      exact (rootsHomeomorph_mem_fixedPoints_iff hq w).2 hw
    · obtain ⟨w, rfl⟩ := e.surjective ξ
      exact ⟨w, (rootsHomeomorph_mem_fixedPoints_iff hq w).1 h, rfl⟩
  have hx₀ : x ∈ fixedPoints (Cech.circleRoots (p * q)) Y := fun g => hx g
  change _ ↔ e y ∈ connectedComponentIn _ (e x)
  rw [← himg, ← e.image_connectedComponentIn hx₀, e.injective.mem_set_image]

/-- Divisibility by `pq`, `q = pʲ`, if `r d = κ_q d'` with `r ≡ 1` mod `p`. -/
theorem dvd_iff_of_mul_eq_powCoeff_mul (p j : ℕ) [Fact p.Prime] {r d d' : ℤ}
    (hr : (p : ℤ) ∣ r - 1) (h₁ : r * d = powCoeff (p ^ j) * d') :
    ((p * p ^ j : ℕ) : ℤ) ∣ d ↔ (p : ℤ) ∣ d' := by
  have hcop : IsCoprime ((p * p ^ j : ℕ) : ℤ) r := by
    have h₂ : IsCoprime (p : ℤ) r := by
      obtain ⟨s, hs⟩ := hr
      exact ⟨-s, 1, by linear_combination hs⟩
    have h₃ : ((p * p ^ j : ℕ) : ℤ) = (p : ℤ) ^ (j + 1) := by push_cast; ring
    rw [h₃]
    exact h₂.pow_left
  have h₄ : ((p * p ^ j : ℕ) : ℤ) ∣ d ↔
      ((p * p ^ j : ℕ) : ℤ) ∣ r * d :=
    ⟨fun h => h.mul_left r, fun h => hcop.dvd_of_dvd_mul_left h⟩
  have h₅ : ((p ^ j : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  rw [h₄, h₁, mul_comm p, Nat.cast_mul]
  rcases Int.natAbs_eq (powCoeff (p ^ j)) with h | h <;>
    rw [natAbs_powCoeff_pow] at h <;> rw [h]
  · exact mul_dvd_mul_iff_left h₅
  · rw [neg_mul, dvd_neg]
    exact mul_dvd_mul_iff_left h₅

/-- **Components of the fixed sets of** `C_{pq}`, `q = pʲ`: let `C_q` act trivially on the connected
finitistic paracompact Hausdorff space `Y`, let `α ∈ Ȟ²_{S¹}(Y; ℤ)` restrict to `a ∈ Ȟ²(Y; ℤ)`, let
the powers `1, a, …, aʰ` of the reduction of `a` be a basis of `Ȟ^*(Y; ℤ_p)` and let `Ȟ¹(Y; ℤ)` be
finitely generated. The fixed points `x` and `y` of the circle, at which `α` has the values `c(x) t`
and `c(y) t`, lie in the same component of the fixed set of `C_{pq}` if and only if `c(x) ≡ c(y)`
mod `pq`. -/
theorem mem_connectedComponentIn_iff_dvd_mul (p j : ℕ) [Fact p.Prime] [ConnectedSpace Y]
    (hX : Cech.Finitistic Y) (hq : ∀ (g : Cech.circleRoots (p ^ j)) (y : Y), g • y = y) {h : ℕ}
    {a : Cech.CohomologyGroup ℤ Y (2 * 1)}
    (hap : Function.Bijective fun c : Fin (h + 1) → ZMod p =>
      ∑ j, c j • of (Cech.CohomologyGroup (ZMod p) Y) (2 * 1) (reduceHom p ∅ (2 * 1) a) ^ (j : ℕ))
    (hfg : Module.Finite ℤ (Cech.CohomologyGroup ℤ Y 1))
    {α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) Y) (2 * 1)}
    (hα : fibreRestriction ℤ Circle Y (of (Cech.CohomologyGroup ℤ _) (2 * 1) α) =
      of (Cech.CohomologyGroup ℤ Y) (2 * 1) a) {x y : Y} (hx : ∀ g : Circle, g • x = x)
    (hy : ∀ g : Circle, g • y = y) :
    y ∈ connectedComponentIn (fixedPoints (Cech.circleRoots (p * p ^ j)) Y) x ↔
      ((p * p ^ j : ℕ) : ℤ) ∣ coeffAt x hx α - coeffAt y hy α := by
  have hpr : p.Prime := Fact.out
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ hpr.ne_zero⟩
  have hYT : T2Space (RootsQuot Y (p ^ j)) := (rootsHomeomorph _ hq).symm.isEmbedding.t2Space
  have hYP : ParacompactSpace (RootsQuot Y (p ^ j)) :=
    (rootsHomeomorph _ hq).symm.isClosedEmbedding.paracompactSpace
  let e := rootsHomeomorph _ hq
  let f : C(Y, RootsQuot Y (p ^ j)) := ⟨e, e.continuous⟩
  have hf : ∀ g x, f (g • x) = circlePowHom (p ^ j) g • f x := fun g x =>
    (pow_smul_rootsMk (N := p ^ j) g x).symm
  let a' : Cech.CohomologyGroup ℤ (RootsQuot Y (p ^ j)) (2 * 1) :=
    groupMap e.symm.continuous (2 * 1) a
  have haa' : groupMap e.continuous (2 * 1) a' = a := groupMap_homeomorph_symm_apply e.symm _ a
  have hH : Subsingleton (Cech.CohomologyGroup (ZMod p) (RootsQuot Y (p ^ j)) 1) := by
    have : Subsingleton (Cech.CohomologyGroup (ZMod p) Y 1) :=
      subsingleton_of_bijective_powers hap fun j _ hj => by omega
    exact (bijective_groupMap_homeomorph e 1).1.subsingleton
  have hfg' : Module.Finite ℤ (Cech.CohomologyGroup ℤ (RootsQuot Y (p ^ j)) 1) :=
    Module.Finite.of_injective _ (bijective_groupMap_homeomorph (R := ℤ) e 1).1
  obtain ⟨r, hr, α', hα'⟩ := exists_lift_sub_one p hH hfg' a'
  -- the reduction of `r a'` is the reduction of `a'`
  have hred : reduceHom p ∅ (2 * 1) (r • a') =
      (groupMap e.symm.continuous (2 * 1) (reduceHom p ∅ (2 * 1) a :
        Cech.CohomologyGroup (ZMod p) Y (2 * 1))) := by
    refine Eq.trans ?_ (reduceHom_groupMap p e.symm.continuous (2 * 1) a)
    rw [← sub_eq_zero, ← map_sub, reduceHom_eq_zero_iff]
    obtain ⟨s, hs⟩ := hr
    exact ⟨s • a', (Nat.cast_smul_eq_nsmul ℤ p _).symm.trans (smul_smul_eq_smul_sub hs a')⟩
  have hbij := bijective_powers_homeomorph e.symm hap
  rw [← hred] at hbij
  have hx' : ∀ g : Circle, g • f x = f x := (rootsMk_mem_fixedPoints_iff (N := p ^ j)).2 hx
  have hy' : ∀ g : Circle, g • f y = f y := (rootsMk_mem_fixedPoints_iff (N := p ^ j)).2 hy
  have main := mem_connectedComponentIn_iff_dvd_of_reduce p (hX.of_homeomorph e) le_rfl hbij hα'
    hx' hy'
  obtain ⟨z, hz⟩ := exists_coeffAt_eq_add f hf α α' r (by
    rw [hα', hα, ← of_smul_eq]
    refine (Cech.cohomologyRingMap_of _ _ _).trans (congrArg _ ?_)
    rw [map_smul]
    exact congrArg (r • ·) haa')
  refine (mem_connectedComponentIn_rootsHomeomorph_iff hq hx).trans (main.trans ?_)
  refine (dvd_iff_of_mul_eq_powCoeff_mul p j hr ?_).symm
  linear_combination hz x hx hx' - hz y hy hy'

end Step

end TopComb.BorelCech
