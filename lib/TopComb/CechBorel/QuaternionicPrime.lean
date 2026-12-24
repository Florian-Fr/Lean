module

public import TopComb.CechBorel.QuaternionicComponents

/-!
# Actions of groups of odd prime order on cohomology quaternionic projective spaces

Let `G` have odd prime order `p` and act on the finitistic space `X ∼_p Pʰ(4)`.

* If `h ≥ p` or `P¹` does not vanish on `Ȟ⁴(X; ℤ_p)`, then the fixed set has at most `(p + 1) / 2`
  components (`CechBorel.card_components_le`).
* For `p = 3` at most one component `C` has the type `C ∼₃ Pᵏ(4)`, `k ≥ 1`
  (`CechBorel.eq_of_quaternionic_components`).
* For `p = 3`, if `h ≥ 3`, or `h = 2` and `P¹` does not vanish on `Ȟ⁴(X; ℤ₃)`, then the restriction
  `Ȟ⁴(X; ℤ₃) → Ȟ⁴(C; ℤ₃)` is an isomorphism for every component `C ∼₃ Pᵏ(2)`, `k ≥ 2`
  (`CechBorel.bijective_of_complex_component`).

These are Theorems VII.3.4, VII.3.5 and VII.3.6 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), pp. 385–387.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum Finset Polynomial TopComb.Smith

universe u

namespace TopComb.CechBorel

section Unique

variable {p : ℕ} {Y : Type u} [TopologicalSpace Y]

/-- The square of a class of degree two as a class of degree four. -/
theorem exists_square (x : Cech.CohomologyGroup (ZMod p) Y 2) :
    ∃ y : Cech.CohomologyGroup (ZMod p) Y 4,
      DirectSum.of (Cech.CohomologyGroup (ZMod p) Y) 2 x ^ 2 =
        DirectSum.of (Cech.CohomologyGroup (ZMod p) Y) 4 y :=
  ⟨_, (pow_two _).trans (DirectSum.of_mul_of x x)⟩

variable [Fact p.Prime]

/-- **The numbers `k ≥ 1` and `m ≥ 1` of a space `Y ∼_p Pᵏ(m)` are unique.** -/
theorem projective_type_unique {k k' m m' : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hm' : 1 ≤ k' → 1 ≤ m')
    (h : Cech.IsCohomologyProjectiveSpace (ZMod p) Y k m)
    (h' : Cech.IsCohomologyProjectiveSpace (ZMod p) Y k' m') : k' = k ∧ m' = m := by
  have hkk : k' = k := by
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := h'
    exact Nat.succ_injective (hb.finrank_eq.symm.trans ha.finrank_eq)
  subst hkk
  have key : ∀ {m m' : ℕ}, 1 ≤ m → Cech.IsCohomologyProjectiveSpace (ZMod p) Y k' m →
      Cech.IsCohomologyProjectiveSpace (ZMod p) Y k' m' → m' ≤ m := by
    intro m m' hm h h'
    by_contra hlt
    obtain ⟨b, hb⟩ := h'
    have := subsingleton_of_bijective_powers hb.bijective (i := m) fun j _ hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · omega
      · have := Nat.mul_le_mul_right m' hj0
        omega
    have h2 := finrank_cohomologyGroup_eq_one h hk hm
    rw [Module.finrank_zero_of_subsingleton] at h2
    omega
  exact ⟨rfl, le_antisymm (key hm h h') (key (hm' hk) h' h)⟩

/-- For a space `Y ∼_p Pᵏ(2)`, `k ≥ 2`, there are nonzero classes `x ∈ Ȟ²(Y; ℤ_p)` and
`y ∈ Ȟ⁴(Y; ℤ_p)` with `x² = y`. -/
theorem exists_square_ne_zero {k : ℕ} (hk : 2 ≤ k)
    (h : Cech.IsCohomologyProjectiveSpace (ZMod p) Y k 2) :
    ∃ (x : Cech.CohomologyGroup (ZMod p) Y 2) (y : Cech.CohomologyGroup (ZMod p) Y 4), x ≠ 0 ∧
      y ≠ 0 ∧ DirectSum.of (Cech.CohomologyGroup (ZMod p) Y) 2 x ^ 2 =
        DirectSum.of (Cech.CohomologyGroup (ZMod p) Y) 4 y := by
  have h1 := finrank_cohomologyGroup_eq_one h (by omega) (by omega)
  have : Nontrivial (Cech.CohomologyGroup (ZMod p) Y 2) :=
    Module.nontrivial_of_finrank_pos (R := ZMod p) (by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : Cech.CohomologyGroup (ZMod p) Y 2)
  obtain ⟨y, hy⟩ := exists_square x
  obtain ⟨b, hb⟩ := h
  refine ⟨x, y, hx, ?_, hy⟩
  rintro rfl
  exact pow_ne_zero_of_generator (by omega) hb hx hk (hy.trans (map_zero _))

/-- `Ȟ⁴(Y; ℤ_p)` has rank one for a space `Y ∼_p Pᵏ(2)`, `k ≥ 2`. -/
theorem finrank_degree_four {k : ℕ} (hk : 2 ≤ k)
    (h : Cech.IsCohomologyProjectiveSpace (ZMod p) Y k 2) :
    Module.finrank (ZMod p) (Cech.CohomologyGroup (ZMod p) Y 4) = 1 := by
  obtain ⟨_, y, -, hy, -⟩ := exists_square_ne_zero hk h
  obtain ⟨b, hb⟩ := h
  exact finrank_eq_one _ hy (exists_smul_eq_of_generator one_le_two hb (j := 2) rfl hy)

/-- If a map `f : Z → Y` of spaces of the types `Pᵏ(2)` with `k ≥ 2` is an isomorphism on `Ȟ²`, then
it is an isomorphism on `Ȟ⁴`. -/
theorem bijective_degree_four_of_two {Z : Type u} [TopologicalSpace Z] {f : Z → Y}
    (hf : Continuous f) {k k' : ℕ} (hk : 2 ≤ k) (hk' : 2 ≤ k')
    (hY : Cech.IsCohomologyProjectiveSpace (ZMod p) Y k 2)
    (hZ : Cech.IsCohomologyProjectiveSpace (ZMod p) Z k' 2)
    (h : Function.Injective (Cech.groupMap (R := ZMod p) hf 2)) :
    Function.Bijective (Cech.groupMap (R := ZMod p) hf 4) := by
  obtain ⟨x, y, hx, -, hxy⟩ := exists_square_ne_zero hk hY
  refine bijective_of_finrank_one (finrank_degree_four hk hY) (finrank_degree_four hk' hZ) _
    (v := y) fun h0 => ?_
  obtain ⟨b, hb⟩ := hZ
  have hx' : Cech.groupMap (R := ZMod p) hf 2 x ≠ 0 := fun h1 => hx (h (h1.trans (map_zero _).symm))
  refine pow_ne_zero_of_generator one_le_two hb hx' hk' ?_
  rw [← Cech.cohomologyRingMap_of, ← map_pow, hxy, Cech.cohomologyRingMap_of, h0, map_zero]

end Unique

section Relations

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] {h : ℕ} {a : Cech.CohomologyGroup (ZMod p) X 4} {f : (ZMod p)[X]}
  {v : ConnectedComponents (MulAction.fixedPoints G X) → ZMod p}
  {h' n' : ConnectedComponents (MulAction.fixedPoints G X) → ℕ}

/-- If `P¹` does not vanish on `Ȟ⁴(X; ℤ_p)`, then the leading coefficient of the equation is not
zero. -/
theorem QuaternionicRelations.coeff_ne_zero (R : QuaternionicRelations h a f v h' n')
    {x : Cech.CohomologyGroup (ZMod p) X 4} (hx : Cech.ringPower 1
      (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 x) ≠ 0) : f.coeff ((p + 1) / 2) ≠ 0 := by
  intro h0
  refine hx ?_
  have h1 := R.power
  rw [h0, zero_smul] at h1
  obtain ⟨c, hc⟩ := R.generator.bijective.2 (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 x)
  have h2 := degreePart_sum_pow (R := ZMod p) a (by omega) c 1
  rw [show ∑ i, c i • DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 a ^ (i : ℕ) =
    DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 x from hc] at h2
  rw [← degreePart_of_same (R := ZMod p) (V := Cech.CohomologyGroup (ZMod p) X) 4 x]
  refine (congrArg _ h2).trans ?_
  split_ifs
  · rw [pow_one, map_smul, h1, smul_zero]
  · exact map_zero _

/-- The number of points of a component is at most the total number. -/
theorem QuaternionicRelations.le (R : QuaternionicRelations h a f v h' n')
    (C : ConnectedComponents (MulAction.fixedPoints G X)) : h' C ≤ h := by
  have := R.finite
  have := Fintype.ofFinite (ConnectedComponents (MulAction.fixedPoints G X))
  have h1 := R.sum
  rw [finsum_eq_sum_of_fintype] at h1
  have h2 := Finset.single_le_sum (f := fun C => h' C + 1) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ C)
  have h3 := h2.trans_eq h1
  omega

/-- If the fixed set has only the component `C`, then `h_C = h`. -/
theorem QuaternionicRelations.eq_of_forall_eq (R : QuaternionicRelations h a f v h' n')
    (C : ConnectedComponents (MulAction.fixedPoints G X)) (hC : ∀ D, v D = v C) : h' C = h := by
  have h1 := R.sum
  rw [finsum_eq_single _ C fun D hD => absurd (R.injective (hC D)) hD] at h1
  omega

/-- If `P¹` vanishes on `Ȟ⁴(X; ℤ_p)`, or the number of components is greater than `(p + 1) / 2`, and
there are at least `(p + 1) / 2` components, then all components are acyclic and their number is
`h + 1`. -/
theorem QuaternionicRelations.card_eq (R : QuaternionicRelations h a f v h' n') (hp : p ≠ 2)
    (H : f.natDegree < Nat.card (ConnectedComponents (MulAction.fixedPoints G X)))
    (hc : (p + 1) / 2 ≤ Nat.card (ConnectedComponents (MulAction.fixedPoints G X))) :
    f.coeff ((p + 1) / 2) = 0 ∧
      Nat.card (ConnectedComponents (MulAction.fixedPoints G X)) = h + 1 := by
  have hp' := (Fact.out : p.Prime).two_le
  have := R.finite
  have := Fintype.ofFinite (ConnectedComponents (MulAction.fixedPoints G X))
  have h1 : f - C 2 * Polynomial.X = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ R.injective (fun D => ?_) ?_
    · rw [eval_sub, R.eval, eval_mul, eval_C, eval_X, sub_self]
    · rw [← Nat.card_eq_fintype_card]
      exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt H (lt_of_le_of_lt
        ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by omega)))
  have h2 : f = C 2 * Polynomial.X := sub_eq_zero.1 h1
  have h3 : f.coeff ((p + 1) / 2) = 0 := by
    rw [h2, coeff_C_mul_X, ite_eq_right (by omega)]
  have h4 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0)
    have := Nat.le_of_dvd two_pos this
    omega
  have h5 : ∀ D, h' D = 0 := by
    intro D
    by_contra hD
    have h6 : f.derivative.eval (v D) = 2 := by
      rw [h2, derivative_C_mul_X, eval_C]
    rcases R.type D (by omega) with h7 | h7
    · exact h4 (h6.symm.trans (R.derivative_four D (by omega) h7))
    · have h8 := h6.symm.trans (R.derivative_two D (by omega) h7)
      have h9 : (1 : ZMod p) = 0 := by linear_combination h8
      exact one_ne_zero h9
  have h6 := R.sum
  simp only [h5, finsum_eq_sum_of_fintype, sum_const, card_univ, zero_add, smul_eq_mul,
    mul_one] at h6
  exact ⟨h3, (Nat.card_eq_fintype_card).trans h6⟩

/-- **The number of components** is at most `(p + 1) / 2` if `P¹` does not vanish on `Ȟ⁴(X; ℤ_p)` or
`h ≥ p`. -/
theorem QuaternionicRelations.card_le_of (R : QuaternionicRelations h a f v h' n') (hp : p ≠ 2)
    (H : f.coeff ((p + 1) / 2) ≠ 0 ∨ p ≤ h) :
    Nat.card (ConnectedComponents (MulAction.fixedPoints G X)) ≤ (p + 1) / 2 := by
  by_contra hlt
  obtain ⟨h1, h2⟩ := R.card_eq hp (lt_of_le_of_lt R.natDegree_le (not_le.1 hlt)) (by omega)
  have h3 := R.card_le
  exact H.elim (fun h => h h1) fun h => by omega

/-- If `P¹` vanishes on `Ȟ⁴(X; ℤ_p)` and there are at least `(p + 1) / 2` components, then their
number is `h + 1`. -/
theorem QuaternionicRelations.card_eq_of_coeff_eq_zero (R : QuaternionicRelations h a f v h' n')
    (hp : p ≠ 2) (h0 : f.coeff ((p + 1) / 2) = 0)
    (hc : (p + 1) / 2 ≤ Nat.card (ConnectedComponents (MulAction.fixedPoints G X))) :
    Nat.card (ConnectedComponents (MulAction.fixedPoints G X)) = h + 1 := by
  have hp' := (Fact.out : p.Prime).two_le
  refine (R.card_eq hp (lt_of_lt_of_le ?_ hc) hc).2
  refine lt_of_le_of_ne R.natDegree_le fun h1 => ?_
  have h2 : f.leadingCoeff = 0 := by rw [leadingCoeff, h1, h0]
  rw [leadingCoeff_eq_zero.1 h2, natDegree_zero] at h1
  omega

end Relations

section Three

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] {h : ℕ} {a : Cech.CohomologyGroup (ZMod 3) X 4} {f : (ZMod 3)[X]}
  {v : ConnectedComponents (MulAction.fixedPoints G X) → ZMod 3}
  {h' n' : ConnectedComponents (MulAction.fixedPoints G X) → ℕ}

/-- The values of a quadratic polynomial and of its derivative. -/
theorem eval_quadratic {R : Type*} [CommRing R] {f : R[X]} (hf : f.natDegree ≤ 2) (x : R) :
    f.eval x = f.coeff 0 + f.coeff 1 * x + f.coeff 2 * x ^ 2 ∧
      f.derivative.eval x = f.coeff 1 + f.coeff 2 * (2 * x) := by
  have h : f = C (f.coeff 0) + C (f.coeff 1) * Polynomial.X + C (f.coeff 2) * Polynomial.X ^ 2 := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
    rw [sum_range_succ, sum_range_succ, sum_range_one, pow_zero, mul_one, pow_one]
  constructor
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp [one_add_one_eq_two]

/-- **At most one component of type `Pᵏ(4)`, `k ≥ 1`**, for `p = 3`. -/
theorem QuaternionicRelations.eq_of_four (R : QuaternionicRelations h a f v h' n')
    {C C' : ConnectedComponents (MulAction.fixedPoints G X)} (hC : 1 ≤ h' C) (hC4 : n' C = 4)
    (hC' : 1 ≤ h' C') (hC4' : n' C' = 4) : C = C' := by
  refine R.injective ?_
  have h1 := R.eval C
  have h2 := R.eval C'
  have h3 := R.derivative_four C hC hC4
  have h4 := R.derivative_four C' hC' hC4'
  rw [(eval_quadratic R.natDegree_le _).1] at h1 h2
  rw [(eval_quadratic R.natDegree_le _).2] at h3 h4
  generalize f.coeff 0 = A₀, f.coeff 1 = A₁, f.coeff 2 = A₂, v C = c, v C' = c' at h1 h2 h3 h4 ⊢
  decide +revert

/-- If the coefficient of degree two of the equation vanishes, then a component of positive
dimension is the only component. -/
theorem QuaternionicRelations.eq_of_coeff_eq_zero (R : QuaternionicRelations h a f v h' n')
    (hA : f.coeff 2 = 0) {C : ConnectedComponents (MulAction.fixedPoints G X)} (hC : 1 ≤ h' C) :
    h' C = h := by
  refine R.eq_of_forall_eq C fun D => ?_
  have h1 := R.eval C
  have h2 := R.eval D
  have h3 : f.derivative.eval (v C) = 0 ∨ f.derivative.eval (v C) = 1 :=
    (R.type C hC).imp (R.derivative_four C hC) (R.derivative_two C hC)
  rw [(eval_quadratic R.natDegree_le _).1, hA] at h1 h2
  rw [(eval_quadratic R.natDegree_le _).2, hA] at h3
  generalize f.coeff 0 = A₀, f.coeff 1 = A₁, v C = c, v D = d at h1 h2 h3 ⊢
  decide +revert

variable (X) in
/-- The condition on `X ∼₃ Pʰ(4)` in Theorem VII.3.6: `h ≥ 3`, or `h = 2` and `P¹` does not vanish
on `Ȟ⁴(X; ℤ₃)`. -/
def QuaternionicCondition (h : ℕ) : Prop :=
  3 ≤ h ∨ h = 2 ∧ ∃ x : Cech.CohomologyGroup (ZMod 3) X 4,
    Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 x) ≠ 0

/-- **The restriction to a component of type `Pᵏ(2)`, `k ≥ 2`**, does not vanish in degree four. -/
theorem QuaternionicRelations.groupMap_ne_zero (R : QuaternionicRelations h a f v h' n')
    (H : QuaternionicCondition X h) {C : ConnectedComponents (MulAction.fixedPoints G X)}
    (hC : 2 ≤ h' C) (hC2 : n' C = 2) : Cech.groupMap (R := ZMod 3)
      (continuous_subtype_val.comp continuous_subtype_val : Continuous
        ((Subtype.val : MulAction.fixedPoints G X → X) ∘
          (Subtype.val : Cech.componentSet C → MulAction.fixedPoints G X))) 4 a ≠ 0 := by
  refine R.restrict_ne_zero C rfl hC hC2 fun hA => ?_
  have h1 := R.eq_of_coeff_eq_zero hA (C := C) (by omega)
  have h2 := R.le_two C rfl hC2 hA
  rcases H with H | ⟨-, x, hx⟩
  · omega
  · exact R.coeff_ne_zero hx hA

/-- **The condition is inherited** by the components of type `Pᵏ(4)`, `k ≥ 2`. -/
theorem QuaternionicRelations.condition (R : QuaternionicRelations h a f v h' n')
    (H : QuaternionicCondition X h) {C : ConnectedComponents (MulAction.fixedPoints G X)}
    (hC : 2 ≤ h' C) (hC4 : n' C = 4) : QuaternionicCondition (Cech.componentSet C) (h' C) := by
  rcases hC.eq_or_lt with h2 | h3
  swap
  · exact Or.inl h3
  refine Or.inr ⟨h2.symm, Cech.groupMap (R := ZMod 3)
    (continuous_subtype_val.comp continuous_subtype_val) 4 a, ?_⟩
  have hA : f.coeff 2 ≠ 0 := by
    intro hA
    have h1 := R.eq_of_coeff_eq_zero hA (C := C) (by omega)
    rcases H with H | ⟨-, x, hx⟩
    · omega
    · exact R.coeff_ne_zero hx hA
  have h3 := R.restrict_four C (by omega) hC4
  have h4 := congrArg (Cech.cohomologyRingMap
    (continuous_subtype_val.comp continuous_subtype_val : Continuous
      ((Subtype.val : MulAction.fixedPoints G X → X) ∘
        (Subtype.val : Cech.componentSet C → MulAction.fixedPoints G X)))) R.power
  rw [Cech.cohomologyRingMap_ringPower, map_smul, map_pow, Cech.cohomologyRingMap_of] at h4
  rw [h4]
  obtain ⟨b, hb⟩ := hC4 ▸ R.projective C
  exact smul_ne_zero hA (pow_ne_zero_of_generator (by omega) hb h3 hC)

end Three

section Statements

/-- An empty space has no components. -/
theorem finite_components_of_eq_empty {Y : Type*} [TopologicalSpace Y] {F : Set Y} (hF : F = ∅)
    (n : ℕ) : Finite (ConnectedComponents F) ∧ Nat.card (ConnectedComponents F) ≤ n := by
  have : IsEmpty F := Set.isEmpty_coe_sort.2 hF
  have : IsEmpty (ConnectedComponents F) :=
    ⟨fun C => (ConnectedComponents.surjective_coe C).elim fun x _ => isEmptyElim x⟩
  exact ⟨inferInstance, by rw [Nat.card_of_isEmpty]; exact Nat.zero_le _⟩

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **The number of components of the fixed set** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem VII.3.4, p. 385). Let `p` be an odd prime and let `G` of order `p` act on the
finitistic space `X ∼_p Pʰ(4)`. If `h ≥ p` or `P¹` does not vanish on `Ȟ⁴(X; ℤ_p)`, then the fixed
set has at most `(p + 1) / 2` components. -/
theorem card_components_le (hp : p ≠ 2) (hG : Nat.card G = p) (hX : Cech.Finitistic X) {h : ℕ}
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h 4)
    (H : p ≤ h ∨ ∃ x : Cech.CohomologyGroup (ZMod p) X 4,
      Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 x) ≠ 0) :
    Finite (ConnectedComponents (MulAction.fixedPoints G X)) ∧
      Nat.card (ConnectedComponents (MulAction.fixedPoints G X)) ≤ (p + 1) / 2 := by
  rcases Set.eq_empty_or_nonempty (MulAction.fixedPoints G X) with hF | hF
  · exact finite_components_of_eq_empty hF _
  obtain ⟨a, f, v, h', n', R⟩ := exists_quaternionicRelations hp hG hX hP hF
  exact ⟨R.finite, R.card_le_of hp (H.symm.imp (fun ⟨x, hx⟩ => R.coeff_ne_zero hx) id)⟩

/-- The fixed set on `X ∼_p Pʰ(4)` has at most `h + 1` components. -/
theorem card_components_le_succ (hp : p ≠ 2) (hG : Nat.card G = p) (hX : Cech.Finitistic X) {h : ℕ}
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h 4) :
    Finite (ConnectedComponents (MulAction.fixedPoints G X)) ∧
      Nat.card (ConnectedComponents (MulAction.fixedPoints G X)) ≤ h + 1 := by
  rcases Set.eq_empty_or_nonempty (MulAction.fixedPoints G X) with hF | hF
  · exact finite_components_of_eq_empty hF _
  obtain ⟨b, f, v, h', n', R⟩ := exists_quaternionicRelations hp hG hX hP hF
  refine ⟨R.finite, ?_⟩
  have := R.finite
  have := Fintype.ofFinite (ConnectedComponents (MulAction.fixedPoints G X))
  have h1 := R.sum
  rw [finsum_eq_sum_of_fintype, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card] at h1
  omega

/-- **The number of components of the fixed set**, with the hypothesis `P¹(a) = ± 2 a^{(p+1)/2}` for
a generator `a` of `Ȟ⁴(X; ℤ_p)` (Bredon, *Introduction to Compact Transformation Groups*, Theorem
VII.3.4, p. 385); any nonzero factor `e` is admitted. -/
theorem card_components_le_of_generator (hp : p ≠ 2) (hG : Nat.card G = p) (hX : Cech.Finitistic X)
    {h : ℕ} {a : Cech.CohomologyGroup (ZMod p) X 4} (ha : IsTruncatedGenerator (ZMod p) h
      (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 a)) {e : ZMod p} (he : e ≠ 0)
    (H : Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 a) =
      e • DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 a ^ ((p + 1) / 2)) :
    Finite (ConnectedComponents (MulAction.fixedPoints G X)) ∧
      Nat.card (ConnectedComponents (MulAction.fixedPoints G X)) ≤ (p + 1) / 2 := by
  rcases Nat.lt_or_ge h ((p + 1) / 2) with hh | hh
  · obtain ⟨h1, h2⟩ := card_components_le_succ hp hG hX ⟨a, ha⟩
    exact ⟨h1, h2.trans hh⟩
  · refine card_components_le hp hG hX ⟨a, ha⟩ (Or.inr ⟨a, ?_⟩)
    rw [H]
    exact smul_ne_zero he (generator_pow_ne_zero ha hh)

end Statements

section StatementsThree

/-- The condition of Theorem VII.3.6 holds if `h ≥ 3`, or if `h = 2` and `P¹(a) = ± 2 a²` for a
generator `a` of `Ȟ⁴(X; ℤ₃)`. -/
theorem quaternionicCondition_of_generator {X : Type u} [TopologicalSpace X] {h : ℕ}
    (H : 3 ≤ h ∨ h = 2 ∧ ∃ a : Cech.CohomologyGroup (ZMod 3) X 4,
      IsTruncatedGenerator (ZMod 3) h (DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 a) ∧
        ∃ e : ZMod 3, e ≠ 0 ∧
          Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 a) =
            e • DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 a ^ 2) :
    QuaternionicCondition X h :=
  H.imp_right fun ⟨h2, a, ha, e, he, hP⟩ => ⟨h2, a, by
    rw [hP]
    exact smul_ne_zero he (generator_pow_ne_zero ha h2.ge)⟩

/-- If `P¹` does not vanish on `Ȟ⁴(X; ℤ₃)`, `X ∼₃ Pʰ(4)` with `h ≥ 2`, then `P¹(a) = ± 2 a²` for
every generator `a` of `Ȟ⁴(X; ℤ₃)`. -/
theorem ringPower_eq_two_smul {X : Type u} [TopologicalSpace X] {h : ℕ} (hh : 2 ≤ h)
    {a : Cech.CohomologyGroup (ZMod 3) X 4} (ha : IsTruncatedGenerator (ZMod 3) h
      (DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 a))
    (H : ∃ x : Cech.CohomologyGroup (ZMod 3) X 4,
      Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 x) ≠ 0) :
    Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 a) =
        (2 : ZMod 3) • DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 a ^ 2 ∨
      Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 a) =
        (-2 : ZMod 3) • DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 a ^ 2 := by
  have h2 : DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 a ^ 2 ≠ 0 :=
    generator_pow_ne_zero ha hh
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact generator_pow_ne_zero ha (j := 1) (by omega) (by rw [pow_one, map_zero])
  obtain ⟨y, hy⟩ : ∃ y : Cech.CohomologyGroup (ZMod 3) X 8,
      DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 a ^ 2 = DirectSum.of _ 8 y :=
    ⟨_, (pow_two _).trans (DirectSum.of_mul_of a a)⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact h2 (hy.trans (map_zero _))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_generator (by omega) ha (j := 2) rfl hy0
    ((Cech.reducedPower ∅ 1 4 8 rfl).hom a)
  have h3 : Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 a) =
      c • DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 a ^ 2 := by
    rw [hy, Cech.ringPower_of]
    exact (congrArg (DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 8) hc.symm).trans
      ((DirectSum.lof (ZMod 3) ℕ (Cech.CohomologyGroup (ZMod 3) X) 8).map_smul c y)
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := H
    obtain ⟨d, rfl⟩ := exists_smul_eq_of_generator (by omega) ha (one_mul 4) ha0 x
    refine hx ?_
    rw [show DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 (d • a) = d • DirectSum.of _ 4 a from
      (DirectSum.lof (ZMod 3) ℕ (Cech.CohomologyGroup (ZMod 3) X) 4).map_smul d a, map_smul, h3,
      zero_smul, smul_zero]
  have h4 : ∀ c : ZMod 3, c ≠ 0 → c = 2 ∨ c = -2 := by decide
  rcases h4 c hc0 with rfl | rfl
  · exact Or.inl h3
  · exact Or.inr h3

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **At most one component of quaternionic type** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem VII.3.5, p. 386). Let `G` of order `3` act on the finitistic space `X ∼₃ Pʰ(4)`.
Then at most one component `C` of the fixed set has the type `C ∼₃ Pᵏ(4)` with `k ≥ 1`. -/
theorem eq_of_quaternionic_components (hG : Nat.card G = 3) (hX : Cech.Finitistic X) {h : ℕ}
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod 3) X h 4)
    {C C' : ConnectedComponents (MulAction.fixedPoints G X)} {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hC : Cech.IsCohomologyProjectiveSpace (ZMod 3) (Cech.componentSet C) k 4)
    (hC' : Cech.IsCohomologyProjectiveSpace (ZMod 3) (Cech.componentSet C') k' 4) : C = C' := by
  have hF : (MulAction.fixedPoints G X).Nonempty :=
    (Cech.nonempty_componentSet C).elim fun x _ => ⟨x, x.2⟩
  obtain ⟨a, f, v, h', n', R⟩ := exists_quaternionicRelations (by omega) hG hX hP hF
  have key : ∀ {D : ConnectedComponents (MulAction.fixedPoints G X)} {k : ℕ}, 1 ≤ k →
      Cech.IsCohomologyProjectiveSpace (ZMod 3) (Cech.componentSet D) k 4 →
        1 ≤ h' D ∧ n' D = 4 := fun {D k} hk hD => by
    obtain ⟨h1, h2⟩ := projective_type_unique hk (by omega)
      (fun h => by rcases R.type D h with h | h <;> omega) hD (R.projective D)
    exact ⟨h1 ▸ hk, h2⟩
  exact R.eq_of_four (key hk hC).1 (key hk hC).2 (key hk' hC').1 (key hk' hC').2

/-- **The types of the components** for `p = 3` (Bredon, *Introduction to Compact Transformation
Groups*, Theorem VII.3.5, p. 386): each component is of type `Pᵏ(4)` with `k ≥ 1` or of type
`Pᵏ(2)`. -/
theorem exists_type_component (hG : Nat.card G = 3) (hX : Cech.Finitistic X) {h : ℕ}
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod 3) X h 4)
    (C : ConnectedComponents (MulAction.fixedPoints G X)) :
    ∃ k, (1 ≤ k ∧ Cech.IsCohomologyProjectiveSpace (ZMod 3) (Cech.componentSet C) k 4) ∨
      Cech.IsCohomologyProjectiveSpace (ZMod 3) (Cech.componentSet C) k 2 := by
  have hF : (MulAction.fixedPoints G X).Nonempty :=
    (Cech.nonempty_componentSet C).elim fun x _ => ⟨x, x.2⟩
  obtain ⟨a, f, v, h', n', R⟩ := exists_quaternionicRelations (by omega) hG hX hP hF
  rcases Nat.eq_zero_or_pos (h' C) with h0 | h0
  · exact ⟨0, Or.inr ((h0 ▸ R.projective C).zero_degree 2)⟩
  rcases R.type C h0 with h1 | h1
  · exact ⟨h' C, Or.inl ⟨h0, h1 ▸ R.projective C⟩⟩
  · exact ⟨h' C, Or.inr (h1 ▸ R.projective C)⟩

/-- **The restriction to a component of complex type** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.3.6, p. 387). Let `G` of order `3` act on the finitistic space
`X ∼₃ Pʰ(4)`, where `h ≥ 3`, or `h = 2` and `P¹` does not vanish on `Ȟ⁴(X; ℤ₃)`. If a component `C`
of the fixed set has the type `C ∼₃ Pᵏ(2)`, `k ≥ 2`, then the restriction `Ȟ⁴(X; ℤ₃) → Ȟ⁴(C; ℤ₃)` is
an isomorphism. -/
theorem bijective_of_complex_component (hG : Nat.card G = 3) (hX : Cech.Finitistic X) {h : ℕ}
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod 3) X h 4) (H : QuaternionicCondition X h)
    {C : ConnectedComponents (MulAction.fixedPoints G X)} {k : ℕ} (hk : 2 ≤ k)
    (hC : Cech.IsCohomologyProjectiveSpace (ZMod 3) (Cech.componentSet C) k 2) :
    Function.Bijective (Cech.groupMap (R := ZMod 3)
      (continuous_subtype_val.comp continuous_subtype_val : Continuous
        ((Subtype.val : MulAction.fixedPoints G X → X) ∘
          (Subtype.val : Cech.componentSet C → MulAction.fixedPoints G X))) 4) := by
  have hF : (MulAction.fixedPoints G X).Nonempty :=
    (Cech.nonempty_componentSet C).elim fun x _ => ⟨x, x.2⟩
  obtain ⟨a, f, v, h', n', R⟩ := exists_quaternionicRelations (by omega) hG hX hP hF
  obtain ⟨h1, h2⟩ := projective_type_unique (by omega) (by omega)
    (fun h => by rcases R.type C h with h | h <;> omega) hC (R.projective C)
  exact bijective_of_finrank_one (finrank_cohomologyGroup_eq_one hP
    (H.elim (by omega) fun h => by omega) (by omega)) (finrank_degree_four hk hC) _
      (R.groupMap_ne_zero H (h1 ▸ hk) h2)

end StatementsThree

end TopComb.CechBorel
