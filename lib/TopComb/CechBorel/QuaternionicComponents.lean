module

public import TopComb.Algebra.GradedPolynomial
public import TopComb.CechBorel.ProjectiveInvolution
public import TopComb.CechBorel.QuaternionicEquation

/-!
# The equation of the reduced power on the components of the fixed set

Let `p` be an odd prime and let `G` of order `p` act on the finitistic space `X ∼_p Pʰ(4)` with
nonempty fixed set `F`. The equation of the reduced power `P¹` for a lift of the generator `a` of
`Ȟ⁴(X; ℤ_p)` gives a polynomial `f` over `ℤ_p` of degree at most `(p + 1) / 2` and different numbers
`v_C ∈ ℤ_p` for the components `C` of `F` with `f(v_C) = 2 v_C`. If `C ∼_p Pᵏ(4)`, `k ≥ 1`, then
`f'(v_C) = 0`; if `C ∼_p Pᵏ(2)`, `k ≥ 1`, then `f'(v_C) = 1`. These relations are the structure
`CechBorel.QuaternionicRelations`, and `CechBorel.exists_quaternionicRelations` is the existence.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum Finset Polynomial TopComb.Smith

universe u

namespace TopComb.CechBorel

/-- The powers `1, b, …, bʰ` of the generator of `k[b]/(bʰ⁺¹)` are not zero. -/
theorem generator_pow_ne_zero {k A : Type*} [Field k] [Ring A] [Algebra k A] {h : ℕ} {b : A}
    (hb : IsTruncatedGenerator k h b) {j : ℕ} (hj : j ≤ h) : b ^ j ≠ 0 := by
  intro h0
  have h2 := @hb.bijective.1 (Pi.single ⟨j, by omega⟩ 1) 0 (by
    refine (Finset.sum_eq_zero fun i _ => ?_).trans
      (Finset.sum_eq_zero fun i _ => zero_smul k _).symm
    by_cases hi : i = ⟨j, by omega⟩
    · rw [hi, h0, smul_zero]
    · rw [Pi.single_eq_of_ne hi, zero_smul])
  have h3 := congrFun h2 ⟨j, by omega⟩
  rw [Pi.single_eq_same] at h3
  exact one_ne_zero h3

/-- In `k[b]/(bʰ⁺¹)` with `b` of degree `m ≥ 1`, the powers `xʲ`, `j ≤ h`, of a nonzero element `x`
of degree `m` are not zero. -/
theorem pow_ne_zero_of_generator {k : Type*} [Field k] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] [GRing V] [GAlgebra k V] {h m : ℕ} (hm : 1 ≤ m) {b : V m}
    (hb : IsTruncatedGenerator k h (DirectSum.of V m b)) {x : V m} (hx : x ≠ 0) {j : ℕ}
    (hj : j ≤ h) : DirectSum.of V m x ^ j ≠ 0 := by
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_generator hm hb (one_mul m) hx b
  intro h0
  have h1 : DirectSum.of V m (c • x) = c • DirectSum.of V m x :=
    (DirectSum.lof k ℕ V m).map_smul _ _
  exact generator_pow_ne_zero hb hj (by rw [h1, smul_pow, h0, smul_zero])

section Component

variable {p : ℕ} [Fact p.Prime] {C : Type u} [TopologicalSpace C]
  {f : (ZMod p)[X]} {x : Cech.CohomologyRing (ZMod p) C} {v : ZMod p}
  (h0 : degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 0 x = algebraMap (ZMod p) _ v)
  (hx : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 →
    degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) i x = 0)
  (hE : aeval x f = Cech.ringPower 1 x +
    (2 : ZMod p) • degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 0 x +
      degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 2 x)

include hx in
/-- The components of `P¹ x` for `x` with components in the degrees `0`, `2` and `4`. -/
theorem ringPower_one_of_degrees : Cech.ringPower 1 x =
    degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 2 x ^ p +
      Cech.ringPower 1 (degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 4 x) := by
  have h : x = degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 0 x +
      degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 2 x +
        degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 4 x :=
    ext_degreePart (R := ZMod p) fun i => by
      rw [map_add, map_add]
      by_cases h0 : i = 0
      · subst h0
        rw [degreePart_degreePart_same, degreePart_degreePart_ne (by omega),
          degreePart_degreePart_ne (by omega), add_zero, add_zero]
      by_cases h2 : i = 2
      · subst h2
        rw [degreePart_degreePart_same, degreePart_degreePart_ne (by omega),
          degreePart_degreePart_ne (by omega), add_zero, zero_add]
      by_cases h4 : i = 4
      · subst h4
        rw [degreePart_degreePart_same, degreePart_degreePart_ne (by omega),
          degreePart_degreePart_ne (by omega), add_zero, zero_add]
      rw [hx i h0 h2 h4, degreePart_degreePart_ne h0, degreePart_degreePart_ne h2,
        degreePart_degreePart_ne h4, add_zero, add_zero]
  conv_lhs => rw [h, map_add, map_add]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [degreePart_apply, Cech.ringPower_eq_zero (by omega), zero_add, degreePart_apply]
  exact Cech.ringPower_top 1 _

include hx in
/-- `P¹ x` has only components in the degrees `2p` and `2p + 2`. -/
theorem degreePart_ringPower_eq_zero {i : ℕ} (h1 : i ≠ 2 * p) (h2 : i ≠ 2 * p + 2) :
    degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) i (Cech.ringPower 1 x) = 0 := by
  have hp := (Fact.out : p.Prime).pos
  have h3 := Cech.ringPower_top 1 (x 2)
  rw [ringPower_one_of_degrees hx, map_add, degreePart_apply 2, ← h3,
    Cech.degreePart_ringPower_of_ne (n := 2 * 1) (by omega), degreePart_apply 4,
    Cech.degreePart_ringPower_of_ne (by omega), add_zero]

include h0 hx hE in
/-- **The equation in degree zero**: `f(v) = 2 v`. -/
theorem eval_eq_two_mul [Nonempty C] : f.eval v = 2 * v := by
  have : Nontrivial (Cech.CohomologyRing (ZMod p) C) :=
    ⟨DirectSum.of _ 0 (Cech.one PUnit.{1} _ (ZMod p)), 0, fun h =>
      Cech.one_ne_zero_of_nonempty (k := ZMod p) (Y := C)
        (DirectSum.of_injective 0 (h.trans (map_zero _).symm))⟩
  have hp := (Fact.out : p.Prime).pos
  have h := congrArg (degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 0) hE
  rw [degreePart_zero_aeval h0, map_add, map_add, degreePart_ringPower_eq_zero hx (by omega)
    (by omega), map_smul, degreePart_degreePart_same, degreePart_degreePart_ne (by omega), zero_add,
    add_zero, h0, Algebra.smul_def, ← map_mul] at h
  exact (algebraMap (ZMod p) (Cech.CohomologyRing (ZMod p) C)).injective h

include h0 hx hE in
/-- **The equation in degree two**: `f'(v) = 1` if `x₂ ≠ 0`. -/
theorem derivative_eval_eq_one
    (h2 : degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 2 x ≠ 0) :
    f.derivative.eval v = 1 := by
  have hp' := (Fact.out : p.Prime).two_le
  have h := congrArg (degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 2) hE
  rw [degreePart_aeval_of_lt h0 f (m := 2) (fun j hj hj0 => hx j hj0 (by omega) (by omega))
    two_ne_zero (by omega), map_add, map_add, degreePart_ringPower_eq_zero hx (by omega) (by omega),
    map_smul, degreePart_degreePart_same, degreePart_degreePart_ne (by omega), smul_zero, zero_add,
    zero_add] at h
  by_contra h3
  refine (sub_ne_zero.2 h3 : f.derivative.eval v - 1 ≠ 0) ?_
  exact (smul_eq_zero.1 (by rw [sub_smul, one_smul, h, sub_self] :
    (f.derivative.eval v - 1) •
      degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 2 x = 0)).resolve_right h2

include h0 hx hE in
/-- **The equation in degree four**: `f'(v) = 0` if `x₂ = 0` and `x₄ ≠ 0`. -/
theorem derivative_eval_eq_zero (hp : p ≠ 2)
    (h2 : degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 2 x = 0)
    (h4 : degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 4 x ≠ 0) :
    f.derivative.eval v = 0 := by
  have hp' := (Fact.out : p.Prime).two_le
  have h := congrArg (degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 4) hE
  rw [degreePart_aeval_of_lt h0 f (m := 4) (fun j hj hj0 => ?_) (by omega) (by omega), map_add,
    map_add, degreePart_ringPower_eq_zero hx (by omega) (by omega), map_smul,
    degreePart_degreePart_ne (by omega), degreePart_degreePart_ne (by omega), smul_zero, zero_add,
    zero_add] at h
  · exact (smul_eq_zero.1 h).resolve_right h4
  · by_cases hj2 : j = 2
    · rw [hj2, h2]
    · exact hx j hj0 hj2 (by omega)

end Component

section Three

variable {C : Type u} [TopologicalSpace C]
  {f : (ZMod 3)[X]} (hf : f.natDegree ≤ 2) {x : Cech.CohomologyRing (ZMod 3) C} {v : ZMod 3}
  (h0 : degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) C) 0 x = algebraMap (ZMod 3) _ v)
  (hx : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 →
    degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) C) i x = 0)
  (hE : aeval x f = Cech.ringPower 1 x +
    (2 : ZMod 3) • degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) C) 0 x +
      degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) C) 2 x)

include hf h0 hx hE in
/-- **The equations for `p = 3`** in the degrees `4` and `6`, if `x₂ ≠ 0`: `x₄ + A x₂² = 0` and
`A (x₂ x₄ + x₄ x₂) = x₂³`, where `A` is the coefficient of `f` of degree two. -/
theorem quaternionic_equations_three
    (h2 : degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) C) 2 x ≠ 0) :
    degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) C) 4 x + f.coeff 2 •
        degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) C) 2 x ^ 2 = 0 ∧
      (f.coeff 2 = 0 → degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) C) 2 x ^ 3 = 0) := by
  have h1 := derivative_eval_eq_one h0 hx hE h2
  have hq := aeval_add_algebraMap_quadratic hf v (x - algebraMap (ZMod 3) _ v)
  have hy0 : degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) C) 0
      (x - algebraMap (ZMod 3) _ v) = 0 := by
    rw [map_sub, h0, degreePart_zero_algebraMap, sub_self]
  have hyi : ∀ i ≠ 0, degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) C) i
      (x - algebraMap (ZMod 3) _ v) = degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) C) i x :=
    fun i hi => by rw [map_sub, degreePart_algebraMap hi, sub_zero]
  have hy1 := (hyi 1 one_ne_zero).trans (hx 1 (by omega) (by omega) (by omega))
  have hy3 := (hyi 3 (by omega)).trans (hx 3 (by omega) (by omega) (by omega))
  rw [add_sub_cancel, h1, one_smul, hE] at hq
  constructor
  · have h := congrArg (degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) C) 4) hq
    rw [map_add, map_add, degreePart_ringPower_eq_zero hx (by omega) (by omega), map_smul,
      degreePart_degreePart_ne (by omega), degreePart_degreePart_ne (by omega), smul_zero, zero_add,
      zero_add, map_add, map_add, degreePart_algebraMap (by omega), zero_add, hyi 4 (by omega),
      map_smul, degreePart_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [sum_range_succ, sum_range_zero, hy0, hy1, hy3, zero_mul, mul_zero, zero_add,
      add_zero, Nat.sub_self, show 4 - 2 = 2 from rfl, show 4 - 1 = 3 from rfl,
      hyi 2 two_ne_zero] at h
    rw [pow_two]
    exact h.symm
  · intro hA
    have h := congrArg (degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) C) 6) hq
    rw [hA, zero_smul, add_zero, map_add, map_add, map_add, map_smul,
      degreePart_degreePart_ne (by omega), degreePart_degreePart_ne (by omega), smul_zero, add_zero,
      add_zero, degreePart_algebraMap (by omega), zero_add, hyi 6 (by omega),
      hx 6 (by omega) (by omega) (by omega), ringPower_one_of_degrees hx, map_add,
      degreePart_apply 4, Cech.degreePart_ringPower_of_ne (by omega), add_zero, degreePart_apply 2,
      ← Cech.ringPower_top 1, Cech.ringPower_of] at h
    rw [degreePart_apply 2, ← Cech.ringPower_top 1, Cech.ringPower_of]
    exact (degreePart_of_same (R := ZMod 3) 6 _).symm.trans h

end Three

section Relations

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
  [MulAction G X]

/-- **The relations given by the reduced power `P¹`** for the components `C` of the fixed set on
`X ∼_p Pʰ(4)`: a generator `a` of `Ȟ⁴(X; ℤ_p)`, a polynomial `f` over `ℤ_p`, numbers `v_C ∈ ℤ_p` and
the types `C ∼_p P^{h_C}(n_C)` with the properties below. For `p = 3` the last relations are about
the components of type `Pᵏ(2)`. -/
structure QuaternionicRelations (h : ℕ) (a : Cech.CohomologyGroup (ZMod p) X 4) (f : (ZMod p)[X])
    (v : ConnectedComponents (MulAction.fixedPoints G X) → ZMod p)
    (h' n' : ConnectedComponents (MulAction.fixedPoints G X) → ℕ) : Prop where
  generator : IsTruncatedGenerator (ZMod p) h
    (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 a)
  natDegree_le : f.natDegree ≤ (p + 1) / 2
  power : Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 a) =
    f.coeff ((p + 1) / 2) • DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 a ^ ((p + 1) / 2)
  finite : Finite (ConnectedComponents (MulAction.fixedPoints G X))
  card_le : Nat.card (ConnectedComponents (MulAction.fixedPoints G X)) ≤ p
  injective : Function.Injective v
  eval (C) : f.eval (v C) = 2 * v C
  projective (C) : Cech.IsCohomologyProjectiveSpace (ZMod p) (Cech.componentSet C) (h' C) (n' C)
  sum : ∑ᶠ C, (h' C + 1) = h + 1
  type (C) : 1 ≤ h' C → n' C = 4 ∨ n' C = 2
  derivative_four (C) : 1 ≤ h' C → n' C = 4 → f.derivative.eval (v C) = 0
  derivative_two (C) : 1 ≤ h' C → n' C = 2 → f.derivative.eval (v C) = 1
  restrict_four (C) : 1 ≤ h' C → n' C = 4 → Cech.groupMap (R := ZMod p)
    (continuous_subtype_val.comp continuous_subtype_val : Continuous
      ((Subtype.val : MulAction.fixedPoints G X → X) ∘
        (Subtype.val : Cech.componentSet C → MulAction.fixedPoints G X))) 4 a ≠ 0
  restrict_ne_zero (C) : p = 3 → 2 ≤ h' C → n' C = 2 → f.coeff 2 ≠ 0 → Cech.groupMap (R := ZMod p)
    (continuous_subtype_val.comp continuous_subtype_val : Continuous
      ((Subtype.val : MulAction.fixedPoints G X → X) ∘
        (Subtype.val : Cech.componentSet C → MulAction.fixedPoints G X))) 4 a ≠ 0
  le_two (C) : p = 3 → n' C = 2 → f.coeff 2 = 0 → h' C ≤ 2

/-- **Existence of the relations given by `P¹`**: they hold for the action of a group of odd prime
order `p` with a fixed point on a finitistic space `X ∼_p Pʰ(4)`. -/
theorem exists_quaternionicRelations [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X]
    (hp : p ≠ 2) (hG : Nat.card G = p) (hX : Cech.Finitistic X) {h : ℕ}
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h 4)
    (hF : (MulAction.fixedPoints G X).Nonempty) :
    ∃ a f v h' n', QuaternionicRelations (p := p) (G := G) (X := X) h a f v h' n' := by
  obtain ⟨a, u, A, ha, hu, hu4, hua, hodd, -, hA, hE⟩ :=
    exists_quaternionic_equation hp hG hX hP hF
  have hadj : Algebra.adjoin (ZMod p) {u} = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨l, rfl⟩ := hu.2 x
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _) _
  have hclosed : IsClosed (fixedSub G X : Set X) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have : ParacompactSpace (fixedSub G X) := hclosed.isClosedEmbedding_subtypeVal.paracompactSpace
  have hne : Nonempty (fixedSub G X) := hF.to_subtype
  obtain ⟨h1, h2, h3, h', n', h4, h5, h6, -, h8⟩ := Cech.exists_projective_components u hu hu4
  rw [Nat.card_zmod] at h2
  let r := fun D : ConnectedComponents (fixedSub G X) => Cech.cohomologyRingMap (R := ZMod p)
    (continuous_subtype_val : Continuous (Subtype.val : Cech.componentSet D → fixedSub G X))
  have hr : ∀ D i, degreePart (ZMod p) _ i (r D u) = r D (degreePart (ZMod p) _ i u) :=
    fun D i => by
      rw [degreePart_apply, degreePart_apply, Cech.cohomologyRingMap_of,
        Cech.cohomologyRingMap_apply]
  have hr' : ∀ D i, r D u i = Cech.groupMap (continuous_subtype_val :
      Continuous (Subtype.val : Cech.componentSet D → fixedSub G X)) i (u i) := fun D i =>
    Cech.cohomologyRingMap_apply _ _ _
  choose v hv using fun D => Cech.exists_algebraMap_eq_of_connectedSpace (k := ZMod p) (r D u 0)
  have hx : ∀ D i, i ≠ 0 → i ≠ 2 → i ≠ 4 → degreePart (ZMod p) _ i (r D u) = 0 := by
    intro D i hi0 hi2 hi4
    rw [hr, degreePart_apply]
    rcases Nat.even_or_odd i with hi | hi
    · rw [hu4 i (by obtain ⟨j, hj⟩ := hi; omega), map_zero, map_zero]
    · have := hodd i hi
      rw [Subsingleton.elim (u i) 0, map_zero, map_zero]
  let f : (ZMod p)[X] := ∑ j ∈ range ((p + 1) / 2 + 1), monomial j (A j)
  have hf : f.natDegree ≤ (p + 1) / 2 := natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have hfc : f.coeff ((p + 1) / 2) = A ((p + 1) / 2) := by
    rw [finsetSum_coeff, sum_eq_single ((p + 1) / 2), coeff_monomial_same]
    · exact fun j _ hj => coeff_monomial_of_ne _ hj.symm
    · exact fun h => absurd (self_mem_range_succ _) h
  have hEf : ∀ D, aeval (r D u) f = Cech.ringPower 1 (r D u) +
      (2 : ZMod p) • degreePart (ZMod p) _ 0 (r D u) + degreePart (ZMod p) _ 2 (r D u) := by
    intro D
    rw [hr, hr, ← Cech.cohomologyRingMap_ringPower, ← map_smul, ← map_add, ← map_add, ← hE,
      map_sum, map_sum]
    exact sum_congr rfl fun j _ => by
      rw [aeval_monomial, map_smul, map_pow, Algebra.smul_def]
  have hNZ : ∀ D i, r D u i ≠ 0 → degreePart (ZMod p) _ i (r D u) ≠ 0 := fun D i h h0 =>
    h (DirectSum.of_injective i (h0.trans (map_zero _).symm))
  have hC : ∀ D : ConnectedComponents (fixedSub G X), Nonempty (Cech.componentSet D) := fun D =>
    (Cech.nonempty_componentSet D).to_subtype
  have htype : ∀ D, 1 ≤ h' D → n' D = 4 ∨ n' D = 2 := by
    intro D hD
    by_contra hcon
    rw [not_or] at hcon
    refine hNZ D (n' D) ?_ (hx D _ (by have := (h8 D hD).1; omega) hcon.2 hcon.1)
    rw [hr']
    exact (h8 D hD).2
  have hres : ∀ D, r D u 4 = Cech.groupMap (R := ZMod p)
      (continuous_subtype_val.comp continuous_subtype_val : Continuous
        ((Subtype.val : MulAction.fixedPoints G X → X) ∘
          (Subtype.val : Cech.componentSet D → MulAction.fixedPoints G X))) 4 a := fun D => by
    refine (hr' D 4).trans ?_
    rw [hua]
    exact (Cech.groupMap_comp continuous_subtype_val continuous_subtype_val _ a).symm
  have hnz : ∀ D, 1 ≤ h' D → r D u (n' D) ≠ 0 := fun D hD => by
    rw [hr']
    exact (h8 D hD).2
  refine ⟨a, f, v, h', n', ha, hf, hfc ▸ hA, h1, h2, ?_, ?_, h4, h6, htype, ?_, ?_, ?_, ?_, ?_⟩
  · intro D D' hDD
    by_contra hne
    exact Cech.value_ne_of_adjoin hadj h3 hne (hv D) (hv D') hDD
  · intro D
    have := hC D
    exact eval_eq_two_mul (hv D) (hx D) (hEf D)
  · intro D hD hD4
    refine derivative_eval_eq_zero (hv D) (hx D) (hEf D) hp ?_ (hNZ D 4 (hD4 ▸ hnz D hD))
    obtain ⟨b, hb⟩ := h4 D
    have := subsingleton_of_bijective_powers hb.bijective (i := 2) fun j _ hj => by
      rw [hD4] at hj
      omega
    rw [degreePart_apply, Subsingleton.elim (r D u 2) 0, map_zero]
  · exact fun D hD hD2 =>
      derivative_eval_eq_one (hv D) (hx D) (hEf D) (hNZ D 2 (hD2 ▸ hnz D hD))
  · intro D hD hD4
    have h9 := hnz D hD
    rw [hD4] at h9
    exact fun h0 => h9 ((hres D).trans h0)
  · intro D hp3 hD hD2 hA2
    subst hp3
    have h9 : r D u 2 ≠ 0 := hD2 ▸ hnz D (by omega)
    have h10 := (quaternionic_equations_three hf (hv D) (hx D) (hEf D) (hNZ D 2 h9)).1
    obtain ⟨b, hb⟩ := hD2 ▸ h4 D
    have h11 := pow_ne_zero_of_generator (by omega) hb h9 hD
    intro h0
    have h12 : r D u 4 = 0 := (hres D).trans h0
    rw [degreePart_apply 4, h12, map_zero, zero_add] at h10
    exact (smul_ne_zero hA2 h11) h10
  · intro D hp3 hD2 hA2
    subst hp3
    by_contra hD
    have h9 : r D u 2 ≠ 0 := hD2 ▸ hnz D (by omega)
    have h10 := (quaternionic_equations_three hf (hv D) (hx D) (hEf D) (hNZ D 2 h9)).2 hA2
    obtain ⟨b, hb⟩ := hD2 ▸ h4 D
    exact pow_ne_zero_of_generator (by omega) hb h9 (j := 3) (by omega) h10

end Relations

end TopComb.CechBorel
