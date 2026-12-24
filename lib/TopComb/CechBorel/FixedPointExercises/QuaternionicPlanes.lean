module

public import TopComb.CechBorel.QuaternionicPrime
public import TopComb.CechBorel.ProjectivePGroup

/-!
# Restriction in degree four and components of quaternionic type

Let `G` have odd prime order `p` and act on the finitistic space `X ∼_p Pʰ(4)` with fixed set `F`.

* If `p = 3`, `h ≥ 2`, `P¹` vanishes on `Ȟ⁴(X; ℤ₃)` and `F ∼₃ Pᵏ(2)`, `k ≥ 1`, then the restriction
  `Ȟ⁴(X; ℤ₃) → Ȟ⁴(F; ℤ₃)` is zero (`CechBorel.groupMap_four_eq_zero_of_ringPower_eq_zero`).
* If `F` has exactly `(p + 1) / 2` components, then one of them has the type `Pᵏ(4)`, `k ≥ 0`
  (`CechBorel.exists_quaternionic_component`).

These are Exercises VII.2 and VII.4 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 428.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum Finset Polynomial TopComb.Smith

universe u

namespace TopComb.CechBorel

section Three

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- **The restriction in degree four vanishes if `P¹` does.** Let `G` have order `3` and act on the
finitistic space `X ∼₃ Pʰ(4)`, `h ≥ 2`, with fixed set `F ∼₃ Pᵏ(2)`, `k ≥ 1`. If `P¹` is zero on
`Ȟ⁴(X; ℤ₃)`, then `Ȟ⁴(X; ℤ₃) → Ȟ⁴(F; ℤ₃)` is zero. (Bredon, *Introduction to Compact Transformation
Groups*, Exercise VII.2, p. 428.) -/
theorem groupMap_four_eq_zero_of_ringPower_eq_zero (hG : Nat.card G = 3) (hX : Cech.Finitistic X)
    {h : ℕ} (hh : 2 ≤ h) (hP : Cech.IsCohomologyProjectiveSpace (ZMod 3) X h 4)
    (hS : ∀ x : Cech.CohomologyGroup (ZMod 3) X 4,
      Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod 3) X) 4 x) = 0)
    {k : ℕ} (hk : 1 ≤ k)
    (hF : Cech.IsCohomologyProjectiveSpace (ZMod 3) (MulAction.fixedPoints G X) k 2)
    (x : Cech.CohomologyGroup (ZMod 3) X 4) :
    Cech.groupMap (continuous_subtype_val :
      Continuous (Subtype.val : MulAction.fixedPoints G X → X)) 4 x = 0 := by
  have hc := connectedSpace_of_projective one_le_two hF
  have hb1 := finrank_cohomologyGroup_eq_one hF hk one_le_two
  have hne : (MulAction.fixedPoints G X).Nonempty := by
    by_contra h0
    have : IsEmpty (MulAction.fixedPoints G X) :=
      Set.isEmpty_coe_sort.2 (Set.not_nonempty_iff_eq_empty.1 h0)
    have := subsingleton_of_rankENat_eq_zero
      (Cech.rankENat_cohomology_of_isEmpty (p := 3) (X := MulAction.fixedPoints G X) ∅ 2)
    rw [Module.finrank_zero_of_subsingleton] at hb1
    exact zero_ne_one hb1
  have : Nonempty (fixedSub G X) := hne.to_subtype
  have : ConnectedSpace (fixedSub G X) := { toPreconnectedSpace := hc, toNonempty := this }
  obtain ⟨a, u, A, ha, hu, hu4, hua, hodd, -, hA, hE⟩ :=
    exists_quaternionic_equation (by decide) hG hX hP hne
  obtain ⟨v, hv⟩ := Cech.exists_algebraMap_eq_of_connectedSpace (k := ZMod 3) (u 0)
  have hA2 : A 2 = 0 := by
    have h1 := hA
    rw [hS a] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_right (generator_pow_ne_zero ha hh)
  have hx : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 →
      degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) (fixedSub G X)) i u = 0 := by
    intro i hi0 hi2 hi4
    rw [degreePart_apply]
    rcases Nat.even_or_odd i with hi | hi
    · rw [hu4 i (by obtain ⟨j, hj⟩ := hi; omega), map_zero]
    · have := hodd i hi
      rw [Subsingleton.elim (u i) 0, map_zero]
  let f : (ZMod 3)[X] := ∑ j ∈ range 3, monomial j (A j)
  have hf : f.natDegree ≤ 2 := natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have hfc : f.coeff 2 = 0 := by
    simp [f, sum_range_succ, coeff_monomial, hA2]
  have hEf : aeval u f = Cech.ringPower 1 u +
      (2 : ZMod 3) • degreePart (ZMod 3) _ 0 u + degreePart (ZMod 3) _ 2 u := by
    rw [← hE, map_sum]
    exact sum_congr rfl fun j _ => by rw [aeval_monomial, Algebra.smul_def]
  have h2 : degreePart (ZMod 3) (Cech.CohomologyGroup (ZMod 3) (fixedSub G X)) 2 u ≠ 0 := by
    intro h0
    have hs : Subsingleton (Cech.CohomologyGroup (ZMod 3) (fixedSub G X) 2) := by
      refine subsingleton_of_forall_eq 0 fun y => ?_
      obtain ⟨d, hd⟩ := hu.2 (DirectSum.of _ 2 y)
      let g : (ZMod 3)[X] := ∑ j : Fin (h + 1), monomial (j : ℕ) (d j)
      have hg : aeval u g = DirectSum.of _ 2 y := by
        rw [← hd, map_sum]
        exact sum_congr rfl fun j _ => by rw [aeval_monomial, Algebra.smul_def]
      have h3 := congrArg (degreePart (ZMod 3) _ 2) hg
      rw [degreePart_aeval_of_lt hv g (m := 2) (fun j hj hj0 => hx j hj0 (by omega) (by omega))
        two_ne_zero (by omega), h0, smul_zero, degreePart_of_same] at h3
      exact DirectSum.of_injective 2 (h3.symm.trans (map_zero _).symm)
    have h1 : Module.finrank (ZMod 3) (Cech.CohomologyGroup (ZMod 3) (fixedSub G X) 2) = 1 := hb1
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  have h4 := (quaternionic_equations_three hf hv hx hEf h2).1
  rw [hfc, zero_smul, add_zero, degreePart_apply, hua] at h4
  have h5 := DirectSum.of_injective 4 (h4.trans (map_zero _).symm)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact generator_pow_ne_zero ha (j := 1) (by omega) (by rw [map_zero, pow_one])
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_generator (by omega) ha (one_mul 4) ha0 x
  rw [map_smul]
  exact smul_eq_zero.2 (Or.inr h5)

end Three

section Components

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
  [MulAction G X]

/-- A polynomial `f` of degree at most `(p + 1) / 2` over `ℤ_p`, `p` odd, with `f(v) = 2 v` and
`f'(v) = 1` for the elements `v` of a set with `(p + 1) / 2` elements does not exist. -/
theorem card_ne_of_derivative_eval_eq_one (hp : p ≠ 2) {f : (ZMod p)[X]}
    (hf : f.natDegree ≤ (p + 1) / 2) (s : Finset (ZMod p)) (hs : ∀ v ∈ s, f.eval v = 2 * v)
    (hs' : ∀ v ∈ s, f.derivative.eval v = 1) : #s ≠ (p + 1) / 2 := by
  intro hc
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hd : f.derivative - C 1 = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s (fun v hv => ?_) ?_
    · rw [eval_sub, eval_C, hs' v hv, sub_self]
    · have h1 := natDegree_derivative_le f
      have h2 := natDegree_sub_C (p := f.derivative) (a := 1)
      omega
  have hcoeff : ∀ j, 2 ≤ j → f.coeff j = 0 := by
    intro j hj
    by_cases hjp : (p + 1) / 2 < j
    · exact coeff_eq_zero_of_natDegree_lt (hf.trans_lt hjp)
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h1 := congrArg (fun g : (ZMod p)[X] => g.coeff i) (sub_eq_zero.1 hd)
    simp only [coeff_derivative] at h1
    rw [coeff_C_of_ne_zero (by omega)] at h1
    refine (mul_eq_zero.1 h1).resolve_right fun h2 => ?_
    have h3 := (ZMod.natCast_eq_zero_iff (i + 1) p).1 (by exact_mod_cast h2)
    have := Nat.le_of_dvd (Nat.succ_pos i) h3
    omega
  have h1 : f.coeff 1 = 1 := by
    have h1 := congrArg (fun g : (ZMod p)[X] => g.coeff 0) (sub_eq_zero.1 hd)
    simpa [coeff_derivative] using h1
  have hval : ∀ v ∈ s, v = f.coeff 0 := by
    intro v hv
    have h2 := hs v hv
    rw [(eval_quadratic (natDegree_le_iff_coeff_eq_zero.2 fun j hj => hcoeff j (by omega)) v).1,
      h1, hcoeff 2 le_rfl] at h2
    linear_combination -h2
  have : #s ≤ 1 := card_le_one.2 fun v hv w hw => (hval v hv).trans (hval w hw).symm
  omega

/-- **A component of quaternionic type.** Let `G` have odd prime order `p` and act on the finitistic
space `X ∼_p Pʰ(4)`. If the fixed set has exactly `(p + 1) / 2` components, then one of them has the
type `Pᵏ(4)` for some `k ≥ 0`. (Bredon, *Introduction to Compact Transformation Groups*,
Exercise VII.4, p. 429.) -/
theorem exists_quaternionic_component [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X]
    (hp : p ≠ 2) (hG : Nat.card G = p) (hX : Cech.Finitistic X) {h : ℕ}
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h 4)
    (hc : Nat.card (ConnectedComponents (MulAction.fixedPoints G X)) = (p + 1) / 2) :
    ∃ (C : ConnectedComponents (MulAction.fixedPoints G X)) (k : ℕ),
      Cech.IsCohomologyProjectiveSpace (ZMod p) (Cech.componentSet C) k 4 := by
  classical
  have hp3 := (Fact.out : p.Prime).two_le
  have hF : (MulAction.fixedPoints G X).Nonempty := by
    by_contra h0
    have := (finite_components_of_eq_empty (Set.not_nonempty_iff_eq_empty.1 h0) 0).2
    omega
  obtain ⟨a, f, v, h', n', R⟩ := exists_quaternionicRelations hp hG hX hP hF
  by_contra hcon
  push Not at hcon
  have h1 : ∀ C, 1 ≤ h' C := fun C => Nat.pos_of_ne_zero fun h0 =>
    hcon C 0 ((h0 ▸ R.projective C).zero_degree 4)
  have h2 : ∀ C, n' C = 2 := fun C => (R.type C (h1 C)).resolve_left fun h4 =>
    hcon C (h' C) (h4 ▸ R.projective C)
  have := R.finite
  have := Fintype.ofFinite (ConnectedComponents (MulAction.fixedPoints G X))
  refine card_ne_of_derivative_eval_eq_one hp R.natDegree_le (univ.image v) ?_ ?_ ?_
  · simpa using R.eval
  · simpa using fun C => R.derivative_two C (h1 C) (h2 C)
  · rw [card_image_of_injective _ R.injective, card_univ, ← Nat.card_eq_fintype_card, hc]

end Components

end TopComb.CechBorel
