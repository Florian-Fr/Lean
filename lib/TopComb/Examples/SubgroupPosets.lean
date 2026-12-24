module

public import Mathlib.GroupTheory.PGroup
public import TopComb.Nerve.LowerFiniteFiber
public import TopComb.Nerve.OrderComplex

/-!
# Posets of `p`-subgroups

For a group `G` and a prime `p`, let `S_p(G)` be the set of the nontrivial subgroups whose order is
a power of `p`, and `A_p(G)` the set of the nontrivial elementary abelian `p`-subgroups of `G`, both
ordered by inclusion.

* `TopComb.PSubgroupPoset p G`, `TopComb.ElementaryPSubgroupPoset p G`: these posets.
* `TopComb.omegaCenter p P`: the group `Ω₁(Z(P))` of the elements `z` of the centre of `P` with
  `z ^ p = 1`. It is nontrivial if `P` is a nontrivial finite `p`-group.
* `TopComb.contractibleSpace_elementarySubgroups_le`: if `P` is a nontrivial `p`-subgroup, the poset
  of the nontrivial elementary abelian subgroups of `P` is contractible, by `E ≤ E Ω₁(Z(P)) ≥
  Ω₁(Z(P))`.
* `TopComb.exists_homotopyEquiv_elementaryPSubgroupPoset`: **the inclusion of `A_p(G)` into
  `S_p(G)` induces a homotopy equivalence of the order complexes** (D. Quillen). The group `G` may
  be infinite.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*, Adv. Math.
  28 (1978), 101–128, Proposition 2.1.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Definition 9.8, p. 132.
-/

@[expose] public section

open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

variable (p : ℕ) (G : Type*) [Group G]

/-- **The poset `S_p(G)`** of the nontrivial subgroups of `G` whose order is a power of `p`. -/
abbrev PSubgroupPoset : Type _ := {P : Subgroup G // P ≠ ⊥ ∧ ∃ n, Nat.card P = p ^ n}

/-- A subgroup is elementary abelian if it is commutative and all its elements `x` satisfy
`x ^ p = 1`. -/
def IsElementaryAbelianSubgroup {G : Type*} [Group G] (E : Subgroup G) : Prop :=
  (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) ∧ ∀ x ∈ E, x ^ p = 1

/-- **The poset `A_p(G)`** of the nontrivial elementary abelian `p`-subgroups of `G`, that is, of
the elements of `S_p(G)` that are elementary abelian. -/
abbrev ElementaryPSubgroupPoset : Type _ :=
  {P : Subgroup G // P ≠ ⊥ ∧ (∃ n, Nat.card P = p ^ n) ∧ IsElementaryAbelianSubgroup p P}

variable {G}

/-- The inclusion `A_p(G) → S_p(G)`. -/
def elementaryPSubgroupInclusion : ElementaryPSubgroupPoset p G →o PSubgroupPoset p G where
  toFun E := ⟨E.1, E.2.1, E.2.2.1⟩
  monotone' _ _ h := h

@[simp] theorem coe_elementaryPSubgroupInclusion (E : ElementaryPSubgroupPoset p G) :
    (elementaryPSubgroupInclusion p E : Subgroup G) = E.1 := rfl

/-- For a finite group and a prime `p`, the order of a subgroup is a power of `p` if and only if the
subgroup is a `p`-group. -/
theorem natCard_eq_pow_iff_isPGroup [Finite G] [Fact p.Prime] {P : Subgroup G} :
    (∃ n, Nat.card P = p ^ n) ↔ IsPGroup p P := IsPGroup.iff_card.symm

/-- **The group `Ω₁(Z(P))`** of the elements `z` of the centre of `P` with `z ^ p = 1`, as a
subgroup of `G`. -/
def omegaCenter (P : Subgroup G) : Subgroup G where
  carrier := {z | z ∈ P ∧ (∀ x ∈ P, z * x = x * z) ∧ z ^ p = 1}
  mul_mem' := by
    rintro a b ⟨ha, ha', hap⟩ ⟨hb, hb', hbp⟩
    refine ⟨P.mul_mem ha hb, fun x hx => ?_, ?_⟩
    · rw [mul_assoc, hb' x hx, ← mul_assoc, ha' x hx, mul_assoc]
    · rw [(show Commute a b from ha' b hb).mul_pow, hap, hbp, one_mul]
  one_mem' := ⟨P.one_mem, fun x _ => by rw [one_mul, mul_one], one_pow p⟩
  inv_mem' := by
    rintro a ⟨ha, ha', hap⟩
    refine ⟨P.inv_mem ha, fun x hx => ?_, by rw [inv_pow, hap, inv_one]⟩
    exact ((show Commute a x from ha' x hx).inv_left).eq

variable {p}

theorem mem_omegaCenter {P : Subgroup G} {z : G} :
    z ∈ omegaCenter p P ↔ z ∈ P ∧ (∀ x ∈ P, z * x = x * z) ∧ z ^ p = 1 := Iff.rfl

theorem omegaCenter_le (P : Subgroup G) : omegaCenter p P ≤ P := fun _ h => h.1

/-- The group `Ω₁(Z(P))` is elementary abelian. -/
theorem isElementaryAbelianSubgroup_omegaCenter (P : Subgroup G) :
    IsElementaryAbelianSubgroup p (omegaCenter p P) :=
  ⟨fun _ hx y hy => hx.2.1 y hy.1, fun _ hx => hx.2.2⟩

/-- The group `Ω₁(Z(P))` is nontrivial if `P` is a nontrivial finite `p`-group. -/
theorem omegaCenter_ne_bot [Fact p.Prime] {P : Subgroup G} (hP : P ≠ ⊥)
    (hcard : ∃ n, Nat.card P = p ^ n) : omegaCenter p P ≠ ⊥ := by
  have : Finite P := by
    obtain ⟨n, hn⟩ := hcard
    refine Nat.finite_of_card_ne_zero ?_
    rw [hn]
    exact pow_ne_zero n (Fact.out : p.Prime).ne_zero
  have hpP : IsPGroup p P := IsPGroup.iff_card.2 hcard
  have : Nontrivial P := P.nontrivial_iff_ne_bot.2 hP
  have := hpP.center_nontrivial
  obtain ⟨n, hn, hn'⟩ := (hpP.to_subgroup (Subgroup.center P)).nontrivial_iff_card.1 this
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center P) p
    (hn' ▸ dvd_pow_self p hn.ne')
  intro h
  have hmem : ((z : P) : G) ∈ omegaCenter p P := by
    refine ⟨z.1.2, fun x hx => ?_, ?_⟩
    · exact congrArg Subtype.val (Subgroup.mem_center_iff.1 z.2 ⟨x, hx⟩).symm
    · have := pow_orderOf_eq_one z
      rw [hz] at this
      exact_mod_cast congrArg (fun w : Subgroup.center P => ((w : P) : G)) this
  rw [h, Subgroup.mem_bot] at hmem
  have h1 : z = 1 := Subtype.ext (Subtype.ext hmem)
  rw [h1, orderOf_one] at hz
  exact (Fact.out : p.Prime).one_lt.ne hz

/-- If `E` is an elementary abelian subgroup of `P`, then so is `E Ω₁(Z(P))`. -/
theorem IsElementaryAbelianSubgroup.sup_omegaCenter {P E : Subgroup G}
    (hE : IsElementaryAbelianSubgroup p E) (hEP : E ≤ P) :
    IsElementaryAbelianSubgroup p (E ⊔ omegaCenter p P) := by
  have hmem : ∀ x ∈ E ⊔ omegaCenter p P, ∃ a ∈ E, ∃ z ∈ omegaCenter p P, a * z = x := by
    intro x hx
    rw [Subgroup.sup_eq_closure] at hx
    refine Subgroup.closure_induction (p := fun x _ => ∃ a ∈ E, ∃ z ∈ omegaCenter p P, a * z = x)
      ?_ ⟨1, one_mem _, 1, one_mem _, mul_one 1⟩ ?_ ?_ hx
    · rintro x (hx | hx)
      exacts [⟨x, hx, 1, one_mem _, mul_one x⟩, ⟨1, one_mem _, x, hx, one_mul x⟩]
    · rintro _ _ - - ⟨a, ha, z, hz, rfl⟩ ⟨b, hb, w, hw, rfl⟩
      refine ⟨a * b, mul_mem ha hb, z * w, mul_mem hz hw, ?_⟩
      exact ((show Commute z b from hz.2.1 b (hEP hb)).symm.mul_mul_mul_comm a w)
    · rintro _ - ⟨a, ha, z, hz, rfl⟩
      refine ⟨a⁻¹, inv_mem ha, z⁻¹, inv_mem hz, ?_⟩
      rw [← mul_inv_rev, hz.2.1 a (hEP ha)]
  constructor
  · intro x hx y hy
    obtain ⟨a, ha, z, hz, rfl⟩ := hmem x hx
    obtain ⟨b, hb, w, hw, rfl⟩ := hmem y hy
    have h1 : Commute a b := hE.1 a ha b hb
    have h2 : Commute z b := hz.2.1 b (hEP hb)
    have h3 : Commute w a := hw.2.1 a (hEP ha)
    have h4 : Commute z w := hz.2.1 w hw.1
    exact (h1.mul_right h3.symm).mul_left (h2.mul_right h4)
  · intro x hx
    obtain ⟨a, ha, z, hz, rfl⟩ := hmem x hx
    have h2 : Commute a z := (hz.2.1 a (hEP ha)).symm
    rw [h2.mul_pow, hE.2 a ha, hz.2.2, one_mul]

/-- A subgroup of a finite `p`-subgroup has order a power of `p`. -/
theorem exists_natCard_eq_pow_of_le [Fact p.Prime] {P Q : Subgroup G} (hQ : Q ≤ P)
    (hP : ∃ n, Nat.card P = p ^ n) : ∃ n, Nat.card Q = p ^ n := by
  obtain ⟨n, hn⟩ := hP
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1
    (hn ▸ Subgroup.card_dvd_of_le hQ)
  exact ⟨m, hm⟩

/-- **The poset of the nontrivial elementary abelian subgroups of a nontrivial `p`-subgroup `P` is
contractible**, by the comparisons `E ≤ E Ω₁(Z(P)) ≥ Ω₁(Z(P))`. -/
theorem contractibleSpace_elementarySubgroups_le [Fact p.Prime] (P : PSubgroupPoset p G) :
    ContractibleSpace
      (orderComplex {E : ElementaryPSubgroupPoset p G //
        elementaryPSubgroupInclusion p E ≤ P}).Realization := by
  have hZ : ∃ n, Nat.card (omegaCenter p P.1) = p ^ n :=
    exists_natCard_eq_pow_of_le (omegaCenter_le P.1) P.2.2
  let Z : {E : ElementaryPSubgroupPoset p G // elementaryPSubgroupInclusion p E ≤ P} :=
    ⟨⟨omegaCenter p P.1, omegaCenter_ne_bot P.2.1 P.2.2, hZ,
      isElementaryAbelianSubgroup_omegaCenter P.1⟩, omegaCenter_le P.1⟩
  let f : {E : ElementaryPSubgroupPoset p G // elementaryPSubgroupInclusion p E ≤ P} →o
      {E : ElementaryPSubgroupPoset p G // elementaryPSubgroupInclusion p E ≤ P} :=
    { toFun := fun E => ⟨⟨E.1.1 ⊔ omegaCenter p P.1,
        fun h => E.1.2.1 (le_bot_iff.1 (le_sup_left.trans h.le)),
        exists_natCard_eq_pow_of_le (sup_le E.2 (omegaCenter_le P.1)) P.2.2,
        E.1.2.2.2.sup_omegaCenter E.2⟩, sup_le E.2 (omegaCenter_le P.1)⟩
      monotone' := fun E F h => sup_le_sup_right (show E.1.1 ≤ F.1.1 from h) _ }
  exact Nerve.contractibleSpace_realization_orderComplex_of_zigzag' f (OrderHom.const _ Z) Z
    (fun E => show E.1.1 ≤ E.1.1 ⊔ _ from le_sup_left)
    (fun E => show omegaCenter p P.1 ≤ E.1.1 ⊔ _ from le_sup_right) le_rfl

/-- A subgroup whose order is a power of `p` contains only finitely many subgroups. -/
theorem finite_Iic_pSubgroupPoset [Fact p.Prime] (P : PSubgroupPoset p G) :
    (Set.Iic P).Finite := by
  obtain ⟨n, hn⟩ := P.2.2
  have : Finite P.1 := Nat.finite_of_card_ne_zero (by
    rw [hn]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  refine Set.Finite.subset (((P.1 : Set G).toFinite.powerset).preimage
    (f := fun Q : PSubgroupPoset p G => (Q.1 : Set G)) ?_) fun Q hQ => ?_
  · exact fun Q _ Q' _ h => Subtype.ext (SetLike.coe_injective h)
  · exact hQ

variable (p G)

/-- **Quillen's theorem on the posets of `p`-subgroups.** For a group `G`, possibly infinite, and a
prime `p`, the inclusion `A_p(G) → S_p(G)` induces a homotopy equivalence of the order complexes. -/
theorem exists_homotopyEquiv_elementaryPSubgroupPoset [Fact p.Prime]
    [DecidableEq (PSubgroupPoset p G)] :
    ∃ e : (orderComplex (ElementaryPSubgroupPoset p G)).Realization ≃ₕ
        (orderComplex (PSubgroupPoset p G)).Realization,
      ⇑e.toFun = (orderComplexMap (elementaryPSubgroupInclusion p)).realizationMap :=
  Nerve.exists_homotopyEquiv_orderComplexMap_of_finite_Iic finite_Iic_pSubgroupPoset _
    contractibleSpace_elementarySubgroups_le

end TopComb
