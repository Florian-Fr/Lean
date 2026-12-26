module

public import Mathlib.GroupTheory.Nilpotent
public import TopComb.Examples.SubgroupPosets
public import TopComb.Nerve.UpperFiber
public import TopComb.SubgroupComplexes.EquivariantFiberLemma

/-!
# The posets of `p`-subgroups as posets with a group action

A group `G` acts by conjugation on the posets `S_p(G)` of the nontrivial `p`-subgroups and `A_p(G)`
of the nontrivial elementary abelian `p`-subgroups.

* `TopComb.SubgroupComplexes.IsConjInvariant S`: the predicate `S` on the subgroups of `G` is
  invariant under conjugation. Then `G` acts on the poset of the subgroups with `S`. A subgroup `H`
  fixes `P` if and only if `H` normalizes `P`
  (`TopComb.SubgroupComplexes.mem_fixedPoints_iff_le_normalizer`).
* `TopComb.SubgroupComplexes.exists_equivariantHomotopyEquiv_elementaryPSubgroupPoset`: the
  inclusion of `A_p(G)` into `S_p(G)` is an equivariant homotopy equivalence.
* `TopComb.SubgroupComplexes.isEquivariantlyContractible_pSubgroupPoset_iff`: **`S_p(G)` is
  equivariantly contractible if and only if `G` has a nontrivial normal `p`-subgroup.** In
  particular it is contractible in this case
  (`TopComb.SubgroupComplexes.contractibleSpace_pSubgroupPoset`, Quillen).
* `TopComb.SubgroupComplexes.exists_equivariantHomotopyEquiv_radicalPSubgroupPoset`: the inclusion
  of the poset `B_p(G)` of the radical `p`-subgroups, that is, of the nontrivial `p`-subgroups `P`
  with `P = O_p(N_G(P))`, is an equivariant homotopy equivalence (Bouc; Thévenaz and Webb).

## References

* K. S. Brown, *Euler characteristics of groups: the `p`-fractional part*, Invent. Math. 29 (1975).
* D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*, Adv. Math.
  28 (1978), 101–128.
* S. Bouc, *Homologie de certains ensembles ordonnés*, C. R. Acad. Sci. Paris 299 (1984), 49–52.
* J. Thévenaz and P. J. Webb, *Homotopy equivalence of posets with a group action*, J. Combin.
  Theory Ser. A 56 (1991), 173–181.
-/

@[expose] public section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap Pointwise

namespace TopComb.SubgroupComplexes

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

variable {p : ℕ} {G : Type*} [Group G]

/-! ### The conjugation action -/

/-- A predicate on the subgroups of `G` is **conjugation invariant** if it holds for the conjugates
of every subgroup for which it holds. -/
class IsConjInvariant (S : Subgroup G → Prop) : Prop where
  /-- The predicate holds for the conjugates. -/
  smul_mem : ∀ (g : G) (P : Subgroup G), S P → S (MulAut.conj g • P)

variable {S : Subgroup G → Prop} [IsConjInvariant S]

/-- The action of `G` by conjugation on the poset of the subgroups with a conjugation invariant
property. -/
scoped instance conjMulAction : MulAction G {P : Subgroup G // S P} where
  smul g P := ⟨MulAut.conj g • P.1, IsConjInvariant.smul_mem g P.1 P.2⟩
  one_smul P := Subtype.ext (by
    change MulAut.conj (1 : G) • P.1 = P.1
    rw [map_one, one_smul])
  mul_smul g h P := Subtype.ext (by
    change MulAut.conj (g * h) • P.1 = MulAut.conj g • MulAut.conj h • P.1
    rw [map_mul, mul_smul])

@[simp] theorem coe_conj_smul (g : G) (P : {P : Subgroup G // S P}) :
    ((g • P : {P : Subgroup G // S P}) : Subgroup G) = MulAut.conj g • P.1 := rfl

scoped instance covariantClass_conj :
    CovariantClass G {P : Subgroup G // S P} (· • ·) (· ≤ ·) :=
  ⟨fun _ _ _ h => Subgroup.pointwise_smul_le_pointwise_smul_iff.2 h⟩

/-- A group element fixes a subgroup under conjugation if and only if it normalizes it. -/
theorem conj_smul_eq_self_iff {g : G} {P : Subgroup G} :
    MulAut.conj g • P = P ↔ g ∈ Subgroup.normalizer (P : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  rfl

theorem conj_smul_eq_self_of_normal (g : G) (P : Subgroup G) [P.Normal] :
    MulAut.conj g • P = P := Subgroup.Normal.conj_smul_eq_self g P

/-- **Fixed points of the conjugation action.** A subgroup `H` fixes `P` if and only if it is
contained in the normalizer of `P`. -/
theorem mem_fixedPoints_iff_le_normalizer {H : Subgroup G} {P : {P : Subgroup G // S P}} :
    P ∈ MulAction.fixedPoints H {P : Subgroup G // S P} ↔
      H ≤ Subgroup.normalizer (P.1 : Set G) :=
  ⟨fun h g hg => conj_smul_eq_self_iff.1 (congrArg Subtype.val (h ⟨g, hg⟩)),
    fun h g => Subtype.ext (conj_smul_eq_self_iff.2 (h g.2))⟩

/-- Conjugate subgroups have the same order. -/
theorem natCard_conj_smul (g : G) (P : Subgroup G) :
    Nat.card (MulAut.conj g • P : Subgroup G) = Nat.card P :=
  (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) P).toEquiv).symm

/-- If all subgroups with the property `S` are finite, then a conjugate of `P` that is contained in
`P` is equal to `P`. -/
theorem conj_smul_eq_of_le (hS : ∀ P, S P → Finite P) (g : G) (P : {P : Subgroup G // S P})
    (h : g • P ≤ P) : g • P = P := by
  have := hS P.1 P.2
  exact Subtype.ext (Subgroup.eq_of_le_of_card_ge h (natCard_conj_smul g P.1).ge)

/-! ### `S_p(G)` and `A_p(G)` -/

section PSubgroups

variable (p)

instance isConjInvariant_pSubgroup : IsConjInvariant
    (fun P : Subgroup G => P ≠ ⊥ ∧ ∃ n, Nat.card P = p ^ n) where
  smul_mem g P h := ⟨fun h' => h.1 (by
    rw [← inv_smul_smul (MulAut.conj g) P, h', Subgroup.smul_bot]), by
    rw [natCard_conj_smul]
    exact h.2⟩

theorem isElementaryAbelianSubgroup_conj_smul (g : G) {E : Subgroup G}
    (hE : IsElementaryAbelianSubgroup p E) :
    IsElementaryAbelianSubgroup p (MulAut.conj g • E) := by
  constructor
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).1 hx
    obtain ⟨b, hb, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).1 hy
    rw [← smul_mul', ← smul_mul', hE.1 a ha b hb]
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).1 hx
    rw [← smul_pow', hE.2 a ha, smul_one]

instance isConjInvariant_elementaryPSubgroup : IsConjInvariant
    (fun P : Subgroup G => P ≠ ⊥ ∧ (∃ n, Nat.card P = p ^ n) ∧
      IsElementaryAbelianSubgroup p P) where
  smul_mem g P h := ⟨((isConjInvariant_pSubgroup p).smul_mem g P ⟨h.1, h.2.1⟩).1,
    ((isConjInvariant_pSubgroup p).smul_mem g P ⟨h.1, h.2.1⟩).2,
      isElementaryAbelianSubgroup_conj_smul p g h.2.2⟩

variable {p}

theorem finite_of_natCard_eq_pow [hp : Fact p.Prime] {P : Subgroup G}
    (h : ∃ n, Nat.card P = p ^ n) : Finite P := by
  obtain ⟨n, hn⟩ := h
  exact Nat.finite_of_card_ne_zero (hn ▸ pow_ne_zero n hp.out.ne_zero)

/-- The product of two finite `p`-subgroups, one of which normalizes the other, is a finite
`p`-subgroup. -/
theorem exists_natCard_sup_eq_pow [Fact p.Prime] {P Q : Subgroup G}
    (hP : ∃ n, Nat.card P = p ^ n) (hQ : ∃ n, Nat.card Q = p ^ n)
    (h : P ≤ Subgroup.normalizer (Q : Set G)) :
    ∃ n, Nat.card (P ⊔ Q : Subgroup G) = p ^ n := by
  have := finite_of_natCard_eq_pow hP
  have := finite_of_natCard_eq_pow hQ
  have : Finite (P ⊔ Q : Subgroup G) := by
    have h' : ((P ⊔ Q : Subgroup G) : Set G).Finite := by
      rw [Subgroup.coe_mul_of_left_le_normalizer_right P Q h]
      exact (Set.toFinite (P : Set G)).mul (Set.toFinite (Q : Set G))
    exact h'
  exact IsPGroup.iff_card.1 (IsPGroup.to_sup_of_normal_right' (IsPGroup.iff_card.2 hP)
    (IsPGroup.iff_card.2 hQ) h)

/-- If `g` normalizes `P`, it normalizes `Ω₁(Z(P))`. -/
theorem conj_smul_omegaCenter {g : G} {P : Subgroup G} (h : MulAut.conj g • P = P) :
    MulAut.conj g • omegaCenter p P = omegaCenter p P := by
  have key : ∀ g : G, MulAut.conj g • P = P →
      MulAut.conj g • omegaCenter p P ≤ omegaCenter p P := by
    intro g h x hx
    obtain ⟨z, hz, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).1 hx
    refine ⟨h ▸ Subgroup.smul_mem_pointwise_smul _ _ _ hz.1, fun x hx => ?_, ?_⟩
    · rw [← h] at hx
      obtain ⟨y, hy, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).1 hx
      rw [← smul_mul', ← smul_mul', hz.2.1 y hy]
    · rw [← smul_pow', hz.2.2, smul_one]
  refine le_antisymm (key g h) ?_
  have := key g⁻¹ (by rw [map_inv, inv_smul_eq_iff, h])
  rwa [map_inv, ← Subgroup.subset_pointwise_smul_iff] at this

variable (p G)

/-- **Quillen's theorem on the posets of `p`-subgroups, equivariant form.** For a group `G`,
possibly infinite, and a prime `p`, the inclusion of the poset `A_p(G)` of the nontrivial elementary
abelian `p`-subgroups into the poset `S_p(G)` of the nontrivial `p`-subgroups induces an equivariant
homotopy equivalence of the order complexes. -/
theorem exists_equivariantHomotopyEquiv_elementaryPSubgroupPoset [Fact p.Prime]
    [DecidableEq (PSubgroupPoset p G)] :
    ∃ e : EquivariantHomotopyEquiv G (orderComplex (ElementaryPSubgroupPoset p G)).Realization
        (orderComplex (PSubgroupPoset p G)).Realization,
      e.toFun = orderComplexEquivariantMap (elementaryPSubgroupInclusion p) fun _ _ => rfl := by
  refine exists_equivariantHomotopyEquiv_of_fixed_fiber_le
    (conj_smul_eq_of_le fun P hP => finite_of_natCard_eq_pow hP.2.1) finite_Iic_pSubgroupPoset _ _
    fun H P hP => ?_
  have hsmul (h : H) : MulAut.conj h.1 • P.1 = P.1 := congrArg Subtype.val (hP h)
  let X := {E : ElementaryPSubgroupPoset p G //
    E ∈ MulAction.fixedPoints H (ElementaryPSubgroupPoset p G) ∧
      elementaryPSubgroupInclusion p E ≤ P}
  let Z : X := ⟨⟨omegaCenter p P.1, omegaCenter_ne_bot P.2.1 P.2.2,
      exists_natCard_eq_pow_of_le (omegaCenter_le P.1) P.2.2,
      isElementaryAbelianSubgroup_omegaCenter P.1⟩,
    fun h => Subtype.ext (conj_smul_omegaCenter (hsmul h)), omegaCenter_le P.1⟩
  let f : X →o X :=
    { toFun := fun E => ⟨⟨E.1.1 ⊔ omegaCenter p P.1,
        fun h => E.1.2.1 (le_bot_iff.1 (le_sup_left.trans h.le)),
        exists_natCard_eq_pow_of_le (sup_le E.2.2 (omegaCenter_le P.1)) P.2.2,
        E.1.2.2.2.sup_omegaCenter E.2.2⟩, fun h => Subtype.ext (by
          have h₁ : MulAut.conj h.1 • E.1.1 = E.1.1 := congrArg Subtype.val (E.2.1 h)
          change MulAut.conj h.1 • (E.1.1 ⊔ omegaCenter p P.1) = _
          rw [Subgroup.smul_sup, h₁, conj_smul_omegaCenter (hsmul h)]),
        sup_le E.2.2 (omegaCenter_le P.1)⟩
      monotone' := fun E F h => sup_le_sup_right (show E.1.1 ≤ F.1.1 from h) _ }
  exact Nerve.contractibleSpace_realization_orderComplex_of_zigzag' f (OrderHom.const _ Z) Z
    (fun E => show E.1.1 ≤ E.1.1 ⊔ _ from le_sup_left)
    (fun E => show omegaCenter p P.1 ≤ E.1.1 ⊔ _ from le_sup_right) le_rfl

variable {p G}

/-! ### Normal `p`-subgroups -/

/-- If `O` is a nontrivial normal `p`-subgroup of `G`, then `S_p(G)` is equivariantly contractible,
by `P ≤ P O ≥ O`. -/
theorem isEquivariantlyContractible_of_normal [Fact p.Prime] (O : PSubgroupPoset p G)
    [O.1.Normal] : IsEquivariantlyContractible G (PSubgroupPoset p G) := by
  let f : PSubgroupPoset p G →o PSubgroupPoset p G :=
    { toFun := fun P => ⟨P.1 ⊔ O.1, fun h => P.2.1 (le_bot_iff.1 (le_sup_left.trans h.le)),
        exists_natCard_sup_eq_pow P.2.2 O.2.2 (Subgroup.normalizer_eq_top O.1 ▸ le_top)⟩
      monotone' := fun P Q h => sup_le_sup_right (show P.1 ≤ Q.1 from h) _ }
  refine isEquivariantlyContractible_of_zigzag f (OrderHom.const _ O) O (fun g P => ?_)
    (fun g _ => (Subtype.ext (conj_smul_eq_self_of_normal g O.1)).symm)
    (fun g => Subtype.ext (conj_smul_eq_self_of_normal g O.1))
    (fun P => show P.1 ≤ P.1 ⊔ O.1 from le_sup_left)
    (fun P => show O.1 ≤ P.1 ⊔ O.1 from le_sup_right) fun _ => le_rfl
  refine Subtype.ext ?_
  change MulAut.conj g • P.1 ⊔ O.1 = MulAut.conj g • (P.1 ⊔ O.1)
  rw [Subgroup.smul_sup, conj_smul_eq_self_of_normal g O.1]

/-- **Quillen's theorem on normal `p`-subgroups, equivariant form.** The poset `S_p(G)` is
equivariantly contractible if and only if `G` has a nontrivial normal `p`-subgroup.

D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group* (1978), shows
that `S_p(G)` is contractible if `G` has a nontrivial normal `p`-subgroup, and conjectures the
converse for finite `G`. -/
theorem isEquivariantlyContractible_pSubgroupPoset_iff [Fact p.Prime] :
    IsEquivariantlyContractible G (PSubgroupPoset p G) ↔
      ∃ O : PSubgroupPoset p G, O.1.Normal := by
  refine ⟨fun h => ?_, fun ⟨O, hO⟩ => isEquivariantlyContractible_of_normal O⟩
  obtain ⟨O, hO⟩ := h.exists_fixed
  exact ⟨O, .of_conjugate_fixed fun g => congrArg Subtype.val (hO g)⟩

/-- **Quillen's theorem on normal `p`-subgroups.** If `G` has a nontrivial normal `p`-subgroup, then
the poset `S_p(G)` is contractible. -/
theorem contractibleSpace_pSubgroupPoset [Fact p.Prime] (O : PSubgroupPoset p G) [O.1.Normal] :
    ContractibleSpace (orderComplex (PSubgroupPoset p G)).Realization :=
  (isEquivariantlyContractible_of_normal O).contractibleSpace

/-- If `G` has a nontrivial normal `p`-subgroup, then the poset `A_p(G)` is contractible. -/
theorem contractibleSpace_elementaryPSubgroupPoset [Fact p.Prime] (O : PSubgroupPoset p G)
    [O.1.Normal] : ContractibleSpace (orderComplex (ElementaryPSubgroupPoset p G)).Realization := by
  classical
  obtain ⟨e, -⟩ := exists_homotopyEquiv_elementaryPSubgroupPoset p G
  have := contractibleSpace_pSubgroupPoset O
  exact e.contractibleSpace

/-! ### Radical `p`-subgroups -/

variable (p) in
/-- A `p`-subgroup `P` of `G` is **radical** if `P = O_p(N_G(P))`, that is, if `P` is the only
`p`-subgroup `Q` with `P ≤ Q ≤ N_G(P)` that is normal in `N_G(P)`. -/
def IsRadicalPSubgroup (P : Subgroup G) : Prop :=
  (∃ n, Nat.card P = p ^ n) ∧ ∀ Q : Subgroup G, (∃ n, Nat.card Q = p ^ n) → P ≤ Q →
    Q ≤ Subgroup.normalizer (P : Set G) →
      Subgroup.normalizer (P : Set G) ≤ Subgroup.normalizer (Q : Set G) → Q = P

theorem normalizer_conj_smul (g : G) (P : Subgroup G) :
    Subgroup.normalizer ((MulAut.conj g • P : Subgroup G) : Set G) =
      MulAut.conj g • Subgroup.normalizer (P : Set G) := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← conj_smul_eq_self_iff,
    ← conj_smul_eq_self_iff, ← map_inv, MulAut.smul_def, MulAut.conj_apply, map_mul, map_mul,
    mul_smul, mul_smul, inv_inv, map_inv, inv_smul_eq_iff]

variable (p G) in
/-- **The poset `B_p(G)`** of the nontrivial radical `p`-subgroups of `G`. -/
abbrev RadicalPSubgroupPoset : Type _ := {P : Subgroup G // P ≠ ⊥ ∧ IsRadicalPSubgroup p P}

theorem isRadicalPSubgroup_conj_smul (g : G) {P : Subgroup G} (hP : IsRadicalPSubgroup p P) :
    IsRadicalPSubgroup p (MulAut.conj g • P) := by
  refine ⟨by rw [natCard_conj_smul]; exact hP.1, fun Q hQ hPQ hQN hN => ?_⟩
  rw [normalizer_conj_smul] at hQN hN
  have h := hP.2 (MulAut.conj g⁻¹ • Q) (by rw [natCard_conj_smul]; exact hQ)
    (by rwa [map_inv, ← Subgroup.pointwise_smul_subset_iff])
    (by rwa [map_inv, ← Subgroup.subset_pointwise_smul_iff])
    (by rwa [normalizer_conj_smul, map_inv, ← Subgroup.pointwise_smul_subset_iff])
  rwa [map_inv, inv_smul_eq_iff] at h

instance isConjInvariant_radicalPSubgroup : IsConjInvariant
    (fun P : Subgroup G => P ≠ ⊥ ∧ IsRadicalPSubgroup p P) where
  smul_mem g P h := ⟨((isConjInvariant_pSubgroup p).smul_mem g P ⟨h.1, h.2.1⟩).1,
    isRadicalPSubgroup_conj_smul g h.2⟩

variable (p G) in
/-- The inclusion of the poset of the radical `p`-subgroups into the poset of the `p`-subgroups. -/
def radicalPSubgroupInclusion : RadicalPSubgroupPoset p G ↪o PSubgroupPoset p G where
  toFun P := ⟨P.1, P.2.1, P.2.2.1⟩
  inj' _ _ h := Subtype.ext (congrArg Subtype.val h :)
  map_rel_iff' := Iff.rfl

variable (p) in
/-- Isomorphic groups have isomorphic posets of nontrivial `p`-subgroups. -/
def pSubgroupPosetCongr {H : Type*} [Group H] (e : G ≃* H) :
    PSubgroupPoset p G ≃o PSubgroupPoset p H where
  toFun P := ⟨P.1.map e.toMonoidHom, fun h =>
      P.2.1 ((Subgroup.map_eq_bot_iff_of_injective _ e.injective).1 h), by
    rw [Subgroup.card_map_of_injective e.injective]
    exact P.2.2⟩
  invFun P := ⟨P.1.map e.symm.toMonoidHom, fun h =>
      P.2.1 ((Subgroup.map_eq_bot_iff_of_injective _ e.symm.injective).1 h), by
    rw [Subgroup.card_map_of_injective e.symm.injective]
    exact P.2.2⟩
  left_inv P := Subtype.ext (e.mapSubgroup.symm_apply_apply P.1)
  right_inv P := Subtype.ext (e.mapSubgroup.apply_symm_apply P.1)
  map_rel_iff' := Subgroup.map_le_map_iff_of_injective e.injective

/-- **Normalizers grow in finite `p`-groups.** If `P < R` and `R` is a finite `p`-subgroup, then
`P < R ⊓ N_G(P)`. -/
theorem lt_inf_normalizer [Fact p.Prime] {P R : Subgroup G} (hR : ∃ n, Nat.card R = p ^ n)
    (h : P < R) : P < R ⊓ Subgroup.normalizer (P : Set G) := by
  have := finite_of_natCard_eq_pow hR
  have := (IsPGroup.iff_card.2 hR).isNilpotent
  have h₁ : P.subgroupOf R < ⊤ := lt_top_iff_ne_top.2 fun h' =>
    h.not_ge (Subgroup.subgroupOf_eq_top.1 h')
  obtain ⟨-, x, hx, hxP⟩ := IsConcreteLE.lt_iff_le_and_exists.1
    (Group.normalizerCondition_of_isNilpotent (P.subgroupOf R) h₁)
  refine IsConcreteLE.lt_iff_le_and_exists.2 ⟨le_inf h.le Subgroup.le_normalizer, x.1,
    Subgroup.mem_inf.2 ⟨x.2, ?_⟩,
    fun h' => hxP (Subgroup.mem_subgroupOf.2 h')⟩
  rw [Subgroup.mem_normalizer_iff] at hx ⊢
  intro y
  constructor
  · intro hy
    exact Subgroup.mem_subgroupOf.1 ((hx ⟨y, h.le hy⟩).1 (Subgroup.mem_subgroupOf.2 hy))
  · intro hy
    have hyR : y ∈ R := by
      have := R.mul_mem (R.mul_mem (R.inv_mem x.2) (h.le hy)) x.2
      simpa [mul_assoc] using this
    exact Subgroup.mem_subgroupOf.1 ((hx ⟨y, hyR⟩).2 (Subgroup.mem_subgroupOf.2 hy))

/-- If `P` is a `p`-subgroup that is not radical, then for every subgroup `H` of its normalizer the
poset of the `p`-subgroups greater than `P` that are normalized by `H` is contractible. The proof
uses `R ≥ N_R(P) ≤ N_R(P) Q ≥ Q`, where `Q` is a `p`-subgroup greater than `P` that is normal in
`N_G(P)`. -/
theorem contractibleSpace_lt_of_not_isRadical [Fact p.Prime] {P : PSubgroupPoset p G}
    (hP : ¬ IsRadicalPSubgroup p P.1) {H : Subgroup G}
    (hH : P ∈ MulAction.fixedPoints H (PSubgroupPoset p G)) :
    ContractibleSpace (orderComplex {R : PSubgroupPoset p G //
      R ∈ MulAction.fixedPoints H (PSubgroupPoset p G) ∧ P < R}).Realization := by
  classical
  obtain ⟨Q, hQ, hPQ, hQN, hN, hne⟩ : ∃ Q : Subgroup G, (∃ n, Nat.card Q = p ^ n) ∧ P.1 ≤ Q ∧
      Q ≤ Subgroup.normalizer (P.1 : Set G) ∧
        Subgroup.normalizer (P.1 : Set G) ≤ Subgroup.normalizer (Q : Set G) ∧ Q ≠ P.1 := by
    by_contra h
    push Not at h
    exact hP ⟨P.2.2, h⟩
  have hHN := mem_fixedPoints_iff_le_normalizer.1 hH
  have hPlt : P.1 < Q := lt_of_le_of_ne hPQ hne.symm
  let X := {R : PSubgroupPoset p G // R ∈ MulAction.fixedPoints H (PSubgroupPoset p G) ∧ P < R}
  have hbot {R : Subgroup G} (h : P.1 ≤ R) : R ≠ ⊥ := fun h' => P.2.1 (le_bot_iff.1 (h' ▸ h))
  let N := Subgroup.normalizer (P.1 : Set G)
  have hsmulN (h : H) : MulAut.conj h.1 • N = N := by
    rw [← normalizer_conj_smul, show MulAut.conj h.1 • P.1 = P.1 from congrArg Subtype.val (hH h)]
  have hsmulQ (h : H) : MulAut.conj h.1 • Q = Q := conj_smul_eq_self_iff.2 (hN (hHN h.2))
  have hsmul (R : X) (h : H) : MulAut.conj h.1 • R.1.1 = R.1.1 := congrArg Subtype.val (R.2.1 h)
  have hinf (R : X) : ∃ n, Nat.card (R.1.1 ⊓ N : Subgroup G) = p ^ n :=
    exists_natCard_eq_pow_of_le inf_le_left R.1.2.2
  let f₁ : X →o X :=
    { toFun := fun R => ⟨⟨R.1.1 ⊓ N, hbot (lt_inf_normalizer R.1.2.2 R.2.2).le, hinf R⟩,
        fun h => Subtype.ext (by
          change MulAut.conj h.1 • (R.1.1 ⊓ N) = R.1.1 ⊓ N
          rw [Subgroup.smul_inf, hsmul, hsmulN]), lt_inf_normalizer R.1.2.2 R.2.2⟩
      monotone' := fun R R' h => inf_le_inf_right N (show R.1.1 ≤ R'.1.1 from h) }
  let f₂ : X →o X :=
    { toFun := fun R => ⟨⟨(R.1.1 ⊓ N) ⊔ Q, hbot (hPQ.trans le_sup_right),
        exists_natCard_sup_eq_pow (hinf R) hQ (inf_le_right.trans hN)⟩,
        fun h => Subtype.ext (by
          change MulAut.conj h.1 • ((R.1.1 ⊓ N) ⊔ Q) = (R.1.1 ⊓ N) ⊔ Q
          rw [Subgroup.smul_sup, Subgroup.smul_inf, hsmul, hsmulN, hsmulQ]),
        hPlt.trans_le le_sup_right⟩
      monotone' := fun R R' h =>
        sup_le_sup_right (inf_le_inf_right N (show R.1.1 ≤ R'.1.1 from h)) _ }
  let Q₀ : X := ⟨⟨Q, hbot hPQ, hQ⟩, fun h => Subtype.ext (hsmulQ h), hPlt⟩
  have := Nerve.contractibleSpace_realization_orderComplex_of_zigzag' (P := Xᵒᵈ) f₁.dual f₂.dual
    (OrderDual.toDual Q₀) (fun R => show (R.ofDual).1.1 ⊓ N ≤ (R.ofDual).1.1 from inf_le_left)
    (fun R => show (R.ofDual).1.1 ⊓ N ≤ ((R.ofDual).1.1 ⊓ N) ⊔ Q from le_sup_left)
    fun R => show Q ≤ ((R.ofDual).1.1 ⊓ N) ⊔ Q from le_sup_right
  exact (Nerve.orderComplexDualHomeomorph X).contractibleSpace

variable (p G) in
/-- **The radical `p`-subgroups** (S. Bouc, *Homologie de certains ensembles ordonnés*, 1984; the
equivariant form is due to J. Thévenaz and P. J. Webb, *Homotopy equivalence of posets with a group
action*, 1991). For a finite group `G` the inclusion of the poset `B_p(G)` of the nontrivial
`p`-subgroups `P` with `P = O_p(N_G(P))` into the poset `S_p(G)` of all nontrivial `p`-subgroups
induces an equivariant homotopy equivalence of the order complexes. -/
theorem exists_equivariantHomotopyEquiv_radicalPSubgroupPoset [Finite G] [Fact p.Prime]
    [DecidableEq (PSubgroupPoset p G)] :
    ∃ e : EquivariantHomotopyEquiv G (orderComplex (RadicalPSubgroupPoset p G)).Realization
        (orderComplex (PSubgroupPoset p G)).Realization,
      e.toFun = orderComplexEquivariantMap (radicalPSubgroupInclusion p G : _ →o _)
        fun _ _ => rfl :=
  exists_equivariantHomotopyEquiv_orderEmbedding _ (fun _ _ => rfl) fun _ P hP hH =>
    contractibleSpace_lt_of_not_isRadical (fun h => hP ⟨⟨P.1, P.2.1, h⟩, rfl⟩) hH

end PSubgroups

end TopComb.SubgroupComplexes
