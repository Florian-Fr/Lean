module

public import TopComb.Nerve.DominatedVertices
public import TopComb.SubgroupComplexes.PSubgroups

/-!
# Normal chains of `p`-subgroups

A chain `P₀ < P₁ < ⋯ < Pₙ` of `p`-subgroups of a group `G` is normal if every `Pᵢ` is normal in
`Pₙ`. The nontrivial normal chains form a subcomplex `R_p(G)` of the order complex of `S_p(G)`. The
alternating sums over the orbits of normal chains occur in the reformulation of Alperin's weight
conjecture by R. Knörr and G. R. Robinson.

* `TopComb.nonempty_equivariantHomotopyEquiv_of_chains`: let `K` be a stable subcomplex of the order
  complex of a poset `X`. If for all `x` and all subgroups `H` that fix `x` the chains in `K` of
  fixed elements `y ≤ x` form a contractible complex, then `K` is equivariantly homotopy equivalent
  to the order complex of `X`.
* `TopComb.SubgroupComplexes.normalChainComplex p G`: the complex `R_p(G)`.
* `TopComb.SubgroupComplexes.nonempty_equivariantHomotopyEquiv_normalChainComplex`: **`R_p(G)` is
  equivariantly homotopy equivalent to the order complex of `S_p(G)`** (Thévenaz and Webb).

## References

* R. Knörr and G. R. Robinson, *Some remarks on a conjecture of Alperin*, J. London Math. Soc. 39
  (1989), 48–60.
* J. Thévenaz and P. J. Webb, *Homotopy equivalence of posets with a group action*, J. Combin.
  Theory Ser. A 56 (1991), 173–181.
-/

@[expose] public section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap Pointwise

namespace TopComb

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant faceMulActionPre covariantClass_face

/-! ### Subcomplexes of order complexes -/

section Chains

universe u

variable {G : Type*} [Group G] {X : Type u} [PartialOrder X] [MulAction G X]
  [CovariantClass G X (· • ·) (· ≤ ·)] (K : AbstractSimplicialComplex X) [K.IsSimplicialAction G]
  (hK : ∀ σ ∈ K, IsChain (· ≤ ·) (σ : Set X))

omit [CovariantClass G X (· • ·) (· ≤ ·)] [MulAction G X] [Group G] [K.IsSimplicialAction G] in
include hK in
theorem exists_isGreatest_face (σ : Face K.toPreAbstractSimplicialComplex) :
    ∃ x, IsGreatest (σ.1 : Set X) x := by
  obtain ⟨x, hx, h⟩ := IsChain.exists_isGreatest (hK σ.1 σ.2) σ.1.finite_toSet
    (Finset.coe_nonempty.2 (K.isRelLowerSet_faces σ.2).1)
  exact ⟨x, hx, h⟩

/-- The map that sends a chain to its greatest element. -/
noncomputable def greatestOfFace : Face K.toPreAbstractSimplicialComplex →o X where
  toFun σ := (exists_isGreatest_face K hK σ).choose
  monotone' σ τ h := (exists_isGreatest_face K hK τ).choose_spec.2
    (h (exists_isGreatest_face K hK σ).choose_spec.1)

omit [CovariantClass G X (· • ·) (· ≤ ·)] [MulAction G X] [Group G] [K.IsSimplicialAction G] in
theorem isGreatest_greatestOfFace (σ : Face K.toPreAbstractSimplicialComplex) :
    IsGreatest (σ.1 : Set X) (greatestOfFace K hK σ) :=
  (exists_isGreatest_face K hK σ).choose_spec

theorem greatestOfFace_smul (g : G) (σ : Face K.toPreAbstractSimplicialComplex) :
    greatestOfFace K hK (g • σ) = g • greatestOfFace K hK σ := by
  refine (isGreatest_greatestOfFace K hK (g • σ)).unique ⟨?_, ?_⟩
  · exact Finset.mem_coe.2 (Finset.mem_map_of_mem _ (isGreatest_greatestOfFace K hK σ).1)
  · rintro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    exact smul_le_smul_of_covariant g ((isGreatest_greatestOfFace K hK σ).2 hy)

include hK in
/-- **Subcomplexes of order complexes.** Let `K` be a subcomplex of the order complex of a poset `X`
with finite lower intervals, stable under the group `G`. If for all `x : X` and all subgroups `H`
that fix `x` the chains in `K` whose elements are fixed by `H` and at most `x` form a contractible
complex, then the realization of `K` is equivariantly homotopy equivalent to the realization of the
order complex of `X`. -/
theorem nonempty_equivariantHomotopyEquiv_of_chains (hX : ∀ x : X, (Set.Iic x).Finite)
    (hc : ∀ (H : Subgroup G) (x : X), x ∈ MulAction.fixedPoints H X → ContractibleSpace
      (Nerve.Poly (Nerve.fullSub K.toPreAbstractSimplicialComplex
        {y | y ∈ MulAction.fixedPoints H X ∧ y ≤ x}))) :
    Nonempty (EquivariantHomotopyEquiv G K.Realization (orderComplex X).Realization) := by
  classical
  have hregX := smul_eq_of_smul_le_of_finite_Iic (G := G) hX
  have hreg : ∀ (g : G) (σ : Face K.toPreAbstractSimplicialComplex), g • σ ≤ σ → g • σ = σ :=
    fun g σ h => Subtype.ext (Finset.eq_of_subset_of_card_le h (Finset.card_map _).ge)
  obtain ⟨e, -⟩ := exists_equivariantHomotopyEquiv_of_fixed_fiber_le hreg hX
    (greatestOfFace K hK) (greatestOfFace_smul K hK) fun H x hx => by
      have := hc H x hx
      let o : {σ : Face K.toPreAbstractSimplicialComplex //
          σ ∈ MulAction.fixedPoints H (Face K.toPreAbstractSimplicialComplex) ∧
            greatestOfFace K hK σ ≤ x} ≃o
          Face (Nerve.fullSub K.toPreAbstractSimplicialComplex
            {y | y ∈ MulAction.fixedPoints H X ∧ y ≤ x}) :=
        { toFun := fun σ => ⟨σ.1.1, σ.1.2, fun y hy => ⟨fun h =>
            smul_eq_of_map_eq_orderComplex hregX h.1 (mem_orderComplex_iff.2
              ⟨(K.isRelLowerSet_faces σ.1.2).1, hK _ σ.1.2⟩)
                (congrArg Subtype.val (σ.2.1 h)) y hy,
            ((isGreatest_greatestOfFace K hK σ.1).2 hy).trans σ.2.2⟩⟩
          invFun := fun σ => ⟨⟨σ.1, σ.2.1⟩, fun h => Subtype.ext (by
              change σ.1.map ⟨(h.1 • ·), MulAction.injective h.1⟩ = σ.1
              ext y
              rw [Finset.mem_map]
              constructor
              · rintro ⟨z, hz, rfl⟩
                exact Set.mem_of_eq_of_mem ((σ.2.2 hz).1 h) hz
              · exact fun hy => ⟨y, hy, (σ.2.2 hy).1 h⟩),
            (σ.2.2 (isGreatest_greatestOfFace K hK ⟨σ.1, σ.2.1⟩).1).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact ((Nerve.orderComplexHomeomorphOfOrderIso o).trans
        (Nerve.orderComplexFaceHomeomorph _)).contractibleSpace
  exact ⟨(equivariantHomotopyEquivFace K).trans e⟩

end Chains

/-! ### Normal chains -/

namespace SubgroupComplexes

variable {p : ℕ} {G : Type*} [Group G]

variable (p G) in
/-- **The complex `R_p(G)` of the normal chains of `p`-subgroups.** The faces are the nonempty
finite chains of nontrivial `p`-subgroups such that every member is normal in all larger members,
that is, in the greatest member. -/
def normalChainComplex : AbstractSimplicialComplex (PSubgroupPoset p G) where
  faces := {σ | σ.Nonempty ∧ IsChain (fun P Q : PSubgroupPoset p G =>
    P ≤ Q ∧ Q.1 ≤ Subgroup.normalizer (P.1 : Set G)) (σ : Set (PSubgroupPoset p G))}
  isRelLowerSet_faces _ hσ := ⟨hσ.1, fun _ hτ hne => ⟨hne, hσ.2.mono (Finset.coe_subset.2 hτ)⟩⟩
  singleton_mem P := ⟨Finset.singleton_nonempty P, by
    rw [Finset.coe_singleton]
    exact IsChain.singleton⟩

theorem mem_normalChainComplex {σ : Finset (PSubgroupPoset p G)} :
    σ ∈ normalChainComplex p G ↔ σ.Nonempty ∧ IsChain (fun P Q : PSubgroupPoset p G =>
      P ≤ Q ∧ Q.1 ≤ Subgroup.normalizer (P.1 : Set G)) (σ : Set (PSubgroupPoset p G)) := Iff.rfl

/-- The faces of `R_p(G)` are the finite chains all of whose members are normal in the greatest
member. -/
theorem mem_normalChainComplex_iff_isGreatest {σ : Finset (PSubgroupPoset p G)}
    {Q : PSubgroupPoset p G} (hQ : IsGreatest (σ : Set (PSubgroupPoset p G)) Q) :
    σ ∈ normalChainComplex p G ↔ IsChain (· ≤ ·) (σ : Set (PSubgroupPoset p G)) ∧
      ∀ P ∈ σ, Q.1 ≤ Subgroup.normalizer (P.1 : Set G) := by
  constructor
  · refine fun h => ⟨h.2.mono_rel fun _ _ h => h.1, fun P hP => ?_⟩
    by_cases hPQ : P = Q
    · exact hPQ ▸ Subgroup.le_normalizer
    · rcases h.2 hP hQ.1 hPQ with h | h
      · exact h.2
      · exact absurd (le_antisymm (hQ.2 hP) h.1) hPQ
  · refine fun h => ⟨⟨Q, hQ.1⟩, fun P hP R hR hPR => ?_⟩
    exact (h.1 hP hR hPR).imp (fun h' => ⟨h', le_trans (hQ.2 hR : R.1 ≤ Q.1) (h.2 P hP)⟩)
      fun h' => ⟨h', le_trans (hQ.2 hP : P.1 ≤ Q.1) (h.2 R hR)⟩

instance isSimplicialAction_normalChainComplex :
    (normalChainComplex p G).IsSimplicialAction G where
  smul_mem g σ hσ := by
    refine ⟨hσ.1.map, ?_⟩
    rw [Finset.coe_map]
    refine hσ.2.image_of_map_rel _ _ _ fun P Q h => ⟨smul_le_smul_of_covariant g h.1, ?_⟩
    change MulAut.conj g • Q.1 ≤ Subgroup.normalizer ((MulAut.conj g • P.1 : Subgroup G) : Set G)
    rw [normalizer_conj_smul]
    exact Subgroup.pointwise_smul_le_pointwise_smul_iff.2 h.2

theorem omegaCenter_le_normalizer {P Q : Subgroup G} (h : P ≤ Q) :
    omegaCenter p Q ≤ Subgroup.normalizer (P : Set G) := fun z hz => by
  refine Subgroup.mem_normalizer_iff.2 fun x => ?_
  constructor
  · intro hx
    rwa [hz.2.1 x (h hx), mul_inv_cancel_right]
  · intro hx
    have h₁ := hz.2.1 _ (h hx)
    have h₂ : x = z * x * z⁻¹ := by
      have : z * (z * x * z⁻¹) * z⁻¹ = z * x * z⁻¹ := by rw [h₁]; group
      have h₃ := mul_right_cancel this
      exact (mul_left_cancel h₃).symm
    rwa [h₂]

theorem le_normalizer_omegaCenter {P Q : Subgroup G} (h : P ≤ Q) :
    P ≤ Subgroup.normalizer ((omegaCenter p Q : Subgroup G) : Set G) := fun _ hx =>
  conj_smul_eq_self_iff.1 (conj_smul_omegaCenter (conj_smul_eq_self_iff.2
    (Subgroup.le_normalizer (h hx))))

theorem le_normalizer_sup {P Q R : Subgroup G} (hP : R ≤ Subgroup.normalizer (P : Set G))
    (hQ : R ≤ Subgroup.normalizer (Q : Set G)) :
    R ≤ Subgroup.normalizer ((P ⊔ Q : Subgroup G) : Set G) := fun x hx =>
  conj_smul_eq_self_iff.1 (by
    rw [Subgroup.smul_sup, conj_smul_eq_self_iff.2 (hP hx), conj_smul_eq_self_iff.2 (hQ hx)])

/-- For a `p`-subgroup `Q` and a subgroup `H` that normalizes `Q` the normal chains of the
`p`-subgroups of `Q` that are normalized by `H` form a contractible complex: remove the subgroups
`P` that do not contain `Z = Ω₁(Z(Q))`, the large ones first. When it is its turn, `P` is dominated
by `P Z`. The rest is a cone with apex `Z`. -/
theorem contractibleSpace_normalChains [Fact p.Prime] {Q : PSubgroupPoset p G} {H : Subgroup G}
    (hQ : Q ∈ MulAction.fixedPoints H (PSubgroupPoset p G)) :
    ContractibleSpace (Nerve.Poly (Nerve.fullSub (normalChainComplex p G).toPreAbstractSimplicialComplex
      {P | P ∈ MulAction.fixedPoints H (PSubgroupPoset p G) ∧ P ≤ Q})) := by
  classical
  set S : Set (PSubgroupPoset p G) :=
    {P | P ∈ MulAction.fixedPoints H (PSubgroupPoset p G) ∧ P ≤ Q} with hS
  set K := Nerve.fullSub (normalChainComplex p G).toPreAbstractSimplicialComplex S
  have hsmul (h : H) : MulAut.conj h.1 • Q.1 = Q.1 := congrArg Subtype.val (hQ h)
  let Z : PSubgroupPoset p G := ⟨omegaCenter p Q.1, omegaCenter_ne_bot Q.2.1 Q.2.2,
    exists_natCard_eq_pow_of_le (omegaCenter_le Q.1) Q.2.2⟩
  have hZS : Z ∈ S :=
    ⟨fun h => Subtype.ext (conj_smul_omegaCenter (hsmul h)), omegaCenter_le Q.1⟩
  have hfin : {P | P ∈ S ∧ ¬ Z ≤ P}.Finite :=
    (finite_Iic_pSubgroupPoset Q).subset fun P hP => hP.1.2
  let B : Finset (PSubgroupPoset p G) := hfin.toFinset
  have hB {P : PSubgroupPoset p G} : P ∈ B ↔ P ∈ S ∧ ¬ Z ≤ P := hfin.mem_toFinset
  suffices h : ∀ n, ∀ D ⊆ B, (B \ D).card = n → (∀ P ∈ D, ∀ R ∈ B, P ≤ R → R ∈ D) →
      ContractibleSpace (Nerve.Poly (Nerve.avoiding K D)) by
    have := h _ ∅ (Finset.empty_subset _) rfl (by simp)
    rwa [Nerve.avoiding_empty] at this
  intro n
  induction n with
  | zero =>
    intro D hD hn _
    have hBD : B ⊆ D := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)
    refine Nerve.contractibleSpace_avoiding_of_cone (w := Z) (fun h => (hB.1 (hD h)).2 le_rfl)
      ⟨(normalChainComplex p G).singleton_mem Z, by simpa using hZS⟩ fun σ hσ hσD => ?_
    refine ⟨⟨Finset.insert_nonempty _ _, ?_⟩, ?_⟩
    · rw [Finset.coe_insert]
      refine hσ.1.2.insert fun P hP _ => .inl ?_
      have hPS : P ∈ S := hσ.2 hP
      refine ⟨by_contra fun h => Finset.disjoint_left.1 hσD hP (hBD (hB.2 ⟨hPS, h⟩)),
        le_normalizer_omegaCenter hPS.2⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset hZS hσ.2
  | succ n ih =>
    intro D hD hn hup
    have hne : (B \ D).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨P, hP⟩ := (B \ D).exists_maximal hne
    have hPB := (Finset.mem_sdiff.1 hP.prop).1
    have hPD := (Finset.mem_sdiff.1 hP.prop).2
    have hPS := (hB.1 hPB).1
    have hPQ : P.1 ≤ Q.1 := hPS.2
    let R : PSubgroupPoset p G := ⟨P.1 ⊔ omegaCenter p Q.1,
      fun h => P.2.1 (le_bot_iff.1 (le_sup_left.trans h.le)),
      exists_natCard_eq_pow_of_le (sup_le hPQ (omegaCenter_le Q.1)) Q.2.2⟩
    have hRS : R ∈ S := ⟨fun h => Subtype.ext (by
      change MulAut.conj h.1 • (P.1 ⊔ omegaCenter p Q.1) = _
      rw [Subgroup.smul_sup, conj_smul_omegaCenter (hsmul h),
        show MulAut.conj h.1 • P.1 = P.1 from congrArg Subtype.val (hPS.1 h)]),
      sup_le hPQ (omegaCenter_le Q.1)⟩
    have hZR : Z ≤ R := show omegaCenter p Q.1 ≤ _ from le_sup_right
    have hPR : P ≤ R := show P.1 ≤ _ from le_sup_left
    refine Nerve.contractibleSpace_avoiding_of_dominated (v := P) (w := R)
      (fun h => (hB.1 hPB).2 (h ▸ hZR)) (fun h => (hB.1 (hD h)).2 hZR) (fun σ hσ hσD hPσ => ?_)
      (ih _ (Finset.insert_subset hPB hD) ?_ ?_)
    · refine ⟨⟨Finset.insert_nonempty _ _, ?_⟩, ?_⟩
      · rw [Finset.coe_insert]
        refine hσ.1.2.insert fun T hT hTR => ?_
        have hTS : T ∈ S := hσ.2 hT
        have hlow : T ≤ P ∧ P.1 ≤ Subgroup.normalizer (T.1 : Set G) →
            T ≤ R ∧ R.1 ≤ Subgroup.normalizer (T.1 : Set G) := fun h =>
          ⟨h.1.trans hPR, sup_le h.2 (omegaCenter_le_normalizer hTS.2)⟩
        by_cases hTP : T = P
        · exact .inr (hlow ⟨hTP.le, hTP ▸ Subgroup.le_normalizer⟩)
        · rcases hσ.1.2 hT hPσ hTP with h | h
          · exact .inr (hlow h)
          · refine .inl ⟨sup_le (show P.1 ≤ T.1 from h.1) (by_contra fun hZT => ?_),
              le_normalizer_sup h.2 (le_normalizer_omegaCenter hTS.2)⟩
            have hTB : T ∈ B \ D := Finset.mem_sdiff.2 ⟨hB.2 ⟨hTS, hZT⟩,
              Finset.disjoint_left.1 hσD hT⟩
            exact hTP (le_antisymm (hP.le_of_ge hTB h.1) h.1)
      · rw [Finset.coe_insert]
        exact Set.insert_subset hRS hσ.2
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem hP.prop]
      omega
    · intro T hT U hU hTU
      rcases Finset.mem_insert.1 hT with rfl | hT
      · by_cases hUD : U ∈ D
        · exact Finset.mem_insert_of_mem hUD
        · exact Finset.mem_insert.2 (.inl (le_antisymm
            (hP.le_of_ge (Finset.mem_sdiff.2 ⟨hU, hUD⟩) hTU) hTU))
      · exact Finset.mem_insert_of_mem (hup T hT U hU hTU)

variable (p G) in
/-- **The complex of normal chains** (J. Thévenaz and P. J. Webb, *Homotopy equivalence of posets
with a group action*, 1991). For a group `G` and a prime `p` the complex `R_p(G)` of the normal
chains of nontrivial `p`-subgroups is equivariantly homotopy equivalent to the order complex of the
poset `S_p(G)`. The group may be infinite. -/
theorem nonempty_equivariantHomotopyEquiv_normalChainComplex [Fact p.Prime] :
    Nonempty (EquivariantHomotopyEquiv G (normalChainComplex p G).Realization
      (orderComplex (PSubgroupPoset p G)).Realization) :=
  nonempty_equivariantHomotopyEquiv_of_chains (normalChainComplex p G)
    (fun _ hσ => hσ.2.mono_rel fun _ _ h => h.1) finite_Iic_pSubgroupPoset
      fun _ _ hQ => contractibleSpace_normalChains hQ

end SubgroupComplexes

end TopComb
