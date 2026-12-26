module

public import TopComb.SubgroupComplexes.NormalChains
public import TopComb.SubgroupComplexesWebb.OrbitMatching

/-!
# The orbit space of the complex of `p`-subgroups is contractible

Let `G` be a finite group and `p` a prime that divides the order of `G`. P. J. Webb conjectured, and
P. Symonds proved, that the orbit space of the complex of the nontrivial `p`-subgroups of `G` under
conjugation is contractible. The proof here is by discrete Morse theory on the orbits of normal
chains. Let `σ` be a normal chain `P₀ < ⋯ < Pₙ` and `N(σ) = ⋂ N_G(Pᵢ)` its stabilizer. The
greatest member `Pₙ` is a normal `p`-subgroup of `N(σ)`. If it is not a Sylow subgroup of `N(σ)`,
then `σ` is matched with `σ ∪ {T}` for a Sylow subgroup `T` of `N(σ)`; by Sylow's theorem the orbit
of `σ ∪ {T}` does not depend on `T`. Since normalizers grow in `p`-groups, every chain with more
than one member whose greatest member is a Sylow subgroup of the stabilizer is of the form
`σ ∪ {T}`. The only orbit that remains is that of the Sylow subgroups of `G`.

* `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_normalChainComplex`: the orbit space of
  the complex of normal chains.
* `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_pSubgroupPoset`: **the orbit space of
  `S_p(G)` is contractible** (Symonds).
* `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_elementaryPSubgroupPoset`,
  `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_radicalPSubgroupPoset`: the same for
  the elementary abelian and for the radical `p`-subgroups.

## References

* P. J. Webb, *Subgroup complexes*, Proc. Sympos. Pure Math. 47 (1987), 349–365.
* P. Symonds, *The orbit space of the `p`-subgroup complex is contractible*, Comment. Math. Helv. 73
  (1998), 400–405.
* K.-U. Bux, *Orbit spaces of subgroup complexes, Morse theory, and a new proof of a conjecture of
  Webb*, Topology Proc. 24 (1999), 39–51.
-/

@[expose] public section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike MulAction
open scoped Pointwise

namespace TopComb.SubgroupComplexes

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

variable {p : ℕ} {G : Type*} [Group G]

/-! ### The normalizer of a chain -/

/-- The intersection of the normalizers of the members of a finite set of `p`-subgroups. -/
def chainNormalizer (σ : Finset (PSubgroupPoset p G)) : Subgroup G :=
  ⨅ P ∈ σ, Subgroup.normalizer (P.1 : Set G)

theorem le_chainNormalizer_iff {σ : Finset (PSubgroupPoset p G)} {H : Subgroup G} :
    H ≤ chainNormalizer σ ↔ ∀ P ∈ σ, H ≤ Subgroup.normalizer (P.1 : Set G) := le_iInf₂_iff

theorem chainNormalizer_anti {σ τ : Finset (PSubgroupPoset p G)} (h : σ ⊆ τ) :
    chainNormalizer τ ≤ chainNormalizer σ :=
  le_chainNormalizer_iff.2 fun P hP => le_chainNormalizer_iff.1 le_rfl P (h hP)

theorem le_chainNormalizer_translate_iff (g : G) {σ : Finset (PSubgroupPoset p G)}
    {Q : PSubgroupPoset p G} :
    Q.1 ≤ chainNormalizer (translate G g σ) ↔ (g⁻¹ • Q).1 ≤ chainNormalizer σ := by
  rw [le_chainNormalizer_iff, le_chainNormalizer_iff]
  simp only [translate, Finset.mem_map, Function.Embedding.coeFn_mk, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun P _ => ?_
  rw [coe_conj_smul, normalizer_conj_smul, coe_conj_smul, map_inv,
    Subgroup.pointwise_smul_subset_iff, inv_inv]

/-- An element of the normalizer of a chain fixes the chain. -/
theorem translate_eq_self_of_mem {σ : Finset (PSubgroupPoset p G)} {g : G}
    (hg : g ∈ chainNormalizer σ) : translate G g σ = σ := by
  have h (P : PSubgroupPoset p G) (hP : P ∈ σ) : g • P = P :=
    Subtype.ext (conj_smul_eq_self_iff.2
      (le_chainNormalizer_iff.1 (Subgroup.zpowers_le.2 hg) P hP (Subgroup.mem_zpowers g)))
  ext P
  rw [Finset.mem_map]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact Set.mem_of_eq_of_mem (h Q hQ) hQ
  · exact fun hP => ⟨P, hP, h P hP⟩

/-- `T` is a maximal `p`-subgroup of the normalizer of the chain `σ`. -/
def IsMaximalInNormalizer (σ : Finset (PSubgroupPoset p G)) (T : PSubgroupPoset p G) : Prop :=
  T.1 ≤ chainNormalizer σ ∧ ∀ Q : PSubgroupPoset p G, T ≤ Q → Q.1 ≤ chainNormalizer σ → Q = T

theorem IsMaximalInNormalizer.translate {σ : Finset (PSubgroupPoset p G)} {T : PSubgroupPoset p G}
    (h : IsMaximalInNormalizer σ T) (g : G) :
    IsMaximalInNormalizer (translate G g σ) (g • T) := by
  refine ⟨(le_chainNormalizer_translate_iff g).2 (by rw [inv_smul_smul]; exact h.1),
    fun Q hTQ hQ => ?_⟩
  have := h.2 (g⁻¹ • Q) (by simpa using smul_le_smul_of_covariant g⁻¹ hTQ)
    ((le_chainNormalizer_translate_iff g).1 hQ)
  rw [← this, smul_inv_smul]

variable [Finite G] [hp : Fact p.Prime]

/-- By Sylow's theorem the maximal `p`-subgroups of the normalizer of a chain are conjugate in this
normalizer. -/
theorem IsMaximalInNormalizer.exists_smul_eq {σ : Finset (PSubgroupPoset p G)}
    {T T' : PSubgroupPoset p G} (h : IsMaximalInNormalizer σ T) (h' : IsMaximalInNormalizer σ T') :
    ∃ g ∈ chainNormalizer σ, g • T = T' := by
  let H := chainNormalizer σ
  have key : ∀ U : PSubgroupPoset p G, IsMaximalInNormalizer σ U →
      ∃ S : Sylow p H, (S : Subgroup H).map H.subtype = U.1 := by
    intro U hU
    have hmap : (U.1.subgroupOf H).map H.subtype = U.1 := by
      rw [Subgroup.subgroupOf_map_subtype, inf_eq_left]
      exact hU.1
    refine ⟨⟨U.1.subgroupOf H, (IsPGroup.iff_card.2 U.2.2).comap_subtype, fun {Q} hQ hUQ => ?_⟩,
      hmap⟩
    have hle : U.1 ≤ Q.map H.subtype := hmap ▸ Subgroup.map_mono hUQ
    have hcard : ∃ n, Nat.card (Q.map H.subtype) = p ^ n := by
      rw [Subgroup.card_map_of_injective H.subtype_injective]
      exact IsPGroup.iff_card.1 hQ
    have := hU.2 ⟨Q.map H.subtype, fun h => U.2.1 (le_bot_iff.1 (hle.trans h.le)), hcard⟩ hle
      (Subgroup.map_subtype_le Q)
    refine (Subgroup.map_injective H.subtype_injective ?_ : Q = _).le
    rw [hmap]
    exact congrArg Subtype.val this
  obtain ⟨S, hS⟩ := key T h
  obtain ⟨S', hS'⟩ := key T' h'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H S S'
  refine ⟨g.1, g.2, Subtype.ext ?_⟩
  change MulAut.conj g.1 • T.1 = T'.1
  rw [← hS, ← hS', ← hg, Sylow.coe_subgroup_smul]
  ext x
  simp only [Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨MulAut.conj g • y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, ⟨y, hy, rfl⟩, rfl⟩

omit hp in
/-- Every `p`-subgroup of the normalizer of a chain is contained in a maximal one. -/
theorem exists_isMaximalInNormalizer {σ : Finset (PSubgroupPoset p G)} {Q : PSubgroupPoset p G}
    (hQ : Q.1 ≤ chainNormalizer σ) : ∃ T, Q ≤ T ∧ IsMaximalInNormalizer σ T := by
  obtain ⟨T, hQT, hT⟩ := (Set.toFinite {T : PSubgroupPoset p G |
    T.1 ≤ chainNormalizer σ}).exists_le_maximal hQ
  exact ⟨T, hQT, hT.prop, fun U hTU hU => le_antisymm (hT.2 hU hTU) hTU⟩

/-! ### The matching -/

/-- The vertex `T` is a partner of the normal chain `σ` if `T` is greater than all members of `σ`
and a maximal `p`-subgroup of the normalizer of `σ`. -/
def IsPartner (σ : Finset (PSubgroupPoset p G)) (T : PSubgroupPoset p G) : Prop :=
  T ∉ σ ∧ (∀ P ∈ σ, P ≤ T) ∧ IsMaximalInNormalizer σ T

omit [Finite G] hp in
theorem IsPartner.eq_of_insert_eq [DecidableEq (PSubgroupPoset p G)]
    {σ τ : Finset (PSubgroupPoset p G)} {T U : PSubgroupPoset p G} (h : IsPartner σ T)
    (h' : IsPartner τ U) (e : insert T σ = insert U τ) : σ = τ := by
  have h₁ {σ τ : Finset (PSubgroupPoset p G)} {T U : PSubgroupPoset p G} (h' : IsPartner τ U)
      (e : insert T σ = insert U τ) : T ≤ U := by
    have : T ∈ insert U τ := e ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 this with rfl | h₂
    · exact le_rfl
    · exact h'.2.1 _ h₂
  obtain rfl : T = U := le_antisymm (h₁ h' e) (h₁ h e.symm)
  rw [← Finset.erase_insert h.1, e, Finset.erase_insert h'.1]

omit hp in
/-- A conjugate of a member of a normal chain that is itself a member of the chain is equal to it.
-/
theorem conditionA'_normalChainComplex : Smith.ConditionA' (normalChainComplex p G) G := by
  have hle := conj_smul_eq_of_le (S := fun P : Subgroup G => P ≠ ⊥ ∧ ∃ n, Nat.card P = p ^ n)
    fun _ _ => inferInstance
  intro g σ hσ P hP hgP
  by_cases h : g • P = P
  · exact h
  rcases hσ.2 hgP hP h with h' | h'
  · exact hle g P h'.1
  · have := hle g⁻¹ P (by simpa using smul_le_smul_of_covariant g⁻¹ h'.1)
    rwa [inv_smul_eq_iff, eq_comm] at this

/-- **The orbit space of the complex of normal chains is contractible.** Let `G` be a finite group
and `p` a prime that divides its order. The orbit space of the complex of the normal chains of
nontrivial `p`-subgroups of `G` is contractible. -/
theorem contractibleSpace_orbitSpace_normalChainComplex (hG : p ∣ Nat.card G) :
    ContractibleSpace (orbitRel.Quotient G (normalChainComplex p G).Realization) := by
  classical
  obtain ⟨S⟩ : Nonempty (Sylow p G) := inferInstance
  let X : PSubgroupPoset p G := ⟨S, S.ne_bot_of_dvd_card hG,
    IsPGroup.iff_card.1 S.maximal_isPGroup.prop⟩
  have hXmax (Q : PSubgroupPoset p G) (h : X ≤ Q) : Q = X :=
    Subtype.ext (S.maximal_isPGroup.eq_of_ge (IsPGroup.iff_card.2 Q.2.2) h)
  -- a `p`-subgroup that is maximal in its normalizer is a Sylow subgroup
  have hsyl (P : PSubgroupPoset p G)
      (hP : ∀ Q : PSubgroupPoset p G, P < Q → ¬ Q.1 ≤ Subgroup.normalizer (P.1 : Set G)) :
      ∃ g : G, P = g • X := by
    obtain ⟨S', hS'⟩ := (IsPGroup.iff_card.2 P.2.2).exists_le_sylow
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G S S'
    refine ⟨g, by_contra fun hne => ?_⟩
    have hlt : P < g • X := lt_of_le_of_ne hS' hne
    have h := lt_inf_normalizer (g • X).2.2 hlt
    exact hP ⟨_, fun h' => P.2.1 (le_bot_iff.1 (h.le.trans h'.le)),
      exists_natCard_eq_pow_of_le inf_le_left (g • X).2.2⟩ h inf_le_right
  refine contractibleSpace_orbitSpace_of_partner conditionA'_normalChainComplex IsPartner
    (fun σ hσ T hT => ⟨hT.1, Finset.insert_nonempty _ _, ?_⟩)
    (fun g σ _ T hT => ⟨?_, ?_, hT.2.2.translate g⟩) (fun σ _ T T' hT hT' => ?_)
    (fun σ _ T T' hT hT' => ?_) (fun σ _ τ _ T T' hT hT' e => hT.eq_of_insert_eq hT' e) X
    (fun T hT => ?_) (fun σ hσ => ?_) (fun σ => σ.sup fun P => Nat.card P.1) (fun g σ _ => ?_)
    fun σ _ τ _ T T' hT hT' hsub hcard hne => ?_
  · rw [Finset.coe_insert]
    exact hσ.2.insert fun P hP _ => .inr
      ⟨hT.2.1 P hP, le_chainNormalizer_iff.1 hT.2.2.1 P hP⟩
  · exact fun h => hT.1 ((Finset.mem_map' _).1 h)
  · intro P' hP'
    obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hP'
    exact smul_le_smul_of_covariant g (hT.2.1 P hP)
  · obtain ⟨g, hg, h⟩ := hT.2.2.exists_smul_eq hT'.2.2
    exact ⟨g, translate_eq_self_of_mem hg, h⟩
  · have := hT.2.2.2 T' (hT'.2.1 T (Finset.mem_insert_self _ _))
      (hT'.2.2.1.trans (chainNormalizer_anti (Finset.subset_insert _ _)))
    exact hT'.1 (this ▸ Finset.mem_insert_self _ _)
  · exact hT.1 (hXmax T (hT.2.1 X (Finset.mem_singleton_self _)) ▸ Finset.mem_singleton_self _)
  · obtain ⟨P, hP⟩ : ∃ P, IsGreatest (σ : Set (PSubgroupPoset p G)) P :=
      exists_isGreatest_face (normalChainComplex p G)
        (fun _ hσ => hσ.2.mono_rel fun _ _ h => h.1) ⟨σ, hσ⟩
    have hPN : P.1 ≤ chainNormalizer σ := le_chainNormalizer_iff.2
      ((mem_normalChainComplex_iff_isGreatest hP).1 hσ).2
    by_cases h : ∃ Q : PSubgroupPoset p G, P < Q ∧ Q.1 ≤ chainNormalizer σ
    · obtain ⟨Q, hPQ, hQ⟩ := h
      obtain ⟨T, hQT, hT⟩ := exists_isMaximalInNormalizer hQ
      have hPT := hPQ.trans_le hQT
      exact .inl ⟨T, fun h => (hP.2 h).not_gt hPT, fun R hR => (hP.2 hR).trans hPT.le, hT⟩
    push Not at h
    by_cases hne : (σ.erase P).Nonempty
    · refine .inr (.inl ⟨σ.erase P, (normalChainComplex p G).isRelLowerSet_faces.mem_of_le hσ
        (Finset.erase_subset _ _) hne, P, ⟨Finset.notMem_erase _ _, fun R hR =>
          hP.2 (Finset.mem_of_mem_erase hR), hPN.trans (chainNormalizer_anti
            (Finset.erase_subset _ _)), fun Q hPQ hQ => ?_⟩, (Finset.insert_erase hP.1).symm⟩)
      by_contra hQP
      have hlt := lt_inf_normalizer Q.2.2
        (show P.1 < Q.1 from (lt_of_le_of_ne hPQ (Ne.symm hQP) : P < Q))
      refine h ⟨_, fun h' => P.2.1 (le_bot_iff.1 (hlt.le.trans h'.le)),
        exists_natCard_eq_pow_of_le inf_le_left Q.2.2⟩ hlt (le_chainNormalizer_iff.2 fun R hR => ?_)
      by_cases hRP : R = P
      · exact hRP ▸ inf_le_right
      · exact inf_le_left.trans (le_chainNormalizer_iff.1 hQ R (Finset.mem_erase.2 ⟨hRP, hR⟩))
    · have hσP : σ = {P} := by
        rw [← Finset.insert_erase hP.1, Finset.not_nonempty_iff_eq_empty.1 hne]
        rfl
      obtain ⟨g, hg⟩ := hsyl P fun Q hPQ hQ => h Q hPQ (le_chainNormalizer_iff.2 fun R hR => by
        rw [hσP, Finset.mem_singleton] at hR
        exact hR ▸ hQ)
      exact .inr (.inr ⟨g, hσP.trans (by rw [hg])⟩)
  · rw [Finset.sup_map]
    exact congrArg σ.sup (funext fun P => natCard_conj_smul g P.1)
  · have hTτ : T ∈ τ := by
      by_contra h
      exact hne (Finset.eq_of_subset_of_card_le (fun P hP =>
        (Finset.mem_insert.1 (hsub hP)).resolve_left
        fun e => h (e ▸ hP)) hcard.ge)
    refine lt_of_lt_of_le ?_ (Finset.le_sup (f := fun P : PSubgroupPoset p G => Nat.card P.1) hTτ)
    refine (Finset.sup_lt_iff Nat.card_pos).2 fun P hP => ?_
    refine lt_of_le_of_ne (Subgroup.card_le_of_le (hT.2.1 P hP)) fun e => hT.1 ?_
    exact Subtype.ext (Subgroup.eq_of_le_of_card_ge (hT.2.1 P hP) e.ge) ▸ hP

variable (p G) in
/-- **The orbit space of the complex of `p`-subgroups is contractible** (P. Symonds, *The orbit
space of the `p`-subgroup complex is contractible*, 1998; conjectured by P. J. Webb, 1987). Let `G`
be a finite group and `p` a prime that divides the order of `G`. The group `G` acts by conjugation
on the order complex of the poset `S_p(G)` of its nontrivial `p`-subgroups, and the orbit space of
the realization is contractible. -/
theorem contractibleSpace_orbitSpace_pSubgroupPoset (hG : p ∣ Nat.card G) :
    ContractibleSpace (orbitRel.Quotient G (orderComplex (PSubgroupPoset p G)).Realization) := by
  obtain ⟨e⟩ := nonempty_equivariantHomotopyEquiv_normalChainComplex p G
  have := contractibleSpace_orbitSpace_normalChainComplex (G := G) hG
  exact e.orbitHomotopyEquiv.symm.contractibleSpace

variable (p G) in
/-- **The orbit space of the complex of the elementary abelian `p`-subgroups** of a finite group
whose order is divisible by `p` is contractible. -/
theorem contractibleSpace_orbitSpace_elementaryPSubgroupPoset (hG : p ∣ Nat.card G) :
    ContractibleSpace
      (orbitRel.Quotient G (orderComplex (ElementaryPSubgroupPoset p G)).Realization) := by
  classical
  obtain ⟨e, -⟩ := exists_equivariantHomotopyEquiv_elementaryPSubgroupPoset p G
  have := contractibleSpace_orbitSpace_pSubgroupPoset p G hG
  exact e.orbitHomotopyEquiv.contractibleSpace

variable (p G) in
/-- **The orbit space of the complex of the radical `p`-subgroups** of a finite group whose order is
divisible by `p` is contractible. -/
theorem contractibleSpace_orbitSpace_radicalPSubgroupPoset (hG : p ∣ Nat.card G) :
    ContractibleSpace
      (orbitRel.Quotient G (orderComplex (RadicalPSubgroupPoset p G)).Realization) := by
  classical
  obtain ⟨e, -⟩ := exists_equivariantHomotopyEquiv_radicalPSubgroupPoset p G
  have := contractibleSpace_orbitSpace_pSubgroupPoset p G hG
  exact e.orbitHomotopyEquiv.contractibleSpace

end TopComb.SubgroupComplexes
