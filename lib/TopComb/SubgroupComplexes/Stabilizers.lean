module

public import TopComb.Nerve.RelationFibers
public import TopComb.SubgroupComplexes.Brown
public import TopComb.SubgroupComplexes.NormalChains

/-!
# `G`-posets with the equivariant homotopy type of the poset of `p`-subgroups

* `TopComb.nonempty_equivariantHomotopyEquiv_of_relation`: let `R` be an invariant relation between
  two finite `G`-posets that is closed under passing to smaller elements. If for every subgroup `H`
  of `G` and every element fixed by `H` the fixed elements of the other poset that are related to it
  form a contractible poset, then the order complexes of the two posets are equivariantly homotopy
  equivalent.
* `TopComb.SubgroupComplexes.nonempty_equivariantHomotopyEquiv_of_stabilizers`: let `X` be a finite
  poset with an action of a finite group `G`. If the stabilizer of every chain of `X` has a
  nontrivial normal `p`-subgroup, and `X^K` is contractible for every subgroup `K` that has a
  nontrivial normal `p`-subgroup, then the order complex of `X` is equivariantly homotopy equivalent
  to the order complex of `S_p(G)`.

For a finite group of Lie type in characteristic `p` the simplices of the building have parabolic
subgroups as stabilizers, and the second statement gives D. Quillen's theorem that `S_p(G)` has the
homotopy type of the building. `TopComb.SubgroupComplexes.GeneralLinear` contains the case of the
general linear group.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*, Adv. Math.
  28 (1978), 101–128.
* J. Thévenaz and P. J. Webb, *Homotopy equivalence of posets with a group action*, J. Combin.
  Theory Ser. A 56 (1991), 173–181.
-/

@[expose] public section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap Pointwise

namespace TopComb

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant faceMulActionPre covariantClass_face

/-! ### Invariant relations between `G`-posets -/

section Relation

universe u v

variable {G : Type*} [Group G] {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
  [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
  [CovariantClass G Q (· • ·) (· ≤ ·)] [Finite P] [Finite Q]

/-- **Invariant relations with contractible fibers.** Let `R` be an invariant relation between two
finite `G`-posets that is closed under passing to smaller elements. Suppose that for every subgroup
`H` of `G` and every `p` fixed by `H` the poset of the elements `q` fixed by `H` with `R p q` is
contractible, and the same with the two posets interchanged. Then the order complexes of the two
posets are equivariantly homotopy equivalent. -/
theorem nonempty_equivariantHomotopyEquiv_of_relation (R : P → Q → Prop)
    (hR : ∀ {p p' q q'}, p' ≤ p → q' ≤ q → R p q → R p' q')
    (hRG : ∀ (g : G) {p q}, R p q → R (g • p) (g • q))
    (hP : ∀ (H : Subgroup G) (p : P), p ∈ MulAction.fixedPoints H P → ContractibleSpace
      (orderComplex {q : Q // q ∈ MulAction.fixedPoints H Q ∧ R p q}).Realization)
    (hQ : ∀ (H : Subgroup G) (q : Q), q ∈ MulAction.fixedPoints H Q → ContractibleSpace
      (orderComplex {p : P // p ∈ MulAction.fixedPoints H P ∧ R p q}).Realization) :
    Nonempty (EquivariantHomotopyEquiv G (orderComplex P).Realization
      (orderComplex Q).Realization) := by
  classical
  let Z := {z : P × Q // R z.1 z.2}
  let _ : MulAction G Z :=
    { smul := fun g z => ⟨(g • z.1.1, g • z.1.2), hRG g z.2⟩
      one_smul := fun z => Subtype.ext (Prod.ext (one_smul G z.1.1) (one_smul G z.1.2))
      mul_smul := fun g h z =>
        Subtype.ext (Prod.ext (mul_smul g h z.1.1) (mul_smul g h z.1.2)) }
  have : CovariantClass G Z (· • ·) (· ≤ ·) := ⟨fun g _ _ h =>
    ⟨smul_le_smul_of_covariant g h.1, smul_le_smul_of_covariant g h.2⟩⟩
  have hZ := smul_eq_of_smul_le_of_finite_Iic (G := G) (P := Z) fun _ => Set.toFinite _
  let f₁ : Z →o P := ⟨fun z => z.1.1, fun _ _ h => h.1⟩
  let f₂ : Z →o Q := ⟨fun z => z.1.2, fun _ _ h => h.2⟩
  obtain ⟨e₁, -⟩ := exists_equivariantHomotopyEquiv_of_fixed_fiber_ge hZ f₁ (fun _ _ => rfl)
    fun H p hp => by
      have := hP H p hp
      let f : {q : Q // q ∈ MulAction.fixedPoints H Q ∧ R p q} →o
          {z : Z // z ∈ MulAction.fixedPoints H Z ∧ p ≤ f₁ z} :=
        ⟨fun q => ⟨⟨(p, q.1), q.2.2⟩, fun h => Subtype.ext (Prod.ext (hp h) (q.2.1 h)), le_rfl⟩,
          fun _ _ h => ⟨le_rfl, h⟩⟩
      let g : {z : Z // z ∈ MulAction.fixedPoints H Z ∧ p ≤ f₁ z} →o
          {q : Q // q ∈ MulAction.fixedPoints H Q ∧ R p q} :=
        ⟨fun z => ⟨z.1.1.2, fun h => congrArg (fun z : Z => z.1.2) (z.2.1 h),
          hR z.2.2 le_rfl z.1.2⟩, fun _ _ h => h.2⟩
      exact Nerve.contractibleSpace_orderComplex_of_ge f g fun z => ⟨z.2.2, le_rfl⟩
  obtain ⟨e₂, -⟩ := exists_equivariantHomotopyEquiv_of_fixed_fiber_ge hZ f₂ (fun _ _ => rfl)
    fun H q hq => by
      have := hQ H q hq
      let f : {p : P // p ∈ MulAction.fixedPoints H P ∧ R p q} →o
          {z : Z // z ∈ MulAction.fixedPoints H Z ∧ q ≤ f₂ z} :=
        ⟨fun p => ⟨⟨(p.1, q), p.2.2⟩, fun h => Subtype.ext (Prod.ext (p.2.1 h) (hq h)), le_rfl⟩,
          fun _ _ h => ⟨h, le_rfl⟩⟩
      let g : {z : Z // z ∈ MulAction.fixedPoints H Z ∧ q ≤ f₂ z} →o
          {p : P // p ∈ MulAction.fixedPoints H P ∧ R p q} :=
        ⟨fun z => ⟨z.1.1.1, fun h => congrArg (fun z : Z => z.1.1) (z.2.1 h),
          hR le_rfl z.2.2 z.1.2⟩, fun _ _ h => h.1⟩
      exact Nerve.contractibleSpace_orderComplex_of_ge f g fun z => ⟨le_rfl, z.2.2⟩
  exact ⟨e₁.symm.trans e₂⟩

end Relation

/-! ### Stabilizers with normal `p`-subgroups -/

namespace SubgroupComplexes

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] {X : Type*} [PartialOrder X]
  [MulAction G X] [CovariantClass G X (· • ·) (· ≤ ·)] [Finite X]

/-- **Quillen's theorem on stabilizers, equivariant form** (D. Quillen, *Homotopy properties of the
poset of nontrivial `p`-subgroups of a group*, 1978, for groups of Lie type). Let `X` be a
finite poset with an action of a finite group `G`. Suppose that
* for every nonempty chain `σ` of `X` the subgroup `K` of the elements that fix all `x ∈ σ` has a
  normal `p`-subgroup `O ≠ 1`, and
* the poset `X^K` is contractible for every subgroup `K` of `G` that has a normal `p`-subgroup
  different from `1`.

Then the order complexes of `S_p(G)` and of `X` are equivariantly homotopy equivalent. -/
theorem nonempty_equivariantHomotopyEquiv_of_stabilizers
    (hσ : ∀ σ ∈ orderComplex X, ∃ O : PSubgroupPoset p G,
      O.1 ≤ ⨅ x ∈ σ, MulAction.stabilizer G x ∧
        ⨅ x ∈ σ, MulAction.stabilizer G x ≤ Subgroup.normalizer (O.1 : Set G))
    (hX : ∀ (K : Subgroup G) (O : PSubgroupPoset p G), O.1 ≤ K →
      K ≤ Subgroup.normalizer (O.1 : Set G) →
        ContractibleSpace (orderComplex (MulAction.fixedPoints K X)).Realization) :
    Nonempty (EquivariantHomotopyEquiv G (orderComplex (PSubgroupPoset p G)).Realization
      (orderComplex X).Realization) := by
  classical
  have hreg := smul_eq_of_smul_le_of_finite_Iic (G := G) (P := X) fun _ => Set.toFinite _
  have hmem {σ : Finset X} {g : G} :
      g ∈ ⨅ x ∈ σ, MulAction.stabilizer G x ↔ ∀ x ∈ σ, g • x = x := by
    simp only [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  let R : PSubgroupPoset p G → Face (orderComplex X).toPreAbstractSimplicialComplex → Prop :=
    fun P σ => ∀ g ∈ P.1, ∀ x ∈ σ.1, g • x = x
  suffices h : Nonempty (EquivariantHomotopyEquiv G
      (orderComplex (PSubgroupPoset p G)).Realization
      (orderComplex (Face (orderComplex X).toPreAbstractSimplicialComplex)).Realization) from
    h.map fun e => e.trans (equivariantHomotopyEquivFace (G := G) (orderComplex X)).symm
  refine nonempty_equivariantHomotopyEquiv_of_relation (G := G) R
    (fun {P P' σ σ'} (hP : P'.1 ≤ P.1) (hτ : σ'.1 ⊆ σ.1) h g hg x hx => h g (hP hg) x (hτ hx))
    (fun g P σ h k hk x hx => ?_) (fun H P hP => ?_) (fun H σ hH => ?_)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨l, hl, rfl⟩ := hk
    change (g * l * g⁻¹) • g • y = g • y
    rw [mul_smul, inv_smul_smul, mul_smul, h l hl y hy]
  · have hHN := mem_fixedPoints_iff_le_normalizer.1 hP
    have := hX (P.1 ⊔ H) P le_sup_left (sup_le Subgroup.le_normalizer hHN)
    let F := Face (orderComplex X).toPreAbstractSimplicialComplex
    have key (K : Subgroup G) (σ : F) :
        σ ∈ MulAction.fixedPoints K F ↔ K ≤ ⨅ x ∈ σ.1, MulAction.stabilizer G x := by
      constructor
      · exact fun h k hk => hmem.2 fun x hx =>
          smul_eq_of_map_eq_orderComplex hreg k σ.2 (congrArg Subtype.val (h ⟨k, hk⟩)) x hx
      · refine fun h k => Subtype.ext ?_
        change σ.1.map ⟨(k.1 • ·), MulAction.injective k.1⟩ = σ.1
        have h' := hmem.1 (h k.2)
        ext x
        rw [Finset.mem_map]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact Set.mem_of_eq_of_mem (h' y hy) hy
        · exact fun hx => ⟨x, hx, h' x hx⟩
    have hset : {σ : F | σ ∈ MulAction.fixedPoints H F ∧ R P σ} =
        MulAction.fixedPoints ↥(P.1 ⊔ H) F := Set.ext fun σ => by
      rw [key, sup_le_iff, and_comm, ← key H]
      exact and_congr_right fun _ => forall₂_congr fun g _ => hmem.symm
    let o := Set.orderIsoOfEq _ _ hset
    exact ((Nerve.orderComplexHomeomorphOfOrderIso (o.trans (fixedChainsOrderIso _))).trans
      (Nerve.chainsHomeomorph _)).contractibleSpace
  · obtain ⟨O, hO, hO'⟩ := hσ σ.1 σ.2
    set K := ⨅ x ∈ σ.1, MulAction.stabilizer G x
    have hHK : H ≤ K := fun h hh => hmem.2 fun x hx =>
      smul_eq_of_map_eq_orderComplex hreg h σ.2 (congrArg Subtype.val (hH ⟨h, hh⟩)) x hx
    have hP {P : PSubgroupPoset p G} : R P σ ↔ P.1 ≤ K := forall₂_congr fun g _ => hmem.symm
    let Y := {P : PSubgroupPoset p G // P ∈ MulAction.fixedPoints H (PSubgroupPoset p G) ∧ R P σ}
    let f : Y →o Y :=
      { toFun := fun P => ⟨⟨P.1.1 ⊔ O.1, fun h => O.2.1 (le_bot_iff.1 (le_sup_right.trans h.le)),
            exists_natCard_sup_eq_pow P.1.2.2 O.2.2 ((hP.1 P.2.2).trans hO')⟩,
          mem_fixedPoints_iff_le_normalizer.2 (le_normalizer_sup
            (mem_fixedPoints_iff_le_normalizer.1 P.2.1) (hHK.trans hO')),
          hP.2 (sup_le (hP.1 P.2.2) hO)⟩
        monotone' := fun P P' h => sup_le_sup_right (show P.1.1 ≤ P'.1.1 from h) _ }
    let O₀ : Y := ⟨O, mem_fixedPoints_iff_le_normalizer.2 (hHK.trans hO'), hP.2 hO⟩
    exact Nerve.contractibleSpace_realization_orderComplex_of_zigzag' f (OrderHom.const _ O₀) O₀
      (fun P => show P.1.1 ≤ P.1.1 ⊔ O.1 from le_sup_left)
      (fun P => show O.1 ≤ P.1.1 ⊔ O.1 from le_sup_right) fun _ => le_rfl

end SubgroupComplexes

end TopComb
