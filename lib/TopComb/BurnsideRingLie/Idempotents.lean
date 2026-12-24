module

public import TopComb.BurnsideRingLie.Congruences
public import TopComb.BurnsideRingLie.SolvableChains

/-!
# Idempotent elements of the Burnside ring of a compact Lie group

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section IV.7, pp. 266–269, for a compact
Lie group `G`. For a closed subgroup `H` let `H_s` be the smallest closed normal subgroup of `H`
with solvable quotient.

* `mem_burnsideSubring_iff_of_isIdempotentElem` ((7.1)): an idempotent `e ∈ C'(G)` belongs to `A(G)`
  if and only if `e(H) = e(H_s)` for all closed subgroups `H`;
* `LieBurnsideRing.idempotentOf U`: the idempotent of `A(G)` which belongs to an open and closed set
  `U` of conjugacy classes; `φ_H` is `1` on it if and only if `(H_s) ∈ U`;
* `isSolvable_iff_forall_isIdempotentElem` ((7.7)): `G` is solvable if and only if `0` and `1` are
  the only idempotents of `A(G)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise

open scoped commutatorElement

namespace TopComb

section Residual

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If `H ≤ K` and `K/H` is abelian, then `K_s = H_s`. -/
theorem SubgroupSpace.solvableResidual_eq_of_commutator_le {H K : SubgroupSpace G} (hHK : H ≤ K)
    (hcomm : ⁅K.toSubgroup, K.toSubgroup⁆ ≤ H.toSubgroup) :
    H.solvableResidual = K.solvableResidual := by
  refine SubgroupSpace.toSubgroup_injective (le_antisymm ?_ (le_iInf fun n => ?_))
  · exact iInf_mono fun n => closedDerivedSeries_mono hHK n
  · refine (closedSolvableResidual_le_closedDerivedSeries K.toSubgroup (1 + n)).trans ?_
    rw [← closedDerivedSeries_add]
    exact closedDerivedSeries_mono (Subgroup.topologicalClosure_minimal _ hcomm H.isClosed) n

/-- If `K/H` is a torus, then `K_s = H_s`. -/
theorem IsTorusExtension.solvableResidual_eq {H K : SubgroupSpace G}
    (h : IsTorusExtension H.toSubgroup K.toSubgroup) :
    H.solvableResidual = K.solvableResidual := by
  refine SubgroupSpace.solvableResidual_eq_of_commutator_le h.1
    (Subgroup.commutator_le.2 fun x hx y hy => ?_)
  obtain ⟨-, n, π, -, -, hker⟩ := h
  have h₁ : (⁅(⟨x, hx⟩ : K.toSubgroup), ⟨y, hy⟩⁆ : K.toSubgroup) ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  rw [hker] at h₁
  exact Subgroup.mem_subgroupOf.1 h₁

/-- `(⟨w⟩H)_s = H_s` for `w ∈ NH/H`, if `NH/H` is finite. -/
theorem SubgroupSpace.solvableResidual_weylSpan (H : SubgroupSpace G)
    [Finite (NormalizerQuotient H.toSubgroup)] (w : NormalizerQuotient H.toSubgroup) :
    (H.weylSpan w).solvableResidual = H.solvableResidual := by
  refine (solvableResidual_eq_of_commutator_le (H.le_weylSpan w)
    (Subgroup.commutator_le.2 fun x hx y hy => ?_)).symm
  rw [H.toSubgroup_weylSpan] at hx hy
  obtain ⟨n, hn, rfl⟩ := hx
  obtain ⟨m, hm, rfl⟩ := hy
  obtain ⟨i, hi⟩ := hn
  obtain ⟨j, hj⟩ := hm
  have h : ((⁅n, m⁆ : Subgroup.normalizer (H.toSubgroup : Set G)) :
      NormalizerQuotient H.toSubgroup) = 1 := by
    refine (map_commutatorElement (QuotientGroup.mk' _) n m).trans ?_
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact (congrArg₂ (· * ·) hi.symm hj.symm).trans ((zpow_mul_comm w i j).trans
      (congrArg₂ (· * ·) hj hi))
  exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 h)

/-- The subgroup `1`, as an element of `S(G)`. -/
def SubgroupSpace.trivialSubgroup (G : Type*) [Group G] [TopologicalSpace G] [T2Space G] :
    SubgroupSpace G :=
  .mk ⊥ (by rw [Subgroup.coe_bot]; exact isClosed_singleton)

variable [CompactSpace G]

/-- `((H)_s)_s = (H)_s` for conjugacy classes. -/
theorem SubgroupClassSpace.solvableResidual_solvableResidual
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (c : SubgroupClassSpace G) :
    c.solvableResidual.solvableResidual = c.solvableResidual := by
  rw [← c.mk_rep, solvableResidual_mk, solvableResidual_mk,
    SubgroupSpace.solvableResidual_solvableResidual hG]

end Residual

section Ring

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

attribute [local instance] finiteFixedOrbits_of_fact

/-- **`φ_H(x) ≡ φ_K(x) mod p`** if `H ⊴ K` and `K/H` has prime order `p` (tom Dieck, *Transformation
Groups*, Proposition IV.(4.5) (i) (p. 252) in this case). -/
theorem LieBurnsideRing.modEq_of_prime (x : LieBurnsideRing G) {p : ℕ} {H K : SubgroupSpace G}
    (h : IsPrimeExtension p H.toSubgroup K.toSubgroup) : mark H x ≡ mark K x [ZMOD p] := by
  obtain ⟨Y, rfl⟩ := of_surjective x
  exact (CompactGENR.ofFiniteGComplex hG.out Y).isGENR.fixedEulerChar_modEq_of_prime hG.out
    H.isClosed K.isClosed h

/-- A function in `C'(G)` is idempotent if and only if it assumes only the values `0` and `1`
(tom Dieck, *Transformation Groups*, p. 267). -/
theorem isIdempotentElem_iff_forall_eq {X : Type*} [TopologicalSpace X] (e : LocallyConstant X ℤ) :
    IsIdempotentElem e ↔ ∀ x, e x = 0 ∨ e x = 1 := by
  refine ⟨fun h x => ?_, fun h => LocallyConstant.ext fun x => ?_⟩
  · exact IsIdempotentElem.iff_eq_zero_or_one.1 (LocallyConstant.congr_fun h x)
  · exact IsIdempotentElem.iff_eq_zero_or_one.2 (h x)

/-- **Idempotents of `A(G)`** (tom Dieck, *Transformation Groups*, Proposition IV.(7.1) (p. 267)):
an idempotent `e ∈ C'(G)` belongs to `A(G)` if and only if `e(H) = e(H_s)` for all closed subgroups
`H` of `G`. -/
theorem mem_burnsideSubring_iff_of_isIdempotentElem {e : LocallyConstant (SubgroupClassSpace G) ℤ}
    (he : IsIdempotentElem e) :
    e ∈ burnsideSubring G ↔ ∀ H : SubgroupSpace G, e (.mk H) = e (.mk H.solvableResidual) := by
  refine ⟨fun h H => ?_, fun h => (mem_burnsideSubring_iff e).2 ⟨fun H hH => ?_, fun H K hHK => ?_⟩⟩
  · have hR : IsSolvableChainRelation fun H K : SubgroupSpace G => e (.mk K) = e (.mk H) :=
      { refl := fun _ => rfl
        trans := fun _ _ _ h₁ h₂ => h₂.trans h₁
        torus := fun H K hHK => (LieBurnsideRing.apply_eq_of_torus ⟨e, h⟩ hHK).symm
        prime := fun p H K hHK => by
          have h₁ : (p : ℤ) ∣ e (.mk K) - e (.mk H) :=
            (LieBurnsideRing.modEq_of_prime ⟨e, h⟩ hHK).dvd
          have h₂ : (2 : ℤ) ≤ p := by exact_mod_cast hHK.1.two_le
          have h₃ := (isIdempotentElem_iff_forall_eq e).1 he
          refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h₁ ?_)
          rcases h₃ (.mk K) with hK | hK <;> rcases h₃ (.mk H) with hH | hH <;>
            rw [hK, hH] <;> norm_num <;> omega }
    exact hR.solvableResidual hG.out H
  · refine ⟨e (.mk H), ?_⟩
    rw [finsum_lieCongruenceCoeff hG.out H hH, finsum_congr (g := fun _ => e (.mk H)) fun w => ?_]
    · have := Fintype.ofFinite (NormalizerQuotient H.toSubgroup)
      rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
    · change e (.mk (H.weylSpan w)) = _
      rw [h, h H, H.solvableResidual_weylSpan]
  · rw [h H, h K, hHK.solvableResidual_eq]

namespace LieBurnsideRing

/-- **The idempotent of `A(G)` belonging to a set of conjugacy classes** (tom Dieck, *Transformation
Groups*, pp. 268–269): for an open and closed subset `U` of `ψ(G)` the function with value `1` at
`(H)` if `(H_s) ∈ U`, and value `0` otherwise. -/
def idempotentOf {U : Set (SubgroupClassSpace G)} (hU : IsClopen U) : LieBurnsideRing G :=
  ⟨LocallyConstant.charFn ℤ (hU.preimage (SubgroupClassSpace.continuous_solvableResidual hG.out)),
    (mem_burnsideSubring_iff_of_isIdempotentElem ((isIdempotentElem_iff_forall_eq _).2 fun c => by
      classical
      rw [LocallyConstant.coe_charFn, indicator_apply]
      split_ifs
      exacts [Or.inr rfl, Or.inl rfl])).2 fun H => by
        rw [LocallyConstant.coe_charFn]
        refine indicator_eq_indicator (by
          simp only [mem_preimage, SubgroupClassSpace.solvableResidual_mk,
            H.solvableResidual_solvableResidual hG.out]) rfl⟩

/-- The idempotent belonging to `U` has the mark `1` at `H` if `(H_s) ∈ U`. -/
theorem mark_idempotentOf_eq_one {U : Set (SubgroupClassSpace G)} (hU : IsClopen U)
    {H : SubgroupSpace G} (h : .mk H.solvableResidual ∈ U) : mark H (idempotentOf hU) = 1 :=
  (LocallyConstant.charFn_eq_one ℤ (SubgroupClassSpace.mk H)
    (hU.preimage (SubgroupClassSpace.continuous_solvableResidual hG.out))).2 h

/-- The idempotent belonging to `U` has the mark `0` at `H` if `(H_s) ∉ U`. -/
theorem mark_idempotentOf_eq_zero {U : Set (SubgroupClassSpace G)} (hU : IsClopen U)
    {H : SubgroupSpace G} (h : .mk H.solvableResidual ∉ U) : mark H (idempotentOf hU) = 0 :=
  (LocallyConstant.charFn_eq_zero ℤ (SubgroupClassSpace.mk H)
    (hU.preimage (SubgroupClassSpace.continuous_solvableResidual hG.out))).2 h

/-- The element belonging to `U` is idempotent. -/
theorem isIdempotentElem_idempotentOf {U : Set (SubgroupClassSpace G)} (hU : IsClopen U) :
    IsIdempotentElem (idempotentOf hU) := by
  refine ext_mark fun H => ?_
  rw [map_mul]
  by_cases h : SubgroupClassSpace.mk H.solvableResidual ∈ U
  · rw [mark_idempotentOf_eq_one hU h, mul_one]
  · rw [mark_idempotentOf_eq_zero hU h, mul_zero]

/-- If the classes `(H_s)` and `(K_s)` are different, then there is an idempotent `e ∈ A(G)` with
`φ_H(e) = 1` and `φ_K(e) = 0`. -/
theorem exists_isIdempotentElem {H K : SubgroupSpace G}
    (h : SubgroupClassSpace.mk H.solvableResidual ≠ .mk K.solvableResidual) :
    ∃ e : LieBurnsideRing G, IsIdempotentElem e ∧ mark H e = 1 ∧ mark K e = 0 := by
  have := totallyDisconnectedSpace_subgroupClassSpace hG.out
  obtain ⟨U, hU, hH, hK⟩ := exists_isClopen_of_totally_separated h
  exact ⟨idempotentOf hU, isIdempotentElem_idempotentOf hU, mark_idempotentOf_eq_one hU hH,
    mark_idempotentOf_eq_zero hU hK⟩

end LieBurnsideRing

/-- `H_s = 1` if and only if `H` is solvable. -/
theorem solvableResidual_eq_bot_iff (H : SubgroupSpace G) :
    H.solvableResidual = .trivialSubgroup G ↔ Group.IsSolvable H.toSubgroup := by
  obtain ⟨n, hn⟩ := SubgroupSpace.exists_closedDerived_eq_solvableResidual hG.out
  refine Iff.trans ?_ (isSolvable_iff_exists_closedDerivedSeries_eq_bot H.isClosed).symm
  refine ⟨fun h => ⟨n, ?_⟩, fun ⟨m, hm⟩ => SubgroupSpace.toSubgroup_injective ?_⟩
  · rw [← hn] at h
    exact congrArg SubgroupSpace.toSubgroup h
  · exact le_bot_iff.1 ((closedSolvableResidual_le_closedDerivedSeries _ m).trans hm.le)

variable (G) in
/-- **Solvable groups and idempotents** (Dress; tom Dieck, *Transformation Groups*, Proposition
IV.(7.7) (p. 269)): the compact Lie group `G` is solvable if and only if `0` and `1` are the only
idempotents of `A(G)`. -/
theorem isSolvable_iff_forall_isIdempotentElem :
    Group.IsSolvable G ↔ ∀ e : LieBurnsideRing G, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  refine ⟨fun h e he => ?_, fun h => ?_⟩
  · have he' : IsIdempotentElem e.1 := congrArg Subtype.val he
    have h₁ : ∀ H : SubgroupSpace G,
        LieBurnsideRing.mark H e = LieBurnsideRing.mark (.trivialSubgroup G) e :=
      fun H => by
        have := (mem_burnsideSubring_iff_of_isIdempotentElem he').1 e.2 H
        rwa [(solvableResidual_eq_bot_iff H).2 inferInstance] at this
    rcases (isIdempotentElem_iff_forall_eq e.1).1 he' (.mk (.trivialSubgroup G)) with h0 | h0
    · exact Or.inl (LieBurnsideRing.ext_mark fun H => (h₁ H).trans (h0.trans (map_zero _).symm))
    · exact Or.inr (LieBurnsideRing.ext_mark fun H => (h₁ H).trans (h0.trans (map_one _).symm))
  · by_contra hs
    have hne : SubgroupClassSpace.mk (SubgroupSpace.trivialSubgroup G).solvableResidual ≠
        .mk (⊤ : SubgroupSpace G).solvableResidual := fun h => by
      rw [(solvableResidual_eq_bot_iff (.trivialSubgroup G)).2
        (inferInstanceAs (Group.IsSolvable (⊥ : Subgroup G)))] at h
      obtain ⟨g, hg⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 h.symm
      have h₁ : (⊤ : SubgroupSpace G).solvableResidual = .trivialSubgroup G := by
        rw [← hg]
        exact SubgroupSpace.toSubgroup_injective (Subgroup.map_bot _)
      have h₂ : Group.IsSolvable (⊤ : Subgroup G) := (solvableResidual_eq_bot_iff _).1 h₁
      exact hs (Group.isSolvable_of_surjective (f := (⊤ : Subgroup G).subtype)
        fun g => ⟨⟨g, trivial⟩, rfl⟩)
    obtain ⟨e, he, h₁, h₂⟩ := LieBurnsideRing.exists_isIdempotentElem hne
    rcases h e he with rfl | rfl
    · rw [map_zero] at h₁
      exact zero_ne_one h₁
    · rw [map_one] at h₂
      exact one_ne_zero h₂

end Ring

end TopComb
