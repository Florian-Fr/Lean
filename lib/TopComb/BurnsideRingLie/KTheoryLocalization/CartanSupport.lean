module

public import TopComb.BurnsideRingLie.KTheoryLocalization.CartanResiduals
public import TopComb.BurnsideRingLie.OrthogonalGroupTwo
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime

/-!
# The support of the representation ring of a compact Lie group over the Burnside ring

Let `G` be a compact Lie group. The ring `R(G)` of continuous finite-dimensional representations is
an algebra over the Burnside ring `A(G)` by the equivariant Euler characteristic
`χ_G : A(G) → R(G)`. For a closed subgroup `H` and `p` a prime number or `0`, let `q(H, p)` be the
prime ideal of the elements `x` with `φ_H(x) ≡ 0 mod p`. This file is about T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), Proposition IV.(10.20) (p. 291).

* `nontrivial_localized_contRepRing_iff_exists_cartan`: `R(G)_{q(H, p)} ≠ 0` if and only if there is
  a Cartan subgroup `S` with `q(S, p) = q(H, p)`; for a prime number `p` there is then a `p`-regular
  one (`nontrivial_localized_contRepRing_iff_exists`);
* `nontrivial_localized_contRepRing_iff`: if `H_p` has a finite Weyl group, then
  `R(G)_{q(H, p)} ≠ 0` if and only if `H_p` is a `p`-regular Cartan subgroup. The condition holds
  if the order of `NH/H` is finite and prime to `p`
  (`nontrivial_localized_contRepRing_iff_of_not_dvd`), and for finite groups `G`;
* `nontrivial_localized_contRepRing_bot`: the condition cannot be omitted. If `G` is infinite and
  `H = 1`, then `H_p = 1` has an infinite Weyl group, but `R(G)_{q(1, p)} ≠ 0`;
* `nontrivial_localized_contRepRing_dihedral_one`: it is not sufficient that `NH/H` is finite, by
  the example of a subgroup `H` of order two of `O(2)` and `p = 2`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti TauCeti.Lie

namespace TopComb

/-! ### Conjugacy classes of Cartan subgroups -/

section Classes

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The conjugacy classes `(S)` of Cartan subgroups `S` of `G`. -/
def cartanClasses : Set (SubgroupClassSpace G) :=
  SubgroupClassSpace.mk '' {S | BurnsideRing.IsCartanSubgroup S.toSubgroup}

/-- **The set `C(p)`** of the conjugacy classes `(S)` of `p`-regular Cartan subgroups `S` of `G`. -/
def regularCartanClasses (p : ℕ) : Set (SubgroupClassSpace G) :=
  SubgroupClassSpace.mk '' {S | BurnsideRing.IsPRegularCartan p S.toSubgroup}

variable {G}

theorem mk_mem_cartanClasses_iff {S : SubgroupSpace G} :
    SubgroupClassSpace.mk S ∈ cartanClasses G ↔ BurnsideRing.IsCartanSubgroup S.toSubgroup := by
  refine ⟨?_, fun h => ⟨S, h, rfl⟩⟩
  rintro ⟨T, hT, hTS⟩
  obtain ⟨g, rfl⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 hTS
  exact (isCartanSubgroup_smul_iff g S).1 hT

theorem mk_mem_regularCartanClasses_iff {p : ℕ} {S : SubgroupSpace G} :
    SubgroupClassSpace.mk S ∈ regularCartanClasses G p ↔
      BurnsideRing.IsPRegularCartan p S.toSubgroup := by
  refine ⟨?_, fun h => ⟨S, h, rfl⟩⟩
  rintro ⟨T, hT, hTS⟩
  exact (isPRegularCartan_congr p hTS).1 hT

/-- The representative of a class of Cartan subgroups is a Cartan subgroup. -/
theorem isCartanSubgroup_rep (c : cartanClasses G) :
    BurnsideRing.IsCartanSubgroup c.1.rep.toSubgroup :=
  mk_mem_cartanClasses_iff.1 (c.1.mk_rep.symm ▸ c.2)

/-- The representative of a class of `p`-regular Cartan subgroups is a `p`-regular Cartan subgroup.
-/
theorem isPRegularCartan_rep {p : ℕ} (c : regularCartanClasses G p) :
    BurnsideRing.IsPRegularCartan p c.1.rep.toSubgroup :=
  mk_mem_regularCartanClasses_iff.1 (c.1.mk_rep.symm ▸ c.2)

variable [CompactSpace G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- There are only finitely many classes of Cartan subgroups (tom Dieck, *Transformation Groups*,
IV.(10.19)). -/
instance finite_cartanClasses : Finite (cartanClasses G) := by
  refine Set.Finite.to_subtype (Set.Finite.of_finite_image
    ((BurnsideRing.finite_cartanClasses_of_compactLie hG.out).subset ?_)
    SubgroupClassSpace.toOrbitType_injective.injOn)
  rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
  exact ⟨S.toSubgroup, hS, rfl⟩

instance finite_regularCartanClasses (p : ℕ) : Finite (regularCartanClasses G p) :=
  Set.Finite.to_subtype (Set.Finite.subset (Set.toFinite (cartanClasses G)) (by
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨S, hS.1, rfl⟩))

end Classes

namespace LieBurnsideRing

attribute [local instance] finiteFixedOrbits_of_fact locallyPathConnectedSpace_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- `q(H, p)` is a prime ideal for a prime number `p`. -/
instance primeIdeal_isPrime (H : SubgroupSpace G) (p : ℕ) [hp : Fact p.Prime] :
    (primeIdeal H p).IsPrime := isPrime_primeIdeal H (.inl hp.out)

/-- `q(H, 0)` is a prime ideal. -/
instance primeIdeal_zero_isPrime (H : SubgroupSpace G) :
    (primeIdeal H 0).IsPrime := isPrime_primeIdeal H (.inr rfl)

/-- `R(G; k)` as an algebra over `A(G)` by the equivariant Euler characteristic. -/
instance contRepRingAlgebra (k : Type) [Field k] [CharZero k] [TopologicalSpace k]
    [IsTopologicalRing k] :
    Algebra (LieBurnsideRing G) (contRepRing k G) := (eulerCharacter k G).toAlgebra

theorem algebraMap_contRepRing (k : Type) [Field k] [CharZero k] [TopologicalSpace k]
    [IsTopologicalRing k] :
    algebraMap (LieBurnsideRing G) (contRepRing k G) = eulerCharacter k G := rfl

/-! ### The kernel of the Euler characteristic -/

/-- **The kernel of `χ_G : A(G) → R(G)`** consists of the elements `x` with `φ_S(x) = 0` for the
finitely many classes `(S)` of Cartan subgroups. -/
theorem eulerCharacter_eq_zero_iff_cartanClasses (k : Type) [Field k] [CharZero k]
    [TopologicalSpace k] [IsTopologicalRing k]
    (x : LieBurnsideRing G) :
    eulerCharacter k G x = 0 ↔ ∀ c : cartanClasses G, mark c.1.rep x = 0 := by
  rw [eulerCharacter_eq_zero_iff, ← componentEulerCharacter_eq_zero_iff k,
    componentEulerCharacter_eq_zero_iff_cartan]
  refine ⟨fun h c => h _ (isCartanSubgroup_rep c), fun h P hP => ?_⟩
  obtain ⟨g, hg⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 (SubgroupClassSpace.mk P).mk_rep
  rw [← mark_smul g P, hg]
  exact h ⟨_, mk_mem_cartanClasses_iff.2 hP⟩

/-- If `ker φ_S ⊆ q(H, p)`, then `q(S, p) = q(H, p)`, since `x - φ_S(x) ∈ ker φ_S`. -/
theorem primeIdeal_eq_of_forall_mark_eq_zero {S H : SubgroupSpace G} {p : ℕ}
    (h : ∀ x, mark S x = 0 → x ∈ primeIdeal H p) : primeIdeal S p = primeIdeal H p := by
  ext x
  have h1 := h (x - (mark S x : ℤ)) (by rw [map_sub, map_intCast, Int.cast_id, sub_self])
  rw [mem_primeIdeal, map_sub, map_intCast, Int.cast_id] at h1
  rw [mem_primeIdeal, mem_primeIdeal]
  exact (Int.modEq_iff_dvd.2 h1).dvd_iff

/-- **Separation**: for a finite family of closed subgroups `S i` with `q(S i, p) ≠ q(H, p)` there
is an element `a ∉ q(H, p)` with `φ_{S i}(a) = 0` for all `i`. -/
theorem exists_notMem_forall_mark_eq_zero {ι : Type*} [Finite ι] (S : ι → SubgroupSpace G)
    (H : SubgroupSpace G) (p : ℕ) [(primeIdeal H p).IsPrime]
    (hS : ∀ i, primeIdeal (S i) p ≠ primeIdeal H p) :
    ∃ a ∉ primeIdeal H p, ∀ i, mark (S i) a = 0 := by
  classical
  have := Fintype.ofFinite ι
  have h : ∀ i, ∃ a, mark (S i) a = 0 ∧ a ∉ primeIdeal H p := fun i => by
    by_contra! hc
    exact hS i (primeIdeal_eq_of_forall_mark_eq_zero hc)
  choose a ha ha' using h
  refine ⟨∏ i, a i, fun hmem => ?_, fun i => ?_⟩
  · obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (p := primeIdeal H p)).1 hmem
    exact ha' i hi
  · rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ha i)

/-! ### The support -/

/-- `R(G)_{q(H, p)} ≠ 0` if and only if the kernel of `χ_G` is contained in `q(H, p)`. -/
theorem nontrivial_localized_contRepRing_iff_ker (k : Type) [Field k] [CharZero k]
    [TopologicalSpace k] [IsTopologicalRing k]
    (H : SubgroupSpace G) (p : ℕ) [(primeIdeal H p).IsPrime] :
    Nontrivial (LocalizedModule (primeIdeal H p).primeCompl (contRepRing k G)) ↔
      ∀ a : LieBurnsideRing G, eulerCharacter k G a = 0 → a ∈ primeIdeal H p := by
  rw [← not_subsingleton_iff_nontrivial, LocalizedModule.subsingleton_iff]
  constructor
  · intro h a ha
    by_contra hmem
    exact h fun m => ⟨a, hmem, by rw [Algebra.smul_def, algebraMap_contRepRing, ha, zero_mul]⟩
  · intro h h'
    obtain ⟨a, ha, h1⟩ := h' 1
    rw [Algebra.smul_def, mul_one] at h1
    exact ha (h a h1)

/-- **The support of `R(G)` over `A(G)`**: let `p` be a prime number or `0`. For every closed
subgroup `H` one has `R(G)_{q(H, p)} ≠ 0` if and only if `q(H, p) = q(S, p)` for a Cartan subgroup
`S`. -/
theorem nontrivial_localized_contRepRing_iff_exists_cartan (k : Type) [Field k] [CharZero k]
    [TopologicalSpace k] [IsTopologicalRing k]
    (H : SubgroupSpace G) (p : ℕ) [(primeIdeal H p).IsPrime] :
    Nontrivial (LocalizedModule (primeIdeal H p).primeCompl (contRepRing k G)) ↔
      ∃ S : SubgroupSpace G, BurnsideRing.IsCartanSubgroup S.toSubgroup ∧
        primeIdeal S p = primeIdeal H p := by
  rw [nontrivial_localized_contRepRing_iff_ker]
  constructor
  · intro h
    by_contra! hc
    obtain ⟨a, ha, h0⟩ := exists_notMem_forall_mark_eq_zero
      (fun c : cartanClasses G => c.1.rep) H p fun c => hc _ (isCartanSubgroup_rep c)
    exact ha (h a ((eulerCharacter_eq_zero_iff_cartanClasses k a).2 h0))
  · rintro ⟨S, hS, hq⟩ a ha
    rw [← hq, mem_primeIdeal]
    rw [eulerCharacter_eq_zero_iff, ← componentEulerCharacter_eq_zero_iff k,
      componentEulerCharacter_eq_zero_iff_cartan] at ha
    rw [ha S hS]
    exact dvd_zero _

/-- For a prime number `p`: `R(G)_{q(H, p)} ≠ 0` if and only if `q(H, p) = q(S, p)` for a
`p`-regular Cartan subgroup `S`. There is no condition on the closed subgroup `H`. -/
theorem nontrivial_localized_contRepRing_iff_exists (k : Type) [Field k] [CharZero k]
    [TopologicalSpace k] [IsTopologicalRing k]
    (H : SubgroupSpace G) (p : ℕ) [Fact p.Prime] :
    Nontrivial (LocalizedModule (primeIdeal H p).primeCompl (contRepRing k G)) ↔
      ∃ S : SubgroupSpace G, BurnsideRing.IsPRegularCartan p S.toSubgroup ∧
        primeIdeal S p = primeIdeal H p := by
  rw [nontrivial_localized_contRepRing_iff_exists_cartan]
  constructor
  · rintro ⟨S, hS, hq⟩
    obtain ⟨K, hK, hKS⟩ := exists_isPRegularCartan_primeIdeal_eq (p := p) hS
    exact ⟨K, hK, hKS.trans hq⟩
  · rintro ⟨S, hS, hq⟩
    exact ⟨S, hS.1, hq⟩

/-- **The support of the representation ring** (tom Dieck, *Transformation Groups*, Proposition
IV.(10.20) (p. 291)): let `p` be a prime number and let `H` be a closed subgroup such that the
Weyl group of `H_p` is finite. Then `R(G)_{q(H, p)} ≠ 0` if and only if `H_p` is a `p`-regular
Cartan subgroup. -/
theorem nontrivial_localized_contRepRing_iff (k : Type) [Field k] [CharZero k]
    [TopologicalSpace k] [IsTopologicalRing k]
    (H : SubgroupSpace G) (p : ℕ) [Fact p.Prime]
    [Finite (NormalizerQuotient (H.residual p).toSubgroup)] :
    Nontrivial (LocalizedModule (primeIdeal H p).primeCompl (contRepRing k G)) ↔
      BurnsideRing.IsPRegularCartan p (H.residual p).toSubgroup := by
  rw [nontrivial_localized_contRepRing_iff_exists]
  constructor
  · rintro ⟨S, hS, hq⟩
    have : Finite (NormalizerQuotient S.toSubgroup) := hS.1.2.1
    refine (isPRegularCartan_congr p (mk_eq_mk_of_residual_eq_self (p := p) ?_
      (H.residual_residual p) (hq.trans (primeIdeal_residual H).symm))).1 hS
    exact (isPRegularCartan_iff_residual_eq_self p hS.1).1 hS
  · exact fun h => ⟨_, h, primeIdeal_residual H⟩

/-- The support of the representation ring for subgroups `H` such that `NH/H` is finite of order
prime to `p`. By tom Dieck, *Transformation Groups*, IV.(4.5), every ideal `q(K, p)` is of the form
`q(H, p)` for such a subgroup `H`. -/
theorem nontrivial_localized_contRepRing_iff_of_not_dvd (k : Type) [Field k] [CharZero k]
    [TopologicalSpace k] [IsTopologicalRing k]
    (H : SubgroupSpace G) (p : ℕ) [Fact p.Prime] [Finite (NormalizerQuotient H.toSubgroup)]
    (hH : ¬ p ∣ Nat.card (NormalizerQuotient H.toSubgroup)) :
    Nontrivial (LocalizedModule (primeIdeal H p).primeCompl (contRepRing k G)) ↔
      BurnsideRing.IsPRegularCartan p (H.residual p).toSubgroup := by
  have := finite_normalizerQuotient_residual H hH
  exact nontrivial_localized_contRepRing_iff k H p

/-- One direction holds for all closed subgroups `H`: if `H_p` is a `p`-regular Cartan subgroup,
then `R(G)_{q(H, p)} ≠ 0`. -/
theorem nontrivial_localized_contRepRing_of_isPRegularCartan (k : Type) [Field k] [CharZero k]
    [TopologicalSpace k] [IsTopologicalRing k]
    (H : SubgroupSpace G) (p : ℕ) [Fact p.Prime]
    (h : BurnsideRing.IsPRegularCartan p (H.residual p).toSubgroup) :
    Nontrivial (LocalizedModule (primeIdeal H p).primeCompl (contRepRing k G)) :=
  (nontrivial_localized_contRepRing_iff_exists k H p).2 ⟨_, h, primeIdeal_residual H⟩

/-- **The ideals of characteristic zero**: if `NH/H` is finite, then `R(G)_{q(H, 0)} ≠ 0` if and
only if `H` is a Cartan subgroup. -/
theorem nontrivial_localized_contRepRing_zero_iff (k : Type) [Field k] [CharZero k]
    [TopologicalSpace k] [IsTopologicalRing k]
    (H : SubgroupSpace G) [Finite (NormalizerQuotient H.toSubgroup)] :
    Nontrivial (LocalizedModule (primeIdeal H 0).primeCompl (contRepRing k G)) ↔
      BurnsideRing.IsCartanSubgroup H.toSubgroup := by
  rw [nontrivial_localized_contRepRing_iff_exists_cartan]
  constructor
  · rintro ⟨S, hS, hq⟩
    have : Finite (NormalizerQuotient S.toSubgroup) := hS.2.1
    obtain ⟨g, rfl⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 (mk_eq_mk_of_primeIdeal_eq hq
      (not_zero_dvd_mark_orbit S) (not_zero_dvd_mark_orbit H))
    exact (isCartanSubgroup_smul_iff g H).1 hS
  · exact fun h => ⟨H, h, rfl⟩

/-! ### The condition on the Weyl group -/

/-- The trivial subgroup, as an element of the space of closed subgroups. -/
def trivialSubgroup (G : Type*) [Group G] [TopologicalSpace G] [T1Space G] : SubgroupSpace G :=
  .mk ⊥ (by rw [Subgroup.coe_bot]; exact isClosed_singleton)

/-- **The condition on the Weyl group cannot be omitted**: let `G` be infinite and `H = 1`. Then
`H_p = 1` is not a Cartan subgroup, since its Weyl group `G` is infinite; but
`R(G)_{q(1, p)} ≠ 0`. -/
theorem nontrivial_localized_contRepRing_bot (k : Type) [Field k] [CharZero k] [TopologicalSpace k]
    [IsTopologicalRing k] [Infinite G]
    (p : ℕ) [Fact p.Prime] :
    Nontrivial (LocalizedModule (primeIdeal (trivialSubgroup G) p).primeCompl (contRepRing k G)) ∧
      ((trivialSubgroup G).residual p) = trivialSubgroup G ∧
      ¬ BurnsideRing.IsCartanSubgroup (trivialSubgroup G).toSubgroup := by
  refine ⟨(nontrivial_localized_contRepRing_iff_exists_cartan k _ p).2 ?_, ?_, fun h => ?_⟩
  · obtain ⟨P, hP, h⟩ := exists_isCartanSubgroup_mark_eq (1 : G)
    have h1 : SubgroupSpace.closedCyclic (1 : G) = trivialSubgroup G := by
      refine SubgroupSpace.toSubgroup_injective ?_
      rw [SubgroupSpace.toSubgroup_closedCyclic, Subgroup.zpowers_one_eq_bot]
      exact le_antisymm (Subgroup.topologicalClosure_minimal _ le_rfl (trivialSubgroup G).isClosed)
        bot_le
    refine ⟨P, hP, ?_⟩
    ext x
    rw [mem_primeIdeal, mem_primeIdeal, ← h x, h1]
  · exact SubgroupSpace.toSubgroup_injective
      (le_bot_iff.1 (primePowerResidual_le p (trivialSubgroup G).toSubgroup))
  · have hfin : (⊥ : Subgroup G).relIndex (Subgroup.normalizer ((⊥ : Subgroup G) : Set G)) ≠ 0 :=
      OrthogonalTwo.finite_normalizerQuotient_iff_relIndex.1 h.2.1
    rw [Subgroup.normalizer_eq_top, Subgroup.relIndex_top_right, Subgroup.index_bot] at hfin
    exact hfin Nat.card_eq_zero_of_infinite

end LieBurnsideRing

namespace OrthogonalTwo

open LieBurnsideRing

instance infinite_orthogonalTwo : Infinite OrthogonalTwo :=
  have : Infinite Circle := Circle.argEquiv.infinite_iff.2
    (Set.Ioc_infinite (neg_lt_self Real.pi_pos)).to_subtype
  Infinite.of_injective rotation injective_rotation

/-- The subgroup `D_1` of `O(2)` consists of `1` and the reflection `s`. -/
theorem dihedral_one_eq_zpowers : dihedral 1 = Subgroup.zpowers reflection := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.2 (reflection_mem_dihedral 1))
  rintro _ ⟨z, hz, rfl | rfl⟩
  · rw [show z = 1 by simpa using hz, map_one]
    exact one_mem _
  · rw [show z = 1 by simpa using hz, map_one, one_mul]
    exact Subgroup.mem_zpowers _

/-- **It is not sufficient that `NH/H` is finite**: for the subgroup `H = D_1` of order two of
`O(2)` and `p = 2` the group `NH/H` has order two and `R(O(2))_{q(H, 2)} ≠ 0`, but `H_2 = 1` is not
a Cartan subgroup. -/
theorem nontrivial_localized_contRepRing_dihedral_one (k : Type) [Field k] [CharZero k]
    [TopologicalSpace k] [IsTopologicalRing k] :
    let H : SubgroupSpace OrthogonalTwo := .mk (dihedral 1) (isClosed_dihedral 1)
    Nat.card (NormalizerQuotient H.toSubgroup) = 2 ∧
      Nontrivial (LocalizedModule (primeIdeal H 2).primeCompl (contRepRing k OrthogonalTwo)) ∧
      H.residual 2 = trivialSubgroup OrthogonalTwo ∧
      ¬ BurnsideRing.IsCartanSubgroup (H.residual 2).toSubgroup := by
  intro H
  have h1 : Nat.card (NormalizerQuotient H.toSubgroup) = 2 :=
    card_normalizerQuotient_dihedral one_pos
  have h2 : H.residual 2 = trivialSubgroup OrthogonalTwo := by
    refine SubgroupSpace.toSubgroup_injective (le_bot_iff.1
      (IsPrimePowerNormal.primePowerResidual_le ⟨bot_le, ?_, 1, ?_⟩))
    · rw [Subgroup.normalizer_eq_top]
      exact le_top
    · rw [Subgroup.relIndex_bot_left]
      exact card_dihedral one_pos
  refine ⟨h1, (nontrivial_localized_contRepRing_iff_exists_cartan k H 2).2 ⟨H, ⟨H.isClosed,
    Nat.finite_of_card_ne_zero (h1.trans_ne two_ne_zero), ?_⟩, rfl⟩, h2, ?_⟩
  · refine (isTopologicallyCyclic_subgroup_iff H.isClosed).2 ⟨reflection, ?_⟩
    have h3 : (H.toSubgroup : Subgroup OrthogonalTwo) = Subgroup.zpowers reflection :=
      dihedral_one_eq_zpowers
    refine le_antisymm ((closedZpowers_le H.isClosed).2 (reflection_mem_dihedral 1)) ?_
    change H.toSubgroup ≤ _
    rw [h3]
    exact Subgroup.zpowers_le.2 (mem_closedZpowers _)
  · rw [h2]
    exact (nontrivial_localized_contRepRing_bot k 2).2.2

end OrthogonalTwo

end TopComb
