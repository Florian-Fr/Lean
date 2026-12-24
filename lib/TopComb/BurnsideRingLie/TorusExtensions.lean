module

public import TopComb.BurnsideRingLie.Idempotents
public import TopComb.BurnsideRingLie.PrimeIdeals
public import TopComb.TransformationGroups.NonprincipalConnected
public import Mathlib.GroupTheory.IndexNormal

/-!
# Subgroups with the same prime ideal: extensions by tori and `p`-groups

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Proposition IV.(4.5) (p. 252). Let `G` be
a compact Lie group.

* `IsTorusByPGroupExtension p H K`: `H ⊴ K`, and `K/H` is an extension of a torus by a finite
  `p`-group;
* `LieBurnsideRing.primeIdeal_eq_of_torusByPGroup` ((4.5)(i)): then `q(H, p) = q(K, p)`;
* `IsTorusExtension.relIndex_normalizer_ne_zero`: if `P/H` is a torus, then `NP ∩ NH` has finite
  index in `NP`;
* `exists_isTorusExtension_finite` ((4.5)(iii)): for every closed subgroup `H` there is a closed
  subgroup `P` with finite `NP/P` such that `H ⊴ P` and `P/H` is a torus: the preimage of a maximal
  torus of `NH/H`;
* `LieBurnsideRing.exists_isTorusExtension_of_primeIdeal_eq` ((4.5)(ii)): if `q(K, 0) = q(H, 0)`
  and `NK/K` is finite, then, up to conjugation, `H ⊴ K` and `K/H` is a torus.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise Filter TauCeti.Lie

namespace TopComb

/-! ### Extensions of tori by `p`-groups -/

/-- **Extensions of tori by `p`-groups**: `H` is a normal subgroup of `K`, and `K/H` contains a
torus `L/H`, with `L` closed and normal in `K`, such that `K/L` is a finite `p`-group. -/
def IsTorusByPGroupExtension {G : Type*} [Group G] [TopologicalSpace G] (p : ℕ)
    (H K : Subgroup G) : Prop :=
  K ≤ Subgroup.normalizer (H : Set G) ∧ ∃ L : Subgroup G, IsClosed (L : Set G) ∧
    IsTorusExtension H L ∧ L ≤ K ∧ K ≤ Subgroup.normalizer (L : Set G) ∧
      ∃ k : ℕ, L.relIndex K = p ^ k

/-- An extension by a torus is an extension of a torus by the trivial `p`-group. -/
theorem IsTorusExtension.isTorusByPGroupExtension {G : Type*} [Group G] [TopologicalSpace G]
    {H K : Subgroup G} (h : IsTorusExtension H K) (hK : IsClosed (K : Set G)) (p : ℕ) :
    IsTorusByPGroupExtension p H K :=
  ⟨h.le_normalizer, K, hK, h, le_rfl, Subgroup.le_normalizer, 0, by
    rw [Subgroup.relIndex_self, pow_zero]⟩

/-- **Subgroups of index `p`**: let `L ⊴ K` with `K/L` of order `p ^ (k + 1)`. Then there is a
normal subgroup `M` of `K` of index `p` which contains `L`. -/
theorem exists_isPrimeExtension_of_relIndex_eq_pow {G : Type*} [Group G] {p k : ℕ}
    (hp : p.Prime) {L K : Subgroup G} (hLK : L ≤ K) (hK : K ≤ Subgroup.normalizer (L : Set G))
    (hk : L.relIndex K = p ^ (k + 1)) :
    ∃ M : Subgroup G, L ≤ M ∧ IsPrimeExtension p M K ∧ L.relIndex M = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hN : (L.subgroupOf K).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hLK).2 hK
  have hcard : Nat.card (K ⧸ L.subgroupOf K) = p ^ (k + 1) := hk
  have : Finite (K ⧸ L.subgroupOf K) :=
    Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.ne_zero)
  obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime (G := K ⧸ L.subgroupOf K) p (n := k)
    (hcard ▸ pow_dvd_pow p (Nat.le_succ k))
  have hSi : S.index = p := by
    have h := S.card_mul_index
    rw [hS, hcard, pow_succ] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) h
  have hSn : S.Normal := Subgroup.normal_of_index_eq_minFac_card (by
    rw [hSi, hcard, Nat.pow_minFac (Nat.succ_ne_zero k), hp.minFac_eq])
  set S' : Subgroup K := S.comap (QuotientGroup.mk' (L.subgroupOf K)) with hS'
  have hS'n : S'.Normal := hSn.comap _
  have hMK : S'.map K.subtype ≤ K := Subgroup.map_subtype_le S'
  have hsub : (S'.map K.subtype).subgroupOf K = S' := subgroupOf_map_subtype_self K S'
  have hLM : L ≤ S'.map K.subtype := fun l hl => ⟨⟨l, hLK hl⟩, by
    change ((⟨l, hLK hl⟩ : K) : K ⧸ L.subgroupOf K) ∈ S
    rw [(QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hl)]
    exact one_mem _, rfl⟩
  have hidx : (S'.map K.subtype).relIndex K = p := by
    rw [Subgroup.relIndex, hsub, hS', Subgroup.index_comap_of_surjective _
      (QuotientGroup.mk'_surjective _), hSi]
  refine ⟨S'.map K.subtype, hLM, ⟨hp, hMK, ?_, hidx⟩, ?_⟩
  · rw [← Subgroup.normal_subgroupOf_iff_le_normalizer hMK, hsub]
    exact hS'n
  · have h := Subgroup.relIndex_mul_relIndex _ _ _ hLM hMK
    rw [hidx, hk, pow_succ] at h
    exact Nat.eq_of_mul_eq_mul_right hp.pos h

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

section Normalizer

variable {H P : SubgroupSpace G}

/-- **Normalizers of extensions by tori**: if `H ⊴ P` and `P/H` is a torus, then the elements of
`NP` which normalize `H` form a subgroup of finite index in `NP`. For `n ∈ NP` near `1` the image
of `n H n⁻¹` in the torus `P/H` is a small subgroup, hence trivial. -/
theorem IsTorusExtension.relIndex_normalizer_ne_zero
    (h : IsTorusExtension H.toSubgroup P.toSubgroup) :
    (Subgroup.normalizer (H.toSubgroup : Set G)).relIndex
      (Subgroup.normalizer (P.toSubgroup : Set G)) ≠ 0 := by
  obtain ⟨hHP, m, π, hπ, -, hker⟩ := h
  set N := Subgroup.normalizer (P.toSubgroup : Set G)
  have : CompactSpace N :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_normalizer P.isClosed).isCompact
  have : CompactSpace H.toSubgroup := isCompact_iff_compactSpace.1 H.isClosed.isCompact
  have hmem : ∀ (n : N) (x : H.toSubgroup), (n : G) * x * (n : G)⁻¹ ∈ P.toSubgroup := fun n x =>
    (Subgroup.mem_normalizer_iff.1 n.2 _).1 (hHP x.2)
  let c : N → H.toSubgroup →* P.toSubgroup := fun n =>
    { toFun := fun x => ⟨(n : G) * x * (n : G)⁻¹, hmem n x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
  have hc : Continuous fun q : N × H.toSubgroup => π (c q.1 q.2) :=
    hπ.comp (Continuous.subtype_mk (by fun_prop) _)
  obtain ⟨V, hV, hVs⟩ := exists_nhds_one_forall_eq_bot_pi_circle m
  have hc1 : ∀ x, π (c 1 x) = 1 := fun x => by
    have : c 1 x ∈ π.ker := by
      rw [hker, Subgroup.mem_subgroupOf]
      change ((1 : N) : G) * x * ((1 : N) : G)⁻¹ ∈ H.toSubgroup
      simp
    exact this
  have hev : ∀ᶠ n : N in 𝓝 1, ∀ x ∈ (univ : Set H.toSubgroup), π (c n x) ∈ V := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    exact hc.continuousAt.eventually_mem (by simpa only [hc1] using hV)
  have hop : IsOpen ((Subgroup.normalizer (H.toSubgroup : Set G)).subgroupOf N : Set N) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    filter_upwards [hev] with n hn
    have hbot := hVs (π.comp (c n)).range (by
      rintro _ ⟨x, rfl⟩
      exact hn x (mem_univ x))
    refine Subgroup.mem_subgroupOf.2 ((mem_normalizer_iff_forall_conj_mem H.isClosed).2
      fun x hx => ?_)
    have h₁ : π (c n ⟨x, hx⟩) = 1 := by
      rw [← Subgroup.mem_bot, ← hbot]
      exact ⟨⟨x, hx⟩, rfl⟩
    have h₂ : c n ⟨x, hx⟩ ∈ π.ker := h₁
    rwa [hker, Subgroup.mem_subgroupOf] at h₂
  have := Subgroup.quotient_finite_of_isOpen _ hop
  exact Nat.card_pos.ne'

end Normalizer

/-- **Extensions by maximal tori** (tom Dieck, *Transformation Groups*, Proposition IV.(4.5)(iii)
(p. 252)): for a closed subgroup `H` of a compact Lie group `G` there is a closed subgroup `P` such
that `H ⊴ P`, the group `P/H` is a torus and `NP/P` is finite. -/
theorem exists_isTorusExtension_finite (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : SubgroupSpace G) :
    ∃ P : SubgroupSpace G, IsTorusExtension H.toSubgroup P.toSubgroup ∧
      Finite (NormalizerQuotient P.toSubgroup) := by
  set N : Subgroup G := Subgroup.normalizer (H.toSubgroup : Set G) with hNdef
  have hNc : IsClosed (N : Set G) := Subgroup.isClosed_normalizer H.isClosed
  have : CompactSpace N := isCompact_iff_compactSpace.1 hNc.isCompact
  have hcl : IsClosed (H.toSubgroup.subgroupOf N : Set N) :=
    H.isClosed.preimage continuous_subtype_val
  have hW : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient H.toSubgroup) :=
    isFiniteDimRealLieGroup_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc) hcl
  have : T2Space (NormalizerQuotient H.toSubgroup) := hW.t2Space
  obtain ⟨T, hT, -⟩ := exists_isMaximalTorusOf_le_of_isTorus hW
    (K := (⊤ : Subgroup (NormalizerQuotient H.toSubgroup))) isClosed_univ isTorus_bot bot_le
  have hTc := hT.isTorus.isClosed
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isTorus.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.1 hT.isTorus.isConnected
  have : IsMulCommutative T := hT.isTorus.isMulCommutative
  obtain ⟨d, ⟨e⟩⟩ :=
    exists_continuousMulEquiv_pi_circle (isFiniteDimRealLieGroup_subgroup_of_isClosed hW T hTc)
  let q : N →* NormalizerQuotient H.toSubgroup := QuotientGroup.mk' (H.toSubgroup.subgroupOf N)
  have hq : Continuous q := QuotientGroup.continuous_mk
  let S : Subgroup N := T.comap q
  let P : SubgroupSpace G :=
    .mk (S.map N.subtype) (hNc.isClosedEmbedding_subtypeVal.isClosedMap _ (hTc.preimage hq))
  have hPN : P.toSubgroup ≤ N := Subgroup.map_subtype_le S
  have hPS : P.toSubgroup.subgroupOf N = S := subgroupOf_map_subtype_self N S
  let j : P.toSubgroup →* N := Subgroup.inclusion hPN
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hjT : ∀ x, q (j x) ∈ T := by
    rintro ⟨_, ⟨n, hn, rfl⟩⟩
    exact hn
  let π₀ : P.toSubgroup →* T := (q.comp j).codRestrict T hjT
  have hHP : H.toSubgroup ≤ P.toSubgroup := fun x hx =>
    ⟨⟨x, Subgroup.le_normalizer hx⟩, by
      change q ⟨x, Subgroup.le_normalizer hx⟩ ∈ T
      have h1 : q ⟨x, Subgroup.le_normalizer hx⟩ = 1 :=
        (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hx)
      rw [h1]
      exact one_mem _, rfl⟩
  have hext : IsTorusExtension H.toSubgroup P.toSubgroup := by
    refine ⟨hHP, d, e.toMulEquiv.toMonoidHom.comp π₀,
      e.continuous.comp ((hq.comp hj).subtype_mk _), e.surjective.comp ?_, ?_⟩
    · rintro ⟨t, ht⟩
      obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective _ t
      exact ⟨⟨n, ⟨n, ht, rfl⟩⟩, rfl⟩
    · ext x
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      refine (e.map_eq_one_iff (x := π₀ x)).trans (Subtype.ext_iff.trans ?_)
      exact (QuotientGroup.eq_one_iff (j x)).trans Subgroup.mem_subgroupOf
  refine ⟨P, hext, Nat.finite_of_card_ne_zero ?_⟩
  change P.toSubgroup.relIndex (Subgroup.normalizer (P.toSubgroup : Set G)) ≠ 0
  set M := Subgroup.normalizer (P.toSubgroup : Set G) with hM
  have h₁ : (N ⊓ M).relIndex M ≠ 0 := by
    rw [Subgroup.inf_relIndex_right]
    exact hext.relIndex_normalizer_ne_zero
  have h₂ : P.toSubgroup.relIndex (N ⊓ M) ≠ 0 := by
    rw [← Subgroup.relIndex_subgroupOf (K := N ⊓ M) (L := N) inf_le_left, hPS,
      Subgroup.relIndex_comap]
    refine fun h0 => hT.relIndex_inf_normalizer_ne_zero hW isClosed_univ
      (Subgroup.relIndex_eq_zero_of_le_right (le_inf le_top ?_) h0)
    rintro _ ⟨n, hn, rfl⟩
    refine (mem_normalizer_iff_forall_conj_mem hTc).2 fun t ht => ?_
    obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective _ t
    have hsP : (s : G) ∈ P.toSubgroup := ⟨s, ht, rfl⟩
    have hnM : (n : G) ∈ M := (Subgroup.mem_subgroupOf.1 hn).2
    obtain ⟨s', hs', hss'⟩ := (Subgroup.mem_normalizer_iff.1 hnM _).1 hsP
    have : s' = n * s * n⁻¹ := Subtype.ext hss'
    rw [this] at hs'
    have hs'' : q (n * s * n⁻¹) ∈ T := hs'
    rwa [map_mul, map_mul, map_inv] at hs''
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ (le_inf hPN Subgroup.le_normalizer) inf_le_right]
  exact mul_ne_zero h₂ h₁

variable [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

attribute [local instance] finiteFixedOrbits_of_fact

namespace LieBurnsideRing

/-! ### Equal prime ideals -/

/-- `φ_L(x) ≡ φ_K(x) mod p` for `x ∈ A(G)`, if `L ⊴ K` and `K/L` is a finite `p`-group. -/
theorem modEq_of_relIndex_eq_pow (x : LieBurnsideRing G) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∀ {L K : SubgroupSpace G}, L ≤ K →
      K.toSubgroup ≤ Subgroup.normalizer (L.toSubgroup : Set G) →
        L.toSubgroup.relIndex K.toSubgroup = p ^ k → mark L x ≡ mark K x [ZMOD p] := by
  induction k with
  | zero =>
    intro L K hLK _ hk
    obtain rfl : L = K := le_antisymm hLK (Subgroup.relIndex_eq_one.1 (hk.trans (pow_zero p)))
    exact Int.ModEq.refl _
  | succ k ih =>
    intro L K hLK hK hk
    obtain ⟨M, hLM, hMK, hM⟩ := exists_isPrimeExtension_of_relIndex_eq_pow hp hLK hK hk
    have hMc : IsClosed (M : Set G) :=
      isClosed_of_relIndex_ne_zero L.isClosed hLM (hM ▸ pow_ne_zero _ hp.ne_zero)
    exact (ih (L := L) (K := .mk M hMc) hLM (hMK.2.1.trans hK) hM).trans
      (modEq_of_prime x (H := .mk M hMc) hMK)

/-- `φ_H(x) ≡ φ_K(x) mod p` for `x ∈ A(G)`, if `H ⊴ K` and `K/H` is an extension of a torus by a
finite `p`-group. -/
theorem modEq_of_torusByPGroup (x : LieBurnsideRing G) {p : ℕ} (hp : p.Prime)
    {H K : SubgroupSpace G} (h : IsTorusByPGroupExtension p H.toSubgroup K.toSubgroup) :
    mark H x ≡ mark K x [ZMOD p] := by
  obtain ⟨-, L, hLc, hHL, hLK, hKL, k, hk⟩ := h
  rw [apply_eq_of_torus x (K := .mk L hLc) hHL]
  exact modEq_of_relIndex_eq_pow x hp k (L := .mk L hLc) hLK hKL hk

/-- `q(H, p) = q(K, p)` for every `p`, if `H ⊴ K` and `K/H` is a torus. -/
theorem primeIdeal_eq_of_torus {H K : SubgroupSpace G}
    (h : IsTorusExtension H.toSubgroup K.toSubgroup) (p : ℕ) :
    primeIdeal H p = primeIdeal K p := by
  ext x
  rw [mem_primeIdeal, mem_primeIdeal, apply_eq_of_torus x h]

/-- **Extensions of tori by `p`-groups** (tom Dieck, *Transformation Groups*,
Proposition IV.(4.5)(i) (p. 252)): if `H ⊴ K` and `K/H` is an extension of a torus by a finite
`p`-group, then `q(H, p) = q(K, p)`. -/
theorem primeIdeal_eq_of_torusByPGroup {p : ℕ} (hp : p.Prime) {H K : SubgroupSpace G}
    (h : IsTorusByPGroupExtension p H.toSubgroup K.toSubgroup) :
    primeIdeal H p = primeIdeal K p := by
  ext x
  rw [mem_primeIdeal, mem_primeIdeal]
  exact (modEq_of_torusByPGroup x hp h).dvd_iff

/-- If `NK/K` is finite, then `φ_K[G/K]` is not divisible by `0`. -/
theorem not_zero_dvd_mark_orbit (K : SubgroupSpace G)
    [Finite (NormalizerQuotient K.toSubgroup)] : ¬ ((0 : ℕ) : ℤ) ∣ mark K (orbit K) := by
  rw [Nat.cast_zero, zero_dvd_iff, mark_orbit_self]
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

/-- **Subgroups with the same mark** (tom Dieck, *Transformation Groups*,
Proposition IV.(4.5)(ii) (p. 252)): let `q(K, 0) = q(H, 0)` and `(K) ∈ φ(G)`. Then there is a
conjugate `K'` of `K` such that `H ⊴ K'` and `K'/H` is a torus. -/
theorem exists_isTorusExtension_of_primeIdeal_eq {K H : SubgroupSpace G}
    [Finite (NormalizerQuotient K.toSubgroup)] (h : primeIdeal K 0 = primeIdeal H 0) :
    ∃ g : G, IsTorusExtension H.toSubgroup (g • K).toSubgroup := by
  obtain ⟨P, hP, _⟩ := exists_isTorusExtension_finite hG.out H
  obtain ⟨g, rfl⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 (mk_eq_mk_of_primeIdeal_eq
    ((primeIdeal_eq_of_torus hP 0).symm.trans h.symm) (not_zero_dvd_mark_orbit P)
      (not_zero_dvd_mark_orbit K))
  exact ⟨g, hP⟩

end LieBurnsideRing

end TopComb
