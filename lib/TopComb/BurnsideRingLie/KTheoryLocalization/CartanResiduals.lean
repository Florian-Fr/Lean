module

public import TopComb.BurnsideRingLie.KTheoryLocalization.Residual
public import TopComb.LieGroups.Finiteness.PerfectSubgroups

/-!
# Residual subgroups of topologically cyclic groups and prime ideals of the Burnside ring

Let `G` be a compact Lie group and `p` a prime number. For a closed subgroup `H` let `H_p` be the
smallest normal subgroup of `H` such that `H/H_p` is a finite `p`-group (`SubgroupSpace.residual`).

* `LieBurnsideRing.primeIdeal_residual`: `q(H_p, p) = q(H, p)`;
* `LieBurnsideRing.mk_eq_mk_of_residual_eq_self`: if `K_p = K`, `L_p = L`, the groups `NK/K` and
  `NL/L` are finite and `q(K, p) = q(L, p)`, then `K` and `L` are conjugate. This is a form of
  T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Proposition IV.(4.7) (p. 253), without a
  condition on the orders of the Weyl groups;
* `LieBurnsideRing.finite_normalizerQuotient_residual`: if `NH/H` is finite of order prime to `p`,
  then `N(H_p)/H_p` is finite;
* `LieBurnsideRing.exists_primeIdeal_eq_not_dvd`: every ideal `q(K, p)` is given by a subgroup `H`
  such that `NH/H` is finite of order prime to `p`;
* `isPRegularCartan_iff_residual_eq_self`: a Cartan subgroup `S` is `p`-regular if and only if
  `S_p = S`;
* `LieBurnsideRing.exists_isPRegularCartan_primeIdeal_eq`: every ideal `q(S, p)` of a Cartan
  subgroup `S` is the ideal `q(K, p)` of a `p`-regular Cartan subgroup `K`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti TauCeti.Lie

namespace TopComb

/-! ### Topologically cyclic groups -/

section Cyclic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The number of components of a topological group is the index of the identity component. -/
theorem card_connectedComponents_eq_index (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] :
    Nat.card (ConnectedComponents K) = (Subgroup.connectedComponentOfOne K).index := by
  refine Nat.card_congr (Quotient.congrRight fun x y => ?_)
  rw [QuotientGroup.leftRel_apply]
  change connectedComponent x = connectedComponent y ↔ x⁻¹ * y ∈ connectedComponent (1 : K)
  have h : x⁻¹ * y ∈ connectedComponent (1 : K) ↔ y ∈ connectedComponent x := by
    have h1 := (Homeomorph.mulLeft x).image_connectedComponent (1 : K)
    simp only [Homeomorph.coe_mulLeft, mul_one] at h1
    rw [← h1]
    constructor
    · exact fun h => ⟨_, h, mul_inv_cancel_left x y⟩
    · rintro ⟨z, hz, rfl⟩
      rwa [inv_mul_cancel_left]
  rw [h]
  exact ⟨fun h => h ▸ mem_connectedComponent, fun h => connectedComponent_eq h⟩

/-- A closed subgroup of finite index of a topologically cyclic subgroup is topologically cyclic. -/
theorem exists_closedZpowers_eq_of_relIndex_ne_zero {g : G} {N : Subgroup G}
    (hN : IsClosed (N : Set G)) (hNg : N ≤ closedZpowers g)
    (hfin : N.relIndex (closedZpowers g) ≠ 0) : ∃ h : G, closedZpowers h = N := by
  have hcyc : IsCyclic (Subgroup.zpowers g ⊓ N : Subgroup G) :=
    Subgroup.isCyclic_of_le (H' := Subgroup.zpowers g) inf_le_left
  obtain ⟨h, hh⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).1 hcyc
  have hhN : h ∈ N := (hh ▸ Subgroup.mem_zpowers h : h ∈ Subgroup.zpowers g ⊓ N).2
  refine ⟨h, le_antisymm ((closedZpowers_le hN).2 hhN) fun x hx => ?_⟩
  -- the subgroup `N` is open in the closure of the powers of `g`
  have : (N.subgroupOf (closedZpowers g)).FiniteIndex := ⟨hfin⟩
  obtain ⟨U, hU, hUN⟩ := isOpen_induced_iff.1 (Subgroup.isOpen_of_isClosed_of_finiteIndex
    (N.subgroupOf (closedZpowers g)) (hN.preimage continuous_subtype_val))
  have hmem : ∀ y (hy : y ∈ closedZpowers g), y ∈ U ↔ y ∈ N := fun y hy =>
    Set.ext_iff.1 hUN ⟨y, hy⟩
  have hx1 : x ∈ closure (Subgroup.zpowers g : Set G) := by
    have := hNg hx
    rwa [closedZpowers_def] at this
  have hx2 := hU.inter_closure ⟨(hmem x (hNg hx)).2 hx, hx1⟩
  rw [closedZpowers_def, ← SetLike.mem_coe, Subgroup.topologicalClosure_coe]
  refine closure_mono ?_ hx2
  rintro y ⟨hyU, hyg⟩
  rw [hh]
  have hyc : y ∈ closedZpowers g := by
    rw [closedZpowers_def]
    exact Subgroup.le_topologicalClosure _ hyg
  exact ⟨hyg, (hmem y hyc).1 hyU⟩

variable [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {p : ℕ}

include hG

/-- If the closed subgroup `K` is topologically cyclic and has no proper normal subgroups of
`p`-power index, then the number of components of `K` is prime to `p`. -/
theorem not_dvd_index_of_primePowerResidual_eq_self (hp : p.Prime) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (hc : IsTopologicallyCyclic K) (h : primePowerResidual p K = K) :
    ¬ p ∣ (Subgroup.connectedComponentOfOne K).index := by
  have := hG.t2Space
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have hKL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hK
  have := finite_components hKL
  have hcyc := hc.isCyclic_quotient hKL
  intro hdvd
  set C := Subgroup.connectedComponentOfOne K
  obtain ⟨q, hq⟩ := hcyc.exists_generator
  have hord : orderOf q = Nat.card (K ⧸ C) := orderOf_eq_card_of_forall_mem_zpowers hq
  -- the subgroup of the component group generated by `q ^ p` has index `p`
  have hidx : (Subgroup.zpowers (q ^ p)).index = p := by
    have h1 := (Subgroup.zpowers (q ^ p)).card_mul_index
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hp.ne_zero (hord ▸ hdvd), hord] at h1
    have h2 : 0 < Nat.card (K ⧸ C) / p :=
      Nat.div_pos (Nat.le_of_dvd Nat.card_pos hdvd) hp.pos
    exact Nat.eq_of_mul_eq_mul_left h2 (h1.trans (Nat.div_mul_cancel hdvd).symm)
  set M : Subgroup K := (Subgroup.zpowers (q ^ p)).comap (QuotientGroup.mk' C) with hM
  have hMi : M.index = p := by
    rw [hM, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective C), hidx]
  have hMn : M.Normal := ⟨fun n hn g => by rwa [hc.mul_comm g n, mul_inv_cancel_right]⟩
  have hsub : (M.map K.subtype).subgroupOf K = M := subgroupOf_map_subtype_self K M
  have hP : IsPrimePowerNormal p (M.map K.subtype) K := by
    refine ⟨Subgroup.map_subtype_le M, ?_, 1, ?_⟩
    · rw [← Subgroup.normal_subgroupOf_iff_le_normalizer (Subgroup.map_subtype_le M), hsub]
      exact hMn
    · rw [Subgroup.relIndex, hsub, hMi, pow_one]
  have h1 : (M.map K.subtype).relIndex K = 1 :=
    Subgroup.relIndex_eq_one.2 (h.symm.le.trans hP.primePowerResidual_le)
  rw [Subgroup.relIndex, hsub, hMi] at h1
  exact hp.one_lt.ne' h1

/-- An extension `P` of `K` by a torus has no proper normal subgroups of `p`-power index if `K` has
none: the image of such a subgroup in the torus has finite index, and tori are divisible. -/
theorem IsTorusExtension.primePowerResidual_eq_self (hp : p.Prime) {K P : Subgroup G}
    (hP : IsClosed (P : Set G)) (hKP : IsTorusExtension K P) (h : primePowerResidual p K = K) :
    primePowerResidual p P = P := by
  have hPp := isPrimePowerNormal_primePowerResidual_of_isClosed hG hp hP
  set N := primePowerResidual p P
  obtain ⟨hle, n, π, -, hs, hker⟩ := hKP
  have hNn : (N.subgroupOf P).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hPp.le).2 hPp.le_normalizer
  have hKN : K ≤ N := hPp.le_of_primePowerResidual_eq_self hp hle h
  refine le_antisymm hPp.le fun x hx => ?_
  obtain ⟨w, hw⟩ := exists_pow_eq_pi_circle (hPp.relIndex_ne_zero hp) (π ⟨x, hx⟩)
  obtain ⟨z, rfl⟩ := hs w
  have h1 : z ^ N.relIndex P ∈ N.subgroupOf P := Subgroup.pow_index_mem (N.subgroupOf P) z
  have h2 : (z ^ N.relIndex P)⁻¹ * ⟨x, hx⟩ ∈ N.subgroupOf P := by
    have : (z ^ N.relIndex P)⁻¹ * ⟨x, hx⟩ ∈ K.subgroupOf P := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_pow, hw, inv_mul_cancel]
    exact hKN this
  have h3 := (N.subgroupOf P).mul_mem h1 h2
  rwa [mul_inv_cancel_left] at h3

end Cyclic

/-! ### The residual on the space of closed subgroups -/

section SubgroupSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The closed subgroup** `H_p` of a closed subgroup `H` of a compact Lie group: the smallest
normal subgroup of `H` such that `H/H_p` is a finite `p`-group (tom Dieck, *Transformation Groups*,
IV §10, p. 291). -/
def SubgroupSpace.residual (p : ℕ) [hp : Fact p.Prime] (H : SubgroupSpace G) : SubgroupSpace G :=
  .mk (primePowerResidual p H.toSubgroup) (isClosed_primePowerResidual hG.out hp.out H.isClosed)

variable (p : ℕ) [hp : Fact p.Prime] (H : SubgroupSpace G)

/-- The subgroup underlying `H_p`. -/
theorem SubgroupSpace.toSubgroup_residual :
    (H.residual p).toSubgroup = primePowerResidual p H.toSubgroup := rfl

/-- **The characterization of `H_p`**: it is a normal subgroup of `H`, the index is a power of `p`,
and `H_p` is contained in all subgroups with these properties. -/
theorem SubgroupSpace.isLeast_residual :
    IsLeast {N : Subgroup G | IsPrimePowerNormal p N H.toSubgroup} (H.residual p).toSubgroup :=
  ⟨isPrimePowerNormal_primePowerResidual_of_isClosed hG.out hp.out H.isClosed,
    fun _ hN => IsPrimePowerNormal.primePowerResidual_le hN⟩

/-- `(H_p)_p = H_p`. -/
theorem SubgroupSpace.residual_residual : (H.residual p).residual p = H.residual p :=
  toSubgroup_injective (primePowerResidual_primePowerResidual hG.out hp.out H.isClosed)

/-- `(gHg⁻¹)_p = g H_p g⁻¹`. -/
theorem SubgroupSpace.residual_smul (g : G) : (g • H).residual p = g • H.residual p :=
  toSubgroup_injective (primePowerResidual_map p H.toSubgroup (MulAut.conj g)).symm

end SubgroupSpace

/-! ### Conjugation of Cartan subgroups -/

section Conjugation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation by `g`, as an isomorphism `H ≅ gHg⁻¹` of topological groups. -/
def SubgroupSpace.conjEquiv (g : G) (H : SubgroupSpace G) :
    H.toSubgroup ≃ₜ* (g • H).toSubgroup where
  toFun x := ⟨g * x * g⁻¹, x, x.2, rfl⟩
  invFun y := ⟨g⁻¹ * y * g, mem_smul_iff.1 y.2⟩
  left_inv x := Subtype.ext (by group)
  right_inv y := Subtype.ext (by group)
  map_mul' x y := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Conjugates of Cartan subgroups are Cartan subgroups. -/
theorem isCartanSubgroup_smul_iff (g : G) (H : SubgroupSpace G) :
    BurnsideRing.IsCartanSubgroup (g • H).toSubgroup ↔
      BurnsideRing.IsCartanSubgroup H.toSubgroup := by
  have hW : Finite (NormalizerQuotient (g • H).toSubgroup) ↔
      Finite (NormalizerQuotient H.toSubgroup) := by
    rw [← mk_mem_finiteWeylClasses_iff, SubgroupClassSpace.mk_smul,
      mk_mem_finiteWeylClasses_iff]
  exact and_congr (iff_of_true (g • H).isClosed H.isClosed)
    (and_congr hW (SubgroupSpace.conjEquiv g H).isTopologicallyCyclic_iff.symm)

/-- Homeomorphic spaces have the same number of components. -/
theorem card_connectedComponents_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) := by
  refine Nat.card_congr (Quotient.congr e.toEquiv fun x y => ?_)
  change connectedComponent x = connectedComponent y ↔
    connectedComponent (e x) = connectedComponent (e y)
  rw [← e.image_connectedComponent, ← e.image_connectedComponent,
    e.injective.image_injective.eq_iff]

/-- Conjugates of `p`-regular Cartan subgroups are `p`-regular Cartan subgroups. -/
theorem isPRegularCartan_smul_iff (p : ℕ) (g : G) (H : SubgroupSpace G) :
    BurnsideRing.IsPRegularCartan p (g • H).toSubgroup ↔
      BurnsideRing.IsPRegularCartan p H.toSubgroup := by
  have e := card_connectedComponents_congr (SubgroupSpace.conjEquiv g H).toHomeomorph
  exact and_congr (isCartanSubgroup_smul_iff g H) (by rw [e])

/-- Being a `p`-regular Cartan subgroup depends only on the conjugacy class. -/
theorem isPRegularCartan_congr (p : ℕ) {H K : SubgroupSpace G}
    (h : SubgroupClassSpace.mk H = SubgroupClassSpace.mk K) :
    BurnsideRing.IsPRegularCartan p H.toSubgroup ↔
      BurnsideRing.IsPRegularCartan p K.toSubgroup := by
  obtain ⟨g, rfl⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 h
  exact isPRegularCartan_smul_iff p g K

end Conjugation

/-- **Regular Cartan subgroups**: a Cartan subgroup `S` of a compact Lie group is `p`-regular if and
only if `S_p = S`. -/
theorem isPRegularCartan_iff_residual_eq_self {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] (p : ℕ) [hp : Fact p.Prime]
    {S : SubgroupSpace G} (hS : BurnsideRing.IsCartanSubgroup S.toSubgroup) :
    BurnsideRing.IsPRegularCartan p S.toSubgroup ↔ S.residual p = S := by
  rw [BurnsideRing.IsPRegularCartan, and_iff_right hS, card_connectedComponents_eq_index]
  constructor
  · exact fun h => SubgroupSpace.toSubgroup_injective
      (primePowerResidual_eq_self hG.out hp.out S.isClosed h)
  · exact fun h => not_dvd_index_of_primePowerResidual_eq_self hG.out hp.out S.isClosed hS.2.2
      (congrArg SubgroupSpace.toSubgroup h)

/-! ### Prime ideals of the Burnside ring -/

namespace LieBurnsideRing

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {p : ℕ} [hp : Fact p.Prime]

/-- `q(N, p) = q(H, p)` for normal subgroups `N` of `H` of `p`-power index. -/
theorem primeIdeal_eq_of_isPrimePowerNormal {N H : SubgroupSpace G}
    (h : IsPrimePowerNormal p N.toSubgroup H.toSubgroup) : primeIdeal N p = primeIdeal H p := by
  obtain ⟨k, hk⟩ := h.exists_relIndex_eq
  ext x
  rw [mem_primeIdeal, mem_primeIdeal]
  exact (modEq_of_relIndex_eq_pow x hp.out k h.le h.le_normalizer hk).dvd_iff

/-- `q(H_p, p) = q(H, p)`. -/
theorem primeIdeal_residual (H : SubgroupSpace G) :
    primeIdeal (H.residual p) p = primeIdeal H p :=
  primeIdeal_eq_of_isPrimePowerNormal (H.isLeast_residual p).1

omit [T2Space G] in
/-- Let `K_p = K` and let `NK/K` be finite. There is a closed subgroup `P` with `P_p = K` such that
`NP/P` is finite of order prime to `p`: the preimage of a Sylow group of `NK/K`. -/
theorem exists_residual_eq_not_dvd {K : SubgroupSpace G} (hK : K.residual p = K)
    [Finite (NormalizerQuotient K.toSubgroup)] :
    ∃ P : SubgroupSpace G, P.residual p = K ∧ Finite (NormalizerQuotient P.toSubgroup) ∧
      ¬ p ∣ Nat.card (NormalizerQuotient P.toSubgroup) := by
  obtain ⟨P, hKP, hPN, hk, hPp⟩ := exists_sylow_preimage (K := K.toSubgroup) hp.out Nat.card_pos.ne'
  have hPc : IsClosed (P : Set G) := by
    obtain ⟨k, hk⟩ := hk
    exact isClosed_of_relIndex_ne_zero K.isClosed hKP (hk ▸ pow_ne_zero _ hp.out.ne_zero)
  have hres : primePowerResidual p P = K.toSubgroup :=
    (primePowerResidual_eq_of_isPrimePowerNormal hG.out hp.out hPc ⟨hKP, hPN, hk⟩).symm.trans
      (congrArg SubgroupSpace.toSubgroup hK)
  have hNP : Subgroup.normalizer (P : Set G) ≤ Subgroup.normalizer (K.toSubgroup : Set G) := by
    have h := normalizer_le_normalizer_primePowerResidual p P
    rwa [hres] at h
  have hdvd : P.relIndex (Subgroup.normalizer (P : Set G)) ∣
      P.relIndex (Subgroup.normalizer (K.toSubgroup : Set G)) :=
    ⟨_, (Subgroup.relIndex_mul_relIndex _ _ _ Subgroup.le_normalizer hNP).symm⟩
  have hWP : ¬ p ∣ P.relIndex (Subgroup.normalizer (P : Set G)) := fun h => hPp (h.trans hdvd)
  exact ⟨.mk P hPc, SubgroupSpace.toSubgroup_injective hres,
    Nat.finite_of_card_ne_zero fun h0 => hWP (by
      rw [show P.relIndex (Subgroup.normalizer (P : Set G)) = 0 from h0]
      exact dvd_zero p), hWP⟩

/-- **Uniqueness of the residual subgroup**: let `K_p = K` and `L_p = L`, and let `NK/K` and `NL/L`
be finite. If `q(K, p) = q(L, p)`, then `K` and `L` are conjugate. For subgroups `K = H_p` this
contains the uniqueness in tom Dieck, *Transformation Groups*, Proposition IV.(4.7) (p. 253). -/
theorem mk_eq_mk_of_residual_eq_self {K L : SubgroupSpace G} (hK : K.residual p = K)
    (hL : L.residual p = L) [Finite (NormalizerQuotient K.toSubgroup)]
    [Finite (NormalizerQuotient L.toSubgroup)] (h : primeIdeal K p = primeIdeal L p) :
    SubgroupClassSpace.mk K = SubgroupClassSpace.mk L := by
  obtain ⟨P, rfl, _, hP⟩ := exists_residual_eq_not_dvd hK
  obtain ⟨Q, rfl, _, hQ⟩ := exists_residual_eq_not_dvd hL
  rw [primeIdeal_residual, primeIdeal_residual] at h
  obtain ⟨g, rfl⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 (mk_eq_mk_of_primeIdeal_eq h
    (by rwa [mark_orbit_self, Int.natCast_dvd_natCast])
    (by rwa [mark_orbit_self, Int.natCast_dvd_natCast]))
  rw [SubgroupSpace.residual_smul, SubgroupClassSpace.mk_smul]

/-- **The Weyl group of the residual subgroup** `H_p` is finite if the Weyl group of `H` is finite
and its order is prime to `p`. -/
theorem finite_normalizerQuotient_residual (H : SubgroupSpace G)
    [Finite (NormalizerQuotient H.toSubgroup)]
    (hH : ¬ p ∣ Nat.card (NormalizerQuotient H.toSubgroup)) :
    Finite (NormalizerQuotient (H.residual p).toSubgroup) := by
  obtain ⟨P, hP, hfin⟩ := exists_isTorusExtension_finite hG.out (H.residual p)
  have hPp : primePowerResidual p P.toSubgroup = P.toSubgroup :=
    hP.primePowerResidual_eq_self hG.out hp.out P.isClosed
      (congrArg SubgroupSpace.toSubgroup (H.residual_residual p))
  have hq : primeIdeal P p = primeIdeal H p :=
    (primeIdeal_eq_of_torus hP p).symm.trans (primeIdeal_residual H)
  have hne : mark P (orbit H) ≠ 0 := fun h0 => hH (by
    rw [← Int.natCast_dvd_natCast, ← mark_orbit_self, ← mem_primeIdeal, ← hq, mem_primeIdeal, h0]
    exact dvd_zero _)
  obtain ⟨g, hg⟩ := SubgroupClassSpace.toOrbitType_mk_le_mk_iff.1 (le_of_mark_orbit_ne_zero hne)
  -- `gPg⁻¹` is contained in `H`, hence in `H_p`
  have hgP : primePowerResidual p (g • P).toSubgroup = (g • P).toSubgroup := by
    have h := congrArg (Subgroup.map (MulAut.conj g).toMonoidHom) hPp
    rwa [primePowerResidual_map] at h
  have hle : g • P ≤ H.residual p :=
    (H.isLeast_residual p).1.le_of_primePowerResidual_eq_self hp.out hg hgP
  have h := SubgroupClassSpace.eq_of_le_of_mk_le (H := H.residual p) (K := P) hP.1
    (SubgroupClassSpace.toOrbitType_mk_le_mk_iff.2 ⟨g, hle⟩)
  rwa [h]

/-- **Representatives with Weyl groups of order prime to `p`**: every ideal `q(K, p)` is the ideal
`q(H, p)` of a closed subgroup `H` such that `NH/H` is finite of order prime to `p`. -/
theorem exists_primeIdeal_eq_not_dvd (K : SubgroupSpace G) :
    ∃ H : SubgroupSpace G, primeIdeal H p = primeIdeal K p ∧
      Finite (NormalizerQuotient H.toSubgroup) ∧
        ¬ p ∣ Nat.card (NormalizerQuotient H.toSubgroup) := by
  obtain ⟨P, hP, hfin⟩ := exists_isTorusExtension_finite hG.out (K.residual p)
  have hPp : P.residual p = P := SubgroupSpace.toSubgroup_injective
    (hP.primePowerResidual_eq_self hG.out hp.out P.isClosed
      (congrArg SubgroupSpace.toSubgroup (K.residual_residual p)))
  obtain ⟨H, hH, hW, hWp⟩ := exists_residual_eq_not_dvd hPp
  refine ⟨H, ?_, hW, hWp⟩
  rw [← primeIdeal_residual H, hH, ← primeIdeal_eq_of_torus hP p, primeIdeal_residual]

/-- **Regular Cartan subgroups suffice**: for a Cartan subgroup `S` there is a `p`-regular Cartan
subgroup `K` with `q(K, p) = q(S, p)`, namely an extension of `S_p` by a torus. -/
theorem exists_isPRegularCartan_primeIdeal_eq {S : SubgroupSpace G}
    (hS : BurnsideRing.IsCartanSubgroup S.toSubgroup) :
    ∃ K : SubgroupSpace G, BurnsideRing.IsPRegularCartan p K.toSubgroup ∧
      primeIdeal K p = primeIdeal S p := by
  obtain ⟨g, hg⟩ := (isTopologicallyCyclic_subgroup_iff S.isClosed).1 hS.2.2
  have hSp : IsPrimePowerNormal p (S.residual p).toSubgroup (closedZpowers g) :=
    hg.symm ▸ (S.isLeast_residual p).1
  obtain ⟨h, hh⟩ := exists_closedZpowers_eq_of_relIndex_ne_zero (S.residual p).isClosed hSp.le
    (hSp.relIndex_ne_zero hp.out)
  obtain ⟨K, hK, hfin⟩ := exists_isTorusExtension_finite hG.out (S.residual p)
  have hK' : IsTorusExtension (closedZpowers h) K.toSubgroup :=
    (show closedZpowers h = (S.residual p).toSubgroup from hh) ▸ hK
  have hKc : BurnsideRing.IsCartanSubgroup K.toSubgroup :=
    ⟨K.isClosed, hfin, (isTopologicallyCyclic_subgroup_iff K.isClosed).2
      (IsTorusExtension.exists_closedZpowers_eq hG.out K.isClosed hK')⟩
  refine ⟨K, (isPRegularCartan_iff_residual_eq_self p hKc).2 (SubgroupSpace.toSubgroup_injective
    (hK.primePowerResidual_eq_self hG.out hp.out K.isClosed
      (congrArg SubgroupSpace.toSubgroup (S.residual_residual p)))), ?_⟩
  exact (primeIdeal_eq_of_torus hK p).symm.trans (primeIdeal_residual S)

/-- The `p`-regular Cartan subgroups are determined up to conjugation by their prime ideals. -/
theorem mk_eq_mk_of_isPRegularCartan {S T : SubgroupSpace G}
    (hS : BurnsideRing.IsPRegularCartan p S.toSubgroup)
    (hT : BurnsideRing.IsPRegularCartan p T.toSubgroup) (h : primeIdeal S p = primeIdeal T p) :
    SubgroupClassSpace.mk S = SubgroupClassSpace.mk T := by
  have : Finite (NormalizerQuotient S.toSubgroup) := hS.1.2.1
  have : Finite (NormalizerQuotient T.toSubgroup) := hT.1.2.1
  exact mk_eq_mk_of_residual_eq_self ((isPRegularCartan_iff_residual_eq_self p hS.1).1 hS)
    ((isPRegularCartan_iff_residual_eq_self p hT.1).1 hT) h

end LieBurnsideRing

end TopComb
