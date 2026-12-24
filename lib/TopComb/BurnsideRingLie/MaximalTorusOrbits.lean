module

public import TopComb.BurnsideRingLie.SylowExtensions
public import TopComb.TransformationGroups.NonprincipalConnected

/-!
# Maximal tori and the Euler characteristic of homogeneous spaces

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercises 4 and 5 of IV.(4.15) (p. 256).
Let `G` be a compact Lie group with a maximal torus `T`, `N = N(T)`.

* `eulerChar_quotient_eq_relIndex`: `χ(G/H) = χ((G/H)^T) = [N : N ∩ H]` for a closed subgroup
  `H ⊇ T`; in particular `χ(G/T) = |N/T|` (`cechEulerChar_quotient_maximalTorus`) and `χ(G/N) = 1`
  (`eulerChar_quotient_normalizer_maximalTorus`);
* `surjective_normalizer_components`: `N → G/G₀` is surjective;
  `card_normalizerQuotient_eq_mul`: `|N/T| = |G/G₀| |W|` with the Weyl group `W` of `G₀`;
* `LieBurnsideRing.orbit_maximalTorus_mul_self`: `[G/T]² = |N/T| [G/T]` in `A(G)`;
* `not_dvd_fixedEulerChar_quotient`: `χ((G/P)^Q) ≢ 0 mod p` for the preimage `P` of a `p`-Sylow
  group of `N/T` and an extension `Q` of a torus by a finite `p`-group;
  `exists_map_conj_le_of_isTorusByPGroup`: so `Q` is conjugate to a subgroup of `P`;
* `eulerChar_quotient_ne_zero_iff`: `χ(G/H) ≠ 0` if and only if `H` contains a maximal
  torus of `G`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti.Lie

namespace TopComb

open Cech

/-- **Quotients of tori are tori**: `T/K` is a torus for a closed subgroup `K` of a torus `T`. -/
theorem IsTorusExtension.of_isTorus {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {K T : Subgroup G}
    (hK : IsClosed (K : Set G)) (hKT : K ≤ T) (hT : IsTorus T) : IsTorusExtension K T := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hc := hT.isMulCommutative
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.1 hT.isConnected
  have hcomm : ∀ x y : T, x * y = y * x := fun x y => hc.is_comm.comm x y
  let N := K.subgroupOf T
  have hNc : IsClosed (N : Set T) := hK.preimage continuous_subtype_val
  have hN : N.Normal := ⟨fun n hn g => by rwa [hcomm g n, mul_inv_cancel_right]⟩
  have hQ : TopologicalGroup.IsFiniteDimRealLieGroup (T ⧸ N) :=
    isFiniteDimRealLieGroup_quotient (G := T) (N := N)
      (isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hT.isClosed) hNc
  have : IsMulCommutative (T ⧸ N) := ⟨⟨fun x y => by
    induction x using QuotientGroup.induction_on with | H x => ?_
    induction y using QuotientGroup.induction_on with | H y => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hcomm]⟩⟩
  have : ConnectedSpace (T ⧸ N) :=
    (QuotientGroup.mk_surjective (s := N)).connectedSpace QuotientGroup.continuous_mk
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hQ
  refine ⟨hKT, d, e.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' N),
    e.continuous.comp QuotientGroup.continuous_mk,
    e.surjective.comp (QuotientGroup.mk'_surjective N), ?_⟩
  ext t
  exact (e.map_eq_one_iff (x := (t : T ⧸ N))).trans (QuotientGroup.eq_one_iff t)

section Orbits

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- `(G/H)^T = N(T)/(N(T) ∩ H)` for a closed subgroup `H` which contains the maximal torus `T`. -/
theorem card_fixedSubMulAction_maximalTorus (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {T H : Subgroup G} (hT : IsMaximalTorus T) (hH : IsClosed (H : Set G)) (hTH : T ≤ H) :
    Nat.card (fixedSubMulAction T (G ⧸ H)) = H.relIndex (Subgroup.normalizer (T : Set G)) := by
  set N := Subgroup.normalizer (T : Set G) with hN
  have hfix : ∀ n : N, ((n : G) : G ⧸ H) ∈ fixedSubMulAction T (G ⧸ H) := fun n =>
    (mem_fixedSubMulAction_mk_iff _).2 fun t ht => hTH (by
      have := (Subgroup.mem_normalizer_iff.1 (N.inv_mem n.2) t).1 ht
      rwa [inv_inv] at this)
  let f : N ⧸ H.subgroupOf N → fixedSubMulAction T (G ⧸ H) :=
    Quotient.lift (fun n : N => ⟨((n : G) : G ⧸ H), hfix n⟩) fun a b hab => Subtype.ext
      (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)))
  symm
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro a b
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    intro hab
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (QuotientGroup.eq.1
      (congrArg Subtype.val hab)))
  · rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with | H g => ?_
    have hTH' := (isMaximalTorusOf_of_isMaximalTorus hG hH hT hTH).1
    obtain ⟨n, hn, hng⟩ := hTH'.exists_normalizer_smul hG hH hq
    exact ⟨((⟨n, hn⟩ : N) : N ⧸ H.subgroupOf N), Subtype.ext hng⟩

/-- `N(T)/T` is finite for a maximal torus `T`. -/
theorem relIndex_normalizer_maximalTorus_ne_zero (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {T : Subgroup G} (hT : IsMaximalTorus T) :
    T.relIndex (Subgroup.normalizer (T : Set G)) ≠ 0 := by
  have h := (isMaximalTorusOf_top_iff.2 hT).relIndex_inf_normalizer_ne_zero hG isClosed_univ
  rwa [top_inf_eq] at h

/-- `[N(T) : N(T) ∩ H]` is finite for `T ≤ H`. -/
theorem relIndex_normalizer_ne_zero_of_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {T H : Subgroup G} (hT : IsMaximalTorus T) (hTH : T ≤ H) :
    H.relIndex (Subgroup.normalizer (T : Set G)) ≠ 0 := fun h =>
  relIndex_normalizer_maximalTorus_ne_zero hG hT
    (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.relIndex_dvd_of_le_left _ hTH))

/-- **The normalizer of a maximal torus meets every component** (tom Dieck, *Transformation Groups*,
Exercise 4 of IV.(4.15) (p. 256)): the homomorphism `NT → G → G/G₀` is surjective. -/
theorem surjective_normalizer_components [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T : Subgroup G} (hT : IsMaximalTorus T) :
    Function.Surjective fun n : Subgroup.normalizer (T : Set G) =>
      ((n : G) : G ⧸ Subgroup.connectedComponentOfOne G) := by
  intro q
  induction q using QuotientGroup.induction_on with | H g => ?_
  obtain ⟨c, hc, h⟩ := exists_mem_connectedComponent_map_conj_eq hG hT g
  have hn : c⁻¹ * g ∈ Subgroup.normalizer (T : Set G) := by
    refine mem_normalizer_of_map_conj_eq ?_
    rw [← map_conj_map_conj, ← h, map_conj_map_conj, inv_mul_cancel, map_conj_one]
  refine ⟨⟨c⁻¹ * g, hn⟩, QuotientGroup.eq.2 ?_⟩
  have hc' : c ∈ Subgroup.connectedComponentOfOne G := hc
  have := (inferInstance : (Subgroup.connectedComponentOfOne G).Normal).conj_mem c hc' g⁻¹
  simpa [mul_assoc] using this

/-- **`|NT/T| = |G/G₀| |W|`** (tom Dieck, *Transformation Groups*, Exercise 4 of IV.(4.15)
(p. 256)), with the Weyl group `W = N_{G₀}(T)/T` of the identity component `G₀`. -/
theorem card_normalizerQuotient_eq_mul [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T : Subgroup G} (hT : IsMaximalTorus T) :
    Nat.card (NormalizerQuotient T) = Nat.card (G ⧸ Subgroup.connectedComponentOfOne G) *
      Nat.card (NormalizerQuotient (T.subgroupOf (Subgroup.connectedComponentOfOne G))) := by
  set N := Subgroup.normalizer (T : Set G) with hN
  set G₀ := Subgroup.connectedComponentOfOne G with hG₀
  have hTG₀ : T ≤ G₀ := fun t ht =>
    hT.isTorus.isConnected.isPreconnected.subset_connectedComponent T.one_mem ht
  have h1 : Nat.card (NormalizerQuotient (T.subgroupOf G₀)) = T.relIndex (N ⊓ G₀) := by
    change (T.subgroupOf G₀).relIndex (Subgroup.normalizer ((T.subgroupOf G₀ : Subgroup G₀) :
      Set G₀)) = _
    rw [← Subgroup.subgroupOf_normalizer_eq hTG₀, ← Subgroup.inf_subgroupOf_right N G₀,
      Subgroup.relIndex_subgroupOf inf_le_right]
  have h2 : Nat.card (G ⧸ G₀) = (N ⊓ G₀).relIndex N := by
    rw [Subgroup.inf_relIndex_left]
    change _ = Nat.card (N ⧸ G₀.subgroupOf N)
    have hs := surjective_normalizer_components hG hT
    let f : N →* G ⧸ G₀ := (QuotientGroup.mk' G₀).comp N.subtype
    have hf : f.ker = G₀.subgroupOf N := by
      ext n
      exact QuotientGroup.eq_one_iff (n : G)
    rw [← hf]
    exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hs).toEquiv).symm
  rw [h1, h2, mul_comm]
  exact (Subgroup.relIndex_mul_relIndex _ _ _ (le_inf Subgroup.le_normalizer hTG₀)
    inf_le_left).symm

end Orbits

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

omit [IsTopologicalGroup G] in
/-- `χ(X^T) = χ(X)` for a torus `T` and a compact `G`-ENR `X`. -/
theorem IsGENR.fixedEulerChar_eq_eulerChar_of_isTorus
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type} [TopologicalSpace X]
    [CompactSpace X] [MulAction G X] (h : IsGENR G X) {T : Subgroup G}
    (hT : IsTorus T) : fixedEulerChar T X = eulerChar X ∅ := by
  have h1 := h.fixedEulerChar_eq_of_torus hG hT.isClosed
    (IsTorusExtension.of_isTorus hG isTorus_bot.isClosed bot_le hT)
  rw [← h1]
  refine eulerChar_eq_of_homeomorph (B := ∅)
    { toFun := Subtype.val
      invFun := fun x => ⟨x, fun g hg => by rw [Subgroup.mem_bot.1 hg, one_smul]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ } preimage_empty

omit [IsTopologicalGroup G] in
/-- **`χ(G/H) = χ((G/H)^T)`** (tom Dieck, *Transformation Groups*, Exercise 4 of IV.(4.15)
(p. 256)) for a torus `T` and a closed subgroup `H`. -/
theorem fixedEulerChar_quotient_eq_eulerChar (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {T H : Subgroup G} (hT : IsTorus T) (hH : IsClosed (H : Set G)) :
    fixedEulerChar T (G ⧸ H) = eulerChar (G ⧸ H) ∅ := by
  have h : IsGENR G (G ⧸ H) := (CompactGENR.orbit hG H hH).isGENR
  exact h.fixedEulerChar_eq_eulerChar_of_isTorus hG hT

/-- **The Euler characteristic of `G/H` for `H` of maximal rank**: `χ(G/H) = [N(T) : N(T) ∩ H]` for
a closed subgroup `H` which contains the maximal torus `T`. -/
theorem eulerChar_quotient_eq_relIndex (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {T H : Subgroup G} (hT : IsMaximalTorus T) (hH : IsClosed (H : Set G)) (hTH : T ≤ H) :
    eulerChar (G ⧸ H) ∅ = H.relIndex (Subgroup.normalizer (T : Set G)) := by
  have hc := card_fixedSubMulAction_maximalTorus hG hT hH hTH
  have : Finite (fixedSubMulAction T (G ⧸ H)) := Nat.finite_of_card_ne_zero (by
    rw [hc]
    exact relIndex_normalizer_ne_zero_of_le hG hT hTH)
  have : IsClosed (H : Set G) := hH
  rw [← fixedEulerChar_quotient_eq_eulerChar hG hT.isTorus hH, fixedEulerChar_eq_card, hc]

/-- **`χ(G/T) = |NT/T|`** (Hopf and Samelson; tom Dieck, *Transformation Groups*, Exercise 4 of
IV.(4.15) (p. 256)) for a maximal torus `T`. -/
theorem cechEulerChar_quotient_maximalTorus (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {T : Subgroup G} (hT : IsMaximalTorus T) :
    eulerChar (G ⧸ T) ∅ = Nat.card (NormalizerQuotient T) :=
  eulerChar_quotient_eq_relIndex hG hT hT.isTorus.isClosed le_rfl

/-- **`χ(G/NT) = 1`** (tom Dieck, *Transformation Groups*, Exercise 4 of IV.(4.15) (p. 256)) for a
maximal torus `T`. -/
theorem eulerChar_quotient_normalizer_maximalTorus
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T : Subgroup G} (hT : IsMaximalTorus T) :
    eulerChar (G ⧸ Subgroup.normalizer (T : Set G)) ∅ = 1 := by
  rw [eulerChar_quotient_eq_relIndex hG hT (Subgroup.isClosed_normalizer hT.isTorus.isClosed)
    Subgroup.le_normalizer, Subgroup.relIndex_self, Nat.cast_one]

/-- **`χ(G/H) ≠ 0` if and only if `H` has maximal rank** (tom Dieck, *Transformation Groups*,
Exercise 5 of IV.(4.15) (p. 256)), i.e. if and only if `H` contains a maximal torus of `G`. -/
theorem eulerChar_quotient_ne_zero_iff (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    eulerChar (G ⧸ H) ∅ ≠ 0 ↔ ∃ T : Subgroup G, IsMaximalTorus T ∧ T ≤ H := by
  constructor
  · intro h
    obtain ⟨T, hT, -⟩ := exists_isMaximalTorusOf_le_of_isTorus hG isClosed_univ
      (K := ⊤) isTorus_bot bot_le
    rw [isMaximalTorusOf_top_iff] at hT
    rw [← fixedEulerChar_quotient_eq_eulerChar hG hT.isTorus hH] at h
    have hne : Nonempty (fixedSubMulAction T (G ⧸ H)) := by
      by_contra he
      have := not_nonempty_iff.1 he
      exact h (by rw [fixedEulerChar, eulerChar_of_isEmpty])
    obtain ⟨q, hq⟩ := hne
    induction q using QuotientGroup.induction_on with | H g => ?_
    refine ⟨T.map (MulAut.conj g⁻¹).toMonoidHom, hT.map_conj g⁻¹, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have := (mem_fixedSubMulAction_mk_iff g).1 hq t ht
    simpa using this
  · rintro ⟨T, hT, hTH⟩
    rw [eulerChar_quotient_eq_relIndex hG hT hH hTH]
    exact_mod_cast relIndex_normalizer_ne_zero_of_le hG hT hTH

/-- **Sylow subgroups of `NT/T`** (tom Dieck, *Transformation Groups*, Exercise 4 of IV.(4.15)
(p. 256)): if `T ≤ P ≤ NT` and the index of `P/T` in `NT/T` is prime to `p`, then
`χ(G/P) ≢ 0 mod p`. -/
theorem not_dvd_eulerChar_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {T P : Subgroup G} (hT : IsMaximalTorus T) (hP : IsClosed (P : Set G)) (hTP : T ≤ P) {p : ℕ}
    (hp : ¬ p ∣ P.relIndex (Subgroup.normalizer (T : Set G))) :
    ¬ (p : ℤ) ∣ eulerChar (G ⧸ P) ∅ := by
  rw [eulerChar_quotient_eq_relIndex hG hT hP hTP]
  exact_mod_cast hp

/-- **Fixed points of extensions of tori by `p`-groups** (tom Dieck, *Transformation Groups*,
Exercise 4 of IV.(4.15) (p. 256)): let `T ≤ P ≤ NT` such that the index of `P/T` in `NT/T` is prime
to `p`, and let `Q` be an extension of a torus by a finite `p`-group. Then
`χ((G/P)^Q) ≢ 0 mod p`. -/
theorem not_dvd_fixedEulerChar_quotient [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
    {T P : Subgroup G} (hT : IsMaximalTorus T) (hP : IsClosed (P : Set G)) (hTP : T ≤ P) {p : ℕ}
    (hp : p.Prime) (hPp : ¬ p ∣ P.relIndex (Subgroup.normalizer (T : Set G))) {Q S : Subgroup G}
    (hQ : IsTorusByPGroup p Q S) : ¬ (p : ℤ) ∣ fixedEulerChar Q (G ⧸ P) := by
  obtain ⟨hS, hSQ, hQN, k, hk⟩ := hQ
  have hQc : IsClosed (Q : Set G) :=
    isClosed_of_relIndex_ne_zero hS.isClosed hSQ (hk ▸ pow_ne_zero _ hp.ne_zero)
  have h := LieBurnsideRing.modEq_of_relIndex_eq_pow (LieBurnsideRing.orbit (.mk P hP)) hp k
    (L := .mk S hS.isClosed) (K := .mk Q hQc) hSQ hQN hk
  have hPne := not_dvd_eulerChar_quotient hG.out hT hP hTP hPp
  rw [← fixedEulerChar_quotient_eq_eulerChar hG.out hS hP] at hPne
  exact fun hd => hPne ((Int.ModEq.dvd_iff h).2 hd)

/-- **Extensions of tori by `p`-groups are conjugate into `N_pT`** (tom Dieck, *Transformation
Groups*, Exercise 4 of IV.(4.15) (p. 256)): let `T ≤ P ≤ NT` such that the index of `P/T` in `NT/T`
is prime to `p`. Every extension `Q` of a torus by a finite `p`-group is conjugate to a subgroup
of `P`. -/
theorem exists_map_conj_le_of_isTorusByPGroup
    [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
    {T P : Subgroup G} (hT : IsMaximalTorus T) (hP : IsClosed (P : Set G)) (hTP : T ≤ P) {p : ℕ}
    (hp : p.Prime) (hPp : ¬ p ∣ P.relIndex (Subgroup.normalizer (T : Set G))) {Q S : Subgroup G}
    (hQ : IsTorusByPGroup p Q S) : ∃ g : G, Q.map (MulAut.conj g).toMonoidHom ≤ P := by
  have h := not_dvd_fixedEulerChar_quotient hT hP hTP hp hPp hQ
  have hne : Nonempty (fixedSubMulAction Q (G ⧸ P)) := by
    by_contra he
    have := not_nonempty_iff.1 he
    exact h (by rw [fixedEulerChar, eulerChar_of_isEmpty]; exact dvd_zero _)
  obtain ⟨q, hq⟩ := hne
  induction q using QuotientGroup.induction_on with | H g => ?_
  refine ⟨g⁻¹, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  simpa using (mem_fixedSubMulAction_mk_iff g).1 hq t ht

attribute [local instance] finiteFixedOrbits_of_fact

/-- **`[G/T]² = |NT/T| [G/T]` in `A(G)`** (tom Dieck, *Transformation Groups*, Exercise 4 of
IV.(4.15) (p. 256)) for a maximal torus `T`. -/
theorem LieBurnsideRing.orbit_maximalTorus_mul_self
    [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {T : SubgroupSpace G}
    (hT : IsMaximalTorus T.toSubgroup) :
    orbit T * orbit T = (Nat.card (NormalizerQuotient T.toSubgroup) : ℤ) • orbit T := by
  refine ext_mark fun K => ?_
  rw [map_mul, map_zsmul, smul_eq_mul]
  by_cases h : Nonempty (fixedSubMulAction K.toSubgroup (G ⧸ T.toSubgroup))
  · congr 1
    obtain ⟨q, hq⟩ := h
    induction q using QuotientGroup.induction_on with | H g => ?_
    have hle : K.toSubgroup ≤ (g • T).toSubgroup := by
      rw [SubgroupSpace.toSubgroup_smul]
      intro k hk
      exact ⟨g⁻¹ * k * g, (mem_fixedSubMulAction_mk_iff g).1 hq k hk, by simp [mul_assoc]⟩
    have hgT : IsTorus (g • T).toSubgroup := by
      rw [SubgroupSpace.toSubgroup_smul]
      exact (hT.map_conj g).isTorus
    rw [apply_eq_of_torus (orbit T) (K := g • T)
      (.of_isTorus hG.out K.isClosed_toSubgroup hle hgT), mark_orbit,
      fixedEulerChar_quotient_eq_eulerChar hG.out hgT T.isClosed_toSubgroup]
    exact cechEulerChar_quotient_maximalTorus hG.out hT
  · have := not_nonempty_iff.1 h
    rw [mark_orbit, fixedEulerChar, eulerChar_of_isEmpty, mul_zero, mul_zero]

end TopComb
