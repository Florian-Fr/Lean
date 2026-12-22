module

public import TopComb.BurnsideRing.BlockIdempotents

/-!
# Stable elements of the local Burnside rings of the p-group quotients

T. tom Dieck, *Transformation Groups* (1987), IV (10.15), p. 290, for finite groups.
Here `H_p = O^p(H)`. The stability condition on `A(H/H_p)_(p)` is expressed in marks:
the marks agree on subgroups whose inverse images in `H` are conjugate in `G`.
`mem_stableSubring_iff` identifies this condition with compatibility under restriction
along every inclusion `K → H` and its conjugates in `G` with image in `H`.

Restriction to `H` followed by `H_p`-fixed points sends `A(G)_(p)` to this subring.
To lift a stable element, clear its denominator, lift to `A(H)`, induce from `H` to `G`,
and multiply by the inverse of `[G/H]` on the block, extended by zero off the block.
This proves surjectivity without any hypothesis on the fusion in `G`.
-/

@[expose] public section

noncomputable section

open MulAction
open scoped Pointwise

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- The quotient `H/H_p`. -/
abbrev ResidualQuotient (H : Subgroup G) (p : ℕ) :=
  H ⧸ (pResidual p H).subgroupOf H

/-- The subgroup of `G` obtained from a subgroup of `H/H_p` by inverse image in `H`. -/
def residualLift (H : Subgroup G) (p : ℕ) (L : Subgroup (ResidualQuotient H p)) : Subgroup G :=
  (L.comap (QuotientGroup.mk' ((pResidual p H).subgroupOf H))).map H.subtype

variable {H : Subgroup G} (hH : ¬ p ∣ Nat.card H.WeylGroup)

include hH in
lemma map_mem_block_iff (K : Subgroup H) :
    primeIdeal (K.map H.subtype) p = primeIdeal H p ↔ (pResidual p H).subgroupOf H ≤ K := by
  have h := Set.ext_iff.mp (restrict_offBlock_eq hH) K
  have hle : K.map H.subtype ∈ subconjFamily H :=
    mk_le_mk_of_le (Subgroup.map_subtype_le K)
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, hle, true_and, primeFamily] at h
  exact not_iff_not.mp h

include hH in
lemma primeIdeal_residualLift (L : Subgroup (ResidualQuotient H p)) :
    primeIdeal (residualLift H p L) p = primeIdeal H p := by
  apply (map_mem_block_iff hH _).mpr
  exact (QuotientGroup.ker_mk' _).ge.trans (Subgroup.ker_le_comap _ _)

include hH in
lemma exists_residualLift_of_mem_block {K : Subgroup G} (hK : primeIdeal K p = primeIdeal H p) :
    ∃ L : Subgroup (ResidualQuotient H p), Subgroup.IsConjugate K (residualLift H p L) := by
  obtain ⟨g, hg⟩ := OrbitType.mk_le_mk_iff.mp ((primeIdeal_eq_iff hH K).mp hK.symm).2
  let J := (MulAut.conj g • K : Subgroup G).subgroupOf H
  have hJ : J.map H.subtype = MulAut.conj g • K := by
    rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left hg]
  have hc : Subgroup.IsConjugate K (J.map H.subtype) :=
    Subgroup.isConjugate_iff.mpr ⟨g, hJ.symm⟩
  have hn := (map_mem_block_iff hH J).mp ((primeIdeal_eq_of_isConjugate hc p).symm.trans hK)
  refine ⟨J.map (QuotientGroup.mk' ((pResidual p H).subgroupOf H)), ?_⟩
  rwa [residualLift, Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left hn]

/-- Stable elements in `A(H/H_p)_(p)`: equality of marks for inverse images conjugate
in the ambient group. -/
def stableSubring (H : Subgroup G) (p : ℕ) [Fact p.Prime] :
    Subring (PLocal (ResidualQuotient H p) p) where
  carrier := {y | ∀ K L : Subgroup (ResidualQuotient H p),
    Subgroup.IsConjugate (residualLift H p K) (residualLift H p L) →
      pMark p K y = pMark p L y}
  one_mem' _ _ _ := by rw [map_one, map_one]
  zero_mem' _ _ _ := by rw [map_zero, map_zero]
  add_mem' hx hy K L h := by rw [map_add, map_add, hx K L h, hy K L h]
  neg_mem' hx K L h := by rw [map_neg, map_neg, hx K L h]
  mul_mem' hx hy K L h := by rw [map_mul, map_mul, hx K L h, hy K L h]

/-- Restriction to `H` followed by `H_p`-fixed points, localized at `(p)`. -/
def residualFixed (H : Subgroup G) (p : ℕ) [Fact p.Prime] :
    PLocal G p →+* PLocal (ResidualQuotient H p) p :=
  IsLocalization.map (M := pSubmonoid G p) (T := pSubmonoid (ResidualQuotient H p) p) _
    ((normalFixedHom ((pResidual p H).subgroupOf H)).comp (res H.subtype)) (by
      rintro _ ⟨n, hn, rfl⟩
      exact ⟨n, hn, (map_intCast _ n).symm⟩)

lemma pMark_residualFixed (L : Subgroup (ResidualQuotient H p)) (x : PLocal G p) :
    pMark p L (residualFixed H p x) = pMark p (residualLift H p L) x := by
  suffices (pMark p L).comp (residualFixed H p) = pMark p (residualLift H p L) from
    DFunLike.congr_fun this x
  apply IsLocalization.ringHom_ext (pSubmonoid G p)
  ext a
  simp only [RingHom.comp_apply, residualFixed, IsLocalization.map_eq, pMark_algebraMap,
    mark_normalFixedHom, mark_res, residualLift]

/-- The map of IV (10.15) at `H`, with codomain restricted to stable elements. -/
def stableComponent (H : Subgroup G) (p : ℕ) [Fact p.Prime] :
    PLocal G p →+* stableSubring H p :=
  (residualFixed H p).codRestrict (stableSubring H p) fun x K L h => by
    rw [pMark_residualFixed, pMark_residualFixed, pMark_of_isConjugate h]

/-- Evaluate a stable component at any subgroup. -/
lemma pMark_stableComponent (L : Subgroup (ResidualQuotient H p)) (x : PLocal G p) :
    pMark p L (stableComponent H p x) = pMark p (residualLift H p L) x :=
  pMark_residualFixed L x

/-- After clearing an integer denominator, a stable element lifts to `A(H)`.
The formula holds simultaneously at every subgroup of the quotient. -/
lemma exists_lift_stable (y : stableSubring H p) :
    ∃ b : BurnsideRing H, ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧
      ∀ L : Subgroup (ResidualQuotient H p),
        pMark p L y * n =
          (mark (L.comap (QuotientGroup.mk' ((pResidual p H).subgroupOf H))) b : ℚ) := by
  obtain ⟨⟨a, ⟨_, n, hn, rfl⟩⟩, ha⟩ :=
    IsLocalization.surj (pSubmonoid (ResidualQuotient H p) p) (y : PLocal (ResidualQuotient H p) p)
  obtain ⟨b, rfl⟩ := normalFixedHom_surjective ((pResidual p H).subgroupOf H) a
  refine ⟨b, n, hn, fun L => ?_⟩
  have he := congrArg (pMark p L) ha
  simp only [map_mul, pMark_algebraMap, map_intCast, mark_normalFixedHom] at he
  exact he

include hH in
/-- The mark at a subgroup in the block of an induced lift of a stable element.
Every fixed coset contributes the same summand by stability. -/
lemma mark_ind_of_stable (y : stableSubring H p) {b : BurnsideRing H} {n : ℤ}
    (h : ∀ L : Subgroup (ResidualQuotient H p), pMark p L y * n =
      (mark (L.comap (QuotientGroup.mk' ((pResidual p H).subgroupOf H))) b : ℚ))
    (L : Subgroup (ResidualQuotient H p)) :
    (mark (residualLift H p L) (ind H b) : ℚ) =
      mark (residualLift H p L) (orbitClass (OrbitType.mk H)) * (pMark p L y * n) := by
  let K := residualLift H p L
  let _ := Fintype.ofFinite (fixedPointsSet K (G ⧸ H))
  rw [mark_ind, mark_orbitClass, markBasis_mk]
  change ((indMark H K b : ℤ) : ℚ) = (↑(Nat.card (fixedPointsSet K (G ⧸ H)) : ℤ) : ℚ) * _
  have hc : ∀ c : fixedPointsSet K (G ⧸ H), (mark (conjInter H K c.1) b : ℚ) = pMark p L y * n :=
    fun c => by
      let J := conjInter H K c.1
      have hJ : Subgroup.IsConjugate K (J.map H.subtype) :=
        Subgroup.isConjugate_iff.mpr ⟨c.1.out⁻¹, (map_conjInter c.2).symm⟩
      have hN := (map_mem_block_iff hH J).mp
        ((primeIdeal_eq_of_isConjugate hJ p).symm.trans (primeIdeal_residualLift hH L))
      let L' := J.map (QuotientGroup.mk' ((pResidual p H).subgroupOf H))
      have he : L'.comap (QuotientGroup.mk' ((pResidual p H).subgroupOf H)) = J := by
        rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left hN]
      have hc' : Subgroup.IsConjugate (residualLift H p L) (residualLift H p L') := by
        rw [residualLift, residualLift, he]
        exact hJ
      rw [y.2 L L' hc', h L', he]
  simp only [indMark, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_sum, hc, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, Int.cast_natCast]


include hH in
/-- Every stable element has a preimage supported on the block of `H` alone. -/
theorem exists_stableComponent_lift (y : stableSubring H p) :
    ∃ x : PLocal G p, stableComponent H p x = y ∧
      ∀ K : Subgroup G, primeIdeal K p ≠ primeIdeal H p → pMark p K x = 0 := by
  obtain ⟨b, n, hn, h⟩ := exists_lift_stable y
  let d : pSubmonoid G p := ⟨n, n, hn, rfl⟩
  let a := IsLocalization.mk' (PLocal G p) (ind H b) d
  refine ⟨blockWeight hH * a, Subtype.ext (ext_pMark fun L => ?_), fun K hK => ?_⟩
  · let K := residualLift H p L
    have hw : pMark p K (blockWeight hH) * (mark K (orbitClass (OrbitType.mk H)) : ℚ) = 1 :=
      ((exists_blockWeight hH).choose_spec K).1 (primeIdeal_residualLift hH L)
    have ha := congrArg (pMark p K) (IsLocalization.mk'_spec (PLocal G p) (ind H b) d)
    rw [map_mul, pMark_algebraMap, pMark_algebraMap] at ha
    change pMark p K a * (mark K (n : BurnsideRing G) : ℚ) = _ at ha
    rw [map_intCast, Int.cast_id, mark_ind_of_stable hH y h L] at ha
    rw [pMark_stableComponent, map_mul]
    apply mul_right_cancel₀ (show (n : ℚ) ≠ 0 by
      exact_mod_cast (show n ≠ 0 from fun h' => hn (h'.symm ▸ dvd_zero _)))
    rw [mul_assoc, ha, ← mul_assoc, hw, one_mul]
  · have hw : pMark p K (blockWeight hH) = 0 := ((exists_blockWeight hH).choose_spec K).2 hK
    rw [map_mul, hw, zero_mul]

/-- The conjugacy classes `(H) ∈ Φ_p(G)` with `p ∤ |WH|`. -/
abbrev DefiningClass (G : Type*) [Group G] (p : ℕ) :=
  {o : OrbitType G // ¬ p ∣ Nat.card o.out.WeylGroup}

lemma exists_definingClass (K : Subgroup G) :
    ∃ i : DefiningClass G p, primeIdeal K p = primeIdeal i.val.out p := by
  obtain ⟨D, -, hD, he, -⟩ := exists_defining (p := p) K
  have hc := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk D))
  exact ⟨⟨OrbitType.mk D, by rwa [hc.weylCard_eq]⟩,
    he.symm.trans (primeIdeal_eq_of_isConjugate hc p).symm⟩

omit [Fact p.Prime] in
lemma definingClass_eq {i j : DefiningClass G p}
    (h : primeIdeal i.val.out p = primeIdeal j.val.out p) : i = j := by
  have hc := isConjugate_of_primeIdeal_eq (not_dvd_int i.2) (not_dvd_int j.2) h
  apply Subtype.ext
  simpa only [OrbitType.mk_out] using OrbitType.mk_eq_mk_iff.mpr hc

/-- The fixed point map to the product of the subrings of stable elements. -/
def stableProduct (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    PLocal G p →+* ∀ i : DefiningClass G p, ↥(stableSubring i.val.out p) :=
  RingHom.pi fun i => stableComponent i.val.out p

theorem injective_stableProduct : Function.Injective (stableProduct G p) := by
  intro x y h
  refine ext_pMark fun K => ?_
  obtain ⟨i, hi⟩ := exists_definingClass (p := p) K
  obtain ⟨L, hL⟩ := exists_residualLift_of_mem_block i.2 hi
  rw [pMark_of_isConjugate hL, ← pMark_stableComponent, ← pMark_stableComponent,
    show stableComponent i.val.out p x = stableComponent i.val.out p y from congrFun h i]

theorem surjective_stableProduct : Function.Surjective (stableProduct G p) := by
  classical
  have := Fintype.ofFinite (DefiningClass G p)
  intro y
  choose x hx hx0 using fun i : DefiningClass G p => exists_stableComponent_lift i.2 (y i)
  refine ⟨∑ i, x i, funext fun j => ?_⟩
  change stableComponent j.val.out p (∑ i, x i) = y j
  rw [map_sum, Finset.sum_eq_single j, hx]
  · intro i _ hne
    refine Subtype.ext (ext_pMark fun L => ?_)
    rw [pMark_stableComponent]
    change _ = pMark p L 0
    rw [map_zero]
    exact hx0 i _ fun he => hne (definingClass_eq (he.symm.trans (primeIdeal_residualLift j.2 L)))
  · simp

/-- **tom Dieck IV (10.15)**. The fixed point homomorphisms induce a ring isomorphism
`A(G)_(p) ≅ ∏_{(H) ∈ Φ_p(G)} A(H/H_p)_(p)^{inv}`. -/
def stableProductEquiv (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    PLocal G p ≃+* ∀ i : DefiningClass G p, ↥(stableSubring i.val.out p) :=
  RingEquiv.ofBijective (stableProduct G p) ⟨injective_stableProduct, surjective_stableProduct⟩

/-- The individual components of (10.15) are `H_p`-fixed points after restriction. -/
theorem stableProductEquiv_apply (x : PLocal G p) (i : DefiningClass G p) :
    (stableProductEquiv G p x i : PLocal (ResidualQuotient i.val.out p) p) =
      residualFixed i.val.out p x := rfl

/-! ### Characterization by restrictions -/


/-- Restriction along a group homomorphism after localization. -/
def pRes {U V : Type*} [Group U] [Group V] [Finite U] [Finite V]
    (p : ℕ) [Fact p.Prime] (α : U →* V) : PLocal V p →+* PLocal U p :=
  IsLocalization.map (M := pSubmonoid V p) (T := pSubmonoid U p) _ (res α) (by
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨n, hn, (map_intCast _ n).symm⟩)

lemma pMark_pRes {U V : Type*} [Group U] [Group V] [Finite U] [Finite V]
    (α : U →* V) (L : Subgroup U) (x : PLocal V p) :
    pMark p L (pRes p α x) = pMark p (L.map α) x := by
  suffices (pMark p L).comp (pRes p α) = pMark p (L.map α) from DFunLike.congr_fun this x
  apply IsLocalization.ringHom_ext (pSubmonoid V p)
  ext a
  simp only [RingHom.comp_apply, pRes, IsLocalization.map_eq, pMark_algebraMap, mark_res]

/-- Lift a class of `H/H_p` to the `q(H,p)`-summand of the ring of `H` by inflation
followed by the projection cut out by the restriction of `e(H)`. -/
def blockInflation (y : PLocal (ResidualQuotient H p) p) : PLocal H p :=
  pRes p (QuotientGroup.mk' ((pResidual p H).subgroupOf H)) y *
    pRes p H.subtype (blockIdempotent hH)

lemma pMark_blockInflation (L : Subgroup (ResidualQuotient H p))
    (y : PLocal (ResidualQuotient H p) p) :
    pMark p (L.comap (QuotientGroup.mk' ((pResidual p H).subgroupOf H))) (blockInflation hH y) =
      pMark p L y := by
  rw [blockInflation, map_mul, pMark_pRes, pMark_pRes,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _),
    ← residualLift, pMark_blockIdempotent_eq_one hH (primeIdeal_residualLift hH L), mul_one]

lemma pMark_blockInflation_conj (y : stableSubring H p) (U V : Subgroup H)
    (h : Subgroup.IsConjugate (U.map H.subtype) (V.map H.subtype)) :
    pMark p U (blockInflation hH y) = pMark p V (blockInflation hH y) := by
  have he := primeIdeal_eq_of_isConjugate h p
  rw [blockInflation, map_mul, map_mul, pMark_pRes, pMark_pRes, pMark_pRes, pMark_pRes]
  by_cases hu : primeIdeal (U.map H.subtype) p = primeIdeal H p
  · have hv := he.symm.trans hu
    rw [pMark_blockIdempotent_eq_one hH hu, pMark_blockIdempotent_eq_one hH hv]
    congr 1
    apply y.2
    rwa [residualLift, residualLift, Subgroup.comap_map_eq, Subgroup.comap_map_eq,
      QuotientGroup.ker_mk', sup_of_le_left ((map_mem_block_iff hH U).mp hu),
      sup_of_le_left ((map_mem_block_iff hH V).mp hv)]
  · have hv : primeIdeal (V.map H.subtype) p ≠ primeIdeal H p := fun hv => hu (he.trans hv)
    rw [pMark_blockIdempotent_eq_zero hH hu, pMark_blockIdempotent_eq_zero hH hv,
      mul_zero, mul_zero]

/-- The two restrictions on a conjugate pair agree. Here `K → H` is the inclusion
and `j` is its conjugate by `g ∈ G`, again with image in `H`. These are the two maps
tested by the stable elements condition of IV (10.7). -/
def RestrictionStable (x : PLocal H p) : Prop :=
  ∀ (K : Subgroup H) (j : K →* H) (g : G),
    H.subtype.comp j = (MulAut.conj g).toMonoidHom.comp (H.subtype.comp K.subtype) →
    pRes p K.subtype x = pRes p j x

omit [Finite G] [Fact p.Prime] in
lemma conj_map_subtype {K : Subgroup H} {j : K →* H} {g : G}
    (h : H.subtype.comp j = (MulAut.conj g).toMonoidHom.comp (H.subtype.comp K.subtype))
    (L : Subgroup K) :
    MulAut.conj g • ((L.map K.subtype).map H.subtype) = (L.map j).map H.subtype := by
  rw [Subgroup.map_map, Subgroup.map_map, h,
    ← Subgroup.map_map L (MulAut.conj g).toMonoidHom]
  rfl

/-- The mark condition defining the target of (10.15) is equivalent to the
restriction stability of (10.7) on the `q(H,p)`-summand. -/
theorem mem_stableSubring_iff (y : PLocal (ResidualQuotient H p) p) :
    y ∈ stableSubring H p ↔ RestrictionStable (blockInflation hH y) := by
  constructor
  · intro hy K j g h
    refine ext_pMark fun L => ?_
    rw [pMark_pRes, pMark_pRes]
    exact pMark_blockInflation_conj hH ⟨y, hy⟩ _ _
      (Subgroup.isConjugate_iff.mpr ⟨g, conj_map_subtype h L⟩)
  · intro hy U V h
    let π := QuotientGroup.mk' ((pResidual p H).subgroupOf H)
    let K := U.comap π
    let K' := V.comap π
    obtain ⟨g, hg⟩ := Subgroup.isConjugate_iff.mp h
    change MulAut.conj g • (K.map H.subtype) = K'.map H.subtype at hg
    let f := (MulAut.conj g).toMonoidHom.comp (H.subtype.comp K.subtype)
    have hf : ∀ x, f x ∈ H := fun x => by
      apply Subgroup.map_subtype_le K'
      rw [← hg]
      exact Subgroup.mem_map.mpr ⟨H.subtype x.val, Subgroup.mem_map.mpr ⟨x.val, x.2, rfl⟩, rfl⟩
    let j := f.codRestrict H hf
    have he : H.subtype.comp j = f := rfl
    have htop := conj_map_subtype (g := g) he ⊤
    rw [Subgroup.map_top, Subgroup.range_subtype, hg] at htop
    have hj : (⊤ : Subgroup K).map j = K' := Subgroup.map_injective H.subtype_injective htop.symm
    have hh := congrArg (pMark p (⊤ : Subgroup K)) (hy K j g he)
    rw [pMark_pRes, pMark_pRes, hj, Subgroup.map_top, Subgroup.range_subtype,
      pMark_blockInflation, pMark_blockInflation] at hh
    exact hh

/-! ### Integral representatives and the idempotents -/


/-- The stable subring may also be obtained by first taking stable elements in the
integral Burnside ring and then inverting the integers prime to `p`. -/
theorem mem_stableSubring_iff_fraction (y : PLocal (ResidualQuotient H p) p) :
    y ∈ stableSubring H p ↔
      ∃ (a : BurnsideRing (ResidualQuotient H p)) (n : ℤ), ¬ (p : ℤ) ∣ n ∧
        y * n = algebraMap (BurnsideRing (ResidualQuotient H p))
          (PLocal (ResidualQuotient H p) p) a ∧
        ∀ K L : Subgroup (ResidualQuotient H p),
          Subgroup.IsConjugate (residualLift H p K) (residualLift H p L) → mark K a = mark L a := by
  constructor
  · intro hy
    obtain ⟨⟨a, ⟨_, n, hn, rfl⟩⟩, ha⟩ :=
      IsLocalization.surj (pSubmonoid (ResidualQuotient H p) p) y
    simp only [map_intCast] at ha
    refine ⟨a, n, hn, ha, fun K L h => Int.cast_injective (α := ℚ) ?_⟩
    rw [← pMark_algebraMap (p := p), ← pMark_algebraMap (p := p), ← ha,
      map_mul, map_mul, map_intCast, map_intCast, hy K L h]
  · rintro ⟨a, n, hn, ha, h⟩ K L hKL
    apply mul_right_cancel₀ (show (n : ℚ) ≠ 0 by
      exact_mod_cast (show n ≠ 0 from fun h' => hn (h'.symm ▸ dvd_zero _)))
    have hc (J : Subgroup (ResidualQuotient H p)) : pMark p J y * n = (mark J a : ℚ) := by
      rw [← map_intCast (pMark p J) n, ← map_mul, ha, pMark_algebraMap]
    rw [hc, hc, h K L hKL]

/-- Distinct factors of (10.15) correspond to orthogonal idempotents. -/
theorem blockIdempotent_mul_eq_zero {i j : DefiningClass G p} (hne : i ≠ j) :
    blockIdempotent i.2 * blockIdempotent j.2 = 0 := by
  refine ext_pMark fun K => ?_
  rw [map_mul, map_zero]
  by_cases hi : primeIdeal K p = primeIdeal i.val.out p
  · have hj : primeIdeal K p ≠ primeIdeal j.val.out p :=
      fun hj => hne (definingClass_eq (hi.symm.trans hj))
    rw [pMark_blockIdempotent_eq_zero j.2 hj, mul_zero]
  · rw [pMark_blockIdempotent_eq_zero i.2 hi, zero_mul]

/-- The idempotents indexed by `Φ_p(G)` sum to one. -/
theorem sum_blockIdempotent [Fintype (DefiningClass G p)] :
    ∑ i : DefiningClass G p, blockIdempotent i.2 = (1 : PLocal G p) := by
  refine ext_pMark fun K => ?_
  obtain ⟨i, hi⟩ := exists_definingClass (p := p) K
  rw [map_sum, map_one, Finset.sum_eq_single i, pMark_blockIdempotent_eq_one i.2 hi]
  · exact fun j _ hji => pMark_blockIdempotent_eq_zero j.2 fun hj =>
      hji (definingClass_eq (hj.symm.trans hi))
  · simp

end TopComb.BurnsideRing
