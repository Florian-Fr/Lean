module

public import TopComb.BurnsideRingLie.Ring
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The basis of the Burnside ring and of the ring `C(G)`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Propositions IV.(2.2) (p. 240), IV.(4.6)
(p. 253) and IV.(4.14) (p. 255), for a compact Lie group `G`. `C(G)` is the ring of the locally
constant functions `φ(G) → ℤ`, where `φ(G)` is the space of the classes `(H)` with finite `NH/H`.

* `ghostBasisOf`: a family `v_c`, `c ∈ φ(G)`, of locally constant functions with `v_c(c) = 1` and
  `v_c(d) ≠ 0` only for `d ≤ c` is a basis of `C(G)`;
* `LieBurnsideRing.orbit H`: the class `[G/H]`; it is zero if `NH/H` is infinite;
* `LieBurnsideRing.card_dvd_mark_orbit`: `|NH/H|` divides `χ((G/H)^K)` for `(K) ∈ φ(G)`;
* `LieBurnsideRing.ghost`: the homomorphism `φ : A(G) → C(G)`, which is injective ((4.6));
* `LieBurnsideRing.ghostBasis`: the basis `x_H = |NH/H|⁻¹ φ(G/H)` of `C(G)` ((4.14));
* `LieBurnsideRing.basis`: the basis `[G/H]`, `(H) ∈ φ(G)`, of `A(G)` ((2.2)).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise Filter

universe u

namespace TopComb

open Cech

/-! ### Triangular families of functions on `φ(G)` -/

section Triangular

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The representative of a conjugacy class of closed subgroups. -/
def SubgroupClassSpace.rep (c : SubgroupClassSpace G) : SubgroupSpace G := Quotient.out c

omit [CompactSpace G] in
/-- The chosen subgroup `c.rep` belongs to the conjugacy class `c`. -/
@[simp]
theorem SubgroupClassSpace.mk_rep (c : SubgroupClassSpace G) : mk c.rep = c := Quotient.out_eq _

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {v : finiteWeylClasses G → LocallyConstant (finiteWeylClasses G) ℤ}
  (h1 : ∀ c, v c c = 1) (h0 : ∀ c d, v c d ≠ 0 → d.1.toOrbitType ≤ c.1.toOrbitType)

include h1 h0 in
/-- Evaluation at a class `(K)` which is maximal among the classes with nonzero coefficient. -/
theorem linearCombination_apply_of_maximal (a : finiteWeylClasses G →₀ ℤ)
    (k : finiteWeylClasses G)
    (hk : ∀ c, a c ≠ 0 → k.1.toOrbitType ≤ c.1.toOrbitType → c = k) :
    Finsupp.linearCombination ℤ v a k = a k := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  change LocallyConstant.evalRingHom k _ = _
  rw [map_sum, Finset.sum_eq_single k]
  · change a k * v k k = a k
    rw [h1, mul_one]
  · intro c hc hck
    change a c * v c k = 0
    by_contra h
    exact hck (hk c (Finsupp.mem_support_iff.1 hc) (h0 c k (right_ne_zero_of_mul h)))
  · intro h
    change a k * v k k = 0
    rw [Finsupp.notMem_support_iff.1 h, zero_mul]

/-- A nonzero family of coefficients with finite support has a maximal class in its support. -/
theorem exists_maximal_support (a : finiteWeylClasses G →₀ ℤ) (ha : a ≠ 0) :
    ∃ k, a k ≠ 0 ∧ ∀ c, a c ≠ 0 → k.1.toOrbitType ≤ c.1.toOrbitType → c = k := by
  obtain ⟨m, hm⟩ := (a.support.finite_toSet.image fun d => d.1.toOrbitType).exists_maximal
    ((Finsupp.support_nonempty_iff.2 ha).to_set.image _)
  obtain ⟨⟨k, hk, rfl⟩, hmax⟩ := hm
  refine ⟨k, Finsupp.mem_support_iff.1 hk, fun c hc hle => Subtype.ext ?_⟩
  exact SubgroupClassSpace.toOrbitType_antisymm
    (hmax ⟨c, Finsupp.mem_support_iff.2 hc, rfl⟩ hle) hle

include h1 h0 in
/-- A triangular family of functions `v_c`, `c ∈ φ(G)`, is linearly independent. -/
theorem linearIndependent_of_triangular : LinearIndependent ℤ v := by
  rw [linearIndependent_iff]
  intro a ha
  by_contra hne
  obtain ⟨k, hk, hmax⟩ := exists_maximal_support a hne
  refine hk ?_
  rw [← linearCombination_apply_of_maximal h1 h0 a k hmax, ha]
  rfl

include hG h1 h0 in
/-- **Spanning by induction over the closed subgroups** `H`: every function on `φ(G)` which is zero
outside the classes `(K) ≤ (H)` is a linear combination of the functions `v_c`. If `(H) ∈ φ(G)`, one
subtracts a multiple of `v_(H)`, so that the value at `(H)` is zero. The support is then compact and
covered by finitely many of the open and closed sets `{(L) ≤ (K)}` with `(K) < (H)`. -/
theorem mem_span_of_triangular (H : SubgroupSpace G) (z : LocallyConstant (finiteWeylClasses G) ℤ)
    (hz : ∀ d, z d ≠ 0 → d.1.toOrbitType ≤ (SubgroupClassSpace.mk H).toOrbitType) :
    z ∈ Submodule.span ℤ (range v) := by
  classical
  have := hG.t2Space
  have : CompactSpace (finiteWeylClasses G) :=
    isCompact_iff_compactSpace.1 (isClosed_finiteWeylClasses hG).isCompact
  suffices h : ∀ K : Subgroup G, ∀ hK : IsClosed (K : Set G),
      ∀ z : LocallyConstant (finiteWeylClasses G) ℤ,
        (∀ d, z d ≠ 0 → d.1.toOrbitType ≤ (SubgroupClassSpace.mk (.mk K hK)).toOrbitType) →
          z ∈ Submodule.span ℤ (range v) from h H.toSubgroup H.isClosed z hz
  intro K
  induction K using (wellFounded_isClosed_lt hG).induction with | _ K ih => ?_
  intro hK z hz
  -- the case of a function which is zero at `(K)`
  have key : ∀ z : LocallyConstant (finiteWeylClasses G) ℤ,
      (∀ d, z d ≠ 0 → d.1.toOrbitType ≤ (SubgroupClassSpace.mk (.mk K hK)).toOrbitType) →
      (∀ d, d.1 = SubgroupClassSpace.mk (.mk K hK) → z d = 0) →
        z ∈ Submodule.span ℤ (range v) := by
    intro z hz hzK
    let U : finiteWeylClasses G → Set (finiteWeylClasses G) := fun d =>
      {c | c.1.toOrbitType ≤ d.1.toOrbitType}
    have hU : ∀ d, IsClopen (U d) := fun d =>
      (SubgroupClassSpace.isClopen_setOf_le hG d.1).preimage continuous_subtype_val
    have hS : IsClosed {d | z d ≠ 0} := (z.isLocallyConstant.isClopen_fiber 0).compl.1
    obtain ⟨t, htS, ht⟩ := hS.isCompact.elim_nhds_subcover U fun d _ =>
      (hU d).isOpen.mem_nhds (le_refl d.1.toOrbitType)
    have hlt : ∀ d ∈ t, ∀ z : LocallyConstant (finiteWeylClasses G) ℤ,
        (∀ c, z c ≠ 0 → c ∈ U d) → z ∈ Submodule.span ℤ (range v) := by
      intro d hd z' hz'
      have hdK := hz d (htS d hd)
      rw [← d.1.mk_rep] at hdK
      obtain ⟨g, hg⟩ := SubgroupClassSpace.toOrbitType_mk_le_mk_iff.1 hdK
      have hgd : SubgroupClassSpace.mk (g • d.1.rep) = d.1 := by
        rw [SubgroupClassSpace.mk_smul, SubgroupClassSpace.mk_rep]
      refine ih (g • d.1.rep).toSubgroup ⟨(g • d.1.rep).isClosed, lt_of_le_of_ne hg fun h => ?_⟩
        (g • d.1.rep).isClosed z' fun c hc => ?_
      · exact htS d hd (hzK d (hgd.symm.trans (congrArg SubgroupClassSpace.mk
          (SubgroupSpace.toSubgroup_injective h))))
      · exact le_of_le_of_eq (hz' c hc) (congrArg SubgroupClassSpace.toOrbitType hgd.symm)
    clear hz hzK hS htS
    replace ht : ∀ c, z c ≠ 0 → ∃ d ∈ t, c ∈ U d := fun c hc => by simpa using ht hc
    induction t using Finset.induction_on generalizing z with
    | empty =>
      rw [show z = 0 from LocallyConstant.ext fun c => by_contra fun hc => by
        obtain ⟨d, hd, -⟩ := ht c hc
        exact absurd hd (Finset.notMem_empty d)]
      exact zero_mem _
    | insert d t hdt iht =>
      have hsplit : z = z * LocallyConstant.charFn ℤ (hU d) +
          z * (1 - LocallyConstant.charFn ℤ (hU d)) := by ring
      rw [hsplit]
      refine add_mem (hlt d (Finset.mem_insert_self d t) _ fun c hc => ?_)
        (iht _ (fun e he => hlt e (Finset.mem_insert_of_mem he)) fun c hc => ?_)
      · have : LocallyConstant.charFn ℤ (hU d) c ≠ 0 := right_ne_zero_of_mul hc
        by_contra h
        exact this ((LocallyConstant.charFn_eq_zero _ c (hU d)).2 h)
      · have h₁ : z c ≠ 0 := left_ne_zero_of_mul hc
        have h₂ : (1 : ℤ) - LocallyConstant.charFn ℤ (hU d) c ≠ 0 := right_ne_zero_of_mul hc
        obtain ⟨e, he, hce⟩ := ht c h₁
        rcases Finset.mem_insert.1 he with rfl | he
        · exact absurd (by rw [(LocallyConstant.charFn_eq_one _ c (hU _)).2 hce, sub_self]) h₂
        · exact ⟨e, he, hce⟩
  by_cases hKφ : SubgroupClassSpace.mk (.mk K hK) ∈ finiteWeylClasses G
  · set k : finiteWeylClasses G := ⟨_, hKφ⟩ with hk
    have hsplit : z = (z - z k • v k) + z k • v k := (sub_add_cancel _ _).symm
    rw [hsplit]
    refine add_mem (key _ (fun d hd => ?_) fun d hd => ?_)
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self k)))
    · change z d - z k * v k d ≠ 0 at hd
      by_cases hzd : z d = 0
      · rw [hzd, zero_sub, neg_ne_zero] at hd
        exact h0 k d (right_ne_zero_of_mul hd)
      · exact hz d hzd
    · obtain rfl : d = k := Subtype.ext hd
      change z k - z k * v k k = 0
      rw [h1, mul_one, sub_self]
  · exact key z hz fun d hd => absurd (hd ▸ d.2) hKφ

/-- **A triangular family is a basis**: if `v_c`, `c ∈ φ(G)`, are locally constant functions with
`v_c(c) = 1` and `v_c(d) ≠ 0` only for `d ≤ c`, then they form a basis of the group of all locally
constant functions `φ(G) → ℤ`. -/
def ghostBasisOf : Module.Basis (finiteWeylClasses G) ℤ (LocallyConstant (finiteWeylClasses G) ℤ) :=
  .mk (linearIndependent_of_triangular h1 h0) fun z _ =>
    mem_span_of_triangular hG h1 h0 ⊤ z fun d _ => by
      rw [← d.1.mk_rep]
      exact SubgroupClassSpace.mk_le_mk le_top

/-- The elements of the basis `ghostBasisOf` are the functions `v_c`. -/
@[simp]
theorem ghostBasisOf_apply (c : finiteWeylClasses G) : ghostBasisOf hG h1 h0 c = v c := by
  rw [ghostBasisOf, Module.Basis.mk_apply]

end Triangular

/-! ### The fixed point sets of the orbits -/

section Orbits

variable {G : Type u} [Group G]

/-- `gH ∈ (G/H)^K` if and only if `g⁻¹ K g ≤ H`. -/
theorem mem_fixedSubMulAction_mk_iff {H K : Subgroup G} (g : G) :
    (g : G ⧸ H) ∈ fixedSubMulAction K (G ⧸ H) ↔ ∀ k ∈ K, g⁻¹ * k * g ∈ H := by
  refine forall₂_congr fun k hk => ?_
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq, mul_assoc]

/-- **`(G/H)^H ≅ NH/H`** for a closed subgroup `H` of a compact group. -/
theorem card_fixedSubMulAction_quotient_self [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    Nat.card (fixedSubMulAction H (G ⧸ H)) = Nat.card (NormalizerQuotient H) := by
  let f : NormalizerQuotient H → fixedSubMulAction H (G ⧸ H) := fun w =>
    ⟨w • ((1 : G) : G ⧸ H), fun h hh => by
      rw [smul_comm]
      congr 1
      exact QuotientGroup.eq.2 (by simpa using hh)⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun w w' h => ?_, fun q => ?_⟩)).symm
  · have h' : w • ((1 : G) : G ⧸ H) = w' • ((1 : G) : G ⧸ H) := congrArg Subtype.val h
    rw [← inv_smul_eq_iff, ← mul_smul] at h'
    exact (inv_mul_eq_one.1 (eq_one_of_normalizerQuotient_smul_eq h')).symm
  · obtain ⟨q, hq⟩ := q
    induction q using QuotientGroup.induction_on with | H g => ?_
    have hg : g⁻¹ ∈ Subgroup.normalizer (H : Set G) :=
      (mem_normalizer_iff_forall_conj_mem hH).2 fun h hh => by
        simpa using (mem_fixedSubMulAction_mk_iff g).1 hq h hh
    refine ⟨((⟨g⁻¹, hg⟩ : Subgroup.normalizer (H : Set G)) : NormalizerQuotient H),
      Subtype.ext ?_⟩
    change ((1 * (g⁻¹)⁻¹ : G) : G ⧸ H) = g
    rw [one_mul, inv_inv]

/-- `NH/H` acts freely on `(G/H)^K`, hence `|NH/H|` divides `|(G/H)^K|`. -/
theorem card_normalizerQuotient_dvd (H K : Subgroup G) :
    Nat.card (NormalizerQuotient H) ∣ Nat.card (fixedSubMulAction K (G ⧸ H)) := by
  let S : SubMulAction (NormalizerQuotient H) (G ⧸ H) :=
    { carrier := {q | ∀ k ∈ K, k • q = q}
      smul_mem' := fun w q hq k hk => by rw [smul_comm, hq k hk] }
  have hS : ∀ q : S, stabilizer (NormalizerQuotient H) q = ⊥ := fun q =>
    (Subgroup.eq_bot_iff_forall _).2 fun w hw =>
      eq_one_of_normalizerQuotient_smul_eq (congrArg Subtype.val (mem_stabilizer_iff.1 hw))
  have h : Nat.card S = _ := Nat.card_congr (selfEquivOrbitsQuotientProd hS)
  rw [Nat.card_prod] at h
  exact ⟨_, h.trans (mul_comm _ _)⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- `χ((G/H)^K) ≠ 0` only if `(K) ≤ (H)`. -/
theorem le_of_fixedEulerChar_quotient_ne_zero {H K : SubgroupSpace G}
    (h : fixedEulerChar K.toSubgroup (G ⧸ H.toSubgroup) ≠ 0) :
    (SubgroupClassSpace.mk K).toOrbitType ≤ (SubgroupClassSpace.mk H).toOrbitType := by
  by_contra hle
  refine h ?_
  have : IsEmpty (fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup)) := ⟨fun q => hle ?_⟩
  · exact eulerChar_of_isEmpty _ _
  · obtain ⟨q, hq⟩ := q
    induction q using QuotientGroup.induction_on with | H g => ?_
    refine SubgroupClassSpace.toOrbitType_mk_le_mk_iff.2 ⟨g⁻¹, fun x hx => ?_⟩
    have := (mem_fixedSubMulAction_mk_iff g).1 hq _ (SubgroupSpace.mem_smul_iff.1 hx)
    simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at this
    exact this

variable [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG in
/-- `χ((G/H)^H) = |NH/H|` if `NH/H` is finite. -/
theorem fixedEulerChar_quotient_self (H : SubgroupSpace G)
    [hH : Finite (NormalizerQuotient H.toSubgroup)] :
    fixedEulerChar H.toSubgroup (G ⧸ H.toSubgroup) =
      Nat.card (NormalizerQuotient H.toSubgroup) := by
  have := hG.t2Space
  have : IsClosed (H.toSubgroup : Set G) := H.isClosed
  have := finite_fixedSubMulAction_quotient hG H hH H.isClosed_toSubgroup
  rw [fixedEulerChar_eq_card, card_fixedSubMulAction_quotient_self H.isClosed_toSubgroup]

include hG in
/-- **`|NH/H|` divides `χ((G/H)^K)`** for `(K) ∈ φ(G)` (tom Dieck, *Transformation Groups*,
proof of Proposition IV.(4.14) (p. 255)). -/
theorem card_dvd_fixedEulerChar_quotient (H K : SubgroupSpace G)
    (hK : Finite (NormalizerQuotient K.toSubgroup)) :
    (Nat.card (NormalizerQuotient H.toSubgroup) : ℤ) ∣
      fixedEulerChar K.toSubgroup (G ⧸ H.toSubgroup) := by
  have := hG.t2Space
  have : IsClosed (H.toSubgroup : Set G) := H.isClosed
  have := finite_fixedSubMulAction_quotient hG K hK H.isClosed_toSubgroup
  rw [fixedEulerChar_eq_card]
  exact_mod_cast card_normalizerQuotient_dvd H.toSubgroup K.toSubgroup

end Orbits

/-! ### The class `[G/H]` and the homomorphism `φ` -/

section Ring

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

attribute [local instance] finiteFixedOrbits_of_fact

namespace LieBurnsideRing

/-- The class `[G/H] ∈ A(G)` of the orbit `G/H`. -/
def orbit (H : SubgroupSpace G) : LieBurnsideRing G := 
  of (FiniteGComplex.orbit H.toSubgroup H.isClosed_toSubgroup)

/-- `φ_K[G/H] = χ((G/H)^K)`. -/
theorem mark_orbit (H K : SubgroupSpace G) :
    mark K (orbit H) = fixedEulerChar K.toSubgroup (G ⧸ H.toSubgroup) := rfl

/-- **`[G/H] = 0` if `NH/H` is infinite** (tom Dieck, *Transformation Groups*, p. 241). -/
theorem orbit_eq_zero {H : SubgroupSpace G} (hH : Infinite (NormalizerQuotient H.toSubgroup)) :
    orbit H = 0 :=
  ext_mark fun K =>
    eulerChar_fixedSubMulAction_quotient_eq_zero hG.out H.isClosed_toSubgroup K.toSubgroup

/-- `[G/H]` depends only on the conjugacy class of `H`. -/
theorem orbit_smul (g : G) (H : SubgroupSpace G) : orbit (g • H) = orbit H := by
  refine Subtype.ext ?_
  have h : EulerClassGroup.of
        (CompactGENR.orbit hG.out (g • H).toSubgroup (g • H).isClosed_toSubgroup) =
      EulerClassGroup.of (CompactGENR.orbit hG.out H.toSubgroup H.isClosed_toSubgroup) := by
    rw [EulerClassGroup.of_orbit, EulerClassGroup.of_orbit]
    exact congrArg EulerClassGroup.orbitClass (Subtype.ext
      (congrArg SubgroupClassSpace.toOrbitType (SubgroupClassSpace.mk_smul g H)))
  exact (EulerClassGroup.marksHom_orbit _).symm.trans
    ((congrArg EulerClassGroup.marksHom h).trans (EulerClassGroup.marksHom_orbit _))

variable (G) in
/-- **The homomorphism `φ : A(G) → C(G)`** with `φ(x)(H) = φ_H(x)` for `(H) ∈ φ(G)` (tom Dieck,
*Transformation Groups*, Proposition IV.(4.6) (p. 253)). -/
def ghost : LieBurnsideRing G →+* LocallyConstant (finiteWeylClasses G) ℤ :=
  (LocallyConstant.comapRingHom ⟨Subtype.val, continuous_subtype_val⟩).comp
    (burnsideSubring G).subtype

/-- The value of `φ(x)` at a class of `φ(G)`. -/
theorem ghost_apply (x : LieBurnsideRing G) (c : finiteWeylClasses G) : ghost G x c = x.1 c.1 := rfl

/-- `φ_H = φ_K` if `H ⊴ K` and `K/H` is a torus (tom Dieck, *Transformation Groups*,
Proposition IV.(4.5) (p. 252)). -/
theorem apply_eq_of_torus (x : LieBurnsideRing G) {H K : SubgroupSpace G}
    (h : IsTorusExtension H.toSubgroup K.toSubgroup) : mark H x = mark K x := by
  obtain ⟨Y, rfl⟩ := of_surjective x
  exact CompactGENR.marks_eq_of_torus _ h

variable (G) in
/-- **`φ` is injective** (tom Dieck, *Transformation Groups*, Proposition IV.(4.6) (p. 253)). -/
theorem ghost_injective : Function.Injective (ghost G) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
  refine eq_zero_of_forall_sum_eq_zero hG.out _ (fun H K h => apply_eq_of_torus x h) fun H hH => ?_
  refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
  exact LocallyConstant.congr_fun hx ⟨.mk (H.weylSpan w), mem_finiteWeylClasses_of_le hG.out
    (mk_mem_finiteWeylClasses_iff.2 hH) (SubgroupClassSpace.mk_le_mk (H.le_weylSpan w))⟩

/-- `NH/H` is finite for the chosen subgroup `H` of a class in `φ(G)`. -/
instance finite_normalizerQuotient_rep (c : finiteWeylClasses G) :
    Finite (NormalizerQuotient c.1.rep.toSubgroup) :=
  mk_mem_finiteWeylClasses_iff.1 (c.1.mk_rep.symm ▸ c.2)

/-- The function `x_H = |NH/H|⁻¹ φ(G/H)` in `C(G)`, for `(H) ∈ φ(G)`. -/
def ghostVector (c : finiteWeylClasses G) : LocallyConstant (finiteWeylClasses G) ℤ :=
  (ghost G (orbit c.1.rep)).map (· / Nat.card (NormalizerQuotient c.1.rep.toSubgroup))

/-- `φ(G/H)` has the value `χ((G/H)^K)` at `(K)`. -/
theorem ghost_orbit (c d : finiteWeylClasses G) : ghost G (orbit c.1.rep) d =
    fixedEulerChar d.1.rep.toSubgroup (G ⧸ c.1.rep.toSubgroup) :=
  (congrArg (orbit c.1.rep).1 d.1.mk_rep.symm).trans (mark_orbit c.1.rep d.1.rep)

/-- `|NH/H| x_H = φ(G/H)`. -/
theorem card_smul_ghostVector (c : finiteWeylClasses G) :
    (Nat.card (NormalizerQuotient c.1.rep.toSubgroup) : ℤ) • ghostVector c =
      ghost G (orbit c.1.rep) := by
  ext d
  refine Int.mul_ediv_cancel' ?_
  rw [ghost_orbit]
  exact card_dvd_fixedEulerChar_quotient hG.out _ _ (finite_normalizerQuotient_rep d)

/-- `x_H(H) = 1`. -/
theorem ghostVector_self (c : finiteWeylClasses G) : ghostVector c c = 1 := by
  have h := LocallyConstant.congr_fun (card_smul_ghostVector c) c
  have h₂ : ghost G (orbit c.1.rep) c = Nat.card (NormalizerQuotient c.1.rep.toSubgroup) :=
    (ghost_orbit c c).trans (fixedEulerChar_quotient_self hG.out _)
  rw [h₂] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne') (h.trans (mul_one _).symm)

/-- `x_H(K) ≠ 0` only if `(K) ≤ (H)`. -/
theorem le_of_ghostVector_ne_zero (c d : finiteWeylClasses G) (h : ghostVector c d ≠ 0) :
    d.1.toOrbitType ≤ c.1.toOrbitType := by
  have h' : ghost G (orbit c.1.rep) d ≠ 0 := by
    rw [← card_smul_ghostVector]
    exact mul_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne') h
  rw [ghost_orbit] at h'
  rw [← c.1.mk_rep, ← d.1.mk_rep]
  exact le_of_fixedEulerChar_quotient_ne_zero h'

variable (G) in
/-- **The basis `x_H = |NH/H|⁻¹ φ(G/H)`, `(H) ∈ φ(G)`, of `C(G)`** (tom Dieck, *Transformation
Groups*, Proposition IV.(4.14) (p. 255)). -/
def ghostBasis : Module.Basis (finiteWeylClasses G) ℤ (LocallyConstant (finiteWeylClasses G) ℤ) :=
  ghostBasisOf hG.out ghostVector_self le_of_ghostVector_ne_zero

/-- The elements of the basis `ghostBasis G` are the functions `x_H`. -/
@[simp]
theorem ghostBasis_apply (c : finiteWeylClasses G) : ghostBasis G c = ghostVector c :=
  ghostBasisOf_apply _ _ _ c

variable (G) in
/-- The classes `[G/H]`, `(H) ∈ φ(G)`, are linearly independent. -/
theorem linearIndependent_orbit :
    LinearIndependent ℤ fun c : finiteWeylClasses G => (orbit c.1.rep : LieBurnsideRing G) := by
  refine LinearIndependent.of_comp (ghost G).toAddMonoidHom.toIntLinearMap ?_
  have h := (ghostBasis G).linearIndependent
  rw [linearIndependent_iff'] at h ⊢
  intro s a ha i hi
  have := h s (fun c => a c * Nat.card (NormalizerQuotient c.1.rep.toSubgroup))
    (by
      rw [← ha]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_smul, ghostBasis_apply, card_smul_ghostVector]
      rfl) i hi
  exact (mul_eq_zero.1 this).resolve_right (Nat.cast_ne_zero.2 Nat.card_pos.ne')

/-- **The expansion of `[X]`** (tom Dieck, *Transformation Groups*, Proposition IV.(2.2) (p. 240)):
for a finite `G`-complex `X`, `[X] = ∑_(H) χ_c(X_(H)/G) [G/H]`, the sum over `(H) ∈ φ(G)`; only
finitely many terms are different from zero. -/
theorem of_eq_finsum (X : FiniteGComplex G) :
    (Function.support fun c : finiteWeylClasses G =>
      orbitTypeEulerChar X.space c.1.toOrbitType).Finite ∧
    of X = ∑ᶠ c : finiteWeylClasses G,
      orbitTypeEulerChar X.space c.1.toOrbitType • orbit c.1.rep := by
  classical
  obtain ⟨hfin, h⟩ := EulerClassGroup.of_eq_finsum (CompactGENR.ofFiniteGComplex hG.out X)
  let e := SubgroupClassSpace.equivClosedOrbitType (G := G)
  let a : SubgroupClassSpace G → ℤ := fun c => orbitTypeEulerChar X.space c.toOrbitType
  have ha : (Function.support a).Finite := hfin.preimage e.injective.injOn
  have haφ : (Function.support fun c : finiteWeylClasses G => a c).Finite :=
    ha.preimage Subtype.val_injective.injOn
  refine ⟨haφ, Subtype.ext ?_⟩
  have horb : ∀ c : SubgroupClassSpace G,
      EulerClassGroup.marksHom (EulerClassGroup.orbitClass (e c)) = (orbit c.rep).1 := fun c => by
    refine Eq.trans ?_ (EulerClassGroup.marksHom_orbit c.rep.isClosed_toSubgroup)
    rw [EulerClassGroup.of_orbit]
    refine congrArg (fun o => EulerClassGroup.marksHom (EulerClassGroup.orbitClass o)) ?_
    exact Subtype.ext (congrArg SubgroupClassSpace.toOrbitType c.mk_rep.symm)
  have h₁ : (of X).1 = ∑ᶠ c : SubgroupClassSpace G, a c • (orbit c.rep).1 := by
    refine (EulerClassGroup.marksHom_ofComplex X).symm.trans ?_
    refine (congrArg EulerClassGroup.marksHom h).trans ?_
    refine (AddMonoidHom.map_finsum _ (hfin.subset
      (Function.support_smul_subset_left _ _))).trans ?_
    refine (finsum_comp_equiv e).symm.trans (finsum_congr fun c => ?_)
    exact (map_zsmul _ _ _).trans (congrArg (a c • ·) (horb c))
  change (of X).1 = (burnsideSubring G).subtype.toAddMonoidHom _
  refine h₁.trans (Eq.trans ?_ (AddMonoidHom.map_finsum _ (haφ.subset
    (Function.support_smul_subset_left _ _))).symm)
  refine Eq.trans ?_ (finsum_set_coe_eq_finsum_mem (finiteWeylClasses G)
    (f := fun c => (burnsideSubring G).subtype.toAddMonoidHom (a c • orbit c.rep))).symm
  refine finsum_congr fun c => ?_
  by_cases hc : c ∈ finiteWeylClasses G
  · rw [finsum_eq_if, ite_eq_left hc]
    rfl
  · rw [finsum_eq_if, ite_eq_right hc]
    have hinf : Infinite (NormalizerQuotient c.rep.toSubgroup) :=
      not_finite_iff_infinite.1 fun hf => hc (c.mk_rep ▸ mk_mem_finiteWeylClasses_iff.2 hf)
    rw [orbit_eq_zero hinf]
    exact smul_zero _

variable (G) in
/-- **The basis `[G/H]`, `(H) ∈ φ(G)`, of `A(G)`** (tom Dieck, *Transformation Groups*,
Proposition IV.(2.2) (p. 240)). -/
def basis : Module.Basis (finiteWeylClasses G) ℤ (LieBurnsideRing G) :=
  .mk (linearIndependent_orbit G) fun x _ => by
    obtain ⟨X, rfl⟩ := of_surjective x
    rw [(of_eq_finsum X).2]
    exact finsum_induction (· ∈ Submodule.span ℤ _) (Submodule.zero_mem _)
      (fun _ _ => Submodule.add_mem _) fun c =>
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self c))

/-- The elements of the basis `basis G` are the classes `[G/H]`. -/
@[simp]
theorem basis_apply (c : finiteWeylClasses G) : basis G c = orbit c.1.rep := by
  rw [basis, Module.Basis.mk_apply]

end LieBurnsideRing

end Ring

end TopComb
