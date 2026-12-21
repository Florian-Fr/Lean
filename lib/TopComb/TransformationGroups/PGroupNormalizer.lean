module

public import TopComb.Cech.FloydPGroup
public import TopComb.Cech.LocalFiniteness
public import TopComb.Cech.TorusDensity
public import TopComb.Cech.ManifoldFinitistic
public import TopComb.TransformationGroups.LocallySmoothOrbitTypes
public import TopComb.TransformationGroups.LocallySmoothRestrict
public import TopComb.TransformationGroups.FixedTorusDimension
public import TopComb.TransformationGroups.StrataHomogeneous
public import TopComb.TransformationGroups.ToralFixedSets
public import TopComb.TransformationGroups.MaximalRankOrbits

/-!
# `p`-groups are conjugate into the normalizer of a maximal torus

Bredon, *Introduction to Compact Transformation Groups*, Lemma IV.7.1 (p. 201), in Čech
cohomology with coefficients in `𝔽_p`, for a compact Lie group `G` (`G` need not be connected).

* `Cech.isModCohomologyDisk_of_subsingleton`: a one-point space is mod `p` acyclic.
* `exists_pGroup_fixedPoints_eq`, `floyd_torus`: a torus `K` acting with finitely many isotropy
  groups has a finite `p`-subgroup `P` with `X^P = X^K` (elements of `p`-power order are dense,
  Lemma III.10.1); hence Floyd's congruence `χ(X^K) ≡ χ(X) (mod p)` holds for `K`.
* `finite_range_stabilizer_quotient`, `finitistic_quotient`, `tsum_rankENat_quotient_lt_top`: a
  torus `S` of `G` has finitely many isotropy groups on `G/L` (Propositions IV.1.1 and IV.1.2),
  and `G/L` is finitistic with `rk Ȟ*(G/L; 𝔽_p) < ∞`.
* `exists_map_conj_le_normalizer`: **Lemma IV.7.1** in the form used for Theorem IV.7.2. Let
  `T'` be a maximal torus of `G` and `N = N(T')`. If `Q ⊆ G` contains a torus `T` as a normal
  subgroup with `Q/T` a finite `p`-group, then a conjugate of `Q` lies in `N`. Proof as in the
  book: `(G/N)^{T'}` is the single point `N`, so `χ(G/N) ≡ χ((G/N)^{T'}) = 1`; then
  `χ((G/N)^Q) ≡ χ((G/N)^T) ≡ χ(G/N) ≡ 1 (mod p)` and `(G/N)^Q ≠ ∅`. The book's `χ(G/N) = 1`
  (by III.10.9) is replaced by this congruence, which is all the argument uses.
* `exists_map_conj_le_normalizer_of_isPGroup`: **Lemma IV.7.1** as printed, the case `T = 1`.
-/

@[expose] public section

noncomputable section

open Set MulAction TauCeti.Lie

namespace TopComb

universe u v

/-- **A one-point space is mod `p` acyclic.** -/
theorem Cech.isModCohomologyDisk_of_subsingleton {p : ℕ} [Fact p.Prime] {X : Type u}
    [TopologicalSpace X] [Subsingleton X] [Nonempty X] : Cech.IsModCohomologyDisk p X ∅ 0 := by
  have hpt : Cech.IsModCohomologyDisk p PUnit.{u + 1} ∅ 0 := by
    intro i
    rcases i with _ | n
    · simpa using le_antisymm (Cech.rankENat_cohomology_point_le p)
        (Cech.one_le_rankENat_cohomology_point p)
    · have := ModuleCat.subsingleton_of_isZero
        (Cech.isZero_cohomology_point (Smith.fieldCoeff.{0, u} (ZMod p)) n)
      simp
  let _ : Unique X := uniqueOfSubsingleton (Classical.arbitrary X)
  exact hpt.of_homeomorph (Homeomorph.homeomorphOfUnique _ _) (by simp)

section Isotropy

variable {K : Type*} [Group K] {X : Type*} [MulAction K X]

/-- **Isotropy groups of a commutative group**: finitely many orbit types give finitely many
isotropy groups, since conjugate subgroups of a commutative group are equal. -/
theorem finite_range_stabilizer_of_finite_orbitType [IsMulCommutative K]
    (h : (orbitTypeOf K '' (univ : Set X)).Finite) :
    (range fun x : X => stabilizer K x).Finite := by
  have hinj : Set.InjOn (OrbitType.mk : Subgroup K → OrbitType K)
      (range fun x : X => stabilizer K x) := by
    intro H _ H' _ hH
    obtain ⟨a, rfl⟩ := orbitType_mk_eq_mk_iff.1 hH
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · intro hx
      refine ⟨x, hx, ?_⟩
      rw [IsMulCommutative.is_comm.comm a x, mul_inv_cancel_right]
    · rintro ⟨y, hy, rfl⟩
      rwa [IsMulCommutative.is_comm.comm a y, mul_inv_cancel_right]
  refine Set.Finite.of_finite_image (h.subset ?_) hinj
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨x, mem_univ x, rfl⟩

end Isotropy

section Torus

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [ConnectedSpace K] [IsMulCommutative K] (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
  {X : Type u} [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X]
include hK

/-- **`X^K = X^P` for a finite `p`-subgroup `P` of a torus** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem III.10.2, p. 159). If the torus `K` acts on a `T₁`
space `X` with finitely many isotropy groups, then `X^K = X^P` for a finite `p`-subgroup `P`
of `K`. -/
theorem exists_pGroup_fixedPoints_eq [T1Space X]
    (hfin : (range fun x : X => stabilizer K x).Finite) {p : ℕ} (hp : p.Prime) :
    ∃ P : Subgroup K, Finite P ∧ IsPGroup p P ∧ fixedPoints P X = fixedPoints K X := by
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hK
  have hD : Dense (e.symm '' {z : Fin d → Circle | ∃ m : ℕ, orderOf z = p ^ m}) :=
    e.symm.surjective.denseRange.dense_image e.symm.continuous
      (Cech.dense_torus_orderOf_eq_prime_pow d hp)
  obtain ⟨_, ⟨z, ⟨m, hm⟩, rfl⟩, hg⟩ := Cech.exists_fixedPoints_eq_zpowers hfin hD
  have h1 : orderOf (e.symm z) = p ^ m := (MulEquiv.orderOf_eq e.toMulEquiv.symm z).trans hm
  have hcard : Nat.card (Subgroup.zpowers (e.symm z)) = p ^ m := (Nat.card_zpowers _).trans h1
  exact ⟨_, Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.ne_zero),
    IsPGroup.of_card hcard, hg.symm⟩

/-- **Floyd's congruence for a torus** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem III.7.10 (p. 145) with the proof of Theorem III.10.2 (p. 159)). Let the torus `K` act on
a paracompact Hausdorff finitistic space `X` with finitely many isotropy groups, and let
`rk Ȟ*(X; M) < ∞` for a coefficient module `M` over `𝔽_p`. Then `rk Ȟ*(X^K; M) < ∞` and
`χ(X^K) ≡ χ(X) (mod p)`. -/
theorem floyd_torus [T2Space X] [ParacompactSpace X]
    (hfin : (range fun x : X => stabilizer K x).Finite) {p : ℕ} [Fact p.Prime]
    (M : ModuleCat.{u} (ZMod p)) (hX : Cech.Finitistic X)
    (hrk : ∑' j, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X ∅ M j) < ⊤) :
    ∑' j, rankENat (ZMod p) (Cech.cohomology PUnit.{1} (fixedPoints K X) ∅ M j) < ⊤ ∧
      gradedEulerChar (ZMod p)
          (fun j => (Cech.cohomology PUnit.{1} (fixedPoints K X) ∅ M j : Type u)) ≡
        gradedEulerChar (ZMod p) (fun j => (Cech.cohomology PUnit.{1} X ∅ M j : Type u))
          [ZMOD p] := by
  obtain ⟨P, hPf, hP, hPK⟩ := exists_pGroup_fixedPoints_eq hK hfin (Fact.out : p.Prime)
  obtain ⟨h1, h2⟩ := Cech.floyd_pGroup hP M hX isClosed_empty (fun _ => by simp) hrk
  let e : fixedPoints P X ≃ₜ fixedPoints K X := Homeomorph.setCongr hPK
  refine ⟨(Cech.tsum_rankENat_cohomology_homeomorph M e (by simp)).trans_lt h1, ?_⟩
  exact (congrArg (· % (p : ℤ))
    (Cech.gradedEulerChar_cohomology_homeomorph M e (by simp)) : _).trans h2

end Torus

section Homogeneous

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
include hG

/-- **Isotropy groups of a torus on a homogeneous space** (Bredon, *Introduction to Compact
Transformation Groups*, Propositions IV.1.1 and IV.1.2, p. 171 and p. 173): a torus `S` of the
compact Lie group `G` has only finitely many isotropy groups on `G/L`, `L` closed. -/
theorem finite_range_stabilizer_quotient {L : Subgroup G} (hL : IsClosed (L : Set G))
    {S : Subgroup G} (hS : IsTorus S) :
    (range fun x : G ⧸ L => stabilizer S x).Finite := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : IsClosed (L : Set G) := hL
  have hSc : IsClosed (S : Set G) := hS.isClosed
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  have h1 := (isLocallySmooth_quotient hL).subgroup hG S hSc
  have h2 := h1.finite_image_orbitTypeOf (isFiniteDimRealLieGroup_subgroup_of_isClosed hG S hSc)
    isCompact_univ
  have := hS.isMulCommutative
  exact finite_range_stabilizer_of_finite_orbitType h2

/-- **Homogeneous spaces of compact Lie groups are finitistic**: `G/L` is a compact Hausdorff
space of finite covering dimension. -/
theorem finitistic_quotient {L : Subgroup G} (hL : IsClosed (L : Set G)) :
    Cech.Finitistic (G ⧸ L) := by
  have := hG.isTopologicalGroup
  have : IsClosed (L : Set G) := hL
  obtain ⟨b, hb, -⟩ := exists_coveringDim_quotient_eq hG hL
  exact Cech.finitistic_of_coveringDimLE (n := b)
    (coveringDimLE_iff_hasCoveringDimLE.2 (coveringDim_le_iff.1 hb.le))

/-- **Homogeneous spaces of compact Lie groups have finite mod `p` Betti sum**:
`∑ⱼ rk Ȟʲ(G/L; 𝔽_p) < ∞` for a closed subgroup `L` (`G/L` is a compact manifold). -/
theorem tsum_rankENat_quotient_lt_top {L : Subgroup G} (hL : IsClosed (L : Set G)) (p : ℕ)
    [Fact p.Prime] :
    ∑' j, rankENat (ZMod p) (Cech.cohomology PUnit.{1} (G ⧸ L) ∅
      (Smith.fieldCoeff.{0, u} (ZMod p)) j) < ⊤ := by
  have := hG.isTopologicalGroup
  have : IsClosed (L : Set G) := hL
  obtain ⟨b, -, hb⟩ := exists_coveringDim_quotient_eq hG hL
  have hE : Cech.IsLocallyEuclidean b (G ⧸ L) := Cech.isLocallyEuclidean_iff.2 hb
  rw [tsum_eq_sum (s := Finset.range (b + 1)) fun j hj => by
    have := Cech.subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace hE
      (Smith.fieldCoeff.{0, u} (ZMod p)) (i := j) (by simp at hj; omega)
    exact rankENat_eq_zero]
  exact ENat.sum_lt_top.mpr fun j _ => Cech.rankENat_cohomology_fieldCoeff_lt_top hE p j

/-- **`(G/N(T'))^{T'}` is a point** (Bredon, *Introduction to Compact Transformation Groups*,
proof of Lemma IV.7.1, p. 201): for a maximal torus `T'` of `G`, the only coset `g N(T')` fixed
by `T'` is `N(T')`. -/
theorem subsingleton_fixedPoints_quotient_normalizer {T' : Subgroup G} (hT' : IsMaximalTorus T') :
    Subsingleton (fixedPoints T' (G ⧸ Subgroup.normalizer (T' : Set G))) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hNc : IsClosed (Subgroup.normalizer (T' : Set G) : Set G) :=
    Subgroup.isClosed_normalizer hT'.isTorus.isClosed
  have hT'N := (isMaximalTorusOf_of_isMaximalTorus hG hNc hT' Subgroup.le_normalizer).1
  suffices h : ∀ x : fixedPoints T' (G ⧸ Subgroup.normalizer (T' : Set G)),
      (x : G ⧸ Subgroup.normalizer (T' : Set G)) = ((1 : G) : G ⧸ _) from
    ⟨fun x y => Subtype.ext ((h x).trans (h y).symm)⟩
  rintro ⟨x, hx⟩
  induction x using QuotientGroup.induction_on with | H g => ?_
  obtain ⟨n, hn, hng⟩ := hT'N.exists_normalizer_smul hG hNc (g := g) fun t ht => hx ⟨t, ht⟩
  change (g : G ⧸ Subgroup.normalizer (T' : Set G)) = ((1 : G) : G ⧸ _)
  rw [← hng]
  exact QuotientGroup.eq.2 (by simpa using hn)

/-- **Lemma IV.7.1, for extensions of `p`-groups by tori** (Bredon, *Introduction to Compact
Transformation Groups*, Lemma IV.7.1, p. 201). Let `G` be a compact Lie group, `T'` a maximal
torus of `G`, and `p` a prime. Let `Q ⊆ G` contain a torus `T` as a normal subgroup with `Q/T`
a finite `p`-group. Then some conjugate of `Q` lies in `N(T')`. -/
theorem exists_map_conj_le_normalizer {p : ℕ} [Fact p.Prime] {T' : Subgroup G}
    (hT' : IsMaximalTorus T') {Q T : Subgroup G} (hT : IsTorus T) (hTQ : T ≤ Q)
    [(T.subgroupOf Q).Normal]
    [Finite (Q ⧸ T.subgroupOf Q)] (hQ : IsPGroup p (Q ⧸ T.subgroupOf Q)) :
    ∃ g : G, Q.map (MulAut.conj g).toMonoidHom ≤ Subgroup.normalizer (T' : Set G) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  set N := Subgroup.normalizer (T' : Set G)
  have hNc : IsClosed (N : Set G) := Subgroup.isClosed_normalizer hT'.isTorus.isClosed
  have : IsClosed (N : Set G) := hNc
  have hX := finitistic_quotient hG hNc
  have hrk := tsum_rankENat_quotient_lt_top hG hNc p
  set F := Smith.fieldCoeff.{0, u} (ZMod p)
  have key : ∀ S : Subgroup G, IsTorus S →
      ∑' j, rankENat (ZMod p) (Cech.cohomology PUnit.{1} (fixedPoints S (G ⧸ N)) ∅ F j) < ⊤ ∧
      gradedEulerChar (ZMod p)
          (fun j => (Cech.cohomology PUnit.{1} (fixedPoints S (G ⧸ N)) ∅ F j : Type u)) ≡
        gradedEulerChar (ZMod p) (fun j => (Cech.cohomology PUnit.{1} (G ⧸ N) ∅ F j : Type u))
          [ZMOD p] := fun S hS => by
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
    have : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS.isConnected
    have := hS.isMulCommutative
    exact floyd_torus (isFiniteDimRealLieGroup_subgroup_of_isClosed hG S hS.isClosed)
      (finite_range_stabilizer_quotient hG hNc hS) F hX hrk
  -- `χ(G/N) ≡ χ((G/N)^{T'}) = 1`
  have hpt : Cech.IsModCohomologyDisk p (fixedPoints T' (G ⧸ N)) ∅ 0 := by
    have := subsingleton_fixedPoints_quotient_normalizer hG hT'
    have : Nonempty (fixedPoints T' (G ⧸ N)) := ⟨⟨((1 : G) : G ⧸ N), fun t => by
      change ((t : G) • ((1 : G) : G ⧸ N)) = ((1 : G) : G ⧸ N)
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
      exact QuotientGroup.eq.2 (by simpa using Subgroup.le_normalizer t.2)⟩⟩
    exact Cech.isModCohomologyDisk_of_subsingleton
  have h1 := (key T' hT'.isTorus).2.symm.trans
    (congrArg (· % (p : ℤ)) (Cech.gradedEulerChar_of_isModCohomologyDisk_zero hpt) : _)
  obtain ⟨hTfin, hTχ⟩ := key T hT
  -- `(G/N)^T` is the fixed set of `T` as a normal subgroup of `Q`
  have hYeq : fixedPoints (T.subgroupOf Q) (G ⧸ N) = fixedPoints T (G ⧸ N) := by
    ext x
    exact ⟨fun hx t => hx ⟨⟨t, hTQ t.2⟩, t.2⟩, fun hx t => hx ⟨t.1, t.2⟩⟩
  let e : fixedPoints (T.subgroupOf Q) (G ⧸ N) ≃ₜ fixedPoints T (G ⧸ N) :=
    Homeomorph.setCongr hYeq
  have hYfin : Cech.Finitistic (fixedPoints (T.subgroupOf Q) (G ⧸ N)) :=
    hX.subtype_of_isClosed TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have hYrk := (Cech.tsum_rankENat_cohomology_homeomorph F e (A := ∅) (B := ∅)
    (by simp)).symm.trans_lt hTfin
  obtain ⟨-, hQχ⟩ := Cech.floyd_extension (T.subgroupOf Q) hQ F hYfin hYrk
  have hχY := Cech.gradedEulerChar_cohomology_homeomorph F e (A := ∅) (B := ∅) (by simp)
  have hmod := hQχ.trans ((congrArg (· % (p : ℤ)) hχY.symm : _).trans (hTχ.trans h1))
  obtain ⟨⟨x, hx⟩⟩ := Cech.nonempty_of_modEq_one hmod
  induction x using QuotientGroup.induction_on with | H g => ?_
  refine ⟨g⁻¹, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have h := hx ⟨q, hq⟩
  rw [Subgroup.mk_smul, MulAction.Quotient.smul_coe, QuotientGroup.eq] at h
  have h' := N.inv_mem h
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  simpa [mul_assoc] using h'

/-- **Lemma IV.7.1** (Bredon, *Introduction to Compact Transformation Groups*, Lemma IV.7.1,
p. 201): if `T'` is a maximal torus of a compact Lie group `G` and `P` is a finite `p`-subgroup
of `G`, then some conjugate of `P` lies in `N(T')`. -/
theorem exists_map_conj_le_normalizer_of_isPGroup {p : ℕ} [Fact p.Prime] {T' : Subgroup G}
    (hT' : IsMaximalTorus T') {P : Subgroup G} [Finite P] (hP : IsPGroup p P) :
    ∃ g : G, P.map (MulAut.conj g).toMonoidHom ≤ Subgroup.normalizer (T' : Set G) := by
  have := hG.t2Space
  exact exists_map_conj_le_normalizer hG hT' isTorus_bot bot_le
    (hP.to_quotient ((⊥ : Subgroup G).subgroupOf P))

end Homogeneous

end TopComb
