module

public import TopComb.BurnsideRingLie.Characters.IndecomposableIdempotents
public import TopComb.BurnsideRingLie.FiniteGroups

/-!
# Chapter IV, Section 7: the indecomposable idempotents for compact Lie groups

T. tom Dieck, *Transformation Groups*, IV, pp. 268–269 (between (7.5) and (7.7), and the remark
before (7.8)), for a compact Lie group `G`. The notation is the one of
`ChapterIV/Section7Components.lean` and `ChapterIV/Section7Lie.lean`.

* `Π`, the space of the conjugacy classes of perfect subgroups, is `perfectClasses G`, and
  `t : Spec A(G) → Π`, `q(H, p) ↦ (H_s)`, is `LieBurnsideRing.toPerfectClasses G`.
* An idempotent `e` is indecomposable (`BurnsideRing.IsIndecomposableIdempotent`) if `e ≠ 0` and
  `0` and `e` are the only idempotents `e'` with `e' e = e'`.
* The open and closed subsets of `Π` are Mathlib's `Clopens (perfectClasses G)`, and the idempotent
  belonging to `V` is `LieBurnsideRing.clopenIdempotent V`.
* A component of a space is a set `connectedComponent x`.
-/

@[expose] public section

open TopComb TopComb.LieBurnsideRing TopologicalSpace Topology Filter
open TopComb.BurnsideRing (IsIndecomposableIdempotent)

namespace TomDieck

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The idempotent `e(U)`** (pp. 268–269): for an open and closed subset `U` of `Spec A(G)` there
is exactly one idempotent `e(U) ∈ A(G)` such that the complement of `U` is
`V(A(G) e(U)) = {q | A(G) e(U) ⊆ q}`. -/
theorem existsUnique_idempotent_IV_7 {U : Set (PrimeSpectrum (LieBurnsideRing G))}
    (hU : IsClopen U) : ∃! e : LieBurnsideRing G, IsIdempotentElem e ∧
      PrimeSpectrum.zeroLocus (Ideal.span {e} : Set (LieBurnsideRing G)) = Uᶜ := by
  obtain ⟨V, rfl⟩ := exists_preimage_toPerfectClasses hU
  refine ⟨clopenIdempotent V, ⟨isIdempotentElem_clopenIdempotent V, zeroLocus_clopenIdempotent V⟩,
    ?_⟩
  rintro e ⟨he, h⟩
  obtain ⟨W, rfl⟩ := exists_clopenIdempotent_eq he
  rw [zeroLocus_clopenIdempotent, compl_inj_iff] at h
  exact congrArg _ (SetLike.coe_injective ((surjective_toPerfectClasses G).preimage_injective h))

/-- **The set `S(U)`** (p. 269): `S(U) = {H | φ_H(e(U)) = 1}` is the set of the closed subgroups `H`
with `q(H, p) ∈ U` for one, or for all, prime ideals `(p)` of `ℤ`; and `H ∈ S(U)` if and only if
`H_s ∈ S(U)`. -/
theorem mark_eq_one_iff_IV_7 {e : LieBurnsideRing G} (he : IsIdempotentElem e)
    {U : Set (PrimeSpectrum (LieBurnsideRing G))}
    (h : PrimeSpectrum.zeroLocus (Ideal.span {e} : Set (LieBurnsideRing G)) = Uᶜ)
    (H : SubgroupSpace G) :
    (∀ p : PrimeSpectrum ℤ, mark H e = 1 ↔ primeAt (.mk H) p ∈ U) ∧
      (mark H e = 1 ↔ mark H.solvableResidual e = 1) := by
  refine ⟨fun p => ?_, by rw [mark_solvableResidual he]⟩
  obtain ⟨V, rfl⟩ := exists_clopenIdempotent_eq he
  rw [zeroLocus_clopenIdempotent, compl_inj_iff] at h
  rw [mark_clopenIdempotent_eq_one_iff, ← h]
  have h1 : toPerfectClasses G (primeAt (.mk H) p) = residualClass H :=
    Subtype.ext (toPerfectClasses_primeAt _ _)
  rw [Set.mem_preimage, h1]
  rfl

/-- **`e(U)` is indecomposable if and only if `U` is a component** of `Spec A(G)` (p. 269). -/
theorem isIndecomposableIdempotent_iff_IV_7 {e : LieBurnsideRing G} (he : IsIdempotentElem e)
    {U : Set (PrimeSpectrum (LieBurnsideRing G))}
    (h : PrimeSpectrum.zeroLocus (Ideal.span {e} : Set (LieBurnsideRing G)) = Uᶜ) :
    IsIndecomposableIdempotent e ↔ ∃ x, U = connectedComponent x := by
  have hU : (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum (LieBurnsideRing G))) = U := by
    rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, ← PrimeSpectrum.zeroLocus_span, h, compl_compl]
  rw [isIndecomposableIdempotent_iff_exists_connectedComponent he, hU]

/-- **The idempotents of `A(G)`** correspond bijectively to the open and closed subsets `V` of `Π`;
the idempotent belonging to `V` has the values `φ_H = 1` if `(H_s) ∈ V`, and `φ_H = 0` otherwise. -/
theorem idempotents_IV_7 :
    ∃ e : Clopens (perfectClasses G) ≃ {e : LieBurnsideRing G // IsIdempotentElem e},
      ∀ (V : Clopens (perfectClasses G)) (H : SubgroupSpace G),
        ((∃ c ∈ V, (c : SubgroupClassSpace G) = .mk H.solvableResidual) → mark H (e V).1 = 1) ∧
        ((¬ ∃ c ∈ V, (c : SubgroupClassSpace G) = .mk H.solvableResidual) →
          mark H (e V).1 = 0) := by
  have key (V : Clopens (perfectClasses G)) (H : SubgroupSpace G) :
      (∃ c ∈ V, (c : SubgroupClassSpace G) = .mk H.solvableResidual) ↔ residualClass H ∈ V :=
    ⟨fun ⟨c, hc, h⟩ => (Subtype.ext h : c = residualClass H) ▸ hc, fun h => ⟨_, h, rfl⟩⟩
  refine ⟨idempotentsEquiv G, fun V H => ?_⟩
  rw [key, coe_idempotentsEquiv]
  exact ⟨mark_clopenIdempotent_of_mem, mark_clopenIdempotent_of_notMem⟩

/-- **The components `U(H)` and the idempotents `e_H`** (p. 269): let `H` be a perfect subgroup of
`G` which is not a limit of perfect subgroups not conjugate to `H`. Then
`U(H) = {q(K, p) | (K_s) = (H)}` is open and closed, and a component of `Spec A(G)`, and there is
exactly one idempotent `e_H` such that the complement of `U(H)` is `V(A(G) e_H)`. This idempotent
is indecomposable, and `φ_K(e_H) = 1` if `(K_s) = (H)`, and `φ_K(e_H) = 0` otherwise. -/
theorem perfectIdempotent_IV_7 {H : SubgroupSpace G} (hH : H ∈ perfectSubgroups G)
    (hlim : ¬ ∃ K : ℕ → SubgroupSpace G, (∀ n, K n ∈ perfectSubgroups G ∧
      SubgroupClassSpace.mk (K n) ≠ .mk H) ∧ Tendsto K atTop (𝓝 H)) :
    let U : Set (PrimeSpectrum (LieBurnsideRing G)) :=
      {x | ∃ (K : SubgroupSpace G) (p : PrimeSpectrum ℤ),
        SubgroupClassSpace.mk K.solvableResidual = .mk H ∧ primeAt (.mk K) p = x}
    IsClopen U ∧ (∃ x, U = connectedComponent x) ∧
      ∃! e : LieBurnsideRing G, (IsIdempotentElem e ∧
        PrimeSpectrum.zeroLocus (Ideal.span {e} : Set (LieBurnsideRing G)) = Uᶜ) ∧
        IsIndecomposableIdempotent e ∧ ∀ K : SubgroupSpace G,
          (SubgroupClassSpace.mk K.solvableResidual = .mk H → mark K e = 1) ∧
          (SubgroupClassSpace.mk K.solvableResidual ≠ .mk H → mark K e = 0) := by
  intro U
  have ho := (isOpen_singleton_perfectClasses_iff hG.out hH).2 hlim
  have hi := isIndecomposableIdempotent_classIdempotent _ ho
  have hb : (PrimeSpectrum.basicOpen (classIdempotent _ ho) :
      Set (PrimeSpectrum (LieBurnsideRing G))) = U := coe_basicOpen_classIdempotent _ ho
  have hU : IsClopen U := PrimeSpectrum.isClopen_iff.2 ⟨_, hi.1, hb.symm⟩
  have hz : PrimeSpectrum.zeroLocus (Ideal.span {classIdempotent _ ho} :
      Set (LieBurnsideRing G)) = Uᶜ := by
    rw [← hb, PrimeSpectrum.basicOpen_eq_zeroLocus_compl, PrimeSpectrum.zeroLocus_span,
      compl_compl]
  refine ⟨hU, exists_connectedComponent_eq _ ho, classIdempotent _ ho, ⟨⟨hi.1, hz⟩, hi, fun K =>
    ⟨(mark_classIdempotent_eq_one_iff ho).2, mark_classIdempotent_of_ne ho⟩⟩, fun e he => ?_⟩
  exact (existsUnique_idempotent_IV_7 hU).unique he.1 ⟨hi.1, hz⟩

variable (G) in
/-- **The indecomposable idempotents of `A(G)`** (p. 269): `(H) ↦ e_H` is a bijection from the set
of the conjugacy classes of the perfect subgroups `H` which are not limits of perfect subgroups not
conjugate to `H`, i.e. of the isolated points of `Π`, to the set of the indecomposable idempotents
of `A(G)`. -/
theorem indecomposableIdempotents_IV_7 :
    Function.Bijective (fun c : {c : perfectClasses G // IsOpen {c}} =>
      (⟨classIdempotent c.1 c.2, isIndecomposableIdempotent_classIdempotent c.1 c.2⟩ :
        {e : LieBurnsideRing G // IsIndecomposableIdempotent e})) :=
  bijective_classIdempotent G

/-- **Limits of perfect subgroups** (p. 269): the class of a perfect subgroup `H` is an isolated
point of `Π` if and only if `H` is not a limit of perfect subgroups not conjugate to `H`. -/
theorem isolated_iff_IV_7 {H : SubgroupSpace G} (hH : H ∈ perfectSubgroups G) :
    IsOpen {(⟨.mk H, mk_mem_perfectClasses_iff.2 hH⟩ : perfectClasses G)} ↔
      ¬ ∃ K : ℕ → SubgroupSpace G, (∀ n, K n ∈ perfectSubgroups G ∧
        SubgroupClassSpace.mk (K n) ≠ .mk H) ∧ Tendsto K atTop (𝓝 H) :=
  isOpen_singleton_perfectClasses_iff hG.out hH

omit [T2Space G] in
/-- **Limits of conjugate perfect subgroups**: if the normalizer of the perfect subgroup `H` does
not contain the identity component of `G`, then `H` is the limit of perfect subgroups `K_n ≠ H`
which are conjugate to `H`. Therefore the condition in `perfectIdempotent_IV_7` concerns only
perfect subgroups not conjugate to `H`. -/
theorem limit_conjugate_IV_7 {H : SubgroupSpace G} (hH : H ∈ perfectSubgroups G)
    (h : ¬ Subgroup.connectedComponentOfOne G ≤ Subgroup.normalizer (H.toSubgroup : Set G)) :
    ∃ K : ℕ → SubgroupSpace G, (∀ n, K n ∈ perfectSubgroups G ∧ K n ≠ H ∧
      SubgroupClassSpace.mk (K n) = .mk H) ∧ Tendsto K atTop (𝓝 H) := by
  obtain ⟨g, hg, hlim⟩ := exists_tendsto_smul_ne hG.out h
  refine ⟨fun n => g n • H, fun n => ?_, hlim⟩
  have h1 : SubgroupClassSpace.mk (g n • H) = .mk H := SubgroupClassSpace.mk_smul _ _
  exact ⟨mk_mem_perfectClasses_iff.1 (h1 ▸ mk_mem_perfectClasses_iff.2 hH), hg n, h1⟩

/-- **Proposition IV(7.6)** for the ring `A(G)` of a finite group `G`, considered as a compact Lie
group: `(H) ↦ e_H` is a bijection from the conjugacy classes of the perfect subgroups of `G` to the
indecomposable idempotents of `A(G)`. This holds for each compact Lie group with a discrete space
`Π`, i.e. with finitely many conjugacy classes of perfect subgroups, and in particular for finite
groups (`discreteTopology_perfectClasses_IV_7`). -/
theorem proposition_IV_7_6_lie [DiscreteTopology (perfectClasses G)] :
    Function.Bijective (fun c : perfectClasses G =>
      (⟨classIdempotent c (isOpen_discrete _),
        isIndecomposableIdempotent_classIdempotent c (isOpen_discrete _)⟩ :
          {e : LieBurnsideRing G // IsIndecomposableIdempotent e})) :=
  bijective_classIdempotent_of_discrete G

/-- The space `Π` is discrete if and only if there are only finitely many conjugacy classes of
perfect subgroups, and for a finite group `G` this is the case. -/
theorem discreteTopology_perfectClasses_IV_7 :
    (DiscreteTopology (perfectClasses G) ↔ Finite (perfectClasses G)) ∧
      (Finite G → DiscreteTopology (perfectClasses G)) := by
  have : CompactSpace (perfectClasses G) := isCompact_iff_compactSpace.1
    (((isClosed_perfectSubgroups hG.out).isCompact).image SubgroupClassSpace.continuous_mk)
  refine ⟨⟨fun _ => finite_of_compact_of_discrete, fun _ => inferInstance⟩, fun _ => ?_⟩
  have := discreteTopology_subgroupClassSpace (G := G)
  infer_instance

/-- **Geometric idempotents** (p. 269): if `X` is a finite `G`-complex such that `X^H` is empty or
contractible for all closed subgroups `H` of `G`, then `[X] ∈ A(G)` is an idempotent. -/
theorem isIdempotentElem_of_IV_7 (X : FiniteGComplex G)
    (h : ∀ H : SubgroupSpace G, IsEmpty (fixedSubMulAction H.toSubgroup X.space) ∨
      ContractibleSpace (fixedSubMulAction H.toSubgroup X.space)) : IsIdempotentElem (of X) :=
  isIdempotentElem_ofGENR (.ofFiniteGComplex hG.out X) h

end TomDieck
