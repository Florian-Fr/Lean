module

public import TopComb.CompactLie.HomogeneousEuler
public import TopComb.CompactLie.WeylEuler
import TopComb.CompactLie.LieBridge
import TopComb.CW.FiniteCWTypeUniverse
import TopComb.Evasive.FixedPoints

/-!
# The Euler characteristic of homogeneous spaces of maximal rank

Let `G` be a compact Lie group with a maximal torus `T`, and let `K` be a closed subgroup that
contains `T`. The Euler characteristic of `G ⧸ K` in singular homology is the number of the cosets
of `N(T) ∩ K` in the normalizer `N(T)` (`TopComb.eulerChar_quotient_eq_relIndex_normalizer`; Hopf
and Samelson; Lemma 3.9 of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps*, p. 72; T. tom Dieck, *Transformation Groups*, Exercise 4 of IV.(4.15), p. 256).

The formula for the Euler characteristic in Čech cohomology is
`TopComb.eulerChar_quotient_eq_relIndex`. The two numbers agree since `G ⧸ K` is a compact Euclidean
neighbourhood retract of finite CW type. A group in an arbitrary universe is replaced by an
isomorphic closed subgroup of an orthogonal group.
-/

public section

open Set TauCeti TauCeti.Lie Topology
open scoped ContDiff Manifold

namespace TopComb

/-- An isomorphism of topological groups induces homeomorphisms of coset spaces. -/
theorem exists_homeomorph_quotient_map {G G' : Type*} [Group G] [TopologicalSpace G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    (e : G ≃ₜ* G') (K : Subgroup G) :
    Nonempty (G ⧸ K ≃ₜ G' ⧸ K.map e.toMulEquiv.toMonoidHom) := by
  have hm {a b : G} : e a⁻¹ * e b ∈ K.map e.toMulEquiv.toMonoidHom ↔ a⁻¹ * b ∈ K := by
    rw [← map_mul]
    exact Subgroup.mem_map_iff_mem (f := e.toMulEquiv.toMonoidHom) e.injective
  have hc : Continuous fun g : G ↦ (e g : G' ⧸ K.map e.toMulEquiv.toMonoidHom) :=
    QuotientGroup.continuous_mk.comp e.continuous
  have hq : IsOpenQuotientMap fun g : G ↦ (e g : G' ⧸ K.map e.toMulEquiv.toMonoidHom) :=
    (QuotientGroup.isOpenQuotientMap_mk).comp e.toHomeomorph.isOpenQuotientMap
  let f : G ⧸ K → G' ⧸ K.map e.toMulEquiv.toMonoidHom :=
    Quotient.lift (fun g : G ↦ (e g : G' ⧸ K.map e.toMulEquiv.toMonoidHom)) fun a b h ↦
      QuotientGroup.eq.2 (by rw [← map_inv]; exact hm.2 (QuotientGroup.leftRel_apply.1 h))
  have hf : Continuous f := continuous_quot_lift _ hc
  have hi : Function.Injective f := by
    intro x y h
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    exact QuotientGroup.eq.2 (hm.1 (by rw [map_inv]; exact QuotientGroup.eq.1 h))
  have ho : IsOpenMap f := fun U hU ↦ by
    have : f '' U = (fun g : G ↦ (e g : G' ⧸ K.map e.toMulEquiv.toMonoidHom)) ''
        ((QuotientGroup.mk : G → G ⧸ K) ⁻¹' U) := by
      conv_lhs => rw [← image_preimage_eq U QuotientGroup.mk_surjective, ← image_comp]
      rfl
    rw [this]
    exact hq.isOpenMap _ (hU.preimage QuotientGroup.continuous_mk)
  exact ⟨(Equiv.ofBijective f ⟨hi, fun y ↦ by
    obtain ⟨g, rfl⟩ := hq.surjective y
    exact ⟨g, rfl⟩⟩).toHomeomorphOfContinuousOpen hf ho⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {T K : Subgroup G}

include I

/-- **The Euler characteristic of `G ⧸ K` for `K` of maximal rank.** Let `G` be a compact Lie group,
`T` a maximal torus of `G` and `K` a closed subgroup that contains `T`. Then
`χ(G ⧸ K) = [N(T) : N(T) ∩ K]`. See Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps*, Lemma 3.9 (p. 72). -/
theorem eulerChar_quotient_eq_relIndex_normalizer (hT : IsMaximalTorus T)
    (hK : IsClosed (K : Set G)) (ht : T ≤ K) :
    haveI := finiteCWType_quotient I hK
    eulerChar (G ⧸ K) = K.relIndex (Subgroup.normalizer (T : Set G)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have : T2Space G := hG.1
  have := finiteCWType_quotient I hK
  obtain ⟨n, L, hL, ⟨e⟩⟩ := isFiniteDimRealLieGroup_iff_exists_orthogonal.1 hG
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  have hLg := isFiniteDimRealLieGroup_of_isClosed hL
  let K' := K.map e.toMulEquiv.toMonoidHom
  have hK' : IsClosed (K' : Set L) := e.toHomeomorph.isClosedMap _ hK
  have hT' : IsMaximalTorus (T.map e.toMulEquiv.toMonoidHom) :=
    hT.map_mulEquiv e.toMulEquiv e.continuous e.symm.continuous
  obtain ⟨a⟩ := exists_homeomorph_quotient_map e K
  have : FiniteCWType (L ⧸ K') := by
    obtain ⟨_, d, _, h⟩ := hLg
    have : LieGroup (𝓡 d) ∞ L := h
    exact finiteCWType_quotient (𝓡 d) hK'
  have h : IsENR (L ⧸ K') := (CompactGENR.orbit hLg K' hK').isGENR.isENR
  rw [eulerChar_eq_of_homeomorph a, ← h.cechEulerChar_eq_eulerChar,
    eulerChar_quotient_eq_relIndex hLg hT' hK' (Subgroup.map_mono ht)]
  have hN := Subgroup.map_equiv_normalizer_eq T e.toMulEquiv
  have := Subgroup.relIndex_map_map_of_injective (f := e.toMulEquiv.toMonoidHom) K
    (Subgroup.normalizer (T : Set G)) e.injective
  rw [hN] at this
  exact_mod_cast this

end TopComb
