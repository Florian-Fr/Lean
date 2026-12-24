module

public import TopComb.EquivariantHomotopy.FamilyHomology.Adjacent
public import TopComb.EquivariantHomotopy.FamilyHomology.FamilyPair

/-!
# Detecting isomorphisms of homology theories by adjacent pairs of families

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section II.7. Let `G` be a compact Lie
group.

* `not_conj_lt_self`: a closed subgroup of `G` is not conjugate to a proper subgroup of itself;
* `subconjugateFamily_diff`: the closed subgroups subconjugate to `K`, without those properly
  subconjugate to `K`, are the conjugates of `K`;
* `GHomologyTheory.Hom.isIsoOn_of_isFamilyPair`: a natural transformation `t : h → k` of additive
  homology theories is an isomorphism if for every closed subgroup `K` the transformation
  `t[𝔉₁, 𝔉₂]` is one for these two families, on the pairs `(X, ∅)`.
-/

@[expose] public section

open CategoryTheory Set

namespace TopComb

universe v u

section Families

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The conjugate `g⁻¹ K g`, as the subgroup of all `m` with `g m g⁻¹ ∈ K`. -/
abbrev conjPreimage (g : G) (K : Subgroup G) : Subgroup G :=
  K.comap (MulAut.conj g).toMonoidHom

omit [TopologicalSpace G] in
theorem mem_conjPreimage {g : G} {K : Subgroup G} {m : G} :
    m ∈ conjPreimage g K ↔ g * m * g⁻¹ ∈ K :=
  Iff.rfl

theorem isClosed_conjPreimage [IsTopologicalGroup G] (g : G) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) : IsClosed (conjPreimage g K : Set G) :=
  hK.preimage (by fun_prop : Continuous fun m : G => g * m * g⁻¹)

/-- **A closed subgroup of a compact Lie group is not conjugate to a proper subgroup of itself.** -/
theorem not_conj_lt_self [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (g : G) {K : Subgroup G} (hK : IsClosed (K : Set G)) : ¬ conjPreimage g K < K := by
  have := hG.isTopologicalGroup
  induction K using (wellFounded_isClosed_lt hG).induction with
  | _ K ih =>
    intro hlt
    refine ih _ ⟨isClosed_conjPreimage g hK, hlt⟩ (isClosed_conjPreimage g hK) ?_
    refine lt_of_le_of_ne (Subgroup.comap_mono hlt.le) fun he => hlt.ne ?_
    exact Subgroup.comap_injective (MulAut.conj g).surjective he

/-- The closed subgroups subconjugate to `K`, without those properly subconjugate to `K`, are the
conjugates of `K`. -/
theorem subconjugateFamily_diff [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    subconjugateFamily K \ properSubconjugateFamily K = {L | ∃ g : G, L = conjPreimage g K} := by
  have := hG.isTopologicalGroup
  ext L
  constructor
  · rintro ⟨⟨hL, g, hg⟩, hn⟩
    refine ⟨g⁻¹, Subgroup.ext fun l => ?_⟩
    rw [mem_conjPreimage, inv_inv]
    refine ⟨hg l, fun hl => ?_⟩
    by_contra h
    exact hn ⟨hL, g, hg, _, hl, by simpa [mul_assoc] using h⟩
  · rintro ⟨g, rfl⟩
    refine ⟨⟨isClosed_conjPreimage g hK, g⁻¹, fun l hl => by simpa using hl⟩, ?_⟩
    rintro ⟨-, a, ha, k, hk, hk'⟩
    refine not_conj_lt_self hG (g * a) hK ?_
    refine lt_of_le_of_ne (fun m hm => ?_) fun he => ?_
    · have h1 := ha (a * m * a⁻¹) (by
        rw [mem_conjPreimage]
        have := mem_conjPreimage.1 hm
        simpa [mul_assoc] using this)
      simpa [mul_assoc] using h1
    · refine hk' ?_
      have h2 : k ∈ conjPreimage (g * a) K := by
        rw [he]
        exact hk
      have := mem_conjPreimage.1 h2
      rw [mem_conjPreimage]
      simpa [mul_assoc] using this

/-- The subconjugates of `K` form a family closed under subconjugation. -/
theorem mem_subconjugateFamily_of_subconj {K L M : Subgroup G} (hM : IsClosed (M : Set G))
    (hL : L ∈ subconjugateFamily K) {g : G} (hg : ∀ m ∈ M, g⁻¹ * m * g ∈ L) :
    M ∈ subconjugateFamily K := by
  obtain ⟨-, a, ha⟩ := hL
  refine ⟨hM, g * a, fun m hm => ?_⟩
  have := ha _ (hg m hm)
  simpa [mul_assoc] using this

/-- The proper subconjugates of `K` form a family closed under subconjugation. -/
theorem mem_properSubconjugateFamily_of_subconj {K L M : Subgroup G} (hM : IsClosed (M : Set G))
    (hL : L ∈ properSubconjugateFamily K) {g : G} (hg : ∀ m ∈ M, g⁻¹ * m * g ∈ L) :
    M ∈ properSubconjugateFamily K := by
  obtain ⟨-, a, ha, k, hk, hk'⟩ := hL
  refine ⟨hM, g * a, fun m hm => ?_, k, hk, fun h => hk' ?_⟩
  · have := ha _ (hg m hm)
    simpa [mul_assoc] using this
  · have := hg _ h
    simpa [mul_assoc] using this

end Families

namespace GHomologyTheory.Hom

variable {G : Type u} [Group G] [TopologicalSpace G] {h k : GHomologyTheory.{v} G} (t : Hom h k)

/-- **Detection of isomorphisms by adjacent families.** Let `t : h → k` be a natural transformation
of additive equivariant homology theories for a compact Lie group `G`. Suppose that for every
closed subgroup `K` there is a pair of classifying spaces `E = (E𝔉₁, E𝔉₂)` for the families `𝔉₁` of
subconjugates and `𝔉₂` of proper subconjugates of `K` such that `t` is an isomorphism on
`E × (X, ∅)` for every `G`-space `X`. Then `t` is an isomorphism. -/
theorem isIsoOn_of_isFamilyPair [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hh : h.IsAdditive) (hk : k.IsAdditive)
    (ht : ∀ K : Subgroup G, IsClosed (K : Set G) → ∃ E : GTopPair G,
      IsFamilyPair (subconjugateFamily K) (properSubconjugateFamily K) E ∧
      ∀ (Y : Type u) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y],
        t.IsIsoOn (GTopPair.prodPair E (GTopPair.ofSpace Y))) (P : GTopPair G) : t.IsIsoOn P :=
  t.isIsoOn_of_adjacent hG hh hk (fun K hK => by
    obtain ⟨E, hE, htE⟩ := ht K hK
    exact ⟨E, hE.space.nonempty_map (isFamilyNumerable_quotient (self_mem_subconjugateFamily hK)),
      hE.sub.isFamilyNumerable, htE⟩) P

end GHomologyTheory.Hom

end TopComb
