module

public import TopComb.Cech.OrbitCohomology
public import Mathlib.Order.Zorn
public import Mathlib.Topology.LocallyFinite

/-!
# Minimal invariant subcovers

Bredon, *Introduction to Compact Transformation Groups*, Exercise III.6 (p. 167): a locally finite
`G`-covering `𝒰` of a `G`-space `X` has a minimal invariant subcover
(`Cech.GCovering.exists_isMinimal`), by Zorn's lemma: by local finiteness a point lies in only
finitely many members, so the intersection of a chain of invariant subcovers covers. If `𝒰` is
minimal, distinct orbits of members have distinct images in `X/G`
(`Cech.GCovering.injective_orbitSet`), so `K(𝒰)/G` is isomorphic to the nerve of the
self-indexed covering `𝒰_G = {π(U)}` of `X/G`, `Cech.GCovering.orbitCovering 𝒰`
(`Cech.GCovering.nerve_quotient_iso_orbitCovering`).
-/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex
open scoped Pointwise

namespace TopComb.Cech

universe u

namespace GCovering

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  (𝒰 : GCovering G X)

/-- **The invariant subcover** of a `G`-covering on an invariant subcollection that covers. -/
def subcover (S : Set (Set X)) (hS : S ⊆ 𝒰.sets) (hinv : ∀ g : G, ∀ U ∈ S, g • U ∈ S)
    (hcov : ⋃₀ S = univ) : GCovering G X where
  sets := S
  isOpen U hU := 𝒰.isOpen U (hS hU)
  sUnion_eq := hcov
  smul_mem := hinv
  eq_of_inter g U hU := 𝒰.eq_of_inter g U (hS hU)

/-- **Minimal `G`-coverings** (Bredon, Exercise III.6): no proper invariant subcollection covers
`X`. -/
def IsMinimal : Prop :=
  ∀ 𝒲 : GCovering G X, 𝒲.sets ⊆ 𝒰.sets → 𝒲.sets = 𝒰.sets

/-- **Existence of minimal invariant subcovers** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise III.6, p. 167): a locally finite `G`-covering has a minimal invariant
subcover. -/
theorem exists_isMinimal (h : LocallyFinite fun U : 𝒰.sets => (U : Set X)) :
    ∃ 𝒱 : GCovering G X, 𝒱.sets ⊆ 𝒰.sets ∧ 𝒱.IsMinimal := by
  let 𝒮 : Set (Set (Set X)) :=
    {S | S ⊆ 𝒰.sets ∧ (∀ g : G, ∀ U ∈ S, g • U ∈ S) ∧ ⋃₀ S = univ}
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → ∃ lb ∈ 𝒮, ∀ s ∈ c, lb ⊆ s := by
    intro c hc hch
    rcases c.eq_empty_or_nonempty with rfl | ⟨S₁, hS₁⟩
    · exact ⟨𝒰.sets, ⟨subset_rfl, 𝒰.smul_mem, 𝒰.sUnion_eq⟩, fun _ h => h.elim⟩
    refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem hS₁).trans (hc hS₁).1,
      fun g U hU => mem_sInter.mpr fun S hS => (hc hS).2.1 g U (mem_sInter.mp hU S hS),
      eq_univ_of_forall fun x => ?_⟩, fun S hS => sInter_subset_of_mem hS⟩
    let F : Set (Set X) := {U | U ∈ 𝒰.sets ∧ x ∈ U}
    have hF : F.Finite := by
      have := (h.point_finite x).image (fun U : 𝒰.sets => (U : Set X))
      refine this.subset fun U hU => ⟨⟨U, hU.1⟩, hU.2, rfl⟩
    have hfin : ((fun S => S ∩ F) '' c).Finite :=
      hF.finite_subsets.subset fun _ ⟨S, _, hS⟩ => hS ▸ inter_subset_right
    obtain ⟨S₀, hS₀, hmin⟩ := Set.Finite.exists_minimalFor' (fun S => S ∩ F) c hfin ⟨S₁, hS₁⟩
    have hne : ∀ S ∈ c, (S ∩ F).Nonempty := fun S hS => by
      have hx : x ∈ ⋃₀ S := (hc hS).2.2 ▸ mem_univ x
      obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
      exact ⟨U, hU, (hc hS).1 hU, hxU⟩
    obtain ⟨U, hU, hUF⟩ := hne S₀ hS₀
    refine mem_sUnion.mpr ⟨U, mem_sInter.mpr fun S hS => ?_, hUF.2⟩
    rcases hch.total hS hS₀ with hle | hle
    · exact (hmin hS (inter_subset_inter_left F hle) ⟨hU, hUF⟩).1
    · exact hle hU
  obtain ⟨m, ⟨hm𝒰, hminv, hmcov⟩, hmin⟩ := zorn_superset 𝒮 hchain
  refine ⟨𝒰.subcover m hm𝒰 hminv hmcov, hm𝒰, fun 𝒲 h𝒲 => subset_antisymm h𝒲 ?_⟩
  exact hmin ⟨h𝒲.trans hm𝒰, 𝒲.smul_mem, 𝒲.sUnion_eq⟩ h𝒲

variable {𝒰}

/-- **Distinct orbits of members of a minimal `G`-covering have distinct images** `U* = π(U)` in
the orbit space: otherwise the members of one orbit could be removed. -/
theorem injective_orbitSet (h𝒰 : 𝒰.IsMinimal) : Function.Injective 𝒰.orbitSet := by
  intro o₁ o₂ he
  induction o₁ using Quotient.inductionOn with | h U =>
  induction o₂ using Quotient.inductionOn with | h V =>
  by_contra hne
  simp only [orbitSet_mk] at he
  have hUV : ∀ g : G, g • V.val ∉ {W | ∃ k : G, W = k • U.val} := by
    rintro g ⟨k, hk⟩
    refine hne (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨k⁻¹ * g, Vertex.ext ?_⟩))
    change (k⁻¹ * g) • V.val = U.val
    rw [mul_smul, hk, inv_smul_smul]
  let S : Set (Set X) := 𝒰.sets \ {W | ∃ k : G, W = k • U.val}
  have hS : S ⊆ 𝒰.sets := sdiff_subset
  have hinv : ∀ g : G, ∀ W ∈ S, g • W ∈ S := by
    rintro g W ⟨hW, hWU⟩
    refine ⟨𝒰.smul_mem g W hW, fun ⟨k, hk⟩ => hWU ⟨g⁻¹ * k, ?_⟩⟩
    rw [mul_smul, ← hk, inv_smul_smul]
  have hcov : ⋃₀ S = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨W, hW, hxW⟩ := 𝒰.exists_mem x
    by_cases hWU : ∃ k : G, W = k • U.val
    · obtain ⟨k, rfl⟩ := hWU
      have hx : Quotient.mk (MulAction.orbitRel G X) (k⁻¹ • x) ∈
          Quotient.mk (MulAction.orbitRel G X) '' V.val :=
        he ▸ ⟨k⁻¹ • x, (mem_smul_set_iff_inv_smul_mem).mp hxW, rfl⟩
      obtain ⟨y, hyV, hy⟩ := hx
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hy)
      refine mem_sUnion.mpr ⟨(k * g⁻¹) • V.val, ⟨𝒰.smul_mem _ _ V.mem, hUV _⟩, ?_⟩
      have hg' : g • k⁻¹ • x = y := hg
      rw [mul_smul, show x = k • g⁻¹ • y by rw [← hg', inv_smul_smul, smul_inv_smul]]
      exact smul_mem_smul_set (smul_mem_smul_set hyV)
    · exact mem_sUnion.mpr ⟨W, ⟨hW, hWU⟩, hxW⟩
  have hSeq : S = 𝒰.sets := h𝒰 (𝒰.subcover S hS hinv hcov) hS
  have hU : U.val ∈ S := hSeq ▸ U.mem
  exact hU.2 ⟨1, (one_smul G U.val).symm⟩

variable [ContinuousConstSMul G X]

theorem surjective_orbitVertex : Function.Surjective 𝒰.orbitVertex := by
  rintro ⟨_, ⟨o, rfl⟩, _⟩
  exact ⟨o, rfl⟩

/-- **The vertices of `K(𝒰)/G` and of `K(𝒰_G)`** for a minimal `G`-covering `𝒰`: the orbit of
`U` goes to `U* = π(U)` (`Cech.GCovering.orbitVertex`), on the self-indexed covering
`𝒰_G = Cech.GCovering.orbitCovering 𝒰`. -/
def orbitCoveringVertexEquiv (h𝒰 : 𝒰.IsMinimal) :
    MulAction.orbitRel.Quotient G 𝒰.Vertex ≃ 𝒰.orbitCovering.Vertex :=
  Equiv.ofBijective 𝒰.orbitVertex ⟨fun _ _ he =>
    injective_orbitSet h𝒰 (congrArg Vertex.val he), surjective_orbitVertex⟩

@[simp]
theorem orbitCoveringVertexEquiv_val (h𝒰 : 𝒰.IsMinimal)
    (o : MulAction.orbitRel.Quotient G 𝒰.Vertex) :
    (orbitCoveringVertexEquiv h𝒰 o).val = 𝒰.orbitSet o :=
  rfl

/-- **Exercise III.6**, second part (Bredon, *Introduction to Compact Transformation Groups*,
p. 167): if `𝒰` is a minimal `G`-covering, then `K(𝒰)/G ≅ K(𝒰_G)` with `𝒰_G` self-indexed. The
orbit of `U` goes to `U* = π(U)`, and a finite set of orbits is a face of `K(𝒰)/G` iff its image
is a face of the nerve of `𝒰_G`. -/
theorem nerve_quotient_iso_orbitCovering (h𝒰 : 𝒰.IsMinimal)
    (s : Finset (MulAction.orbitRel.Quotient G 𝒰.Vertex)) :
    s ∈ 𝒰.nerve.quotient G ↔
      s.map (orbitCoveringVertexEquiv h𝒰).toEmbedding ∈ 𝒰.orbitCovering.nerve := by
  rw [nerve_quotient_eq_orbitNerve, mem_orbitNerve, mem_nerve, Finset.map_nonempty]
  refine and_congr_right fun _ => ?_
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, iInter_exists, biInter_and',
    iInter_iInter_eq_right, orbitCoveringVertexEquiv_val]

end GCovering

end TopComb.Cech
