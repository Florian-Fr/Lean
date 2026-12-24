module

public import TopComb.EquivariantHomotopy.FamilyHomology.Orbits
public import TopComb.EquivariantHomotopy.FamilyHomology.Relative
public import TopComb.TransformationGroups.FamilyJoin.Classifying
public import TopComb.TransformationGroups.ClosedSubgroupInduction

/-!
# Detecting isomorphisms of homology theories on adjacent families

Let `t : h → k` be a natural transformation of additive equivariant homology theories for a
compact Lie group `G`. Suppose that for every closed subgroup `K` there is a pair of `G`-spaces
`E = (E₁, E₂)` such that `G/K` has a `G`-map to `E₁`, such that `E₂` is numerable for the family
of proper closed subgroups of the conjugates of `K`, and such that `t` is an isomorphism on
`E × (X, ∅)` for every `X`. Then `t` is an isomorphism (`GHomologyTheory.Hom.isIsoOn_of_adjacent`).
The proof is an induction over the closed subgroups of `G`, which satisfy the descending chain
condition: `t` is an isomorphism on all `G`-spaces over `G/K`. For such a `G`-space `Y` the theory
`h_q(E₂ × Y)` is known by induction, so `h_q(E₁ × Y)` is known by the five lemma, and `Y` is a
retract of `E₁ × Y`. For `K = G` every `G`-space lies over `G/K`.

* `subconjugateFamily K`, `properSubconjugateFamily K`: the closed subgroups which are contained in
  a conjugate of `K`, respectively properly contained in a conjugate of `K`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

universe v u

section Families

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The closed subgroups `L` of `G` with `g⁻¹ L g ⊆ K` for some `g ∈ G`. -/
def subconjugateFamily (K : Subgroup G) : Set (Subgroup G) :=
  {L | IsClosed (L : Set G) ∧ ∃ g : G, ∀ l ∈ L, g⁻¹ * l * g ∈ K}

/-- The closed subgroups `L` of `G` with `g⁻¹ L g ⊂ K`, a proper inclusion, for some `g ∈ G`. -/
def properSubconjugateFamily (K : Subgroup G) : Set (Subgroup G) :=
  {L | IsClosed (L : Set G) ∧ ∃ g : G, (∀ l ∈ L, g⁻¹ * l * g ∈ K) ∧ ∃ k ∈ K, g * k * g⁻¹ ∉ L}

theorem properSubconjugateFamily_subset (K : Subgroup G) :
    properSubconjugateFamily K ⊆ subconjugateFamily K :=
  fun _ ⟨hc, g, h, _⟩ => ⟨hc, g, h⟩

theorem self_mem_subconjugateFamily {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    K ∈ subconjugateFamily K :=
  ⟨hK, 1, fun l hl => by simpa using hl⟩

/-- For `g⁻¹ L g ⊆ K` the `G`-map `G/L → G/K`, `x L ↦ x g K`. -/
def orbitMapOfConj {L K : Subgroup G} [IsTopologicalGroup G] (g : G)
    (h : ∀ l ∈ L, g⁻¹ * l * g ∈ K) : EquivariantMap G (G ⧸ L) (G ⧸ K) where
  toFun := Quotient.lift (fun x : G => ((x * g : G) : G ⧸ K)) fun a b hab => by
    rw [QuotientGroup.eq]
    have := h _ (QuotientGroup.leftRel_apply.1 hab)
    simpa [mul_assoc] using this
  continuous_toFun := Continuous.quotient_lift
    (QuotientGroup.continuous_mk.comp (continuous_mul_const g)) _
  map_smul' a x := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    change ((a * x * g : G) : G ⧸ K) = ((a * (x * g) : G) : G ⧸ K)
    rw [mul_assoc]

end Families

namespace GHomologyTheory.Hom

variable {G : Type u} [Group G] [TopologicalSpace G] {h k : GHomologyTheory.{v} G} (t : Hom h k)

/-- The step of the induction: if `t` is an isomorphism on all `G`-spaces over `E₂` and on
`(E₁, E₂) × (Y, ∅)` for all `Y`, then on all `G`-spaces over `E₁`. -/
theorem isIsoOver_carrier {E : GTopPair G} (h₂ : t.IsIsoOver E.sub)
    (hE : ∀ (Y : Type u) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y],
      t.IsIsoOn (GTopPair.prodPair E (GTopPair.ofSpace Y))) : t.IsIsoOver E.carrier := by
  intro Y _ _ _ f
  let P : GTopPair G := GTopPair.prodPair E (GTopPair.ofSpace Y)
  have h1 : t.IsIsoOn (GTopPair.ofSpace P.sub) := h₂ _
    ⟨⟨fun p : GTopPair.prodSub E (GTopPair.ofSpace Y) => ⟨p.1.1, p.2.resolve_right fun h => h⟩,
      by fun_prop⟩, fun _ _ => rfl⟩
  have h2 : t.IsIsoOn (GTopPair.ofSpace P.carrier) := t.isIsoOn_space h1 (hE Y)
  let i : EquivariantMap G Y P.carrier :=
    ⟨⟨fun y => (f y, y), f.continuous.prodMk continuous_id⟩,
      fun g y => Prod.ext (f.map_smul g y) rfl⟩
  let r : EquivariantMap G P.carrier Y := ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl⟩
  refine h2.of_retract (GTopPair.ofMap i) (GTopPair.ofMap r) ?_
  rw [show GTopPair.ofMap i ≫ GTopPair.ofMap r = 𝟙 _ from GTopPair.hom_ext fun _ => rfl]
  exact .refl _

/-- **Detection of isomorphisms on adjacent families.** Let `G` be a compact Lie group and
`t : h → k` a natural transformation of additive equivariant homology theories. Suppose that for
every closed subgroup `K` there is a pair `E = (E₁, E₂)` of `G`-spaces with a `G`-map `G/K → E₁`,
such that `E₂` is numerable for the family of closed subgroups properly contained in a conjugate of
`K` and such that `t` is an isomorphism on `(E₁, E₂) × (Y, ∅)` for every `G`-space `Y`. Then `t` is
an isomorphism on every pair of `G`-spaces. -/
theorem isIsoOn_of_adjacent [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hh : h.IsAdditive) (hk : k.IsAdditive)
    (ht : ∀ K : Subgroup G, IsClosed (K : Set G) → ∃ E : GTopPair G,
      Nonempty (EquivariantMap G (G ⧸ K) E.carrier) ∧
      IsFamilyNumerable (properSubconjugateFamily K) E.sub ∧
      ∀ (Y : Type u) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y],
        t.IsIsoOn (GTopPair.prodPair E (GTopPair.ofSpace Y))) (P : GTopPair G) : t.IsIsoOn P := by
  have := hG.isTopologicalGroup
  have key : ∀ K : Subgroup G, IsClosed (K : Set G) → t.IsIsoOver (G ⧸ K) := by
    intro K hK
    induction K using (wellFounded_isClosed_lt hG).induction with
    | _ K ih =>
      obtain ⟨E, ⟨f⟩, hE₂, hE⟩ := ht K hK
      refine (t.isIsoOver_carrier (isIsoOver_of_isFamilyNumerable hh hk ?_ hE₂) hE).of_map f
      rintro L ⟨hL, g, hg, c, hc, hcL⟩
      -- the conjugate `M = g⁻¹ L g` is a proper closed subgroup of `K`
      let M : Subgroup G := L.comap (MulAut.conj g).toMonoidHom
      have hM : ∀ m, m ∈ M ↔ g * m * g⁻¹ ∈ L := fun m => Iff.rfl
      have hMc : IsClosed (M : Set G) :=
        hL.preimage (by fun_prop : Continuous fun m : G => g * m * g⁻¹)
      have hMK : M < K := by
        refine lt_of_le_of_ne (fun m hm => ?_) fun he => hcL ((hM c).1 (he ▸ hc))
        simpa [mul_assoc] using hg _ ((hM m).1 hm)
      refine (ih M ⟨hMc, hMK⟩ hMc).of_map (orbitMapOfConj g fun l hl => (hM _).2 ?_)
      simpa [mul_assoc] using hl
  let c : EquivariantMap G P.carrier (G ⧸ (⊤ : Subgroup G)) :=
    ⟨⟨fun _ => ((1 : G) : G ⧸ (⊤ : Subgroup G)), continuous_const⟩, fun g _ =>
      Subsingleton.elim (h := QuotientGroup.subsingleton_quotient_top) _ _⟩
  exact (key ⊤ isClosed_univ).isIsoOn c

end GHomologyTheory.Hom

end TopComb
