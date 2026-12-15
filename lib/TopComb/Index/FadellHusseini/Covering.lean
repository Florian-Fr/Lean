module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Maps.OpenQuotient
public import Mathlib.Topology.Constructions

@[expose] public section

/-!
# Quotient covering maps: products and change of group

* `IsQuotientCoveringMap.of_monoidHom`: a quotient covering map for `G` is one for `H` when `H`
  acts through an isomorphism `H ≃ G`.
* `IsQuotientCoveringMap.pi`: a finite product of quotient covering maps `qᵢ` for groups `Gᵢ` is
  a quotient covering map for `∏ Gᵢ`, acting coordinatewise.
-/

namespace TopComb

open Topology

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {q : E → B}

/-- **Change of group.** If `H` acts on `E` through a bijective homomorphism `φ : H → G`, a quotient
covering map for `G` is one for `H`. -/
theorem IsQuotientCoveringMap.of_monoidHom {G H : Type*} [Group G] [Group H] [MulAction G E]
    [MulAction H E] (hq : IsQuotientCoveringMap q G) (φ : H →* G) (hφ : Function.Bijective φ)
    (hsmul : ∀ (h : H) (x : E), h • x = φ h • x) : IsQuotientCoveringMap q H where
  toIsQuotientMap := hq.toIsQuotientMap
  continuous_const_smul h := by
    simp_rw [hsmul]
    exact hq.toContinuousConstSMul.continuous_const_smul (φ h)
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    rw [hq.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨h, rfl⟩ := hφ.2 g
      exact ⟨h, (hsmul h e₂).trans hg⟩
    · rintro ⟨h, hh⟩
      exact ⟨φ h, (hsmul h e₂).symm.trans hh⟩
  disjoint e := by
    obtain ⟨U, hU, hd⟩ := hq.disjoint e
    refine ⟨U, hU, fun h hh => hφ.1 ((hd (φ h) ?_).trans (map_one φ).symm)⟩
    simpa only [hsmul] using hh

/-- **Products.** For a finite family of quotient covering maps `qᵢ : Eᵢ → Bᵢ` for groups `Gᵢ`,
the product map is a quotient covering map for `∏ Gᵢ` acting coordinatewise. -/
theorem IsQuotientCoveringMap.pi {ι : Type*} [Finite ι] {E B G : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (B i)] [∀ i, Group (G i)]
    [∀ i, MulAction (G i) (E i)] {q : ∀ i, E i → B i}
    (hq : ∀ i, IsQuotientCoveringMap (q i) (G i)) :
    IsQuotientCoveringMap (Pi.map q) (∀ i, G i) where
  toIsQuotientMap := by
    have h (i : ι) : IsOpenQuotientMap (q i) :=
      ⟨(hq i).surjective, (hq i).continuous, (hq i).isLocalHomeomorph.isOpenMap⟩
    exact (IsOpenQuotientMap.piMap h).isQuotientMap
  continuous_const_smul g := by
    refine continuous_pi fun i => ?_
    exact ((hq i).toContinuousConstSMul.continuous_const_smul (g i)).comp (continuous_apply i)
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    constructor
    · intro h
      have hi (i : ι) : ∃ g : G i, g • e₂ i = e₁ i :=
        ((hq i).apply_eq_iff_mem_orbit.mp (congrFun h i))
      choose g hg using hi
      exact ⟨g, funext hg⟩
    · rintro ⟨g, rfl⟩
      funext i
      exact (hq i).apply_eq_iff_mem_orbit.mpr ⟨g i, rfl⟩
  disjoint e := by
    have hi (i : ι) := (hq i).disjoint (e i)
    choose U hU hd using hi
    refine ⟨Set.pi Set.univ U, set_pi_mem_nhds Set.finite_univ fun i _ => hU i, fun g hg => ?_⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hgy⟩ := hg
    funext i
    exact hd i (g i) ⟨g i • y i, ⟨y i, hy i (Set.mem_univ i), rfl⟩, hgy i (Set.mem_univ i)⟩

end TopComb
