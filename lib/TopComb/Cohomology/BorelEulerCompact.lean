module

public import TopComb.Cohomology.BorelEulerUniversal
public import TopComb.Cohomology.BorelOrbitSlice

/-!
# The degree theorem for a compact target without fixed points

A finite group acting freely on a compact Hausdorff space has a finite cover by invariant
open sets that admit maps to the regular orbit. For a cyclic group of prime order this
discharges the finite `S`-type hypothesis of the empty-fixed-set degree theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Topology Set

namespace TopComb.BorelEuler

open BorelCyclicDegrees Volovikov.Periodicity
open CyclicCohomologyRing (Coh)

section OpenSlices

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- An open neighborhood whose different translates do not meet. -/
lemma disjoint_neighborhood [Finite G] [T2Space X] (x : X)
    (hx : ∀ g : G, g • x = x → g = 1) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ (g : G) (y : X), y ∈ U → g • y ∈ U → g = 1 :=
  OrbitCover.separated x ⊥ hx

/-- Saturate a slice and map each translate to its coset. -/
lemma exists_orbit_neighborhood (x : X) (U : Set X) (hU : IsOpen U) (hx : x ∈ U)
    (hd : ∀ (g : G) (y : X), y ∈ U → g • y ∈ U → g = 1) :
    ∃ V : SubMulAction G X, IsOpen (V : Set X) ∧ x ∈ V ∧
      Nonempty (EquivariantMap G V (DiscreteOrbit (⊥ : Subgroup G))) :=
  OrbitCover.neighborhood x ⊥ U hU hx hd

/-- Compactness reduces an open cover by such saturated slices to finitely many. -/
theorem finiteType_of_free [Finite G] [T2Space X] [CompactSpace X]
    {K : Type} [CommRing K] {S : Set (BorelClass G K)}
    (hbot : (⊥ : Subgroup G) ∈ borelFamily K S)
    (hfree : ∀ (x : X) (g : G), g • x = x → g = 1) : IsFiniteSType K S X := by
  classical
  have h (x : X) : ∃ V : SubMulAction G X, IsOpen (V : Set X) ∧ x ∈ V ∧
      Nonempty (EquivariantMap G V (DiscreteOrbit (⊥ : Subgroup G))) := by
    obtain ⟨U, ho, hx, hd⟩ := disjoint_neighborhood x (hfree x)
    exact exists_orbit_neighborhood x U ho hx hd
  choose V hV hx hf using h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X)) hV
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨_, fun j => V (e j), fun _ => ⊥, fun j => hV _, ?_, fun _ => hbot, fun j => hf _⟩
  intro x
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨hys, hxy⟩ := mem_iUnion.mp hy
  refine ⟨e.symm ⟨y, hys⟩, ?_⟩
  change x ∈ V (e (e.symm ⟨y, hys⟩))
  rw [Equiv.apply_symm_apply]
  exact hxy

end OpenSlices

section Cyclic

variable {p : ℕ} [Fact p.Prime] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction (Cg p) X] [MulAction (Cg p) Y] [ContinuousConstSMul (Cg p) X]
  [ContinuousConstSMul (Cg p) Y] [T2Space Y] [CompactSpace Y] {n : ℕ}

/-- For a cyclic group of prime order there is no intermediate stabilizer. -/
theorem finiteType_of_empty_fixed (h : IsEmpty (Fixed p Y)) {t : Coh p 2} (ht : t ≠ 0) :
    IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a} Y := by
  have : Fact (Nat.card (Cg p)).Prime := ⟨by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    exact Fact.out⟩
  refine finiteType_of_free ((borelFamily_powers_zmod p ht ⊥).mpr rfl) fun y g hg => ?_
  rcases (MulAction.stabilizer (Cg p) y).eq_bot_or_eq_top_of_prime_card with he | he
  · exact Subgroup.mem_bot.mp (he ▸ (show g ∈ MulAction.stabilizer (Cg p) y from hg))
  · exact (h.false ⟨y, fun k => MulAction.mem_stabilizer_iff.mp (he.symm ▸ Subgroup.mem_top k)⟩).elim

/-- **tom Dieck III.(4.29)**, empty fixed sphere. The target is compact Hausdorff and
has no fixed points. No compactness hypothesis is needed on the source. -/
theorem degree_ne_zero_of_empty_fixed (hX : IsSphere p X n) (hY : IsSphere p Y n)
    (h : IsEmpty (Fixed p Y)) {x : Reduced p X n} (hx : x ≠ 0) {y : Reduced p Y n} (hy : y ≠ 0)
    (f : EquivariantMap (Cg p) X Y) : degree p hX hx y f ≠ 0 := by
  have : Nontrivial (Coh p 2) := (Module.finrank_pos_iff (R := ZMod p)).mp
    (by rw [CyclicCohomologyRing.finrank_coh]; omega)
  obtain ⟨t, ht⟩ := exists_ne (0 : Coh p 2)
  exact degree_ne_zero_free hX hY ht (finiteType_of_empty_fixed h ht) hx hy f

end Cyclic

end TopComb.BorelEuler
