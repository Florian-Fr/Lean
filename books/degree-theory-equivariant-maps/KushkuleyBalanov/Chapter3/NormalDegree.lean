module

public import KushkuleyBalanov.Chapter3.Semifree
public import TopComb.Dimension.FreeTarget
public import Mathlib.GroupTheory.PGroup

/-!
# Chapter 3, §3.1. Normal coefficients for compact Lie groups

When both normal spheres carry free actions, the coefficient in the
semifree comparison is a unit modulo the group order. For infinite
compact Lie groups, restriction to finite subgroups determines the
coefficient as an integer and forces it to be a sign.
-/

@[expose] public section

noncomputable section

open Module TauCeti TopComb TopComb.Examples TopComb.EquivHopf TopologicalSpace MulAction

namespace KushkuleyBalanov

variable {a b : ℕ} {G : Type} [Group G]

local notation "R" n => (EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
local notation "O" n => HomologicalOrientation (Sphere n) (EuclideanSpace ℝ (Fin n)) n

section Lie

variable [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG

private theorem sphere_map_from_free {X : Type} [TopologicalSpace X] [MetrizableSpace X]
    [MulAction G X] [ContinuousSMul G X] (hd : HasCoveringDimLE X b)
    (hfree : ∀ k : G, ∀ x : X, k • x = x → k = 1)
    (σ : G →* R b) (hs : ∀ k v, ‖σ k v‖ = ‖v‖)
    (hc : Continuous fun t : G × Sphere b => sphereActionHom σ hs t.1 t.2) :
    ∃ u : C(X, Sphere b), ∀ k : G, ∀ x, u (k • x) = sphereActionHom σ hs k (u x) := by
  have := hG.isTopologicalGroup
  let _ : MulAction G (Sphere b) := MulAction.compHom _ (sphereActionHom σ hs)
  have : ContinuousSMul G (Sphere b) := ⟨hc⟩
  have hf : ∀ x ∉ (∅ : Set X), stabilizer G x = ⊥ := fun x _ =>
    bot_unique fun g hg => hfree g x (mem_stabilizer_iff.mp hg)
  have hi : ∀ k : G, ∀ x ∈ (∅ : Set X), k • x ∈ (∅ : Set X) := fun _ _ h => h.elim
  have he := hasCoveringDimLE_free_image hG hi hf (Topology.IsEmbedding.subtypeVal.hasCoveringDimLE
    hd)
  obtain ⟨u, hu, -⟩ := corollary_1_4_lie (V := EuclideanSpace ℝ (Fin (b + 1))) hG he
    (by rw [finrank_euclideanSpace_fin]; exact Nat.lt_succ_self _)
    isClosed_empty hi hf ⟨isEmptyElim, continuous_of_discreteTopology⟩ (fun _ a => isEmptyElim a)
  exact ⟨u, hu⟩

variable (σ : G →* R b) (hs : ∀ k v, ‖σ k v‖ = ‖v‖)
  (σ' : G →* R b) (hs' : ∀ k v, ‖σ' k v‖ = ‖v‖)
  (hfree : ∀ k x, sphereActionHom σ hs k x = x → k = 1)
  (hfree' : ∀ k x, sphereActionHom σ' hs' k x = x → k = 1)
  (hb : 0 < b) (p : O b)

include hfree hb

/-- **Corollary 3.7**, existence on free normal spheres with continuous actions. -/
theorem exists_normal_sphere_map_lie
    (hc : Continuous fun t : G × Sphere b => sphereActionHom σ hs t.1 t.2)
    (hc' : Continuous fun t : G × Sphere b => sphereActionHom σ' hs' t.1 t.2) :
    ∃ u : C(Sphere b, Sphere b), ∀ k x,
      u (sphereActionHom σ hs k x) = sphereActionHom σ' hs' k (u x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) = m + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (Sphere (m + 1)) := BoundaryDegree.connectedSpace_sphere (m := m)
  let _ : MulAction G (Sphere (m + 1)) := MulAction.compHom _ (sphereActionHom σ hs)
  have : ContinuousSMul G (Sphere (m + 1)) := ⟨hc⟩
  have hd : HasCoveringDimLE (Sphere (m + 1)) (m + 1) := by
    apply coveringDim_le_iff.mp
    rw [coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin (m + 1))),
      finrank_euclideanSpace_fin]
  exact sphere_map_from_free hG hd hfree σ' hs' hc'

/-- For infinite groups, all normal sphere maps have the same degree. -/
theorem normal_degree_eq [Infinite G] (u v : C(Sphere b, Sphere b))
    (hu : ∀ k x, u (sphereActionHom σ hs k x) = sphereActionHom σ' hs' k (u x))
    (hv : ∀ k x, v (sphereActionHom σ hs k x) = sphereActionHom σ' hs' k (v x)) :
    p.degree p finrank_euclideanSpace_fin u = p.degree p finrank_euclideanSpace_fin v := by
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_finite_subgroup_card_dvd hG
  intro H hH
  exact Int.modEq_iff_dvd.mp (normal_degree_modEq (σ.comp H.subtype) (fun g => hs g)
    (σ'.comp H.subtype) (fun g => hs' g) (fun g x h => Subtype.ext (hfree g x h)) hb p v u
    (fun g => hv g) (fun g => hu g))

include hfree' in
/-- **Corollary 3.7**, the normal coefficient for an infinite compact Lie group. -/
theorem corollary_3_7_sign [Infinite G] (u : C(Sphere b, Sphere b))
    (hu : ∀ k x, u (sphereActionHom σ hs k x) = sphereActionHom σ' hs' k (u x)) :
    p.degree p finrank_euclideanSpace_fin u = 1 ∨ p.degree p finrank_euclideanSpace_fin u = -1 := by
  apply Int.isUnit_iff.mp
  apply isUnit_of_isCoprime_finite_subgroup_card hG
  intro H hH
  exact corollary_3_7_coprime (σ.comp H.subtype) (fun g => hs g)
    (σ'.comp H.subtype) (fun g => hs' g) (fun g x h => Subtype.ext (hfree g x h))
    (fun g x h => Subtype.ext (hfree' g x h)) hb p u (fun g => hu g)

end Lie

/-- **Corollary 3.2(b)**, reduction of the two-row formula modulo p.
For the join case the two rows are supplied by `theorem_3_1_semifree`. -/
theorem corollary_3_2_b_of_two_rows [Finite G] [Nontrivial G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) {d e α : ℤ}
    (h : ∃ c : ℤ, d = c * (Nat.card G : ℤ) + α * e) :
    d ≡ α * e [ZMOD (p : ℤ)] := by
  have hp := hG.card_eq_or_dvd.resolve_left (Finite.one_lt_card.ne')
  obtain ⟨c, rfl⟩ := h
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, add_sub_cancel_right]
  exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp) c

end KushkuleyBalanov
