module

public import TopComb.TransformationGroups.CircleDegrees.DirectSums
public import TopComb.Index.EquivHopf.ManifoldComparison
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Comparison of equivariant radial maps

* `TopComb.RadialMap.card_dvd_degree_sub`: let a finite group `G` act by linear isometries on the
  source and on the target of two equivariant radial maps `φ, ψ : E → E`. If they agree on a closed
  invariant set outside of which the action on the source is free, then `|G|` divides the difference
  of the degrees.
* `TopComb.RadialMap.degree_eq_of_circle`: for the circle group the degrees are equal, since the
  circle contains cyclic groups of all orders.
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti
open scoped ContDiff Manifold

namespace TopComb.RadialMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The action on the unit sphere of a group of linear isometries. -/
private def spherePerm {G : Type*} [Group G] (α : G →* (E ≃ₗᵢ[ℝ] E)) :
    G →* Equiv.Perm (sphere (0 : E) 1) where
  toFun g :=
    { toFun := (ofIsometry (α g)).sphereMap
      invFun := (ofIsometry (α g).symm).sphereMap
      left_inv := fun x ↦ Subtype.ext ((α g).symm_apply_apply (x : E))
      right_inv := fun x ↦ Subtype.ext ((α g).apply_symm_apply (x : E)) }
  map_one' := by
    ext x
    change α 1 x = x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change α (g * h) x = α g (α h x)
    rw [map_mul]
    rfl

/-- **Comparison of degrees.** Two equivariant radial maps which agree on a closed invariant set `N`
have degrees which are congruent modulo the order of the group, if the action on the source is free
outside of `N`. -/
theorem card_dvd_degree_sub {G : Type*} [Group G] [Fintype G] (α β : G →* (E ≃ₗᵢ[ℝ] E))
    (hE : 2 ≤ finrank ℝ E) (φ ψ : RadialMap E E) (hφ : ∀ g x, φ (α g x) = β g (φ x))
    (hψ : ∀ g x, ψ (α g x) = β g (ψ x)) {N : Set E} (hc : IsClosed N)
    (hN : ∀ g, ∀ x ∈ N, α g x ∈ N) (hf : ∀ x ∉ N, ∀ g, α g x = x → g = 1)
    (h : ∀ x ∈ N, φ x = ψ x) : (Fintype.card G : ℤ) ∣ ψ.degree - φ.degree := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 1 + 1 := ⟨finrank ℝ E - 2, by omega⟩
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Fact (finrank ℝ E = m + 1 + 1) := ⟨hm⟩
  have : ConnectedSpace (sphere (0 : E) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  obtain ⟨o, ho⟩ := exists_orientation (V := E) (m := m)
  rw [degree_eq_sphereDegree, degree_eq_sphereDegree, ho, ho]
  let ρ : G →* (E ≃L[ℝ] E) :=
    { toFun := fun g ↦ (β g).toContinuousLinearEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h ↦ by rw [map_mul]; rfl }
  refine EquivHopf.card_dvd_degree_sub_manifold o finrank_euclideanSpace_fin o (spherePerm α)
    (fun g ↦ ?_) ρ (fun g v ↦ (β g).norm_map v) φ.sphereMap ψ.sphereMap (fun g x ↦ hφ g x)
    (fun g x ↦ hψ g x) (N := {x | (x : E) ∈ N}) (hc.preimage continuous_subtype_val)
    (fun g x hx ↦ hN g x hx) (fun x hx g hg ↦ hf x hx g (congrArg Subtype.val hg))
    ⟨fun p ↦ φ.sphereMap p.1, by fun_prop⟩ (fun g x _ ↦ hφ g x) (fun _ ↦ rfl)
    fun x ↦ Subtype.ext (h x x.2)
  exact ContMDiff.codRestrict_sphere
    ((α g).toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere)
    fun x ↦ (ofIsometry (α g)).map_mem_sphere x

/-- **Comparison of degrees for the circle group.** Two equivariant radial maps which agree on a
closed invariant set `N` have the same degree, if the action of the circle on the source is free
outside of `N`. -/
theorem degree_eq_of_circle (α β : Circle →* (E ≃ₗᵢ[ℝ] E)) (hE : 2 ≤ finrank ℝ E)
    (φ ψ : RadialMap E E) (hφ : ∀ z x, φ (α z x) = β z (φ x))
    (hψ : ∀ z x, ψ (α z x) = β z (ψ x)) {N : Set E} (hc : IsClosed N)
    (hN : ∀ z, ∀ x ∈ N, α z x ∈ N) (hf : ∀ x ∉ N, ∀ z, α z x = x → z = 1)
    (h : ∀ x ∈ N, φ x = ψ x) : φ.degree = ψ.degree := by
  let m := (ψ.degree - φ.degree).natAbs + 1
  let c : Multiplicative (ZMod m) →* Circle := (ZMod.toCircle (N := m)).toMonoidHom
  have hcinj : Function.Injective c := ZMod.injective_toCircle.comp Multiplicative.toAdd.injective
  have hd := card_dvd_degree_sub (α.comp c) (β.comp c) hE φ ψ (fun _ ↦ hφ _) (fun _ ↦ hψ _) hc
    (fun _ ↦ hN _) (fun x hx g hg ↦ hcinj ((hf x hx _ hg).trans (map_one c).symm)) h
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Fintype.card_multiplicative, ZMod.card, Int.natAbs_natCast]
    exact Nat.lt_succ_self _)
  exact (sub_eq_zero.1 h0).symm

end TopComb.RadialMap
