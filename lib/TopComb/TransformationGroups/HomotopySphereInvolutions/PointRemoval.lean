module

public import TopComb.Homotopy.Freudenthal.ProductOnto
public import TopComb.TransformationGroups.SemifreeDisks.RelativeVanishing
public import TopComb.TransformationGroups.SemifreeDisks.VanKampenRemoval
public import TopComb.TransformationGroups.HomotopySphereInvolutions.OpenEnds

/-!
# Removing a point from a manifold

Let `θ : ℝᵐ → Y` be an open embedding, `m ≥ 3`.

* `TopComb.simplyConnectedSpace_compl_point`: if `Y` is simply connected, so is `Y ∖ {θ(0)}`;
* `TopComb.relHomologyVanishes_compl_point`: if `Y` is contractible, the homology of `Y ∖ {θ(0)}`
  relative to a punctured ball about the point vanishes.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Morse.Strip

namespace TopComb

variable {m : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] {θ : Euc m → Y}

/-- **Removing a point from a simply connected manifold** of dimension at least `3`. -/
theorem simplyConnectedSpace_compl_point (hθ : IsOpenEmbedding θ) (hm : 3 ≤ m)
    [SimplyConnectedSpace Y] : SimplyConnectedSpace ({θ 0}ᶜ : Set Y) := by
  have h3 : 2 < finrank ℝ (Euc m) := by rw [finrank_euclideanSpace_fin]; omega
  have hi : IsEmbedding (θ ∘ (Subtype.val : ({0}ᶜ : Set (Euc m)) → Euc m)) :=
    hθ.isEmbedding.comp .subtypeVal
  have hAB : range (θ ∘ (Subtype.val : ({0}ᶜ : Set (Euc m)) → Euc m)) =
      {θ 0}ᶜ ∩ range θ := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨fun h => v.2 (hθ.injective h), ⟨v, rfl⟩⟩
    · rintro ⟨h, ⟨v, rfl⟩⟩
      exact ⟨⟨v, fun h0 => h (congrArg θ h0)⟩, rfl⟩
  have := FrProd.simplyConnectedSpace_punct (Euc m) h3
  have : SimplyConnectedSpace (Euc m) := inferInstance
  let e : range θ ≃ₜ PUnit.{1} × Euc m :=
    hθ.isEmbedding.toHomeomorph.symm.trans (Homeomorph.punitProd _).symm
  let e' : ↥({θ 0}ᶜ ∩ range θ) ≃ₜ PUnit.{1} × ({0}ᶜ : Set (Euc m)) :=
    ((Homeomorph.setCongr hAB.symm).trans hi.toHomeomorph.symm).trans
      (Homeomorph.punitProd _).symm
  obtain ⟨h1, h2⟩ := SemifreeDisks.fullyFaithful_of_fst e e' fun _ => rfl
  have hne : ∃ v : Euc m, v ≠ 0 := by
    have : Nontrivial (Euc m) := nontrivial_of_finrank_pos (R := ℝ) (by omega)
    exact exists_ne 0
  obtain ⟨v, hv⟩ := hne
  have hpc : PathConnectedSpace (range θ) := by
    have : PathConnectedSpace (Euc m) := inferInstance
    exact hθ.isEmbedding.toHomeomorph.surjective.pathConnectedSpace
      hθ.isEmbedding.toHomeomorph.continuous
  refine SemifreeDisks.simplyConnectedSpace_of_interior_cover (B := range θ) ?_
    ⟨θ v, fun h => hv (hθ.injective h)⟩ fun x => ?_
  · rw [isOpen_compl_singleton.interior_eq, hθ.isOpen_range.interior_eq]
    exact eq_univ_of_forall fun y => (em (y = θ 0)).elim (fun h => Or.inr ⟨0, h.symm⟩) Or.inl
  · exact ⟨⟨θ v, fun h => hv (hθ.injective h), ⟨v, rfl⟩⟩, PathConnectedSpace.joined _ _⟩

/-- **Removing a point from a contractible manifold**: the homology relative to a punctured ball
about the point vanishes. -/
theorem relHomologyVanishes_compl_point (hθ : IsOpenEmbedding θ) [ContractibleSpace Y] {r : ℝ}
    (hr : 0 < r) : relHomologyVanishes ↥({θ 0}ᶜ : Set Y) (Subtype.val ⁻¹' (θ '' ball 0 r)) := by
  have hc : ContractibleSpace ↥(θ '' ball (0 : Euc m) r) := by
    have h1 : ContractibleSpace (ball (0 : Euc m) r) :=
      (convex_ball 0 r).contractibleSpace ⟨0, mem_ball_self hr⟩
    exact (hθ.isEmbedding.homeomorphImage _).symm.contractibleSpace
  refine SemifreeDisks.relHomologyVanishes_compl isClosed_singleton
    (hθ.isOpenMap _ isOpen_ball) (singleton_subset_iff.2 ⟨0, mem_ball_self hr, rfl⟩)
    (SemifreeDisks.relHomologyVanishes_of_contractible hc) ?_
  have h1 := (isHomotopyEquivInclusion_refl ({θ 0}ᶜ ∩ θ '' ball 0 r)).relHomologyVanishes
  convert h1 using 1
  ext y
  exact ⟨fun _ => y.2, fun _ => y.2.2⟩

end TopComb
