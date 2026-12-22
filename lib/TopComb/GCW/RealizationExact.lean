module

public import TopComb.GCW.RealizationCells
public import TopComb.GCW.DifferencePrimary

/-!
# Realization and exactness of the obstruction sequence

T. tom Dieck, *Transformation Groups*, II(3.10), II(3.13) and p. 119. Work with
integral homology coefficients for an (n−1)-connected target, n at least two,
and a discrete group. Realization permits a prescribed lower homotopy.
When the obstruction class vanishes, realize a primitive of the obstruction cochain
as a difference. The new skeletal map agrees with the old one below dimension n
and has zero obstruction cochain, hence extends over the next skeleton.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology unitInterval

namespace TopComb.RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] [Nonempty Y] {m : ℕ}
  (hY : ∀ k < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))

include hY

/-- **II(3.13), realization with a specified lower homotopy.** Fix the first endpoint
and the entire homotopy through dimension n−1. Adjust only the n-cells of the second
endpoint to attain any prescribed difference cochain. -/
theorem realize_difference (hfree : ∀ j, K.isotropy (m + 2) j = ⊥)
    {a b : SkeletonGMap K (Y := Y) (m + 2)} (k : a.BelowHomotopy b)
    (c : (K.cellularChains ℤ).X (m + 2) ⟶ homologyRep G ℤ Y (m + 2)) :
    ∃ b' : SkeletonGMap K (Y := Y) (m + 2), b'.EqOnBelow b ∧
      ∃ k' : a.BelowHomotopy b', (∀ z, k'.homotopy z = k.homotopy z) ∧ k'.difference ℤ = c := by
  obtain ⟨f, hfb, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  obtain ⟨b', hfb', hd⟩ := realize_difference_right hY hfree f c
  have e : b'.EqOnBelow b := fun x hx ↦ (hfb' x hx).symm.trans (hfb x hx)
  let k' : a.BelowHomotopy b' := {
    homotopy := {
      toContinuousMap := k.homotopy.toContinuousMap
      map_zero_left := k.homotopy.map_zero_left
      map_one_left := fun x ↦ (k.homotopy.map_one_left x).trans (e x.1 x.2).symm }
    map_smul := k.map_smul }
  exact ⟨b', e, k', fun _ ↦ rfl, (k'.difference_eq ℤ hfb' F hF).trans hd⟩

section Exactness

variable (hn : ∀ j, K.isotropy (m + 2) j = ⊥) (hs : ∀ j, K.isotropy (m + 3) j = ⊥)

include hn hs

/-- The obstruction class vanishes exactly when the restriction to the lower
skeleton extends over the next skeleton, with literal equality on the lower skeleton. -/
theorem obstructionClass_eq_zero_iff_exists_extension (a : SkeletonGMap K (Y := Y) (m + 2)) :
    K.obstructionClass ℤ a = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (m + 3), a.EqOnBelow b.restrictSucc := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (K.obstructionClass_eq_zero_iff ℤ a).1 h
    obtain ⟨a', e, hd⟩ := realize_difference_right hY hn a c
    have h₀ : K.obstructionCochain ℤ a' = 0 := by
      have ht := K.obstructionCochain_sub_eq ℤ a a' e
      rw [hd, hc] at ht
      exact sub_eq_self.mp ht
    obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨b, hb⟩ := K.exists_extend_of_obstructionCochain_eq_zero
      (y₀ := y) (fun i hi ↦ hY i hi y) hs a' h₀
    exact ⟨b, fun x hx ↦ (e x hx).trans
      (hb ⟨x, K.skeletonLT_subset_succ (m + 2) hx⟩).symm⟩
  · rintro ⟨b, he⟩
    exact (K.obstructionClass_eq_of_belowHomotopy ℤ (.constant he)).trans
      (K.obstructionClass_restrictSucc ℤ b)

/-- **II(3.10).** The kernel of the obstruction on the image of restriction is
exactly the image of restriction from the next skeleton. Only the n-cells and
(n+1)-cells must be free. -/
theorem obstructionOnImage_exact (q : K.RestrictionImage Y (m + 2)) :
    K.obstructionOnImage ℤ Y (m + 2) q = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (m + 3), K.restrictClass b = q := by
  constructor
  · induction q using Quotient.inductionOn with
    | _ a =>
      intro h
      obtain ⟨b, e⟩ := (obstructionClass_eq_zero_iff_exists_extension hY hn hs a).1 h
      exact ⟨b, Eq.symm (Quotient.sound (show Nonempty (a.BelowHomotopy b.restrictSucc)
        from ⟨.constant e⟩))⟩
  · rintro ⟨b, rfl⟩
    exact K.obstructionOnImage_restrict ℤ b

end Exactness

/-- **The primary obstruction sequence, p. 119.** For free relative cells a
map on the base extends over the (n+1)-skeleton if and only if its primary
obstruction vanishes. -/
theorem primaryObstruction_exact (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
    (f : C(D, Y)) (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    K.primaryObstruction hfree hY ℤ f hf = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (m + 3), b.baseMap = f := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := K.exists_skeletal_extension hfree hY f hf
    rw [K.primaryObstruction_eq hfree hY ℤ _ hf a rfl] at h
    obtain ⟨b, e⟩ := (obstructionClass_eq_zero_iff_exists_extension hY
      (K.isotropy_eq_bot_of_free hfree _) (K.isotropy_eq_bot_of_free hfree _) a).1 h
    exact ⟨b, ContinuousMap.ext fun x ↦ (e _ (K.base_subset_skeletonLT _ x.2)).symm⟩
  · rintro ⟨b, hb⟩
    exact K.primaryObstruction_zero_of_extension hfree hY ℤ f hf b hb

end TopComb.RelGCWComplex
