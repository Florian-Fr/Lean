module

public import TopComb.Cech.TorusDimensionWeights

/-!
# Fixed dimensions for all torus images

The action on a subtorus fixed set retains exactly those multiplicities whose
kernels contain the subtorus. The orbit spaces for this action embed as closed
subspaces of the original orbit spaces, so torus finitisticity is inherited.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech.TorusDimension

open Set MulAction BorelFormula Topology
open scoped Classical QuotientAction

variable {k l : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (Fin k → Circle) X]
  {n r : ℕ} {m : Subtorus k →₀ ℕ}

/-- Fixed points by the entire torus on any subgroup fixed space. -/
def stationaryHomeomorph (A : Subgroup (Fin k → Circle)) :
    fixedPoints (Fin k → Circle) (fixedPoints A X) ≃ₜ fixedPoints (Fin k → Circle) X :=
  (Homeomorph.setCongr (show fixedPoints (Fin k → Circle) (fixedPoints A X) =
      Subtype.val ⁻¹' fixedPoints (Fin k → Circle) X from
    Set.ext fun _ => ⟨fun h t => congrArg Subtype.val (h t), fun h t => Subtype.ext (h t)⟩)).trans
      (preimageValHomeomorphOfSubset fun _ h t => h t)

/-- Taking fixed points successively for nested subgroups. -/
def nestedHomeomorph {A B : Subgroup (Fin k → Circle)} (hle : A ≤ B) :
    fixedPoints B (fixedPoints A X) ≃ₜ fixedPoints B X :=
  (Homeomorph.setCongr (show fixedPoints B (fixedPoints A X) = Subtype.val ⁻¹' fixedPoints B X
    from Set.ext fun _ => ⟨fun h t => congrArg Subtype.val (h t),
      fun h t => Subtype.ext (h t)⟩)).trans
      (preimageValHomeomorphOfSubset (fixedPoints_subgroup_antitone hle))

/-- When the image is transverse to a codimension-one subtorus, they
generate the torus. Their common fixed points are the stationary points. -/
def transverseHomeomorph (H : Subtorus k) (ρ : (Fin l → Circle) →* (Fin k → Circle))
    (hρ : Continuous ρ) (hne : ¬ ρ.range ≤ H.val) :
    fixedPoints H.val (fixedPoints ρ.range X) ≃ₜ fixedPoints (Fin k → Circle) X := by
  refine (Homeomorph.setCongr ?_).trans (stationaryHomeomorph ρ.range)
  ext x
  refine ⟨fun h t => Subtype.ext ?_, fun h g => h g.val⟩
  obtain ⟨a, ha⟩ := surjective_of_not_le H ρ hρ hne (torusChar (weight H) t)
  have hm : t * (ρ a)⁻¹ ∈ H.val := by
    rw [← weight_ker H, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact ha.symm
  have h₁ : (t * (ρ a)⁻¹) • x.val = x.val := congrArg Subtype.val (h ⟨_, hm⟩)
  have h₂ : ρ a • x.val = x.val := x.property ⟨_, a, rfl⟩
  calc t • x.val = (t * (ρ a)⁻¹) • ρ a • x.val := by rw [smul_smul, inv_mul_cancel_right]
       _ = x.val := by rw [h₂, h₁]

omit [TopologicalSpace X] in
/-- Stabilizers on a fixed subspace occur in the original action. -/
theorem finite_stabilizers
    (hfin : (Set.range fun x : X => stabilizer (Fin k → Circle) x).Finite)
    (A : Subgroup (Fin k → Circle)) :
    (Set.range fun x : fixedPoints A X => stabilizer (Fin k → Circle) x).Finite := by
  apply hfin.subset
  rintro _ ⟨x, rfl⟩
  refine ⟨x.val, Subgroup.ext fun t => ?_⟩
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

variable [T2Space X] [ContinuousSMul (Fin k → Circle) X]

/-- Finitisticity of torus orbit spaces passes to all subgroup fixed spaces. -/
theorem fixed_finitistic (hX : TorusFinitistic k X) (A : Subgroup (Fin k → Circle)) :
    TorusFinitistic k (fixedPoints A X) := by
  intro S hSc hSn
  have : CompactSpace S := isCompact_iff_compactSpace.mp hSc.isCompact
  let q := orbitMk S (fixedPoints A X)
  have hsurj : Function.Surjective q := fun ξ => ⟨ξ.out, Quotient.out_eq ξ⟩
  let f : orbitRel.Quotient S (fixedPoints A X) → orbitRel.Quotient S X :=
    Quotient.lift (fun y : fixedPoints A X => orbitMk S X y.1) fun _ _ h => by
      obtain ⟨s, hs⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
      exact (orbitMk_eq_orbitMk_iff _).2 ⟨s, congrArg Subtype.val hs⟩
  have he : IsClosedEmbedding f := by
    have hc : Continuous f := ((orbitMk S X).continuous.comp continuous_subtype_val).quotient_lift _
    refine .of_continuous_injective_isClosedMap hc ?_ ?_
    · intro ξ η h
      obtain ⟨x, rfl⟩ := hsurj ξ
      obtain ⟨y, rfl⟩ := hsurj η
      obtain ⟨s, hs⟩ := (orbitMk_eq_orbitMk_iff _).1 h
      exact (orbitMk_eq_orbitMk_iff _).2 ⟨s, Subtype.ext hs⟩
    intro C hC
    have heq : f '' C = orbitMk S X '' (Subtype.val '' (q ⁻¹' C)) := by
      rw [← hsurj.image_preimage C, image_image, image_image, hsurj.image_preimage C]
      rfl
    rw [heq]
    exact isClosedMap_orbitRel_mk _ ((isClosed_fixedPoints_subgroup A).isClosedEmbedding_subtypeVal
      |>.isClosedMap _ (hC.preimage q.continuous))
  exact ((hX S hSc hSn).subtype_of_isClosed he.isClosed_range).of_homeomorph
    he.isEmbedding.toHomeomorph.symm

omit [T2Space X] [ContinuousSMul (Fin k → Circle) X] in
/-- Passing to the fixed space of a torus image retains exactly the factors
of the ambient table vanishing on that image. -/
theorem Table.restrict {t j : ℕ} {b : Subtorus k →₀ ℕ} (h : Table X n r m)
    (ρ : (Fin l → Circle) →* (Fin k → Circle)) (hρ : Continuous ρ)
    (h' : Table (fixedPoints ρ.range X) j t b) :
    t = r ∧ ∀ H, b H = if ρ.range ≤ H.val then m H else 0 := by
  have ht := (h'.stationary.of_homeomorph (stationaryHomeomorph ρ.range)).eq h.stationary
  refine ⟨ht, fun H => ?_⟩
  split
  · rename_i hle
    have := ((h'.piece H).of_homeomorph (nestedHomeomorph hle)).eq (h.piece H)
    omega
  rename_i hn
  have := ((h'.piece H).of_homeomorph (transverseHomeomorph H ρ hρ hn)).eq h.stationary
  omega

variable [ParacompactSpace X]

/-- The shifted dimension of any torus fixed space is the stationary
contribution plus the contributions of the weights trivial on that torus. -/
theorem Table.on_fixed (h : Table X n r m) (hX : TorusFinitistic k X)
    (hfin : (Set.range fun x : X => stabilizer (Fin k → Circle) x).Finite)
    (hS : IsRatCohomologySphere X n)
    (ρ : (Fin l → Circle) →* (Fin k → Circle)) (hρ : Continuous ρ) :
    ShiftedSphere (fixedPoints ρ.range X)
      (r + ∑ H ∈ m.support with ρ.range ≤ H.val, 2 * m H) := by
  rcases fixed_range_isRatCohomologySphere (iT := MulAction.compHom X ρ) ρ
    (fun _ _ => rfl) hρ hX hfin hS with ⟨he, _⟩ | ⟨j, _, hj, _⟩
  · have hr : r = 0 := by
      by_contra hn
      obtain ⟨x, hx⟩ := h.stationary.nonempty_iff.mpr hn
      exact he.false ⟨x, fun t => hx t⟩
    refine Or.inl ⟨?_, he⟩
    rw [hr, zero_add]
    refine Finset.sum_eq_zero ?_
    intro H hH
    have hle := (Finset.mem_filter.mp hH).2
    by_contra hn
    obtain ⟨x, hx⟩ := (h.piece H).nonempty_iff.mpr (by omega)
    exact he.false ⟨x, fixedPoints_subgroup_antitone hle hx⟩
  have : ParacompactSpace (fixedPoints ρ.range X) :=
    (isClosed_fixedPoints_subgroup ρ.range).isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨t, b, h'⟩ := exists_table (fixed_finitistic hX ρ.range)
    (finite_stabilizers hfin ρ.range) hj
  obtain ⟨rfl, hb⟩ := h.restrict ρ hρ h'
  have hs : b.support = m.support.filter (fun H => ρ.range ≤ H.val) := by
    ext H
    by_cases hle : ρ.range ≤ H.val <;> simp [hb, hle]
  refine Or.inr ⟨j, ?_, hj⟩
  rw [h'.sum, hs]
  exact congrArg (t + ·) (Finset.sum_congr rfl fun H hH => by
    rw [hb, ite_eq_left (Finset.mem_filter.mp hH).2])

end TopComb.Cech.TorusDimension
