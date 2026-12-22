module

public import TopComb.Cohomology.BorelLocalization

/-!
# Slices for a discrete finite group

For each point there is an invariant open neighborhood mapping equivariantly
to its discrete orbit. This supplies the local covers used in the proof of
tom Dieck, *Transformation Groups*, III.(3.3) and III.(3.6).
-/

@[expose] public section

noncomputable section

open AlgebraicTopology Set

namespace TopComb.OrbitCover

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- A neighborhood disjoint from the translates outside a subgroup containing the stabilizer. -/
theorem separated [Finite G] [T2Space X] (x : X) (H : Subgroup G)
    (hx : ∀ g : G, g • x = x → g ∈ H) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ (g : G) (y : X), y ∈ U → g • y ∈ U → g ∈ H := by
  classical
  have h (g : G) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, g • y ∈ W → g ∈ H := by
    by_cases hg : g ∈ H
    · exact ⟨univ, isOpen_univ, mem_univ x, fun _ _ _ => hg⟩
    obtain ⟨A, B, hA, hB, ha, hb, hd⟩ := t2_separation (show x ≠ g • x from
      fun h => hg (hx g h.symm))
    exact ⟨A ∩ (g • ·) ⁻¹' B, hA.inter (hB.preimage (continuous_const_smul g)),
      ⟨ha, hb⟩, fun _ hy hy' => (Set.disjoint_left.mp hd hy'.1 hy.2).elim⟩
  choose W hW hxW hdisj using h
  exact ⟨⋂ g, W g, isOpen_iInter_of_finite hW, mem_iInter.mpr hxW, fun g y hy hgy =>
    hdisj g y (mem_iInter.mp hy g) (mem_iInter.mp hgy g)⟩

/-- Saturate a slice and map each translate to its coset. -/
theorem neighborhood (x : X) (H : Subgroup G) (U : Set X) (hU : IsOpen U) (hx : x ∈ U)
    (hd : ∀ (g : G) (y : X), y ∈ U → g • y ∈ U → g ∈ H) :
    ∃ V : SubMulAction G X, IsOpen (V : Set X) ∧ x ∈ V ∧
      Nonempty (EquivariantMap G V (DiscreteOrbit H)) := by
  classical
  let V : SubMulAction G X := {
    carrier := {y | ∃ g : G, g⁻¹ • y ∈ U}
    smul_mem' := by
      rintro g y ⟨k, hk⟩
      exact ⟨g * k, by rw [mul_inv_rev, mul_smul, inv_smul_smul]; exact hk⟩ }
  have ho : IsOpen (V : Set X) := by
    rw [show (V : Set X) = ⋃ g : G, (g⁻¹ • ·) ⁻¹' U from
      Set.ext fun y => by rw [mem_iUnion]; rfl]
    exact isOpen_iUnion fun g => hU.preimage (continuous_const_smul _)
  choose k hk using (show ∀ y : V, ∃ g : G, g⁻¹ • y.val ∈ U from fun y => y.property)
  have he (y : V) (g : G) (hg : g⁻¹ • y.val ∈ U) :
      QuotientGroup.mk (s := H) (k y) = QuotientGroup.mk g := by
    have h := hd (g⁻¹ * k y) _ (hk y) (by rw [mul_smul, smul_inv_smul]; exact hg)
    exact (QuotientGroup.eq.mpr h).symm
  let f (y : V) : DiscreteOrbit H := QuotientGroup.mk (k y)
  refine ⟨V, ho, ⟨1, by simpa using hx⟩, ⟨⟨⟨f, ?_⟩, ?_⟩⟩⟩
  · refine continuous_iff_continuousAt.mpr fun y =>
      (continuousAt_const (y := f y)).congr ?_
    have hv : IsOpen {w : V | (k y)⁻¹ • w.val ∈ U} :=
      hU.preimage ((continuous_const_smul _).comp continuous_subtype_val)
    exact Filter.eventually_of_mem (hv.mem_nhds (hk y)) fun w hw =>
      (he w (k y) hw).symm
  · intro g y
    exact he (g • y) (g * k y) (by
      change (g * k y)⁻¹ • g • y.val ∈ U
      rw [mul_inv_rev, mul_smul, inv_smul_smul]
      exact hk y)

/-- An invariant open neighborhood with a map to the orbit of the point. -/
theorem exists_slice (G : Type) [Group G] [MulAction G X] [ContinuousConstSMul G X]
    [Finite G] [T2Space X] (x : X) :
    ∃ V : SubMulAction G X, IsOpen (V : Set X) ∧ x ∈ V ∧
      Nonempty (EquivariantMap G V (DiscreteOrbit (MulAction.stabilizer G x))) := by
  obtain ⟨U, ho, hx, hd⟩ := separated x (MulAction.stabilizer G x) (fun _ h => h)
  exact neighborhood x _ U ho hx hd

end TopComb.OrbitCover
