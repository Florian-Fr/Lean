module

public import TopComb.EquivariantHomotopy.Suspension.EquivariantFreudenthal
public import TopComb.EquivariantHomotopy.Suspension.PointedWhitehead
public import TopComb.GCW.Topology

/-!
# The suspension map on pointed homotopy sets

Let a finite group `G` act linearly on the finite dimensional real vector space `V`. For pointed
`G`-spaces `X` and `Y` let `Σ^V : [X, Y]⁰_G → [Σ^V X, Σ^V Y]⁰_G` be the suspension map
(`TopComb.repSuspensionClasses`). If `Y` satisfies the connectivity conditions of the equivariant
suspension theorem for `ν` and `X` is a pointed `G`-complex, then `Σ^V` is bijective for
`Dim X < ν` and surjective for `Dim X ≤ ν` (T. tom Dieck, *Transformation Groups*, p. 108:
(2.10) together with (2.6)).

The condition on the base point of `Y` holds if `Y` is a pointed `G`-complex
(`TopComb.RelGCWComplex.hasHomotopyExtensionProperty_fixedPoints`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval TauCeti

universe u v w

namespace TopComb

/-! ### The base point of a pointed `G`-complex -/

section BasePoint

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {x₀ : X}

variable (G) in
/-- The invariant subspace `X × 0 ∪ {x₀} × I` of the cylinder. -/
def baseCylinder (hx₀ : ∀ g : G, g • x₀ = x₀) : SubMulAction G (GCyl X) where
  carrier := {p | p.1 = 0 ∨ p.2 = x₀}
  smul_mem' g p hp := hp.imp id fun h ↦ by
    change g • p.2 = x₀
    rw [h, hx₀]

/-- **The base point of a pointed `G`-complex.** For each subgroup `H` the base point of `X^H` has
the homotopy extension property. -/
theorem RelGCWComplex.hasHomotopyExtensionProperty_fixedPoints
    (K : RelGCWComplex G (univ : Set X) {x₀}) (hx₀ : ∀ g : G, g • x₀ = x₀) (H : Subgroup G) :
    HasHomotopyExtensionProperty ({fixedBase H hx₀} : Set (MulAction.fixedPoints H X)) := by
  classical
  let Z := baseCylinder G hx₀
  let z : X → Z := fun x ↦ ⟨((0 : I), x), .inl rfl⟩
  let h : I × X → Z := fun p ↦ if hp : p.1 = 0 ∨ p.2 = x₀ then ⟨p, hp⟩ else z p.2
  have hh : ∀ p : I × X, (p.1 = 0 ∨ p.2 = x₀) → ((h p).1 : I × X) = p := fun p hp ↦
    congrArg Subtype.val (dite_eq_left hp)
  have hD : ∀ p ∈ ({0} ×ˢ univ ∪ univ ×ˢ {x₀} : Set (I × X)), p.1 = 0 ∨ p.2 = x₀ := fun p hp ↦
    hp.imp And.left And.right
  have hg : ∀ (g : G) t x, (t = 0 ∨ x = x₀) → h (t, g • x) = g • h (t, x) := fun g t x hp ↦ by
    have hp' : t = 0 ∨ g • x = x₀ := hp.imp id fun h1 ↦ (congrArg (g • ·) h1).trans (hx₀ g)
    have h1 : ((g • h (t, x)).1 : I × X) = (t, g • x) :=
      congrArg (fun p : I × X ↦ (p.1, g • p.2)) (hh (t, x) hp)
    exact Subtype.ext ((hh (t, g • x) hp').trans h1.symm)
  have hid : IsNuEquivalence (ContinuousMap.id Z) (fun (_ : G) _ ↦ rfl) fun _ ↦ ⊤ :=
    fun J _ m _ ↦ isNConnected_of_hasDiskLifting fun q _ a b hab ↦
      ⟨b, hab, b.comp ContinuousMap.snd, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  obtain ⟨F, -, hF, hFG, hFh, -⟩ := K.exists_extend_lift_of_isNuEquivalence
    (ν := fun _ ↦ ⊤) (fun _ _ _ _ ↦ le_top) (ContinuousMap.id Z) (fun _ _ ↦ rfl) hid h
    (by
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
      exact continuousOn_id.congr fun p hp ↦ hh p (hD p hp))
    (fun g t x hp ↦ hg g t x (hD _ hp))
    (fun x ↦ h (1, x)) (by
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
      exact (continuous_const.prodMk continuous_id : Continuous fun x : X ↦ ((1 : I), x)
        ).continuousOn.congr fun x hx ↦ hh _ (.inr hx))
    (fun g x hx ↦ hg g 1 x (.inr hx))
    (fun _ _ ↦ rfl)
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hF
  have hFfix : ∀ t, ∀ x ∈ MulAction.fixedPoints H X, ((F (t, x)).1 : I × X).2 ∈
      MulAction.fixedPoints H X := fun t x hx g ↦ by
    have h1 := hFG (g : G) t x (mem_univ x)
    rw [show (g : G) • x = x from hx g] at h1
    exact (congrArg (fun p : Z ↦ (p.1 : I × X).2) h1).symm
  have hFh' : ∀ t x, (t = 0 ∨ x = x₀) → ((F (t, x)).1 : I × X) = (t, x) := fun t x hp ↦ by
    rw [hFh (t, x) (hp.imp (fun h1 ↦ ⟨h1, mem_univ _⟩) fun h1 ↦ ⟨mem_univ _, h1⟩)]
    exact hh _ hp
  let r : C(I × MulAction.fixedPoints H X, I × MulAction.fixedPoints H X) :=
    ⟨fun p ↦ (((F (p.1, p.2)).1 : I × X).1, ⟨((F (p.1, p.2)).1 : I × X).2, hFfix _ _ p.2.2⟩), by
      have h1 : Continuous fun p : I × MulAction.fixedPoints H X ↦ ((F (p.1, p.2)).1 : I × X) :=
        continuous_subtype_val.comp (hFc.comp (by fun_prop))
      exact (continuous_fst.comp h1).prodMk ((continuous_snd.comp h1).subtype_mk _)⟩
  have hcl : IsClosed ({fixedBase H hx₀} : Set (MulAction.fixedPoints H X)) := by
    convert K.isClosed_base.preimage (continuous_subtype_val (p := (· ∈ MulAction.fixedPoints H X)))
      using 1
    ext x
    exact Subtype.ext_iff
  refine hasHomotopyExtensionProperty_of_retraction hcl (r := r) (fun p ↦ ?_) fun p hp ↦ ?_
  · rw [mem_cylinderExtensionDomain_iff]
    exact (F (p.1, p.2)).2.imp id fun h1 ↦ Subtype.ext h1
  · rw [mem_cylinderExtensionDomain_iff] at hp
    have h1 := hFh' p.1 p.2 (hp.imp id fun h1 ↦ congrArg Subtype.val h1)
    exact Prod.ext (congrArg (fun q : I × X ↦ q.1) h1)
      (Subtype.ext (congrArg (fun q : I × X ↦ q.2) h1))

end BasePoint

/-! ### The suspension map -/

section Suspension

variable {G : Type v} [Group G] {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] {X : Type u} [TopologicalSpace X] [MulAction G X] {Y : Type*}
  [TopologicalSpace Y] [MulAction G Y] {x₀ : X} {y₀ : Y} (hx₀ : ∀ g : G, g • x₀ = x₀)
  (hy₀ : ∀ g : G, g • y₀ = y₀)

variable (V) in
/-- **The suspension map** `Σ^V : [X, Y]⁰_G → [Σ^V X, Σ^V Y]⁰_G`, `[f] ↦ [id ∧ f]` (tom Dieck,
*Transformation Groups*, (2.8), p. 107). -/
def repSuspensionClasses : PointedEquivariantHomotopyClasses G X Y x₀ y₀ →
    PointedEquivariantHomotopyClasses G (RepSuspension G V hx₀) (RepSuspension G V hy₀)
      Smash.base Smash.base :=
  smashClasses onePoint_smul_infty hx₀ hy₀

variable [SMulCommClass G ℝ V] [FiniteDimensional ℝ V] [T2Space Y] [TopologicalSpace G]
  [DiscreteTopology G] [Finite G] [ContinuousSMul G X] [ContinuousSMul G Y]
  [ContinuousConstSMul G V]

omit [SMulCommClass G ℝ V] [T2Space Y] in
/-- **The suspension theorem for homotopy sets**: under the hypotheses of the equivariant suspension
theorem for `ν` and `Y`, the map `Σ^V : [X, Y]⁰_G → [Σ^V X, Σ^V Y]⁰_G` is surjective for pointed
`G`-complexes `X` with `Dim X ≤ ν` and bijective if `Dim X < ν`. -/
theorem repSuspensionClasses_surjective_and_bijective (K : RelGCWComplex G (univ : Set X) {x₀})
    {ν : Subgroup G → ℕ∞} (hν : IsNuEquivalence (repUnit G V hy₀) (repUnit_smul hy₀) ν) :
    (K.DimLE ν → Function.Surjective (repSuspensionClasses V hx₀ hy₀)) ∧
      (K.DimLT ν → Function.Bijective (repSuspensionClasses V hx₀ hy₀)) := by
  have h : repSuspensionClasses V hx₀ hy₀ =
      (smashAdjClasses onePoint_smul_infty hx₀ Smash.smul_base).symm ∘
        pointedPostcomp (smashUnit onePoint_smul_infty hy₀) :=
    smashClasses_eq onePoint_smul_infty hx₀ hy₀
  rw [h]
  exact ⟨fun hK ↦ (Equiv.surjective _).comp (K.surjective_pointedPostcomp hK _ hy₀ hν),
    fun hK ↦ (Equiv.bijective _).comp (K.bijective_pointedPostcomp hK _ hy₀ hν)⟩

end Suspension

end TopComb
