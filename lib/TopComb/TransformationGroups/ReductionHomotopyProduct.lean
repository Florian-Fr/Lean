module

public import TopComb.TransformationGroups.NumerableCharts
public import TopComb.TransformationGroups.ReductionHomotopy

/-!
# Principal bundles over `B × I`

A principal bundle over `B × I`, with `B` paracompact Hausdorff, is the product of its
restriction to `B × 0` with `I`: the bundle is numerable
(`TopComb.Dold.isNumerablePrincipal_of_paracompact`), so homotopies of the base starting at the
identity lift to equivariant homotopies (`TopComb.MilnorJoin.lift_homotopy`); lifting the homotopy
raising `B × 0` along `I` gives the product structure, and lifting the homotopy lowering `B × I`
onto `B × 0` gives its inverse. This is the fact "a bundle over `B × I` is the product of some
bundle over `B` with `I`" used in G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), the remark after Theorem V.3.1 (p. 235).

* `TopComb.exists_homeomorph_bottom_prod`: the equivariant homeomorphism `P|_{B × 0} × I ≅ P` over
  `B × I`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti
open scoped unitInterval

namespace TopComb

variable {G P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [MulAction G P]

/-- The homotopy `(u, (b, s)) ↦ (b, min s (1 - u))` of `B × I`, starting at the identity and
lowering `B × I` onto `B × 0`. -/
def lowerHomotopy (B : Type*) [TopologicalSpace B] : C(I × (B × I), B × I) :=
  ⟨fun z => (z.2.1, min z.2.2 (σ z.1)),
    continuous_snd.fst.prodMk (continuous_snd.snd.min (unitInterval.continuous_symm.comp
      continuous_fst))⟩

theorem lowerHomotopy_apply {B : Type*} [TopologicalSpace B] (u : I) (b : B) (s : I) :
    lowerHomotopy B (u, (b, s)) = (b, min s (σ u)) :=
  rfl

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ParacompactSpace B] {p : P → B × I}

/-- **Principal bundles over `B × I` are products** (the fact used in Bredon, *Introduction to
Compact Transformation Groups*, the remark after Theorem V.3.1 (p. 235)). Let `p : P → B × I` be
a principal `G`-bundle with equivariant charts, `B` paracompact Hausdorff, and
`P₀ = p⁻¹(B × 0)`. There is a homeomorphism `Ψ : P₀ × I ≅ P` with `p (Ψ (z, u)) = (b, u)` for
`p z = (b, 0)`, equivariant in the first factor. -/
theorem exists_homeomorph_bottom_prod (h : HasEquivariantCharts G p) :
    ∃ Ψ : {z : P // (p z).2 = 0} × I ≃ₜ P, (∀ z u, p (Ψ (z, u)) = ((p z.1).1, u)) ∧
      ∀ (g : G) (z : {z : P // (p z).2 = 0}) u,
        Ψ (⟨g • z.1, (congrArg Prod.snd (h.proj_smul g z.1)).trans z.2⟩, u) = g • Ψ (z, u) := by
  let P₀ := {z : P // (p z).2 = 0}
  obtain ⟨K, hK0, hKs, hKp⟩ := Dold.exists_equivariantLift_of_paracompact h (raiseHomotopy B)
    (fun c => Prod.ext rfl (max_eq_left bot_le))
  obtain ⟨D, hD0, -, hDp⟩ := Dold.exists_equivariantLift_of_paracompact h (lowerHomotopy B)
    (fun c => Prod.ext rfl (show min c.2 (σ 0) = c.2 by
      rw [unitInterval.symm_zero]; exact min_eq_left le_top))
  have hKp₀ : ∀ (z : P₀) u, p (K (u, z.1)) = ((p z.1).1, u) := fun z u => by
    rw [hKp]
    exact Prod.ext rfl (by rw [raiseHomotopy_apply, z.2]; exact max_eq_right bot_le)
  have hD1 : ∀ z, (p (D (1, z))).2 = 0 := fun z => by
    rw [hDp]
    show min (p z).2 (σ 1) = 0
    rw [unitInterval.symm_one]
    exact min_eq_right bot_le
  have hD1' : ∀ z, (p (D (1, z))).1 = (p z).1 := fun z => by
    rw [hDp]
    rfl
  -- injectivity of `z ↦ K (u, z)` on `P₀`
  have hinj : ∀ (z₁ z₂ : P₀) u, K (u, z₁.1) = K (u, z₂.1) → z₁ = z₂ := fun z₁ z₂ u hz => by
    have hp : p z₁.1 = p z₂.1 := Prod.ext (by
      have := congrArg (fun z => (p z).1) hz
      simpa [hKp₀] using this) (z₁.2.trans z₂.2.symm)
    obtain ⟨g, hg⟩ := h.exists_smul_eq hp
    have : g • K (u, z₁.1) = K (u, z₁.1) := by rw [← hKs, hg, hz]
    rw [h.eq_one_of_smul_eq this, one_smul] at hg
    exact Subtype.ext hg
  -- the inverse `z ↦ (k(z) D(1, z), s)` with `k(z) K(s, D(1, z)) = z`
  have hdom : ∀ z : P, (K ((p z).2, D (1, z)), z) ∈ translationDomain G P := fun z =>
    h.exists_smul_eq (Prod.ext (by rw [hKp, raiseHomotopy_apply, hD1']) (by
      rw [hKp]
      show max (p (D (1, z))).2 (p z).2 = (p z).2
      rw [hD1]
      exact max_eq_right bot_le))
  let k : P → G := fun z => translationFunction ⟨_, hdom z⟩
  have hkc : Continuous k := h.continuous_translationFunction.comp
    (((K.continuous.comp ((h.continuous_proj.snd).prodMk
      (D.continuous.comp (continuous_const.prodMk continuous_id)))).prodMk
        continuous_id).subtype_mk _)
  have hk : ∀ z, k z • K ((p z).2, D (1, z)) = z := fun z => translationFunction_smul ⟨_, hdom z⟩
  have hm : ∀ z, (p (k z • D (1, z))).2 = 0 := fun z => by rw [h.proj_smul]; exact hD1 z
  have := h.continuousSMul
  refine ⟨{
    toFun := fun w => K (w.2, w.1.1)
    invFun := fun z => (⟨k z • D (1, z), hm z⟩, (p z).2)
    left_inv := fun w => ?_
    right_inv := fun z => ?_
    continuous_toFun := K.continuous.comp (continuous_snd.prodMk
      (continuous_subtype_val.comp continuous_fst))
    continuous_invFun := ((hkc.smul (D.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _).prodMk
        (h.continuous_proj.snd) }, fun z u => hKp₀ z u, fun g z u => hKs u g z.1⟩
  · obtain ⟨z₀, u⟩ := w
    have hu : (p (K (u, z₀.1))).2 = u := by rw [hKp₀]
    refine Prod.ext (hinj _ _ u ?_) hu
    show K (u, k (K (u, z₀.1)) • D (1, K (u, z₀.1))) = K (u, z₀.1)
    conv_rhs => rw [← hk (K (u, z₀.1))]
    rw [hKs, hu]
  · show K ((p z).2, k z • D (1, z)) = z
    rw [hKs, hk]

end TopComb
