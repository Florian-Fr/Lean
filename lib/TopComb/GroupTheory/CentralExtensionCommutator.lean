module

public import TauCeti.GroupTheory.GroupExtension.Cohomology
import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Commutators in central extensions and the order of the second cohomology

Let `u` and `v` be commuting elements of a group `G`. The commutator of lifts of `u` and `v` to a
central extension of `G` depends only on the class of the extension, and for trivial coefficients
`ℤ/p` it defines a homomorphism `H²(G; ℤ/p) → ℤ/p`, `[f] ↦ f(u, v) - f(v, u)`.

* `card_groupCohomologyTwo_of_commutator`: if this homomorphism detects the splitting of extensions
  and is not zero, then `H²(G; ℤ/p)` has `p` elements.
-/

@[expose] public section

noncomputable section

open TauCeti TauCeti.ContCohomology groupCohomology

namespace TopComb

section Pairing

variable {G M : Type} [Group G] [CommGroup M] [MulDistribMulAction G M]

/-- The homomorphism `[f] ↦ f(u, v) - f(v, u)` on the second cohomology with trivial coefficients
for commuting elements `u` and `v`. -/
theorem exists_commutatorPairing (htriv : ∀ (g : G) (m : M), g • m = m) {u v : G}
    (huv : u * v = v * u) :
    ∃ φ : H2 (Rep.ofMulDistribMulAction G M) →+ Additive M, ∀ α : FactorSet G M,
      φ α.cohomologyClass = Additive.ofMul (α (u, v) / α (v, u)) := by
  let A := Rep.ofMulDistribMulAction G M
  let ψ : cocycles₂ A →+ Additive M :=
    { toFun := fun f => (f (u, v) : Additive M) - (f (v, u) : Additive M)
      map_zero' := sub_self (0 : Additive M)
      map_add' := fun f g => add_sub_add_comm (f (u, v) : Additive M) (g (u, v) : Additive M)
        (f (v, u) : Additive M) (g (v, u) : Additive M) }
  let q : cocycles₂ A →+ H2 A := (H2π A).hom.toAddMonoidHom
  have hq : Function.Surjective q := (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hker : q.ker ≤ ψ.ker := by
    intro f hf
    have h1 := isMulCoboundary₂_of_mem_coboundaries₂ _ ((H2π_eq_zero_iff f).1 hf)
    obtain ⟨x, hx⟩ := h1
    have h2 := hx u v
    have h3 := hx v u
    rw [htriv] at h2 h3
    refine sub_eq_zero.2 (h2.symm.trans (Eq.trans ?_ h3))
    rw [huv, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  refine ⟨q.liftOfSurjective hq ⟨ψ, hker⟩, fun α => ?_⟩
  rw [FactorSet.cohomologyClass_def]
  refine (AddMonoidHom.liftOfRightInverse_comp_apply _ _
    (Function.rightInverse_surjInv hq) ⟨ψ, hker⟩ α.toCocycles₂).trans ?_
  change (α.toCocycles₂ (u, v) : Additive M) - (α.toCocycles₂ (v, u) : Additive M) = _
  rw [FactorSet.coe_toCocycles₂]
  rfl

end Pairing

/-- The two descriptions of the second cohomology with trivial coefficients `ℤ/m`. -/
theorem nonempty_groupCohomologyTwo_trivial_addEquiv (G : Type) [Group G] (m : ℕ) :
    letI := trivialMulDistribMulAction G (Multiplicative (ZMod m))
    Nonempty (groupCohomology (Rep.trivial (ZMod m) G (ZMod m)) 2 ≃+
      H2 (Rep.ofMulDistribMulAction G (Multiplicative (ZMod m)))) := by
  let k := ZMod m
  let M := Multiplicative k
  let : MulDistribMulAction G M := trivialMulDistribMulAction G M
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  let : DistribMulAction G k :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  let : ContinuousSMul G k := ⟨continuous_of_discreteTopology⟩
  let eZ : ContCohomology.H2 G k ≃+ groupCohomology (Rep.ofMulDistribMulAction G M) 2 :=
    explicitH2AddEquivGroupCohomology (MulEquiv.refl G) (AddEquiv.refl k) (fun _ _ => rfl)
  let eK : ContCohomology.H2 G k ≃+ groupCohomology (Rep.trivial k G k) 2 :=
    explicitH2AddEquivGroupCohomology (MulEquiv.refl G) (AddEquiv.refl k) (fun _ _ => rfl)
  exact ⟨eK.symm.trans eZ⟩

/-- **A criterion for `H²(G; ℤ/p)` to have order `p`.** Let `u` and `v` be commuting elements of
`G`. Suppose that a central extension with a kernel of exponent `p` splits if some lifts of `u` and
`v` commute, and that there is a central extension by a group of order `p` in which some
lifts of `u` and `v` do not commute. Then `H²(G; ℤ/p)` has `p` elements. -/
theorem card_groupCohomologyTwo_of_commutator (G : Type) [Group G] (p : ℕ) [Fact p.Prime]
    {u v : G} (huv : u * v = v * u)
    (hsplit : ∀ {E : Type} [Group E] (q : E →* G), Function.Surjective q →
      q.ker ≤ Subgroup.center E → (∀ x ∈ q.ker, x ^ p = 1) →
      (∃ a b, q a = u ∧ q b = v ∧ a * b = b * a) → ∃ s : G →* E, q.comp s = MonoidHom.id G)
    {E : Type} [Group E] (q : E →* G) (hq : Function.Surjective q)
    (hc : q.ker ≤ Subgroup.center E) (hcard : Nat.card q.ker = p)
    {a b : E} (ha : q a = u) (hb : q b = v) (hab : a * b ≠ b * a) :
    Nat.card (groupCohomology (Rep.trivial (ZMod p) G (ZMod p)) 2) = p := by
  let M := Multiplicative (ZMod p)
  let : MulDistribMulAction G M := trivialMulDistribMulAction G M
  obtain ⟨e⟩ := nonempty_groupCohomologyTwo_trivial_addEquiv G p
  obtain ⟨φ, hφ⟩ := exists_commutatorPairing (M := M) (fun _ _ => rfl) huv
  rw [Nat.card_congr e.toEquiv]
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun x hx => ?_
    obtain ⟨c, rfl⟩ := FactorSet.exists_cohomologyClass_eq x
    rw [hφ, ofMul_eq_zero, div_eq_one] at hx
    let r := c.rightHom
    obtain ⟨s, hs⟩ := hsplit r c.rightHom_surjective
      (by
        rw [← c.range_inl_eq_ker_rightHom]
        exact c.inl_range_le_center (fun _ _ => rfl))
      (fun x hx => by
        rw [← c.range_inl_eq_ker_rightHom] at hx
        obtain ⟨a, rfl⟩ := hx
        have ha : a ^ p = 1 := ZModModule.char_nsmul_eq_zero p a.toAdd
        rw [← map_pow, ha, map_one])
      ⟨⟨1, u⟩, ⟨1, v⟩, c.rightHom_apply _, c.rightHom_apply _, by
        refine FactorSet.Extension.ext ?_ huv
        rw [FactorSet.Extension.mul_left, FactorSet.Extension.mul_left]
        exact congrArg (1 * 1 * ·) hx⟩
    exact FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero.mp
      ⟨⟨s, fun g => by
        rw [FactorSet.groupExtension_rightHom]
        exact DFunLike.congr_fun hs g⟩⟩
  -- a class with a non-zero value
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    let i : M ≃* q.ker := mulEquivOfPrimeCardEq (p := p)
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)) hcard
    let S : GroupExtension M E G :=
      { inl := q.ker.subtype.comp i.toMonoidHom
        rightHom := q
        inl_injective := q.ker.subtype_injective.comp i.injective
        range_inl_eq_ker_rightHom := by
          rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 i.surjective, ← MonoidHom.range_eq_map,
            Subgroup.range_subtype]
        rightHom_surjective := hq }
    have hSc : S.inl.range ≤ Subgroup.center E := by
      rw [S.range_inl_eq_ker_rightHom]
      exact hc
    let σ := GroupExtension.normalizeSection S.surjInvRightHom
    have hact : GroupExtension.InducesAction S :=
      (GroupExtension.inducesAction_iff_smul_eq_self hSc).2 fun _ _ => rfl
    let c := GroupExtension.factorSet σ (GroupExtension.normalizeSection_one _) hact
    refine ⟨c.cohomologyClass, fun h => hab ?_⟩
    rw [hφ, ofMul_eq_zero, div_eq_one] at h
    have h1 := GroupExtension.inl_factorSet σ (GroupExtension.normalizeSection_one _) hact u v
    have h2 := GroupExtension.inl_factorSet σ (GroupExtension.normalizeSection_one _) hact v u
    have h3 : σ u * σ v = σ v * σ u := by
      rw [show GroupExtension.factorSet σ _ hact (u, v) =
        GroupExtension.factorSet σ _ hact (v, u) from h, h2, huv] at h1
      exact (mul_right_cancel h1).symm
    have key : ∀ (y : E) (g : G), q y = g → ∃ z ∈ Subgroup.center E, y = z * σ g := by
      intro y g hy
      refine ⟨y * (σ g)⁻¹, hc ?_, by group⟩
      have h4 : q (σ g) = g := σ.rightHom_section g
      rw [MonoidHom.mem_ker, map_mul, map_inv, hy, h4, mul_inv_cancel]
    obtain ⟨z, hz, rfl⟩ := key a u ha
    obtain ⟨w, hw, rfl⟩ := key b v hb
    have hz : ∀ g, Commute g z := fun g => Subgroup.mem_center_iff.1 hz g
    have hw : ∀ g, Commute g w := fun g => Subgroup.mem_center_iff.1 hw g
    exact (((hw z).mul_right (hz (σ v)).symm).mul_left
      ((hw (σ u)).mul_right (show Commute (σ u) (σ v) from h3))).eq
  have hsurj : Function.Surjective φ := by
    intro y
    let t : ZMod p := (φ x).toMul.toAdd
    let y' : ZMod p := y.toMul.toAdd
    have ht : t ≠ 0 := hx
    refine ⟨(y' * t⁻¹).val • x, ?_⟩
    rw [map_nsmul]
    change (y' * t⁻¹).val • t = y'
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ ht]
  rw [Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)]
  exact Nat.card_zmod p

end TopComb
