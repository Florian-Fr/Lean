module

public import TopComb.Cohomology.BorelDimension.ConeSphere
public import TopComb.FixedPointSpheres.Complexes
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.ModPDegree
public import TopComb.EquivariantHomotopy.FamilyHomology.FamilyPair
public import TopComb.EquivariantHomotopy.RelativeHomotopySets.CofibrationDeformation

/-!
# Fixed points of elementary abelian groups on cohomology spheres

Let `G` be a finite elementary abelian `p`-group and `X` a `G`-space which is a mod `p` cohomology
sphere. If the fixed point sets of the elements of `G` are cofibrations and their complements have
finite type, in particular for finite dimensional `G`-complexes, then the fixed point set of every
subgroup is empty or a mod `p` cohomology sphere of dimension at most that of `X`. The proof adds
the elements of the subgroup one at a time and uses P. A. Smith's theorem for the group of order
`p`.

* `TopComb.BorelDimension.isGCofibration_restrict`: restriction of a cofibration to the fixed
  points of a subgroup and to the action of another group;
* `TopComb.BorelDimension.isEmpty_or_isSphere_fixed`: the theorem on fixed points.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti unitInterval

namespace TopComb.BorelDimension

open HomotopySphere (isSphere_of_homotopyEquiv)
open BorelEuler ElementaryLocalization Volovikov.Periodicity
open CyclicCohomologyRing (Coh)

/-! ### The action of a cyclic group through an element -/

section Element

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G]

/-- The homomorphism from the cyclic group of order `p` that takes the generator to `g`. -/
def elementHom (g : G) (hg : g ^ p = 1) : Cg p →* G :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift p ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
    rw [zmultiplesHom_apply, natCast_zsmul]
    exact congrArg Additive.ofMul hg⟩)

theorem elementHom_ofAdd (g : G) (hg : g ^ p = 1) (n : ℕ) :
    elementHom g hg (Multiplicative.ofAdd (n : ZMod p)) = g ^ n := by
  change Additive.toMul (ZMod.lift p _ (n : ZMod p)) = _
  rw [show ((n : ℕ) : ZMod p) = ((n : ℤ) : ZMod p) by push_cast; rfl, ZMod.lift_coe]
  exact zpow_natCast g n

theorem elementHom_eq_pow (g : G) (hg : g ^ p = 1) (c : Cg p) :
    ∃ n : ℕ, elementHom g hg c = g ^ n :=
  ⟨(Multiplicative.toAdd c).val, by
    rw [← elementHom_ofAdd g hg, ZMod.natCast_zmod_val]
    rfl⟩

/-- A subgroup that contains the image of a nontrivial element contains `g`. -/
theorem mem_of_elementHom_mem {g : G} {hg : g ^ p = 1} {L : Subgroup G} {c : Cg p} (hc : c ≠ 1)
    (h : elementHom g hg c ∈ L) : g ∈ L := by
  have : Fact (Nat.card (Cg p)).Prime := ⟨by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]; exact Fact.out⟩
  have h1 : c ∈ L.comap (elementHom g hg) := h
  have h2 := (L.comap (elementHom g hg)).eq_bot_or_eq_top_of_prime_card.resolve_left fun h ↦ hc (by
    rwa [h, Subgroup.mem_bot] at h1)
  have h3 : Multiplicative.ofAdd ((1 : ℕ) : ZMod p) ∈ L.comap (elementHom g hg) := h2 ▸ trivial
  rw [Subgroup.mem_comap, elementHom_ofAdd, pow_one] at h3
  exact h3

end Element

/-! ### Restriction of cofibrations -/

section Restrict

variable {G C X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [Group C] [TopologicalSpace C]

/-- Let `D` be an invariant subset of the `G`-space `X` with `D ⊆ X` a cofibration, and let `Y` be a
space with an action of a group `C` and an injective map to `X`, homeomorphic onto a subset that is
preserved by equivariant maps, such that `C` acts through `G`. Then the preimage of `D` is a
`C`-cofibration. -/
theorem isGCofibration_restrict {D : SubMulAction G X} (h : IsGCofibration G (D : Set X))
    (B : Set X) (hB : ∀ f : X → X, (∀ (g : G) x, f (g • x) = g • f x) → MapsTo f B B)
    [MulAction C B] (φ : C → G) (hφ : ∀ (c : C) (x : B), (c • x).1 = φ c • x.1)
    {E : SubMulAction C B} (hE : ∀ x : B, x ∈ E ↔ x.1 ∈ D) : IsGCofibration C (E : Set B) := by
  obtain ⟨H, w, hH, hw, h0, hfix, hD, h1⟩ := h.exists_invariant_deformation
  refine isGCofibration_of_deformation (A := E) ⟨fun x ↦ (w x.1 : ℝ), by fun_prop⟩
    ⟨fun p ↦ ⟨H (p.1, p.2.1), hB (fun x ↦ H (p.1, x)) (fun g x ↦ hH g p.1 x) p.2.2⟩, by fun_prop⟩
    (fun c x ↦ ?_) (fun x ↦ (w x.1).2.1) (fun x ↦ ?_) (fun t c x ↦ ?_) (fun x ↦ Subtype.ext (h0 _))
    (fun t x hx ↦ Subtype.ext (hfix t _ ((hE x).1 hx))) fun x hx ↦ (hE _).2 (h1 1 _ (w x.1).2.2 hx)
  · exact congrArg Subtype.val ((congrArg w (hφ c x)).trans (hw _ _))
  · rw [hE]
    exact (hD _).symm.trans Subtype.ext_iff
  · refine Subtype.ext ?_
    rw [hφ]
    exact (congrArg (fun y ↦ H (t, y)) (hφ c x)).trans (hH _ _ _)

omit [TopologicalSpace C] in
/-- A discrete space with a free action has an equivariant map to the group. -/
theorem exists_equivariantMap_of_free {Z : Type} [TopologicalSpace Z] [DiscreteTopology Z]
    [MulAction C Z] (hZ : ∀ (c : C) (z : Z), c • z = z → c = 1) :
    Nonempty (EquivariantMap C Z (DiscreteOrbit (⊥ : Subgroup C))) := by
  have h (z : Z) : ∃ c : C, c • (Quotient.out (Quotient.mk (orbitRel C Z) z)) = z :=
    orbitRel_apply.1 (Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel C Z) z)).symm)
  choose f hf using h
  refine ⟨{ toFun := fun z ↦ (QuotientGroup.mk (f z) : C ⧸ (⊥ : Subgroup C)),
            continuous_toFun := continuous_of_discreteTopology,
            map_smul' := fun c z ↦ congrArg (QuotientGroup.mk (s := (⊥ : Subgroup C)))
              (show f (c • z) = c * f z from ?_) }⟩
  have h1 : Quotient.mk (orbitRel C Z) (c • z) = Quotient.mk (orbitRel C Z) z :=
    Quotient.sound (orbitRel_apply.2 ⟨c, rfl⟩)
  have h2 := hf (c • z)
  rw [h1] at h2
  have h3 : ((c * f z)⁻¹ * f (c • z)) • (Quotient.out (Quotient.mk (orbitRel C Z) z)) =
      Quotient.out (Quotient.mk (orbitRel C Z) z) := by
    rw [mul_smul, h2, inv_smul_eq_iff, mul_smul, hf]
  exact (inv_mul_eq_one.1 (hZ _ _ h3)).symm

end Restrict

/-! ### Fixed point sets -/

section Fixed

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  {X : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

omit [DiscreteTopology G] in
/-- The step from `X^H` to `X^{H ⊔ ⟨g⟩}`. -/
theorem isEmpty_or_isSphere_fixed_sup (hexp : ∀ g : G, g ^ p = 1) (H : Subgroup G) (g : G)
    (hcof : IsGCofibration G (fixed (Subgroup.zpowers g) X : Set X))
    (hfin : IsFiniteSType (ZMod p) (denominators p (Subgroup.zpowers g))
      (subMulActionCompl (fixed (Subgroup.zpowers g) X))) {n : ℕ}
    (hX : IsSphere p (fixed H X) n) : IsEmpty (fixed (H ⊔ Subgroup.zpowers g) X) ∨
      ∃ r ≤ n, IsSphere p (fixed (H ⊔ Subgroup.zpowers g) X) r := by
  let φ := elementHom g (hexp g)
  let _ : MulAction (Cg p) (fixed H X) := MulAction.compHom _ φ
  have hs (c : Cg p) (x : fixed H X) : (c • x).1 = φ c • x.1 := rfl
  have : ContinuousSMul (Cg p) (fixed H X) :=
    ⟨continuous_prod_of_discrete_left.2 fun c ↦ continuous_const_smul (φ c)⟩
  let D := fixedSetSubMulAction (Cg p) (fixed H X)
  have hD (x : fixed H X) : x ∈ D ↔ x.1 ∈ fixed (Subgroup.zpowers g) X := by
    rw [mem_fixed, Subgroup.zpowers_le]
    constructor
    · intro h
      have h1 := congrArg Subtype.val (h (Multiplicative.ofAdd ((1 : ℕ) : ZMod p)))
      rw [hs, elementHom_ofAdd, pow_one] at h1
      exact h1
    · intro h c
      refine Subtype.ext ?_
      obtain ⟨m, hm⟩ := elementHom_eq_pow g (hexp g) c
      rw [hs, show φ c = g ^ m from hm]
      exact (stabilizer G x.1).pow_mem h m
  obtain ⟨t, ht⟩ := exists_class_two_ne_zero p
  have htaut : IsBorelTaut (Fp p) D := isBorelTaut_of_cofibration _ _
    (isGCofibration_restrict hcof (fixed H X : Set X) (fun f hf x hx h ↦ by
      rw [← show f (h • x) = h • f x from hf h x, hx h]) φ hs hD)
  have hfin' : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a} (subMulActionCompl D) := by
    obtain ⟨r, U, L, hU, hcov, hL, hf⟩ := hfin
    let j : C(subMulActionCompl D, subMulActionCompl (fixed (Subgroup.zpowers g) X)) :=
      ⟨fun x ↦ ⟨x.1.1, fun h ↦ x.2 ((hD _).2 h)⟩, by fun_prop⟩
    refine ⟨r, fun i ↦ ⟨j ⁻¹' U i, fun c x hx ↦ (U i).smul_mem (φ c) hx⟩, fun _ ↦ ⊥,
      fun i ↦ (hU i).preimage j.continuous, fun x ↦ hcov (j x),
      fun _ ↦ (borelFamily_powers_zmod p ht _).2 rfl, fun i ↦ ?_⟩
    obtain ⟨q⟩ := hf i
    let _ : MulAction (Cg p) (DiscreteOrbit (L i)) := MulAction.compHom _ φ
    obtain ⟨q'⟩ := exists_equivariantMap_of_free (C := Cg p) (Z := DiscreteOrbit (L i))
      fun c z hz ↦ by
        by_contra hc
        have h1 := (mem_family hexp _ _).1 (hL i)
        rw [Subgroup.zpowers_le] at h1
        refine h1 (mem_of_elementHom_mem (hg := hexp g) hc ?_)
        induction z using QuotientGroup.induction_on with
        | H z =>
          have h2 : (QuotientGroup.mk (φ c * z) : G ⧸ L i) = QuotientGroup.mk z := hz
          have h3 := QuotientGroup.eq.1 h2.symm
          rwa [mul_comm (φ c), inv_mul_cancel_left] at h3
    exact ⟨q'.comp
      { toFun := fun x ↦ q ⟨j x.1, x.2⟩
        continuous_toFun := by fun_prop
        map_smul' := fun c x ↦ q.map_smul (φ c) ⟨j x.1, x.2⟩ }⟩
  have hhom : Fixed p (fixed H X) ≃ₜ fixed (H ⊔ Subgroup.zpowers g) X := {
    toFun := fun x ↦ ⟨x.1.1, (mem_fixed _ _).2 (sup_le ((mem_fixed _ _).1 x.1.2)
      ((mem_fixed _ _).1 ((hD x.1).1 x.2)))⟩
    invFun := fun x ↦ ⟨⟨x.1, (mem_fixed _ _).2 (le_sup_left.trans ((mem_fixed _ _).1 x.2))⟩,
      (hD _).2 ((mem_fixed _ _).2 (le_sup_right.trans ((mem_fixed _ _).1 x.2)))⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  refine (isEmpty_or_sphereAction hX ht htaut hfin').imp
    (fun h ↦ ⟨fun x ↦ h.false (hhom.symm x)⟩) ?_
  rintro ⟨r, hr, h⟩
  exact ⟨r, hr, isSphere_of_homotopyEquiv p hhom.symm.toHomotopyEquiv h.fixed⟩

omit [DiscreteTopology G] in
/-- **The fixed points of the subgroups of an elementary abelian `p`-group** on a mod `p` cohomology
sphere are empty or mod `p` cohomology spheres. -/
theorem isEmpty_or_isSphere_fixed [Finite G] (hexp : ∀ g : G, g ^ p = 1)
    (hcof : ∀ g : G, IsGCofibration G (fixed (Subgroup.zpowers g) X : Set X))
    (hfin : ∀ g : G, IsFiniteSType (ZMod p) (denominators p (Subgroup.zpowers g))
      (subMulActionCompl (fixed (Subgroup.zpowers g) X))) {n : ℕ} (hX : IsSphere p X n)
    (H : Subgroup G) : IsEmpty (fixed H X) ∨ ∃ r ≤ n, IsSphere p (fixed H X) r := by
  classical
  have h (S : Finset G) : IsEmpty (fixed (Subgroup.closure (S : Set G)) X) ∨
      ∃ r ≤ n, IsSphere p (fixed (Subgroup.closure (S : Set G)) X) r := by
    induction S using Finset.induction_on with
    | empty =>
      let e : fixed (Subgroup.closure ((∅ : Finset G) : Set G)) X ≃ₜ X := {
        toFun := Subtype.val
        invFun := fun x ↦ ⟨x, (mem_fixed _ _).2 (by simp)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := by fun_prop }
      exact .inr ⟨n, le_rfl, isSphere_of_homotopyEquiv p e.toHomotopyEquiv hX⟩
    | insert g S _ ih =>
      rw [Finset.coe_insert, insert_eq, Subgroup.closure_union, sup_comm,
        ← Subgroup.zpowers_eq_closure]
      rcases ih with h | ⟨r, hr, h⟩
      · exact .inl ⟨fun x ↦ h.false ⟨x.1, (mem_fixed _ _).2
          (le_sup_left.trans ((mem_fixed _ _).1 x.2))⟩⟩
      · exact (isEmpty_or_isSphere_fixed_sup hexp _ g (hcof g) (hfin g) h).imp_right
          fun ⟨r', hr', h'⟩ ↦ ⟨r', hr'.trans hr, h'⟩
  have : Fintype H := Fintype.ofFinite H
  have h1 := h (H : Set G).toFinset
  rwa [coe_toFinset, Subgroup.closure_eq] at h1

end Fixed

end TopComb.BorelDimension
