module

public import TopComb.Cech.OrbitCylinderQuotient

/-!
# The action of `G/H` on `X/H`

Bredon, *Introduction to Compact Transformation Groups*, proof of Lemma III.10.4 (p. 161): "`T/H`
acts semifreely on `X/H`". For a subgroup `H` of a commutative group `G` acting on `X`, the
quotient group `G/H` acts on `X/H` by `(gH)(Hx) = H(gx)`.

* `TopComb.Cech.quotOrbitHomeomorph`: the orbit space of `X/H` under `G/H` is `X/G`, compatibly
  with `ρ : X/H → X/G`.
* `TopComb.Cech.orbitMk_mem_fixedPoints_iff`: for a finite `H` and a connected `G` acting
  continuously on a `T₁` space, `Hx` is fixed by `G/H` exactly when `x` is fixed by `G`.
* `TopComb.Cech.eq_one_of_smul_orbitMk_eq`: if every isotropy group other than `G` lies in `H`,
  then `G/H` acts freely outside its fixed set.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise CategoryTheory TauCeti TauCeti.MappingCylinder
  TopComb.MappingCylinder

universe u v

namespace TopComb.Cech

section Action

variable {G : Type*} [CommGroup G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (H : Subgroup G)

theorem orbitMk_mul_smul (g g' : G) (hg : g⁻¹ * g' ∈ H) (h : H) (x : X) :
    orbitMk H X (g • (h : G) • x) = orbitMk H X (g' • x) := by
  have e : g • (h : G) • x = ((h : G) * (g⁻¹ * g')⁻¹) • g' • x := by
    have hm : (h : G) * (g⁻¹ * g')⁻¹ * g' = g * h := by
      rw [mul_inv_rev, inv_inv, mul_comm g'⁻¹ g, mul_assoc, inv_mul_cancel_right, mul_comm]
    rw [smul_smul, smul_smul, hm]
  rw [e]
  exact orbitMk_smul (⟨_, H.mul_mem h.2 (H.inv_mem hg)⟩ : H) (g' • x)

/-- **`G/H` acts on `X/H`**: `(gH)(Hx) = H(gx)`, for a commutative `G`. -/
instance quotientMulAction : MulAction (G ⧸ H) (orbitRel.Quotient H X) where
  smul a ξ := Quotient.liftOn₂' a ξ (fun g x => orbitMk H X (g • x)) fun g x g' x' hg hx => by
    obtain ⟨h, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hx)
    exact orbitMk_mul_smul H g g' (QuotientGroup.leftRel_apply.1 hg) h x'
  one_smul ξ := by
    induction ξ using Quotient.inductionOn with
    | h x => exact congrArg (orbitMk H X) (one_smul G x)
  mul_smul a b ξ := by
    induction a using QuotientGroup.induction_on with
    | H g =>
      induction b using QuotientGroup.induction_on with
      | H g' =>
        induction ξ using Quotient.inductionOn with
        | h x => exact congrArg (orbitMk H X) (mul_smul g g' x)

theorem quotient_smul_orbitMk (g : G) (x : X) :
    (g : G ⧸ H) • orbitMk H X x = orbitMk H X (g • x) :=
  rfl

/-- **The action of `G/H` on `X/H` is continuous** for a topological group `G` acting
continuously on `X`. -/
instance [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] :
    ContinuousSMul (G ⧸ H) (orbitRel.Quotient H X) := by
  refine ⟨((QuotientGroup.isOpenQuotientMap_mk (N := H)).prodMap
    (isOpenQuotientMap_quotientMk (Γ := H) (T := X))).isQuotientMap.continuous_iff.2 ?_⟩
  exact (orbitMk H X).continuous.comp continuous_smul

/-- `ρ : X/H → X/G` is constant on the orbits of `G/H`. -/
theorem subOrbitMap_smul (a : G ⧸ H) (ξ : orbitRel.Quotient H X) :
    subOrbitMap X H (a • ξ) = subOrbitMap X H ξ := by
  induction a using QuotientGroup.induction_on with
  | H g =>
    induction ξ using Quotient.inductionOn with
    | h x => exact orbitMk_smul g x

/-- **The orbit space of `X/H` under `G/H` is `X/G`** (Bredon, p. 161, `M_π/H` is the mapping
cylinder of `X/H → X/T`), by `ρ`. -/
def quotOrbitHomeomorph :
    orbitRel.Quotient (G ⧸ H) (orbitRel.Quotient H X) ≃ₜ orbitRel.Quotient G X where
  toFun := Quotient.lift (subOrbitMap X H) fun a b hab => by
    obtain ⟨c, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
    exact subOrbitMap_smul H c b
  invFun := Quotient.lift (fun x => orbitMk (G ⧸ H) _ (orbitMk H X x)) fun a b hab => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
    exact orbitMk_smul (g : G ⧸ H) (orbitMk H X b)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h ξ =>
      induction ξ using Quotient.inductionOn with
      | h x => rfl
  right_inv y := by
    induction y using Quotient.inductionOn with
    | h x => rfl
  continuous_toFun := (subOrbitMap X H).continuous.quotient_lift _
  continuous_invFun :=
    ((orbitMk (G ⧸ H) _).continuous.comp (orbitMk H X).continuous).quotient_lift _

theorem quotOrbitHomeomorph_mk (ξ : orbitRel.Quotient H X) :
    quotOrbitHomeomorph H (orbitMk (G ⧸ H) _ ξ) = subOrbitMap X H ξ :=
  rfl

theorem quotOrbitHomeomorph_symm_orbitMk (x : X) :
    (quotOrbitHomeomorph H).symm (orbitMk G X x) = orbitMk (G ⧸ H) _ (orbitMk H X x) :=
  rfl

/-- **`G/H` acts semifreely on `X/H`** (Bredon, p. 161): if every isotropy group of `G` other than
`G` lies in `H`, then an element of `G/H` fixing a point `Hx` with `x ∉ X^G` is the identity. -/
theorem eq_one_of_smul_orbitMk_eq (hH : ∀ x : X, stabilizer G x ≠ ⊤ → stabilizer G x ≤ H)
    {x : X} (hx : x ∉ fixedPoints G X) (a : G ⧸ H) (ha : a • orbitMk H X x = orbitMk H X x) :
    a = 1 := by
  induction a using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨h, hh⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact ha.symm))
    have hst : stabilizer G x ≠ ⊤ := fun htop => hx fun g' =>
      mem_stabilizer_iff.1 (htop ▸ Subgroup.mem_top g')
    have hmem : (h : G) * g ∈ stabilizer G x := by
      rw [mem_stabilizer_iff, mul_smul]
      exact hh
    have hg : g ∈ H := by
      have := H.mul_mem (H.inv_mem h.2) (hH x hst hmem)
      rwa [inv_mul_cancel_left] at this
    exact (QuotientGroup.eq_one_iff g).2 hg

end Action

section Fixed

variable {G : Type*} [CommGroup G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (H : Subgroup G)

/-- **The fixed set of `G/H` on `X/H`** (Bredon, p. 161): for a finite subgroup `H` of a connected
group `G` acting continuously on a `T₁` space, `Hx` is fixed by `G/H` exactly when `x` is fixed by
`G`: the orbit `Gx` would otherwise be a connected subset of the finite set `Hx`. -/
theorem orbitMk_mem_fixedPoints_iff [PreconnectedSpace G] [T1Space X] [Finite H] {x : X} :
    orbitMk H X x ∈ fixedPoints (G ⧸ H) (orbitRel.Quotient H X) ↔ x ∈ fixedPoints G X := by
  refine ⟨fun hx g => ?_, fun hx a => ?_⟩
  · have hfin : (orbit H x).Finite := Set.finite_range _
    have hmaps : MapsTo (fun g : G => g • x) univ (orbit H x) := fun g _ =>
      orbitRel_apply.1 (Quotient.exact (hx (g : G ⧸ H)))
    exact isPreconnected_univ.constant_of_mapsTo hfin.isDiscrete
      (continuous_id.smul continuous_const).continuousOn hmaps (mem_univ g) (mem_univ 1) |>.trans
        (one_smul G x)
  · induction a using QuotientGroup.induction_on with
    | H g => exact congrArg (orbitMk H X) (hx g)

end Fixed

section Cylinder

variable {G : Type*} [CommGroup G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (H : Subgroup G)

/-- **The image of the fixed set of `G/H` in `X*`** (Bredon, p. 161): for a finite subgroup `H` of a
connected group `G` acting continuously on a `T₁` space, `ρ((X/H)^{G/H}) = π(X^G)`. -/
theorem image_subOrbitMap_fixedPoints [PreconnectedSpace G] [T1Space X] [Finite H] :
    subOrbitMap X H '' fixedPoints (G ⧸ H) (orbitRel.Quotient H X) =
      orbitMk G X '' fixedPoints G X := by
  ext y
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    induction ξ using Quotient.inductionOn with
    | h x => exact ⟨x, (orbitMk_mem_fixedPoints_iff H (x := x)).1 hξ, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨orbitMk H X x, (orbitMk_mem_fixedPoints_iff H).2 hx, rfl⟩

omit [TopologicalSpace G] [ContinuousSMul G X] in
theorem subCyl_square (ξ : orbitRel.Quotient H X) :
    orbitMk (G ⧸ H) (orbitRel.Quotient H X) (Homeomorph.refl _ ξ) =
      (quotOrbitHomeomorph H).symm (subOrbitMap X H ξ) := by
  induction ξ using Quotient.inductionOn with
  | h x => rfl

/-- **The mapping cylinder of `ρ : X/H → X*` is that of the orbit map of `X/H` under `G/H`**,
by the identity of `X/H` and `X* ≅ (X/H)/(G/H)`. -/
def subCylHomeomorph :
    MappingCylinder (subOrbitMap X H) ≃ₜ OrbitCyl (G ⧸ H) (orbitRel.Quotient H X) :=
  cylHomeomorph (Homeomorph.refl _) (quotOrbitHomeomorph H).symm (subCyl_square H)

omit [TopologicalSpace G] [ContinuousSMul G X] in
theorem preimage_subCylHomeomorph (E : Set (orbitRel.Quotient (G ⧸ H) (orbitRel.Quotient H X))) :
    subCylHomeomorph H ⁻¹'
        (orbitCylBottom (G ⧸ H) (orbitRel.Quotient H X) ∪
          proj (orbitMk (G ⧸ H) (orbitRel.Quotient H X)) ⁻¹' E) =
      range (incl (subOrbitMap X H)) ∪ proj (subOrbitMap X H) ⁻¹'
        ((quotOrbitHomeomorph H).symm ⁻¹' E) :=
  cylMap_preimage_bottom_union _ _ (subCyl_square H) E

/-- **`M_π/H` is the mapping cylinder of the orbit map of `X/H` under `G/H`** (Bredon, p. 161). -/
def orbitCylQuotHomeomorph :
    orbitRel.Quotient H (OrbitCyl G X) ≃ₜ OrbitCyl (G ⧸ H) (orbitRel.Quotient H X) :=
  (orbitCylQuotientHomeomorph H).trans (subCylHomeomorph H)

theorem coe_orbitCylQuotHomeomorph :
    ⇑(orbitCylQuotHomeomorph (X := X) H) = subCylHomeomorph H ∘ orbitCylQuotientHomeomorph H :=
  rfl

/-- **`X'/H` is the set `X'` of the action of `G/H` on `X/H`** (Bredon, p. 161): under
`M_π/H ≅ M_{X/H → (X/H)/(G/H)}`, the set `X'/H` corresponds to `X/H ∪ F_{X/H}`, for a finite
subgroup `H` of a connected group `G` acting continuously on a `T₁` space. -/
theorem preimage_orbitCylQuotHomeomorph [PreconnectedSpace G] [T1Space X] [Finite H] :
    orbitCylQuotHomeomorph H ⁻¹' orbitCylAug (G ⧸ H) (orbitRel.Quotient H X) =
      orbitMk H (OrbitCyl G X) '' orbitCylAug G X := by
  have hE : (quotOrbitHomeomorph H).symm ⁻¹'
      (orbitMk (G ⧸ H) (orbitRel.Quotient H X) '' fixedPoints (G ⧸ H) (orbitRel.Quotient H X)) =
        orbitMk G X '' fixedPoints G X := by
    rw [Homeomorph.preimage_symm, image_image, ← image_subOrbitMap_fixedPoints (X := X) H]
    rfl
  rw [orbitCylAug_eq_bottom_union, orbitCylAug_eq_bottom_union]
  rw [coe_orbitCylQuotHomeomorph, preimage_comp]
  rw [preimage_subCylHomeomorph, hE, preimage_orbitCylQuotientHomeomorph]

end Cylinder

section Rational

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [LocallyCompactSpace G]
  [PathConnectedSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ) (H : Subgroup G) [Fintype H]

variable (X) in
/-- **The map `Ȟⁿ(M_ρ', X'_{X/H}) → Ȟⁿ(M_π, X')`** of `M_π → M_π/H ≅ M_ρ'`, for the orbit map
`ρ'` of `X/H` under `G/H`. -/
def orbitCylQuotCohomologyMap :
    cohomology PUnit.{1} (OrbitCyl (G ⧸ H) (orbitRel.Quotient H X))
        (orbitCylAug (G ⧸ H) (orbitRel.Quotient H X)) M n ⟶
      cohomology PUnit.{1} (OrbitCyl G X) (orbitCylAug G X) M n :=
  (cohomologyIsoOfHomeomorph .rel M n (orbitCylQuotHomeomorph H)
      (preimage_orbitCylQuotHomeomorph H)).hom ≫
    quotientProjCohomologyMap H (orbitCylAug G X) M n

/-- **`Ȟ*(M_π, X') ≅ Ȟ*(M_ρ', X'_{X/H})` rationally** (Bredon, p. 161, by Theorem III.7.2): for a
finite subgroup `H` of a path connected locally compact commutative group `G` acting continuously
on `X`, with `|H|` a unit of `R`, the map of `M_π → M_π/H ≅ M_ρ'` is bijective on
`Ȟⁿ(·, ·; M)`, where `ρ'` is the orbit map of `X/H` under `G/H`. -/
theorem bijective_orbitCylQuotCohomologyMap (hH : IsUnit (Fintype.card H : R)) :
    Function.Bijective (orbitCylQuotCohomologyMap X M n H).hom := by
  have hT : ∀ g : G, g • orbitCylAug G X ⊆ orbitCylAug G X := smul_orbitCylAug_subset
  exact (bijective_quotientProjCohomologyMap_orbitCyl M n H hH hT).comp
    (ConcreteCategory.bijective_of_isIso _)

end Rational

end TopComb.Cech
