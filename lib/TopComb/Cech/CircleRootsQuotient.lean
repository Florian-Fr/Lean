module

public import TopComb.Cech.SemifreeQuotient
public import TopComb.Cech.CircleIsotropy
public import TopComb.TransformationGroups.ToralSubgroups

/-!
# The circle acting on `X/μ_N` through `z ↦ z^N`

Bredon, *Introduction to Compact Transformation Groups*, proof of Lemma III.10.4 (p. 161): "`T/H`
acts semifreely on `X/H`", with `T/H ≅ T`. For the group `μ_N = circleRoots N` of `N`-th roots of
unity, `w ↦ w^N` induces `Circle/μ_N ≅ Circle`, and the circle acts on `X/μ_N` by
`w^N · μ_N x = μ_N (w x)`.

* `TopComb.Cech.RootsQuot X N`: `X/μ_N` with this action of the circle, which is continuous for a
  continuous action on `X`.
* `TopComb.Cech.rootsQuot_semifree`: the action is semifree when every isotropy group other than
  the circle lies in `μ_N`; `TopComb.Cech.rootsMk_mem_fixedPoints_iff`: its fixed set is the image
  of `X^T`.
* `TopComb.Cech.rootsQuotOrbitHomeomorph`: the orbit space of `X/μ_N` is `X*`.
* `TopComb.Cech.bijective_rootsCylCohomologyMap`: rationally, `Ȟ*(M_π, X')` is the corresponding
  group of the mapping cylinder of the orbit map of `X/μ_N`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise CategoryTheory TauCeti TauCeti.MappingCylinder
  TopComb.MappingCylinder

universe u v

namespace TopComb.Cech

section Group

variable {N : ℕ}

theorem surjective_powMonoidHom_circle (hN : 0 < N) :
    Function.Surjective (powMonoidHom N : Circle →* Circle) :=
  fun z => exists_pow_eq_circle hN z

/-- **`Circle/μ_N ≅ Circle`** (Bredon, p. 161, `T/H ≅ T`), by `w μ_N ↦ w^N`. -/
def circleRootsQuotientEquiv (hN : 0 < N) : Circle ⧸ circleRoots N ≃* Circle :=
  QuotientGroup.quotientKerEquivOfSurjective _ (surjective_powMonoidHom_circle hN)

theorem circleRootsQuotientEquiv_mk (hN : 0 < N) (w : Circle) :
    circleRootsQuotientEquiv hN (w : Circle ⧸ circleRoots N) = w ^ N :=
  rfl

theorem circleRootsQuotientEquiv_symm_pow (hN : 0 < N) (w : Circle) :
    (circleRootsQuotientEquiv hN).symm (w ^ N) = w :=
  (MulEquiv.symm_apply_eq _).2 (circleRootsQuotientEquiv_mk hN w).symm

theorem continuous_circleRootsQuotientEquiv (hN : 0 < N) :
    Continuous (circleRootsQuotientEquiv hN) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (continuous_id.pow N)

/-- **`Circle/μ_N ≅ Circle` as topological groups**: `w μ_N ↦ w^N` is a homeomorphism. -/
def circleRootsQuotientHomeomorph (hN : 0 < N) : Circle ⧸ circleRoots N ≃ₜ Circle :=
  (continuous_circleRootsQuotientEquiv hN).homeoOfEquivCompactToT2
    (f := (circleRootsQuotientEquiv hN).toEquiv)

theorem coe_circleRootsQuotientHomeomorph_symm (hN : 0 < N) :
    ⇑(circleRootsQuotientHomeomorph hN).symm = (circleRootsQuotientEquiv hN).symm :=
  rfl

end Group

section Space

variable (X : Type u) [TopologicalSpace X] [MulAction Circle X] (N : ℕ)

/-- **`X/μ_N` as a circle space** (Bredon, p. 161): the orbit space of `X` under the `N`-th roots
of unity, on which the circle acts through `Circle ≅ Circle/μ_N`, `w^N ↤ w μ_N`. -/
def RootsQuot : Type u :=
  orbitRel.Quotient (circleRoots N) X

instance : TopologicalSpace (RootsQuot X N) :=
  inferInstanceAs (TopologicalSpace (orbitRel.Quotient (circleRoots N) X))

instance [NeZero N] : MulAction Circle (RootsQuot X N) :=
  letI : MulAction (Circle ⧸ circleRoots N) (RootsQuot X N) := quotientMulAction (circleRoots N)
  MulAction.compHom _ (circleRootsQuotientEquiv (Nat.pos_of_neZero N)).symm.toMonoidHom

variable {X N}

/-- The orbit map `X → X/μ_N`. -/
def rootsMk : C(X, RootsQuot X N) :=
  orbitMk (circleRoots N) X

theorem smul_rootsMk [NeZero N] (z : Circle) (x : X) :
    z • (rootsMk x : RootsQuot X N) = ((circleRootsQuotientEquiv (Nat.pos_of_neZero N)).symm z •
      orbitMk (circleRoots N) X x : orbitRel.Quotient (circleRoots N) X) :=
  rfl

/-- **`w^N · μ_N x = μ_N (w x)`.** -/
theorem pow_smul_rootsMk [NeZero N] (w : Circle) (x : X) :
    w ^ N • (rootsMk x : RootsQuot X N) = rootsMk (w • x) := by
  rw [smul_rootsMk, circleRootsQuotientEquiv_symm_pow]
  rfl

/-- **The circle acts continuously on `X/μ_N`** for a continuous action on `X`. -/
instance [NeZero N] [ContinuousSMul Circle X] : ContinuousSMul Circle (RootsQuot X N) :=
  ⟨by
    have := (continuous_smul : Continuous fun p : (Circle ⧸ circleRoots N) ×
      orbitRel.Quotient (circleRoots N) X => p.1 • p.2).comp
        ((circleRootsQuotientHomeomorph (Nat.pos_of_neZero N)).symm.continuous.prodMap
          continuous_id)
    exact this⟩

/-- The fixed set of the circle on `X/μ_N` is that of `Circle/μ_N`. -/
theorem fixedPoints_rootsQuot [NeZero N] :
    (fixedPoints Circle (RootsQuot X N) : Set (orbitRel.Quotient (circleRoots N) X)) =
      fixedPoints (Circle ⧸ circleRoots N) (orbitRel.Quotient (circleRoots N) X) := by
  ext ξ
  induction ξ using Quotient.inductionOn with
  | h x =>
    refine ⟨fun h a => ?_, fun h z => (smul_rootsMk z x).trans
      (h ((circleRootsQuotientEquiv (Nat.pos_of_neZero N)).symm z))⟩
    have := (smul_rootsMk (circleRootsQuotientEquiv (Nat.pos_of_neZero N) a) x).symm.trans
      (h (circleRootsQuotientEquiv (Nat.pos_of_neZero N) a))
    rwa [MulEquiv.symm_apply_apply] at this

/-- **The fixed set of the circle on `X/μ_N`** (Bredon, p. 161): for a continuous action on a `T₁`
space, `μ_N x` is fixed exactly when `x` is. -/
theorem rootsMk_mem_fixedPoints_iff [NeZero N] [ContinuousSMul Circle X] [T1Space X] {x : X} :
    (rootsMk x : RootsQuot X N) ∈ fixedPoints Circle (RootsQuot X N) ↔
      x ∈ fixedPoints Circle X := by
  have := finite_circleRoots (Nat.pos_of_neZero N)
  exact (Set.ext_iff.1 fixedPoints_rootsQuot (rootsMk x)).trans
    (orbitMk_mem_fixedPoints_iff (circleRoots N))

/-- **The circle acts semifreely on `X/μ_N`** (Bredon, p. 161): if every isotropy group of the
action on `X` other than the circle lies in `μ_N`, then only the identity fixes a point of `X/μ_N`
outside its fixed set. -/
theorem rootsQuot_semifree [NeZero N]
    (hH : ∀ x : X, stabilizer Circle x ≠ ⊤ → stabilizer Circle x ≤ circleRoots N) (z : Circle)
    (ξ : RootsQuot X N) (hξ : ξ ∉ fixedPoints Circle (RootsQuot X N)) (hz : z • ξ = ξ) :
    z = 1 := by
  induction ξ using Quotient.inductionOn with
  | h x =>
    have hx : x ∉ fixedPoints Circle X := fun hx => hξ fun w => by
      obtain ⟨v, rfl⟩ := exists_pow_eq_circle (Nat.pos_of_neZero N) w
      exact (pow_smul_rootsMk v x).trans (congrArg rootsMk (hx v))
    have := eq_one_of_smul_orbitMk_eq (circleRoots N) hH hx
      ((circleRootsQuotientEquiv (Nat.pos_of_neZero N)).symm z) ((smul_rootsMk z x).symm.trans hz)
    exact (MulEquiv.map_eq_one_iff _).1 this

/-- **The orbit space of `X/μ_N` under the circle is `X*`**, by `μ_N x ↦ T x`. -/
def rootsQuotOrbitHomeomorph [NeZero N] :
    orbitRel.Quotient Circle (RootsQuot X N) ≃ₜ orbitRel.Quotient Circle X where
  toFun := Quotient.lift (subOrbitMap X (circleRoots N)) fun a b hab => by
    obtain ⟨z, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
    exact subOrbitMap_smul (circleRoots N)
      ((circleRootsQuotientEquiv (Nat.pos_of_neZero N)).symm z) b
  invFun := Quotient.lift (fun x => orbitMk Circle (RootsQuot X N) (rootsMk x)) fun a b hab => by
    obtain ⟨w, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
    show orbitMk Circle (RootsQuot X N) (rootsMk (w • b)) = _
    rw [← pow_smul_rootsMk]
    exact orbitMk_smul _ _
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h ξ =>
      induction ξ using Quotient.inductionOn with
      | h x => rfl
  right_inv y := by
    induction y using Quotient.inductionOn with
    | h x => rfl
  continuous_toFun := (subOrbitMap X (circleRoots N)).continuous.quotient_lift _
  continuous_invFun :=
    ((orbitMk Circle (RootsQuot X N)).continuous.comp rootsMk.continuous).quotient_lift _

theorem rootsQuotOrbitHomeomorph_symm_orbitMk [NeZero N] (x : X) :
    (rootsQuotOrbitHomeomorph (N := N)).symm (orbitMk Circle X x) =
      orbitMk Circle (RootsQuot X N) (rootsMk x) :=
  rfl

end Space

section Cylinder

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] {N : ℕ} [NeZero N]

/-- The orbit spaces of `X/μ_N` under `Circle/μ_N` and under the circle agree. -/
def rootsOrbitHomeomorph :
    orbitRel.Quotient (Circle ⧸ circleRoots N) (orbitRel.Quotient (circleRoots N) X) ≃ₜ
      orbitRel.Quotient Circle (RootsQuot X N) :=
  (quotOrbitHomeomorph (circleRoots N)).trans rootsQuotOrbitHomeomorph.symm

theorem rootsCyl_square (ξ : orbitRel.Quotient (circleRoots N) X) :
    orbitMk Circle (RootsQuot X N) (Homeomorph.refl (RootsQuot X N) ξ) =
      rootsOrbitHomeomorph (orbitMk (Circle ⧸ circleRoots N) _ ξ) := by
  induction ξ using Quotient.inductionOn with
  | h x => rfl

/-- **The mapping cylinder of the orbit map of `X/μ_N` under `Circle/μ_N` is that under the
circle.** -/
def rootsCylHomeomorph :
    OrbitCyl (Circle ⧸ circleRoots N) (orbitRel.Quotient (circleRoots N) X) ≃ₜ
      OrbitCyl Circle (RootsQuot X N) :=
  cylHomeomorph (Homeomorph.refl (RootsQuot X N)) rootsOrbitHomeomorph rootsCyl_square

theorem preimage_rootsCylHomeomorph :
    rootsCylHomeomorph ⁻¹' orbitCylAug Circle (RootsQuot X N) =
      orbitCylAug (Circle ⧸ circleRoots N) (orbitRel.Quotient (circleRoots N) X) := by
  have hE : orbitMk Circle (RootsQuot X N) '' fixedPoints Circle (RootsQuot X N) =
      rootsOrbitHomeomorph '' (orbitMk (Circle ⧸ circleRoots N) _ ''
        fixedPoints (Circle ⧸ circleRoots N) (orbitRel.Quotient (circleRoots N) X)) := by
    rw [image_image, ← fixedPoints_rootsQuot]
    exact image_congr fun ξ _ => rootsCyl_square ξ
  rw [orbitCylAug_eq_bottom_union, orbitCylAug_eq_bottom_union, hE]
  exact (cylMap_preimage_bottom_union _ _ rootsCyl_square _).trans
    (by erw [Homeomorph.preimage_image]; rfl)

variable [ContinuousSMul Circle X]

/-- **`M_π/μ_N` is the mapping cylinder of the orbit map of the circle space `X/μ_N`**
(Bredon, p. 161). -/
def orbitCylRootsHomeomorph :
    orbitRel.Quotient (circleRoots N) (OrbitCyl Circle X) ≃ₜ OrbitCyl Circle (RootsQuot X N) :=
  (orbitCylQuotHomeomorph (circleRoots N)).trans rootsCylHomeomorph

theorem coe_orbitCylRootsHomeomorph :
    ⇑(orbitCylRootsHomeomorph (X := X) (N := N)) =
      rootsCylHomeomorph ∘ orbitCylQuotHomeomorph (circleRoots N) :=
  rfl

/-- **`X'/μ_N` is the set `X'` of the circle space `X/μ_N`** (Bredon, p. 161), for a continuous
action of the circle on a `T₁` space. -/
theorem preimage_orbitCylRootsHomeomorph [T1Space X] :
    orbitCylRootsHomeomorph ⁻¹' orbitCylAug Circle (RootsQuot X N) =
      orbitMk (circleRoots N) (OrbitCyl Circle X) '' orbitCylAug Circle X := by
  have := finite_circleRoots (Nat.pos_of_neZero N)
  rw [coe_orbitCylRootsHomeomorph, preimage_comp, preimage_rootsCylHomeomorph,
    preimage_orbitCylQuotHomeomorph]

end Cylinder

section Rational

variable (X : Type u) [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ) (N : ℕ) [NeZero N]

/-- **The map `Ȟⁿ(M_ρ, X'_{X/μ_N}) → Ȟⁿ(M_π, X')`** of `M_π → M_π/μ_N ≅ M_ρ`, for the orbit map
`ρ` of the circle space `X/μ_N`. -/
def rootsCylCohomologyMap :
    cohomology PUnit.{1} (OrbitCyl Circle (RootsQuot X N)) (orbitCylAug Circle (RootsQuot X N))
        M n ⟶ cohomology PUnit.{1} (OrbitCyl Circle X) (orbitCylAug Circle X) M n :=
  haveI := finite_circleRoots (Nat.pos_of_neZero N)
  haveI := Fintype.ofFinite (circleRoots N)
  (cohomologyIsoOfHomeomorph .rel M n orbitCylRootsHomeomorph
      (preimage_orbitCylRootsHomeomorph (N := N))).hom ≫
    quotientProjCohomologyMap (circleRoots N) (orbitCylAug Circle X) M n

/-- **`Ȟ*(M_π, X') ≅ Ȟ*(M_ρ, X'_{X/μ_N})` rationally** (Bredon, p. 161, by Theorem III.7.2): for
a continuous action of the circle and coefficients in a `ℚ`-algebra `R`, the map of
`M_π → M_π/μ_N ≅ M_ρ` is bijective on `Ȟⁿ(·, ·; M)`, where `ρ` is the orbit map of the circle
space `X/μ_N`. -/
theorem bijective_rootsCylCohomologyMap [Algebra ℚ R] :
    Function.Bijective (rootsCylCohomologyMap X M n N).hom := by
  have := finite_circleRoots (Nat.pos_of_neZero N)
  let := Fintype.ofFinite (circleRoots N)
  have hH : IsUnit (Fintype.card (circleRoots N) : R) := by
    have h : ((Fintype.card (circleRoots N) : ℚ)) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simpa using h.isUnit.map (algebraMap ℚ R)
  have hT : ∀ g : Circle, g • orbitCylAug Circle X ⊆ orbitCylAug Circle X :=
    smul_orbitCylAug_subset
  exact (bijective_quotientProjCohomologyMap_orbitCyl M n (circleRoots N) hH hT).comp
    (ConcreteCategory.bijective_of_isIso _)

end Rational

end TopComb.Cech
