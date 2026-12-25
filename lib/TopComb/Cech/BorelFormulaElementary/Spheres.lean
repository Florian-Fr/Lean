module

public import TopComb.Cech.BorelFormulaElementary.Disks
public import TopComb.Cech.BorelFormulaElementary.Cone

/-!
# Borel's formula for elementary abelian `p`-groups: spheres

Let `G` be a finite commutative group with `g ^ p = 1` for all `g`, that is `G ≅ (ℤ_p)ᵏ`, acting
on a paracompact Hausdorff finitistic space `X` which is a mod `p` Čech cohomology `n`-sphere.
For every subgroup `H` the fixed set `X^H` is a mod `p` Čech cohomology `r(H)`-sphere, where
`r(H) = -1` stands for `X^H = ∅`, and

`n − r(G) = ∑_H (r(H) − r(G))`,

the sum over the subgroups `H` of index `p` (Bredon, *Introduction to Compact Transformation
Groups*, the remark after Theorem III.10.12, p. 165). The formula for disks
(`Cech.borel_formula_disk`) is applied to the cone of `X`, where `(CX, X)` and its fixed sets are
disks of dimension one larger.

* `Cech.IsFixedSphereDimension p X r`: `r : Subgroup G → ℤ` gives the dimensions of the fixed
  sets of the subgroups;
* `Cech.exists_isFixedSphereDimension`: such an `r` exists, `r(H) ≤ n`, and for `p` odd all
  differences `n − r(H)` are even;
* `Cech.borel_formula_sphere`: the formula;
* `Cech.exists_borel_formula_disk`: the statement for a mod `p` Čech cohomology disk `(X, A)`.
-/

@[expose] public section

noncomputable section

open Set MulAction TauCeti TauCeti.MappingCylinder TopComb.MappingCylinder
open scoped Pointwise

namespace TopComb.Cech

universe u

variable {p : ℕ} {G : Type} [CommGroup G] {X : Type u} [TopologicalSpace X] [MulAction G X]

variable (p X) in
/-- **The dimensions of the fixed sets**: `r : Subgroup G → ℤ` is such that for every subgroup
`H` either `X^H` is empty and `r(H) = -1`, or `X^H` is a mod `p` Čech cohomology `r(H)`-sphere. -/
def IsFixedSphereDimension (r : Subgroup G → ℤ) : Prop :=
  ∀ H : Subgroup G, (IsEmpty (fixedPoints H X) ∧ r H = -1) ∨
    ∃ m : ℕ, r H = m ∧ IsModCohomologySphere p (fixedPoints H X) m

variable [Fact p.Prime] [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X]

variable (G X) in
/-- The equivariant map of `X` to a point; its mapping cylinder is the cone of `X`. -/
def mapToPoint : EquivariantMap G X PUnit.{u + 1} where
  toContinuousMap := .const X PUnit.unit
  map_smul' _ _ := rfl

/-- **The fixed sets of the cone are contractible.** -/
instance contractibleSpace_fixedPoints_cone (H : Subgroup G) :
    ContractibleSpace (fixedPoints H (MappingCylinder (mapToPoint G X).toContinuousMap)) := by
  refine contractible_iff_id_nullhomotopic _ |>.2
    ⟨fixedBase (mapToPoint G X) H ⟨PUnit.unit, fun _ => rfl⟩, ?_⟩
  refine ⟨(fixedSlide (mapToPoint G X) H).symm.trans (.cast (.refl _) ?_ rfl)⟩
  exact ContinuousMap.ext fun _ => congrArg (fixedBase (mapToPoint G X) H)
    (Subsingleton.elim (α := fixedPoints H PUnit.{u + 1}) _ _)

/-- **The fixed sets of the cone are disks**: if `r` gives the dimensions of the fixed sets of
`X`, then `((CX)^H, X^H)` is a mod `p` Čech cohomology `(r(H) + 1)`-disk. -/
theorem isModCohomologyDisk_fixedPoints_cone {r : Subgroup G → ℤ}
    (hr : IsFixedSphereDimension p X r) (H : Subgroup G) :
    IsModCohomologyDisk p (fixedPoints H (MappingCylinder (mapToPoint G X).toContinuousMap))
      (Subtype.val ⁻¹' range (incl (mapToPoint G X).toContinuousMap)) (r H + 1).toNat := by
  have hcl := isClosed_fixedPoints_sub (X := MappingCylinder (mapToPoint G X).toContinuousMap) H
  have : ParacompactSpace (fixedPoints H (MappingCylinder (mapToPoint G X).toContinuousMap)) :=
    hcl.isClosedEmbedding_subtypeVal.paracompactSpace
  have he := isClosedEmbedding_fixedIncl (mapToPoint G X) H
  rw [← range_fixedIncl]
  rcases hr H with ⟨hE, h⟩ | ⟨m, h, hm⟩
  · rw [h, range_eq_empty]
    exact isAcyclic_of_contractibleSpace.isModCohomologyDisk p
  · rw [h]
    exact isModCohomologyDisk_of_contractible he.isClosed_range
      (hm.of_homeomorph he.isEmbedding.toHomeomorph)

variable [Finite G] {n : ℕ}

omit [Fact p.Prime] [Finite G] in
theorem isPGroup_of_pow_eq_one (hexp : ∀ g : G, g ^ p = 1) : IsPGroup p G := fun g =>
  ⟨1, by rw [pow_one, hexp]⟩

/-- **The fixed sets of the subgroups are spheres** (Theorem III.7.11 of Bredon, *Introduction to
Compact Transformation Groups*, p. 145, for the subgroups of `G`): if `X` is a mod `p` Čech
cohomology `n`-sphere, every `X^H` is empty or a mod `p` Čech cohomology `r(H)`-sphere with
`r(H) ≤ n`; with `r(H) = -1` for `X^H = ∅`, all `n − r(H)` are even if `p` is odd. -/
theorem exists_isFixedSphereDimension (hX : Finitistic X) (hS : IsModCohomologySphere p X n)
    (hexp : ∀ g : G, g ^ p = 1) : ∃ r : Subgroup G → ℤ, IsFixedSphereDimension p X r ∧
      (∀ H, -1 ≤ r H ∧ r H ≤ n) ∧ (p ≠ 2 → ∀ H, Even ((n : ℤ) - r H)) := by
  have h : ∀ H : Subgroup G, ∃ r : ℤ, ((IsEmpty (fixedPoints H X) ∧ r = -1) ∨
      ∃ m : ℕ, r = m ∧ IsModCohomologySphere p (fixedPoints H X) m) ∧ (-1 ≤ r ∧ r ≤ n) ∧
      (p ≠ 2 → Even ((n : ℤ) - r)) := fun H => by
    rcases fixed_isModCohomologySphere ((isPGroup_of_pow_eq_one hexp).to_subgroup H) hX hS with
      ⟨hE, ho⟩ | ⟨m, hm, hS', he⟩
    · refine ⟨-1, .inl ⟨hE, rfl⟩, by omega, fun hp => ?_⟩
      obtain ⟨a, ha⟩ := ho hp
      exact ⟨a + 1, by omega⟩
    · refine ⟨m, .inr ⟨m, rfl, hS'⟩, by omega, fun hp => ?_⟩
      obtain ⟨a, ha⟩ := he hp
      exact ⟨a, by omega⟩
  choose r h₁ h₂ h₃ using h
  exact ⟨r, h₁, h₂, fun hp H => h₃ H hp⟩

/-- **Borel's formula for elementary abelian `p`-groups** (the remark after Theorem III.10.12 of
Bredon, *Introduction to Compact Transformation Groups*, p. 165): let `G ≅ (ℤ_p)ᵏ` act on a
paracompact Hausdorff finitistic space `X` which is a mod `p` Čech cohomology `n`-sphere, and let
`X^H` be a mod `p` Čech cohomology `r(H)`-sphere for all subgroups `H`, with `r(H) = -1` for
`X^H = ∅`. Then `n − r(G) = ∑_H (r(H) − r(G))`, the sum over the subgroups `H` of index `p`. -/
theorem borel_formula_sphere (hX : Finitistic X) (hS : IsModCohomologySphere p X n)
    (hexp : ∀ g : G, g ^ p = 1) {r : Subgroup G → ℤ} (hr : IsFixedSphereDimension p X r)
    (𝓗 : Finset (Subgroup G)) (h𝓗 : ∀ H, H ∈ 𝓗 ↔ H.index = p) :
    (n : ℤ) - r ⊤ = ∑ H ∈ 𝓗, (r H - r ⊤) := by
  have hA' : ∀ g : G, g • range (incl (mapToPoint G X).toContinuousMap) ⊆
      range (incl (mapToPoint G X).toContinuousMap) := by
    rintro g _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨g • x, incl_smul g x⟩
  have h := borel_formula_disk (finitistic_mappingCylinder_const hX _)
    (isClosedEmbedding_incl (f := (mapToPoint G X).toContinuousMap)).isClosed_range hA' hexp
    (isModCohomologyDisk_fixedPoints_cone hr) 𝓗 h𝓗
  have hc : ∀ H, ((r H + 1).toNat : ℤ) = r H + 1 := fun H => Int.toNat_of_nonneg (by
    rcases hr H with ⟨-, h⟩ | ⟨m, h, -⟩ <;> omega)
  have hbot : r ⊥ = n := by
    have hu : fixedPoints (⊥ : Subgroup G) X = univ := by simp
    have hS' : IsModCohomologySphere p (fixedPoints (⊥ : Subgroup G) X) n :=
      hS.of_homeomorph ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ X)).symm
    rcases hr ⊥ with ⟨hE, -⟩ | ⟨m, h, hm⟩
    · exact (not_isEmpty_iff.2 (nonempty_of_isModCohomologySphere hS') hE).elim
    · rw [h, IsModCohomologySphere.eq hm hS']
  simp only [hc] at h
  rw [hbot] at h
  simpa only [add_sub_add_right_eq_sub] using h

/-- **Borel's formula for elementary abelian `p`-groups acting on a disk** (the remark after
Theorem III.10.12 of Bredon, *Introduction to Compact Transformation Groups*, p. 165, for a pair):
let `G ≅ (ℤ_p)ᵏ` act on a paracompact Hausdorff finitistic space `X`, let `A` be closed and
invariant and let `(X, A)` be a mod `p` Čech cohomology `n`-disk. Then `(X^H, A ∩ X^H)` is a mod
`p` Čech cohomology `r(H)`-disk with `r(H) ≤ n` for every subgroup `H`, with `n − r(H)` even for
`p` odd, and `n − r(G) = ∑_H (r(H) − r(G))`, the sum over the subgroups `H` of index `p`. -/
theorem exists_borel_formula_disk (hX : Finitistic X) {A : Set X} (hA : IsClosed A)
    (hA' : ∀ g : G, g • A ⊆ A) (hD : IsModCohomologyDisk p X A n) (hexp : ∀ g : G, g ^ p = 1) :
    ∃ r : Subgroup G → ℕ, (∀ H : Subgroup G,
        IsModCohomologyDisk p (fixedPoints H X) (Subtype.val ⁻¹' A) (r H) ∧
          r H ≤ n ∧ (p ≠ 2 → Even (n - r H))) ∧
      ∀ 𝓗 : Finset (Subgroup G), (∀ H, H ∈ 𝓗 ↔ H.index = p) →
        (n : ℤ) - r ⊤ = ∑ H ∈ 𝓗, ((r H : ℤ) - r ⊤) := by
  have h : ∀ H : Subgroup G, ∃ r : ℕ,
      IsModCohomologyDisk p (fixedPoints H X) (Subtype.val ⁻¹' A) r ∧ r ≤ n ∧
        (p ≠ 2 → Even (n - r)) := fun H => by
    obtain ⟨r, hr, h, he⟩ := fixed_isModCohomologyDisk
      ((isPGroup_of_pow_eq_one hexp).to_subgroup H) hX hA (fun g => hA' g) hD
    exact ⟨r, h, hr, he⟩
  choose r hr using h
  refine ⟨r, hr, fun 𝓗 h𝓗 => ?_⟩
  have hbot : r ⊥ = n := by
    have hu : fixedPoints (⊥ : Subgroup G) X = univ := by simp
    exact IsModCohomologyDisk.eq (hr ⊥).1
      (hD.of_homeomorph ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ X)).symm rfl)
  rw [← hbot]
  exact borel_formula_disk hX hA hA' hexp (fun H => (hr H).1) 𝓗 h𝓗

end TopComb.Cech
