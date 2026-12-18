module

public import TopComb.Cech.OrbitCylinderRestrict
public import TopComb.Cech.SubgroupTransfer

/-!
# The action on the mapping cylinder of an orbit map, and Theorem III.7.2 for a subgroup

Bredon, *Introduction to Compact Transformation Groups*, proof of Lemma III.10.4 (p. 161): "since
`T` acts trivially in cohomology, 7.2 shows that `Ȟ*(M_π, X') ≈ Ȟ*(M_π/H, X'/H)` for rational
coefficients". The group `G` acts on `M_π` by `g [t, x] = [t, g x]`, trivially on the base.

* `TopComb.Cech.smulCohomologyMap_eq_one_of_joined`: an element joined to `1` by a path acts
  trivially on `Ȟⁿ(Y, A; M)`, for a continuous action and an invariant `A`.
* `TopComb.Cech.bijective_quotientProjCohomologyMap_of_smul_eq_one`: Theorem III.7.2 for a finite
  group acting trivially in cohomology, with `|G|` invertible in `R`:
  `π^* : Ȟⁿ(Y/G, A/G; M) → Ȟⁿ(Y, A; M)` is bijective.
* `TopComb.Cech.orbitCylSMulMap`, the action of `G` on `M_π`, continuous for a locally compact
  `G` acting continuously on `X`; `X'` and the parts `M_A` over invariant sets are invariant.
* `TopComb.Cech.bijective_quotientProjCohomologyMap_orbitCyl`: for a path connected `G` (the
  circle) and a finite subgroup `H` with `|H|` invertible in `R` (rational coefficients),
  `Ȟⁿ(M_π/H, T/H; M) → Ȟⁿ(M_π, T; M)` is bijective for every invariant `T ⊆ M_π`, for instance
  `T = X'`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory TauCeti TauCeti.MappingCylinder Pointwise unitInterval

universe u v

namespace TopComb.Cech

open TopComb.MappingCylinder

section Trivial

variable {G : Type*} [Group G] [TopologicalSpace G] {Y : Type u} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] [ParacompactSpace Y] [T2Space Y] {A : Set Y}
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ) (hA : ∀ g : G, g • A ⊆ A)

/-- **Elements of the identity path component act trivially in cohomology** (Bredon, p. 161):
if `g` is joined to `1` by a path, then `g^* = 1` on `Ȟⁿ(Y, A; M)` for an invariant `A`. -/
theorem smulCohomologyMap_eq_one_of_joined {g : G} (hg : Joined 1 g) :
    smulCohomologyMap M n hA g = 𝟙 _ := by
  let f : G → C(Y, Y) := fun c => ⟨fun y => c • y, continuous_const_smul c⟩
  let γ := hg.somePath
  let F : (f 1).Homotopy (f g) :=
    { toFun := fun p => γ p.1 • p.2
      continuous_toFun := (γ.continuous.comp continuous_fst).smul continuous_snd
      map_zero_left := fun y => by
        show γ 0 • y = (1 : G) • y
        rw [γ.source]
      map_one_left := fun y => by
        show γ 1 • y = g • y
        rw [γ.target] }
  have h := cohomologyMap_eq_of_homotopy (k := .rel) (M := M) (n := n) F (A := A) (B := A)
    (fun t x hx => hA (γ t) (smul_mem_smul_set hx)) (subset_preimage_smul hA 1)
    (subset_preimage_smul hA g)
  rw [← smulCohomologyMap_one M n hA]
  exact h.symm

/-- **Theorem III.7.2 for a group acting trivially in cohomology** (Bredon, p. 142): for a finite
group `H` acting on `Y` with every `h^*` the identity on `Ȟⁿ(Y, A; M)` and `|H|` a unit of `R`,
`π^* : Ȟⁿ(Y/H, A/H; M) → Ȟⁿ(Y, A; M)` is bijective. -/
theorem bijective_quotientProjCohomologyMap_of_smul_eq_one {H : Type*} [Group H] [Fintype H]
    [MulAction H Y] [ContinuousConstSMul H Y] (hA : ∀ h : H, h • A ⊆ A)
    (hH : IsUnit (Fintype.card H : R)) (htriv : ∀ h : H, smulCohomologyMap M n hA h = 𝟙 _) :
    Function.Bijective (quotientProjCohomologyMap H A M n).hom := by
  have hb := bijective_quotientProjCohomologyMap_invariants (M := M) (n := n) hA hH
  have hinv : ∀ x, x ∈ (cohomologyRep M n hA).invariants := fun x =>
    (mem_cohomologyRep_invariants_iff M n hA x).2 fun h => by
      rw [htriv]
      rfl
  refine ⟨fun a b hab => hb.1 (Subtype.ext hab), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hb.2 ⟨y, hinv y⟩
  exact ⟨x, congrArg Subtype.val hx⟩

variable [PathConnectedSpace G]

include hA in
/-- **A path connected group acts trivially in cohomology**, and so does each of its subgroups:
for `h ∈ H ≤ G` and a `G`-invariant `A`, `h^* = 1` on `Ȟⁿ(Y, A; M)`. -/
theorem smulCohomologyMap_subgroup_eq_one (H : Subgroup G) (hAH : ∀ h : H, h • A ⊆ A) (h : H) :
    smulCohomologyMap M n hAH h = 𝟙 _ :=
  smulCohomologyMap_eq_one_of_joined M n hA (PathConnectedSpace.joined 1 (h : G))

include hA in
/-- **Theorem III.7.2 for a finite subgroup of a path connected group** (Bredon, p. 161): for a
finite subgroup `H` of a path connected group `G` acting continuously on `Y`, a `G`-invariant `A`
and `|H|` a unit of `R`, `π^* : Ȟⁿ(Y/H, A/H; M) → Ȟⁿ(Y, A; M)` is bijective. -/
theorem bijective_quotientProjCohomologyMap_subgroup (H : Subgroup G) [Fintype H]
    (hH : IsUnit (Fintype.card H : R)) :
    Function.Bijective (quotientProjCohomologyMap H A M n).hom :=
  bijective_quotientProjCohomologyMap_of_smul_eq_one M n (fun h => hA h) hH
    (smulCohomologyMap_subgroup_eq_one M n hA H fun h => hA h)

end Trivial

section Action

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

theorem orbitCylSMul_square (g : G) (x : X) :
    orbitMk G X ((⟨fun x => g • x, continuous_const_smul g⟩ : C(X, X)) x) =
      ContinuousMap.id _ (orbitMk G X x) :=
  orbitMk_smul g x

/-- **The action of `g ∈ G` on `M_π`**: `[t, x] ↦ [t, g x]`, the identity on the base `X*`. -/
def orbitCylSMulMap (g : G) : C(OrbitCyl G X, OrbitCyl G X) :=
  cylMap ⟨fun x => g • x, continuous_const_smul g⟩ (ContinuousMap.id _) (orbitCylSMul_square g)

instance : SMul G (OrbitCyl G X) :=
  ⟨fun g m => orbitCylSMulMap g m⟩

theorem orbitCyl_smul_mkCyl (g : G) (q : I × X) :
    g • mkCyl (orbitMk G X) q = mkCyl (orbitMk G X) (q.1, g • q.2) :=
  cylMap_mkCyl _ _ _ q

theorem orbitCyl_smul_mkBase (g : G) (y : orbitRel.Quotient G X) :
    g • mkBase (orbitMk G X) y = mkBase (orbitMk G X) y :=
  cylMap_mkBase _ _ _ y

theorem orbitCyl_smul_incl (g : G) (x : X) :
    g • incl (orbitMk G X) x = incl (orbitMk G X) (g • x) := by
  rw [incl_apply, incl_apply, orbitCyl_smul_mkCyl]

theorem proj_orbitCyl_smul (g : G) (m : OrbitCyl G X) :
    proj (orbitMk G X) (g • m) = proj (orbitMk G X) m :=
  proj_cylMap _ _ _ m

/-- **`G` acts on `M_π`.** -/
instance : MulAction G (OrbitCyl G X) where
  one_smul m := by
    induction m using ind with
    | cyl q => rw [orbitCyl_smul_mkCyl (1 : G) q, one_smul]
    | base y => rw [orbitCyl_smul_mkBase (1 : G) y]
  mul_smul g h m := by
    induction m using ind with
    | cyl q =>
      rw [orbitCyl_smul_mkCyl (g * h) q, orbitCyl_smul_mkCyl h q, orbitCyl_smul_mkCyl g, mul_smul]
    | base y =>
      rw [orbitCyl_smul_mkBase (g * h) y, orbitCyl_smul_mkBase h y, orbitCyl_smul_mkBase g y]

instance : ContinuousConstSMul G (OrbitCyl G X) :=
  ⟨fun g => (orbitCylSMulMap g).continuous⟩

/-- **The action on `M_π` is continuous** for a locally compact group acting continuously on
`X`. -/
instance [TopologicalSpace G] [LocallyCompactSpace G] [ContinuousSMul G X] :
    ContinuousSMul G (OrbitCyl G X) := by
  refine ⟨continuous_prod_iff.2 ⟨?_, ?_⟩⟩
  · exact ((mkCyl (orbitMk G X)).continuous.comp (continuous_snd.fst.prodMk
      (continuous_fst.smul continuous_snd.snd))).congr fun q =>
        (orbitCyl_smul_mkCyl q.1 q.2).symm
  · exact ((mkBase (orbitMk G X)).continuous.comp continuous_snd).congr fun q =>
      (orbitCyl_smul_mkBase q.1 q.2).symm

/-- **`X'` is invariant.** -/
theorem smul_orbitCylAug_subset (g : G) : g • orbitCylAug G X ⊆ orbitCylAug G X := by
  rintro _ ⟨m, hm | hm, rfl⟩
  · obtain ⟨x, rfl⟩ := hm
    show g • incl (orbitMk G X) x ∈ _
    rw [orbitCyl_smul_incl g x]
    exact Or.inl ⟨_, rfl⟩
  · obtain ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩ := hm
    show g • mkCyl (orbitMk G X) (t, x) ∈ _
    rw [orbitCyl_smul_mkCyl g (t, x)]
    exact Or.inr ⟨(t, g • x), ⟨mem_univ _, smul_fixedPoints_subset g (smul_mem_smul_set hx)⟩,
      rfl⟩

/-- **The part of `M_π` over an invariant set is invariant.** -/
theorem smul_orbitCylOver_subset {A : Set X} (hA : ∀ g : G, g • A ⊆ A) (g : G) :
    g • orbitCylOver G X A ⊆ orbitCylOver G X A := by
  rintro _ ⟨m, ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩, rfl⟩
  show g • mkCyl (orbitMk G X) (t, x) ∈ _
  rw [orbitCyl_smul_mkCyl g (t, x)]
  exact ⟨(t, g • x), ⟨mem_univ _, hA g (smul_mem_smul_set hx)⟩, rfl⟩

end Action

section Rational

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [PathConnectedSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)] [ParacompactSpace (orbitRel.Quotient G X)]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **`G` acts trivially on `Ȟ*(M_π, T)`** (Bredon, p. 161, "`T` acts trivially in cohomology"):
for a path connected locally compact group `G` acting continuously on `X` and an invariant
`T ⊆ M_π` (for instance `X'`), every `g^*` is the identity on `Ȟⁿ(M_π, T; M)`. -/
theorem smulCohomologyMap_orbitCyl_eq_one {T : Set (OrbitCyl G X)} (hT : ∀ g : G, g • T ⊆ T)
    (g : G) : smulCohomologyMap M n hT g = 𝟙 _ :=
  smulCohomologyMap_eq_one_of_joined M n hT (PathConnectedSpace.joined 1 g)

/-- **`Ȟ*(M_π, T) ≅ Ȟ*(M_π/H, T/H)`** (Bredon, p. 161, by Theorem III.7.2): for a finite subgroup
`H` of a path connected locally compact group `G` acting continuously on `X`, an invariant
`T ⊆ M_π` (for instance `X'`) and `|H|` a unit of `R` (rational coefficients), the map of the
orbit map `M_π → M_π/H` is bijective on `Ȟⁿ(·, ·; M)`. -/
theorem bijective_quotientProjCohomologyMap_orbitCyl (H : Subgroup G) [Fintype H]
    (hH : IsUnit (Fintype.card H : R)) {T : Set (OrbitCyl G X)} (hT : ∀ g : G, g • T ⊆ T) :
    Function.Bijective (quotientProjCohomologyMap H T M n).hom :=
  bijective_quotientProjCohomologyMap_subgroup M n hT H hH

end Rational

end TopComb.Cech
