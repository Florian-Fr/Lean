module

public import TopComb.TransformationGroups.ExercisesIIIDegreeShift
public import TopComb.Cech.ExercisesIIITopVanishing
public import TopComb.Cech.SphereHalves
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Exercise III.11: free actions on cohomology spheres and periodic cohomology

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise
III.11 (p. 168), for odd `n`: if a finite group `G` acts freely on a compact Hausdorff space `X`
with the integral Čech cohomology of the `n`-sphere, then `Hⁱ(G; ℤ) ≅ Hⁱ⁺ⁿ⁺¹(G; ℤ)` for `i > 0`
(`Cech.nonempty_groupCohomology_linearEquiv_of_free_of_odd`).

By `Cech.nonempty_groupCohomology_cohomologyRep_linearEquiv` there is an isomorphism with
coefficients in `Ȟⁿ(X; ℤ)` on the left
(`Cech.nonempty_groupCohomology_linearEquiv_of_isIntCohomologySphere`, for all
`n > 0`). For odd `n` the group acts trivially on `Ȟⁿ(X; ℤ) ≅ ℤ`
(`Cech.cohomologyRep_eq_self_of_free_of_odd`): if `g` acts by `−1`, then `H¹(⟨g⟩; Ȟⁿ(X; ℤ)) ≠ 0`,
while `Hⁿ⁺²(⟨g⟩; ℤ) = 0` because `n + 2` is odd. For `n = 2`, `X = S²` and `G = ℤ₂` acting by the
antipodal map, `H¹(G; ℤ) = 0` and `H⁴(G; ℤ) ≅ ℤ₂`, so the coefficients `Ȟⁿ(X; ℤ)` are needed for
even `n`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb.GroupCohomology

variable {H : Type} [CommGroup H] [Finite H] {g : H}

/-- **The cohomology of a finite cyclic group with trivial torsion-free coefficients vanishes in odd
degrees.** -/
theorem subsingleton_groupCohomology_trivial_of_odd (hg : ∀ x, x ∈ Subgroup.zpowers g) {V : Type}
    [AddCommGroup V] [Module.IsTorsionFree ℤ V] {i : ℕ} (hi : Odd i) :
    Subsingleton (groupCohomology (Rep.trivial ℤ H V) i) := by
  have : Fintype H := Fintype.ofFinite H
  have hπ : Function.Surjective
      (Rep.FiniteCyclicGroup.groupCohomologyπOdd (Rep.trivial ℤ H V) g hg i hi) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := hπ a
  obtain ⟨y, rfl⟩ := hπ b
  have h (z : LinearMap.ker (Rep.trivial ℤ H V).norm.asHom.hom.toLinearMap) : z = 0 := by
    have h1 : (Representation.trivial ℤ H V).norm z.1 = 0 := z.2
    rw [Representation.norm, LinearMap.sum_apply] at h1
    simp only [Representation.isTrivial_def, LinearMap.id_apply, Finset.sum_const,
      Finset.card_univ] at h1
    refine Subtype.ext ((smul_eq_zero_iff_right (R := ℤ) (r := (Fintype.card H : ℤ)) ?_).1 ?_)
    · exact_mod_cast Fintype.card_ne_zero
    · rw [natCast_zsmul]
      exact h1
  rw [h x, h y]

/-- **The cohomology of a finite cyclic group with coefficients the integers with the generator
acting by `−1` does not vanish in odd degrees.** -/
theorem not_subsingleton_groupCohomology_of_neg (hg : ∀ x, x ∈ Subgroup.zpowers g) (A : Rep.{0} ℤ H)
    (e : A ≃ₗ[ℤ] ℤ) (hA : ∀ v : A, A.ρ g v = -v) {i : ℕ} (hi : Odd i) :
    ¬ Subsingleton (groupCohomology A i) := by
  intro hs
  have : Fintype H := Fintype.ofFinite H
  let v : A := e.symm 1
  have hv : A.ρ.norm v = 0 := by
    have h1 : A.ρ g (A.ρ.norm v) = A.ρ.norm v :=
      LinearMap.congr_fun (Representation.self_comp_norm A.ρ g) v
    rw [hA] at h1
    have h2 := congrArg e h1
    rw [map_neg] at h2
    refine e.injective ?_
    rw [map_zero]
    omega
  have h1 := (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff A g hg i hi ⟨v, hv⟩).1
    (Subsingleton.elim _ _)
  obtain ⟨w, hw⟩ := h1
  have h2 : A.ρ g w - w = v := by
    refine Eq.trans ?_ hw
    simp [Rep.sub_hom]
  rw [hA] at h2
  have h3 := congrArg e h2
  rw [map_sub, map_neg, LinearEquiv.apply_symm_apply] at h3
  omega

/-- Endomorphisms of an infinite cyclic group are multiplications. -/
theorem apply_eq_mul_of_linearEquiv {V : Type*} [AddCommGroup V] [Module ℤ V] (e : V ≃ₗ[ℤ] ℤ)
    (φ : V →ₗ[ℤ] V) (w : V) : e (φ w) = e w * e (φ (e.symm 1)) := by
  have h := (e.toLinearMap ∘ₗ φ ∘ₗ e.symm.toLinearMap).map_smul (e w) 1
  rw [smul_eq_mul, mul_one] at h
  exact (congrArg (fun x => e (φ x)) (e.symm_apply_apply w)).symm.trans h

/-- Equivariant isomorphisms of coefficients induce isomorphisms of cohomology. -/
theorem nonempty_linearEquiv_of_equiv {G : Type} [Group G] {A B : Rep.{0} ℤ G} (e : A ≃ₗ[ℤ] B)
    (he : ∀ g a, e (A.ρ g a) = B.ρ g (e a)) (i : ℕ) :
    Nonempty (groupCohomology A i ≃ₗ[ℤ] groupCohomology B i) :=
  ⟨((groupCohomology.functor ℤ G i).mapIso (Rep.mkIso (ρ := A.ρ) (σ := B.ρ)
    { e with isIntertwining' := fun g => LinearMap.ext (he g) })).toLinearEquiv⟩

end TopComb.GroupCohomology

namespace TopComb.Cech

attribute [local instance 2000] ModuleCat.instLinear ModuleCat.isModule

variable {G : Type} [Group G] [Finite G] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **Exercise III.11 with the coefficients `Ȟⁿ(X; ℤ)`** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise III.11, p. 168): if a finite group `G` acts freely on a compact
Hausdorff space `X` which is an integral Čech cohomology `n`-sphere, `n > 0`, then
`Hⁱ(G; Ȟⁿ(X; ℤ)) ≅ Hⁱ⁺ⁿ⁺¹(G; ℤ)` for `i > 0`. -/
theorem nonempty_groupCohomology_linearEquiv_of_isIntCohomologySphere
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) {n : ℕ} (hn : n ≠ 0)
    (hX : IsIntCohomologySphere X n) (hA : ∀ g : G, g • (∅ : Set X) ⊆ ∅) {i : ℕ} (hi : 0 < i) :
    Nonempty (groupCohomology (Rep.of (cohomologyRep intCoeff.{0} n hA)) i ≃ₗ[ℤ]
      groupCohomology (Rep.trivial ℤ G ℤ) (i + n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have := hX.preconnectedSpace hn
  have : Nonempty X := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact nonempty_of_isModCohomologySphere (hX.isModCohomologySphere 2)
  have hY := subsingleton_quotient_cohomology_int_gt (G := G) finitistic_of_compactSpace
    isClosed_empty hA (n := m + 1) fun i hi => hX.subsingleton (by omega) hi.ne'
  rw [image_empty] at hY
  obtain ⟨e⟩ := nonempty_groupCohomology_cohomologyRep_linearEquiv hfree intCoeff.{0} m
    (fun i hi hin => hX.subsingleton hi.ne' hin) hY hA j
  obtain ⟨e'⟩ := GroupCohomology.nonempty_linearEquiv_of_equiv (G := G)
    (A := Rep.trivial ℤ G (ULift.{0} ℤ)) (B := Rep.trivial ℤ G ℤ) ULift.moduleEquiv
    (fun _ _ => rfl) (j + 1 + (m + 1) + 1)
  exact ⟨e.trans e'⟩

/-- **A free action on an integral cohomology sphere of odd dimension preserves the orientation**
(Bredon, *Introduction to Compact Transformation Groups*, Exercise III.11, p. 168): `G` acts
trivially on `Ȟⁿ(X; ℤ)`. -/
theorem cohomologyRep_eq_self_of_free_of_odd (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) {n : ℕ}
    (hn : Odd n) (hX : IsIntCohomologySphere X n) (hA : ∀ g : G, g • (∅ : Set X) ⊆ ∅) (g : G)
    (v : cohomology PUnit.{1} X ∅ intCoeff.{0} n) : cohomologyRep intCoeff.{0} n hA g v = v := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by decide)
  -- the top group is infinite cyclic
  have hcard : (if n = 0 then 1 else 0) + (if n = n then 1 else 0) = 1 := by simp [hn0]
  let e : cohomology PUnit.{1} X ∅ intCoeff.{0} n ≃ₗ[ℤ] ℤ :=
    ((hX n).some.trans (LinearEquiv.funCongrLeft ℤ ℤ (finCongr hcard.symm))).trans
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ)
  set ρ := cohomologyRep (G := G) intCoeff.{0} n hA with hρ
  -- the group acts by signs
  have hlin (h : G) (w) : e (ρ h w) = e w * e (ρ h (e.symm 1)) :=
    GroupCohomology.apply_eq_mul_of_linearEquiv e (ρ h) w
  have hunit : e (ρ g (e.symm 1)) = 1 ∨ e (ρ g (e.symm 1)) = -1 := by
    refine Int.eq_one_or_neg_one_of_mul_eq_one (v := e (ρ g⁻¹ (e.symm 1))) ?_
    rw [← hlin, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    exact e.apply_symm_apply 1
  rcases hunit with h1 | h1
  · refine e.injective ?_
    rw [hlin, h1, mul_one]
  · -- the subgroup generated by an element acting by `−1`
    exfalso
    let H : Subgroup G := Subgroup.zpowers g
    let _ : CommGroup H := { (inferInstance : Group H) with
      mul_comm := by
        rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
        exact Subtype.ext (zpow_mul_comm g a b) }
    let g' : H := ⟨g, Subgroup.mem_zpowers g⟩
    have hg' : ∀ x : H, x ∈ Subgroup.zpowers g' := by
      rintro ⟨_, a, rfl⟩
      exact ⟨a, Subtype.ext rfl⟩
    have hfree' : ∀ (h : H) (x : X), h • x = x → h = 1 := fun h x hx => Subtype.ext (hfree h x hx)
    have hA' : ∀ h : H, h • (∅ : Set X) ⊆ ∅ := fun h => hA h
    obtain ⟨E⟩ := nonempty_groupCohomology_linearEquiv_of_isIntCohomologySphere
      hfree' hn0 hX hA' one_pos
    have h2 := GroupCohomology.subsingleton_groupCohomology_trivial_of_odd hg' (V := ℤ)
      (i := 1 + n + 1) (by obtain ⟨k, rfl⟩ := hn; exact ⟨k + 1, by ring⟩)
    refine GroupCohomology.not_subsingleton_groupCohomology_of_neg hg'
      (Rep.of (cohomologyRep intCoeff.{0} n hA')) e (fun w => ?_) odd_one E.toEquiv.subsingleton
    refine e.injective ?_
    change e (ρ g w) = _
    rw [hlin, h1, map_neg, mul_neg, mul_one]

/-- **Exercise III.11 for odd `n`** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise III.11, p. 168): if a finite group `G` acts freely on a compact Hausdorff space `X` which
is an integral Čech cohomology `n`-sphere, `n` odd, then `Hⁱ(G; ℤ) ≅ Hⁱ⁺ⁿ⁺¹(G; ℤ)` for `i > 0`. -/
theorem nonempty_groupCohomology_linearEquiv_of_free_of_odd
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) {n : ℕ} (hn : Odd n)
    (hX : IsIntCohomologySphere X n) {i : ℕ} (hi : 0 < i) :
    Nonempty (groupCohomology (Rep.trivial ℤ G ℤ) i ≃ₗ[ℤ]
      groupCohomology (Rep.trivial ℤ G ℤ) (i + n + 1)) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by decide)
  have hA (g : G) : g • (∅ : Set X) ⊆ ∅ := by rw [smul_set_empty]
  have hcard : (if n = 0 then 1 else 0) + (if n = n then 1 else 0) = 1 := by simp [hn0]
  let e : cohomology PUnit.{1} X ∅ intCoeff.{0} n ≃ₗ[ℤ] ℤ :=
    ((hX n).some.trans (LinearEquiv.funCongrLeft ℤ ℤ (finCongr hcard.symm))).trans
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ)
  obtain ⟨E⟩ := nonempty_groupCohomology_linearEquiv_of_isIntCohomologySphere hfree hn0
    hX hA hi
  obtain ⟨E'⟩ := GroupCohomology.nonempty_linearEquiv_of_equiv (G := G)
    (A := Rep.of (cohomologyRep intCoeff.{0} n hA)) (B := Rep.trivial ℤ G ℤ) e
    (fun g v => congrArg e (cohomologyRep_eq_self_of_free_of_odd hfree hn hX hA g v)) i
  exact ⟨E'.symm.trans E⟩

end TopComb.Cech
