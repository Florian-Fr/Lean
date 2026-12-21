module

public import TopComb.Cech.TopDegreeComponents
public import TopComb.Cech.MayerVietoris
public import TopComb.Cech.FreeActions
public import TopComb.Cech.ZeroConnected
public import TopComb.Cech.CircleProduct
public import TopComb.TransformationGroups.ToralAcyclic

/-!
# Halves of integral Čech cohomology spheres

Cohomological steps of Theorem IV.2.6 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 179: a compact `n`-manifold `X` (`n > 0`) that is an integral
Čech cohomology `n`-sphere, cut into two closed halves `C₁`, `C₂` with `C₁ ∪ C₂ = X`.

* `Cech.IsIntCohomologySphere.of_homeomorph`, `Cech.IsIntCohomologySphere.preconnectedSpace`:
  integral Čech cohomology spheres are invariant under homeomorphisms, and connected in positive
  dimension;
* `Cech.isAcyclic_of_section`: if `π : X → Y` has a continuous section `s` with values in a
  closed set `A ≠ X`, then `Y` is acyclic. The map `s^*` is onto (`s^* π^* = 1`), `Ȟⁱ(X; ℤ) = 0`
  for `0 < i < n`, and in degree `n` the map `s^*` factors through the restriction to `A`, which
  vanishes (`Cech.cohomologyRestriction_eq_zero_of_ne_univ`);
* `Cech.isIntCohomologySphere_inter`: if `X` is an integral Čech cohomology `(k + 1)`-sphere and
  `C₁`, `C₂` are acyclic closed sets with `C₁ ∪ C₂ = X` and `C₁ ∩ C₂ ≠ ∅`, then `C₁ ∩ C₂` is an
  integral Čech cohomology `k`-sphere: the Mayer–Vietoris sequence gives
  `Ȟⁱ(C₁ ∩ C₂; ℤ) ≅ Ȟⁱ⁺¹(X; ℤ)` for `i > 0` and `Ȟ⁰(C₁ ∩ C₂; ℤ) ≅ ℤ ⊕ Ȟ¹(X; ℤ)`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits

namespace TopComb.Cech

universe u

attribute [local instance 2000] ModuleCat.instLinear

section Point

variable {X : Type u} [TopologicalSpace X]

/-- **The point map is onto `Ȟ⁰(X; ℤ)` for an acyclic space `X`.** -/
theorem IsAcyclic.surjective_pointCohomologyMap (h : IsAcyclic X) :
    Function.Surjective (pointCohomologyMap X intCoeff.{u} 0).hom := by
  have := h.2 0
  exact (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- **An acyclic space has no integral Čech cohomology in positive degrees.** -/
theorem IsAcyclic.subsingleton (h : IsAcyclic X) (m : ℕ) :
    Subsingleton (cohomology PUnit.{1} X ∅ intCoeff.{u} (m + 1)) := by
  have := h.2 (m + 1)
  exact ModuleCat.subsingleton_of_isZero ((isZero_cohomology_point intCoeff.{u} m).of_iso
    (asIso (pointCohomologyMap X intCoeff.{u} (m + 1))).symm)

end Point

section Spheres

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- **Integral Čech cohomology spheres are invariant under homeomorphisms.** -/
theorem IsIntCohomologySphere.of_homeomorph (e : X ≃ₜ Y) (h : IsIntCohomologySphere X n) :
    IsIntCohomologySphere Y n := fun i =>
  ⟨(cohomologyIsoOfHomeomorph .rel intCoeff.{u} i e preimage_empty).toLinearEquiv.trans
    (h i).some⟩

/-- **An integral Čech cohomology `n`-sphere with `n > 0` is connected**: `Ȟ⁰(X; ℤ₂)` has rank
one, and a disconnected space has `Ȟ⁰` of rank at least two. -/
theorem IsIntCohomologySphere.preconnectedSpace (hn : n ≠ 0) (h : IsIntCohomologySphere X n) :
    PreconnectedSpace X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hc
  have h2 := two_le_rankENat_cohomology_zero_of_not_preconnected 2 hc
  rw [h.isModCohomologySphere 2 0] at h2
  simp [Ne.symm hn] at h2

/-- **`Ȟ⁰(X; ℤ) ≅ ℤ` for an integral Čech cohomology `n`-sphere with `n > 0`.** -/
def IsIntCohomologySphere.zeroEquiv (hn : n ≠ 0) (h : IsIntCohomologySphere X n) :
    cohomology PUnit.{1} X ∅ intCoeff.{u} 0 ≃ₗ[ℤ] (Fin 1 → ℤ) :=
  (h 0).some.trans (LinearEquiv.funCongrLeft ℤ ℤ (finCongr (by simp [Ne.symm hn])))

/-- **An integral Čech cohomology `n`-sphere has no cohomology in degrees `i ≠ 0, n`.** -/
theorem IsIntCohomologySphere.subsingleton (h : IsIntCohomologySphere X n) {i : ℕ} (hi0 : i ≠ 0)
    (hin : i ≠ n) : Subsingleton (cohomology PUnit.{1} X ∅ intCoeff.{u} i) := by
  have h0 : (if i = 0 then 1 else 0) + (if i = n then 1 else 0) = 0 := by simp [hi0, hin]
  have : Subsingleton (Fin ((if i = 0 then 1 else 0) + (if i = n then 1 else 0)) → ℤ) := by
    rw [h0]
    infer_instance
  exact (h i).some.toEquiv.subsingleton

end Spheres

section Section

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [CompactSpace X] [TopologicalSpace Y] {n : ℕ}

/-- **Acyclicity from a section into a proper closed set** (Bredon, *Introduction to Compact
Transformation Groups*, the proof of Theorem IV.2.6, p. 179): let `X` be a compact Hausdorff,
second countable space that is locally Euclidean of dimension `n > 0` and an integral Čech
cohomology `n`-sphere, `π : X → Y` a map with a continuous section `s : Y → X` (`π ∘ s = 1`)
whose values lie in a closed set `A ≠ X`. Then `Y` is acyclic: `s^*` is onto, `Ȟⁱ(X; ℤ) = 0` for
`0 < i < n`, and on `Ȟⁿ(X; ℤ)` the map `s^*` factors through `Ȟⁿ(X; ℤ) → Ȟⁿ(A; ℤ)`, which is
zero. -/
theorem isAcyclic_of_section (hn : n ≠ 0) (hX : IsLocallyEuclidean n X)
    (hS : IsIntCohomologySphere X n) {π : X → Y} {s : Y → X} (hπ : Continuous π)
    (hs : Continuous s) (hπs : ∀ y, π (s y) = y) {A : Set X} (hA : IsClosed A)
    (hAu : A ≠ univ) (hsA : ∀ y, s y ∈ A) : IsAcyclic Y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hS.preconnectedSpace hn
  have : Nonempty X := nonempty_of_isModCohomologySphere (p := 2) (hS.isModCohomologySphere 2)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have : Nonempty Y := ⟨π x₀⟩
  set sq : ∀ q, cohomology PUnit.{1} X ∅ intCoeff.{u} q ⟶ cohomology PUnit.{1} Y ∅ intCoeff.{u} q :=
    fun q => cohomologyMap .rel intCoeff.{u} q hs (punit_equivariant s)
      (empty_subset _ : (∅ : Set Y) ⊆ s ⁻¹' ∅) with hsq
  have hsurj : ∀ q, Function.Surjective (sq q).hom := by
    intro q c
    refine ⟨(cohomologyMap .rel intCoeff.{u} q hπ (punit_equivariant π)
      (empty_subset _ : (∅ : Set X) ⊆ π ⁻¹' ∅)).hom c, ?_⟩
    rw [hsq, cohomologyMap_cohomologyMap_apply intCoeff.{u} q hs hπ continuous_id hπs
      (empty_subset _) (empty_subset _) (empty_subset _),
      cohomologyMap_eq_id .rel intCoeff.{u} q continuous_id _ rfl]
    rfl
  refine ⟨‹Nonempty Y›, fun q => ?_⟩
  rcases q with _ | m
  · have := isIso_pointCohomologyMap_zero (hS.zeroEquiv hn)
    have hpt : ∀ a, (sq 0).hom ((pointCohomologyMap X intCoeff.{u} 0).hom a) =
        (pointCohomologyMap Y intCoeff.{u} 0).hom a := fun a =>
      cohomologyMap_cohomologyMap_apply intCoeff.{u} 0 hs continuous_const continuous_const
        (fun _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _) a
    have hep : Function.Surjective (pointCohomologyMap Y intCoeff.{u} 0).hom := fun c => by
      obtain ⟨d, rfl⟩ := hsurj 0 c
      obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
        (inferInstance : Epi (pointCohomologyMap X intCoeff.{u} 0)) d
      exact ⟨a, (hpt a).symm⟩
    have := (ModuleCat.epi_iff_surjective _).2 hep
    have := mono_pointCohomologyMap Y intCoeff.{u} 0
    exact isIso_of_mono_of_epi _
  · have hsub : Subsingleton (cohomology PUnit.{1} Y ∅ intCoeff.{u} (m + 1)) := by
      by_cases hmn : m + 1 = n
      · subst hmn
        have hzero : ∀ c, (sq (m + 1)).hom c = 0 := fun c => by
          let s' : Y → A := fun y => ⟨s y, hsA y⟩
          have hs' : Continuous s' := hs.subtype_mk _
          rw [hsq, ← cohomologyMap_cohomologyMap_apply intCoeff.{u} (m + 1) hs'
            continuous_subtype_val hs (fun _ => rfl) (empty_subset _) (empty_subset _)
            (empty_subset _)]
          change (cohomologyMap .rel intCoeff.{u} (m + 1) hs' (punit_equivariant s')
            (empty_subset _)).hom ((cohomologyRestriction A intCoeff.{u} (m + 1)).hom c) = 0
          rw [cohomologyRestriction_eq_zero_of_ne_univ intCoeff.{u} hX hA hAu]
          simp
        refine ⟨fun c c' => ?_⟩
        obtain ⟨d, rfl⟩ := hsurj _ c
        obtain ⟨d', rfl⟩ := hsurj _ c'
        rw [hzero, hzero]
      · have := hS.subsingleton (Nat.succ_ne_zero m) hmn
        refine ⟨fun c c' => ?_⟩
        obtain ⟨d, rfl⟩ := hsurj _ c
        obtain ⟨d', rfl⟩ := hsurj _ c'
        rw [Subsingleton.elim d d']
    exact isIso_of_source_target_iso_zero _ (isZero_cohomology_point intCoeff.{u} m).isoZero
      (ModuleCat.isZero_of_subsingleton _).isoZero

end Section

section MayerVietoris

variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X] {C₁ C₂ : Set X}

/-- **The intersection of two acyclic halves of a sphere is a sphere** (Bredon, *Introduction to
Compact Transformation Groups*, the proof of Theorem IV.2.6, p. 179, with the Mayer–Vietoris
sequence in place of Poincaré–Lefschetz duality): let `X` be a paracompact Hausdorff space that
is an integral Čech cohomology `(k + 1)`-sphere, and `C₁`, `C₂` closed acyclic sets with
`C₁ ∪ C₂ = X` and `C₁ ∩ C₂` nonempty. Then `C₁ ∩ C₂` is an integral Čech cohomology `k`-sphere:
`Ȟⁱ(C₁ ∩ C₂; ℤ) ≅ Ȟⁱ⁺¹(X; ℤ)` for `i > 0`, and `Ȟ⁰(C₁ ∩ C₂; ℤ) ≅ Ȟ⁰(pt; ℤ) ⊕ Ȟ¹(X; ℤ)`. -/
theorem isIntCohomologySphere_inter (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (hcov : C₁ ∪ C₂ = univ) (h₁ : IsAcyclic C₁) (h₂ : IsAcyclic C₂) (hne : (C₁ ∩ C₂).Nonempty)
    {k : ℕ} (hX : IsIntCohomologySphere X (k + 1)) :
    IsIntCohomologySphere (C₁ ∩ C₂ : Set X) k := by
  have : Nonempty (C₁ ∩ C₂ : Set X) := hne.to_subtype
  set δ := fun q => mvConnecting isClosed_empty hC₁ hC₂ hcov intCoeff.{u} q with hδ
  have hex₁ := fun q => exact_mvFromProd_mvConnecting isClosed_empty hC₁ hC₂ hcov intCoeff.{u} q
  have hex₂ := fun q => exact_mvConnecting_mvToProd isClosed_empty hC₁ hC₂ hcov intCoeff.{u} q
  -- `δ` is onto
  have hδs : ∀ q, Function.Surjective (δ q).hom := fun q c => by
    have : Subsingleton (cohomology PUnit.{1} C₁ (Subtype.val ⁻¹' ∅) intCoeff.{u} (q + 1)) :=
      h₁.subsingleton q
    have : Subsingleton (cohomology PUnit.{1} C₂ (Subtype.val ⁻¹' ∅) intCoeff.{u} (q + 1)) :=
      h₂.subsingleton q
    exact (hex₂ q c).1 (Subsingleton.elim _ _)
  intro i
  rcases i with _ | j
  · -- degree `0`
    set ι : cohomology PUnit.{1} PUnit.{u + 1} ∅ intCoeff.{u} 0 ⟶
        cohomology PUnit.{1} ↥(C₁ ∩ C₂) (Subtype.val ⁻¹' ∅) intCoeff.{u} 0 :=
      pointCohomologyMap (C₁ ∩ C₂ : Set X) intCoeff.{u} 0
    have hj : ∀ (C : Set X) (hC : C₁ ∩ C₂ ⊆ C) a,
        (cohomologyMap .rel intCoeff.{u} 0 (continuous_inclusion hC) (fun _ _ => rfl)
          (A := (Subtype.val ⁻¹' ∅ : Set ↥(C₁ ∩ C₂))) (B := (Subtype.val ⁻¹' ∅ : Set C))
          fun _ h => h).hom ((pointCohomologyMap C intCoeff.{u} 0).hom a) = ι.hom a :=
      fun C hC a => cohomologyMap_cohomologyMap_apply intCoeff.{u} 0 (continuous_inclusion hC)
        continuous_const continuous_const (fun _ => rfl) (fun _ h => h) (empty_subset _)
        (empty_subset _) a
    have hfrom : ∀ a b, mvFromProd ∅ C₁ C₂ intCoeff.{u} 0
        ((pointCohomologyMap C₁ intCoeff.{u} 0).hom a,
          (pointCohomologyMap C₂ intCoeff.{u} 0).hom b) = ι.hom (a - b) := fun a b => by
      simp only [mvFromProd, LinearMap.coprod_apply, LinearMap.neg_apply]
      rw [hj C₁ inter_subset_left, hj C₂ inter_subset_right, map_sub, sub_eq_add_neg]
    have hδι : ∀ a, (δ 0).hom (ι.hom a) = 0 := fun a => by
      refine (hex₁ 0 _).2 ⟨((pointCohomologyMap C₁ intCoeff.{u} 0).hom a,
        (pointCohomologyMap C₂ intCoeff.{u} 0).hom 0), ?_⟩
      rw [hfrom, sub_zero]
    obtain ⟨e₁⟩ := hX 1
    have : Module.Projective ℤ (cohomology PUnit.{1} X ∅ intCoeff.{u} (0 + 1)) :=
      Module.Projective.of_equiv' e₁.symm
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (δ 0).hom LinearMap.id (hδs 0)
    have hσ' : ∀ b, (δ 0).hom (σ b) = b := fun b => LinearMap.congr_fun hσ b
    let eP : cohomology PUnit.{1} PUnit.{u + 1} ∅ intCoeff.{u} 0 ≃ₗ[ℤ] (Fin 1 → ℤ) :=
      ((pointEquiv (R := ℤ) intCoeff.{u}).trans ULift.moduleEquiv).trans
        (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
    let Ψ := ι.hom ∘ₗ eP.symm.toLinearMap ∘ₗ LinearMap.funLeft ℤ ℤ Sum.inl +
      σ ∘ₗ e₁.symm.toLinearMap ∘ₗ LinearMap.funLeft ℤ ℤ Sum.inr
    have hΨ : ∀ f, Ψ f = ι.hom (eP.symm (f ∘ Sum.inl)) + σ (e₁.symm (f ∘ Sum.inr)) :=
      fun _ => rfl
    have hΨb : Function.Bijective Ψ := by
      constructor
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro f hf
        rw [hΨ] at hf
        have hb : f ∘ Sum.inr = 0 := by
          have h := congrArg (δ 0).hom hf
          rw [map_add, hδι, hσ'] at h
          have h' : e₁.symm (f ∘ Sum.inr) = 0 := by simpa using h
          exact e₁.symm.injective (h'.trans (map_zero _).symm)
        rw [hb, map_zero, map_zero, add_zero] at hf
        have := mono_pointCohomologyMap (C₁ ∩ C₂ : Set X) intCoeff.{u} 0
        have ha : f ∘ Sum.inl = 0 := eP.symm.injective
          ((ModuleCat.mono_iff_injective ι).1 this (hf.trans (map_zero _).symm) |>.trans
            (map_zero _).symm)
        funext x
        rcases x with x | x
        · exact congrFun ha x
        · exact congrFun hb x
      · intro c
        obtain ⟨⟨x₁, x₂⟩, hx⟩ := (hex₁ 0 (c - σ ((δ 0).hom c))).1
          (by rw [map_sub, hσ', sub_self])
        obtain ⟨a₁, rfl⟩ := h₁.surjective_pointCohomologyMap x₁
        obtain ⟨a₂, rfl⟩ := h₂.surjective_pointCohomologyMap x₂
        refine ⟨Sum.elim (eP (a₁ - a₂)) (e₁ ((δ 0).hom c)), ?_⟩
        rw [hΨ, Sum.elim_comp_inl, Sum.elim_comp_inr, LinearEquiv.symm_apply_apply,
          LinearEquiv.symm_apply_apply, ← hfrom, hx, sub_add_cancel]
    refine ⟨(LinearEquiv.ofBijective Ψ hΨb).symm.trans
      (LinearEquiv.funCongrLeft ℤ ℤ (finSumFinEquiv.trans (finCongr ?_)).symm)⟩
    by_cases hk : k = 0 <;> simp [hk, eq_comm]
  · -- degree `j + 1`
    have hinj : Function.Injective (δ (j + 1)).hom := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (hex₁ (j + 1) c).1 hc
      have : Subsingleton (cohomology PUnit.{1} C₁ (Subtype.val ⁻¹' ∅) intCoeff.{u} (j + 1)) :=
        h₁.subsingleton j
      have : Subsingleton (cohomology PUnit.{1} C₂ (Subtype.val ⁻¹' ∅) intCoeff.{u} (j + 1)) :=
        h₂.subsingleton j
      rw [Subsingleton.elim x₁ 0, Subsingleton.elim x₂ 0, Prod.mk_zero_zero, map_zero]
    obtain ⟨e⟩ := hX (j + 1 + 1)
    refine ⟨(LinearEquiv.ofBijective (δ (j + 1)).hom ⟨hinj, hδs (j + 1)⟩).trans
      (e.trans (LinearEquiv.funCongrLeft ℤ ℤ (finCongr ?_)))⟩
    simp

end MayerVietoris

end TopComb.Cech
