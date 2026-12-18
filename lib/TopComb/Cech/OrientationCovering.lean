module

public import TopComb.Cech.OrientationProduct
public import TopComb.Cech.OrientationReflection

@[expose] public section

/-!
# Deck transformations of local homeomorphisms into orientable spaces

Bredon, *Introduction to Compact Transformation Groups*, p. 186 (the proof of Proposition
IV.3.11), uses that the deck involution of a double covering `G/H → G/K` of a connected space
preserves the orientation when `G/K` is orientable. In Čech cohomology:

* `Cech.openCollapse j : B → A⁺` for an open embedding `j : A → B`: the inverse of `j` on its range
  and `∞` elsewhere; it is continuous for Hausdorff `B` (`Cech.continuous_openCollapse`), and for
  `B = Y⁺` it is a relative homeomorphism `(Y⁺, Y⁺ − j(S)) → (A⁺, A⁺ − S)`
  (`Cech.bijective_cohomologyMap_openCollapse`).
* `Cech.cohomologyMap_onePointCongr_eq_self_of_isOrientable`: let `π : Y → Z` be a local
  homeomorphism from a connected Hausdorff, second countable space `Y` that is locally Euclidean
  of dimension `d` into an `R`-orientable locally compact Hausdorff space `Z`, and `σ` a
  homeomorphism of `Y` with `π ∘ σ = π`. Then `σ` acts trivially on `Ȟᵈ(Y⁺, ∞; R)`. The generators
  of `Z` pull back to the cells `C` of `Y` on which `π` is an open embedding, through the collapses
  `Y⁺ → C⁺ ← Z⁺`; their images in `Ȟᵈ(Y⁺, ∞; R)` agree (`Y` is connected), and `σ` carries the
  pulled back generator of `σ(C)` to that of `C`.
-/

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint

namespace TopComb.Cech

universe u v

/-! ### The collapse onto an open embedding -/

section OpenCollapse

variable {A B : Type*}

open scoped Classical in
/-- **The collapse onto an open embedding**: for `j : A → B`, the map `B → A⁺` inverse to `j` on
its range and `∞` elsewhere. -/
def openCollapse (j : A → B) (b : B) : OnePoint A :=
  if h : ∃ a, j a = b then (h.choose : OnePoint A) else ∞

theorem openCollapse_apply {j : A → B} (hj : Function.Injective j) (a : A) :
    openCollapse j (j a) = a := by
  have h : ∃ a', j a' = j a := ⟨a, rfl⟩
  simp only [openCollapse, h, ↓reduceDIte]
  rw [hj h.choose_spec]

theorem openCollapse_of_notMem {j : A → B} {b : B} (hb : b ∉ range j) :
    openCollapse j b = ∞ := by
  simp only [openCollapse, show ¬∃ a, j a = b from hb, ↓reduceDIte]

theorem preimage_openCollapse_image_coe {j : A → B} (hj : Function.Injective j) (S : Set A) :
    openCollapse j ⁻¹' ((↑) '' S : Set (OnePoint A)) = j '' S := by
  ext b
  by_cases hb : b ∈ range j
  · obtain ⟨a, rfl⟩ := hb
    simp only [mem_preimage, openCollapse_apply hj, mem_image, OnePoint.coe_eq_coe,
      exists_eq_right, hj.eq_iff]
  · rw [mem_preimage, openCollapse_of_notMem hb]
    exact ⟨fun ⟨_, _, h⟩ => absurd h (OnePoint.coe_ne_infty _),
      fun ⟨a, _, ha⟩ => absurd ⟨a, ha⟩ hb⟩

/-- **The relative sets of the collapse**: for an injective `j : A → B`, the preimage of `A⁺ − S`
under the collapse `B⁺ → A⁺` along `A → B⁺` is `B⁺ − j(S)`. -/
theorem preimage_openCollapse_onePointCompl {j : A → B} (hj : Function.Injective j) (S : Set A) :
    openCollapse ((↑) ∘ j : A → OnePoint B) ⁻¹' onePointCompl S = onePointCompl (j '' S) := by
  rw [onePointCompl, preimage_compl,
    preimage_openCollapse_image_coe (OnePoint.coe_injective.comp hj), image_comp]
  rfl

/-- **Collapses compose**: for injective `j : A → B` and `k : A' → A`, the collapse along `j ∘ k`
is the collapse along `A' → A → A⁺` after the collapse along `j`. -/
theorem openCollapse_comp {A' : Type*} {j : A → B} {k : A' → A} (hj : Function.Injective j)
    (hk : Function.Injective k) (b : B) :
    openCollapse (j ∘ k) b = openCollapse ((↑) ∘ k : A' → OnePoint A) (openCollapse j b) := by
  have hck : Function.Injective ((↑) ∘ k : A' → OnePoint A) := OnePoint.coe_injective.comp hk
  by_cases hb : b ∈ range j
  · obtain ⟨a, rfl⟩ := hb
    rw [openCollapse_apply hj]
    by_cases ha : a ∈ range k
    · obtain ⟨a', rfl⟩ := ha
      exact (openCollapse_apply (hj.comp hk) a').trans (openCollapse_apply hck a').symm
    · have h₁ : j a ∉ range (j ∘ k) := fun ⟨a', ha'⟩ => ha ⟨a', hj ha'⟩
      have h₂ : (a : OnePoint A) ∉ range ((↑) ∘ k : A' → OnePoint A) := fun ⟨a', ha'⟩ =>
        ha ⟨a', OnePoint.coe_injective ha'⟩
      rw [openCollapse_of_notMem h₁, openCollapse_of_notMem h₂]
  · have h₁ : b ∉ range (j ∘ k) := fun ⟨a', ha'⟩ => hb ⟨k a', ha'⟩
    have h₂ : (∞ : OnePoint A) ∉ range ((↑) ∘ k : A' → OnePoint A) := fun ⟨a', ha'⟩ =>
      OnePoint.coe_ne_infty _ ha'
    rw [openCollapse_of_notMem h₁, openCollapse_of_notMem hb, openCollapse_of_notMem h₂]

/-- **Collapses and homeomorphisms**: if `j' ∘ e_A = e ∘ j` for an injective `e : B → B'` and a
homeomorphism `e_A : A ≃ₜ A'`, the collapses along `j` and `j'` correspond under `e` and
`e_A⁺`. -/
theorem openCollapse_comp_eq {A' B' : Type*} [TopologicalSpace A] [TopologicalSpace A']
    {j : A → B} {j' : A' → B'} (hj : Function.Injective j) (hj' : Function.Injective j')
    {e : B → B'} (he : Function.Injective e) (eA : A ≃ₜ A') (h : ∀ a, j' (eA a) = e (j a))
    (b : B) : openCollapse j' (e b) = eA.onePointCongr (openCollapse j b) := by
  by_cases hb : b ∈ range j
  · obtain ⟨a, rfl⟩ := hb
    rw [← h, openCollapse_apply hj', openCollapse_apply hj]
    rfl
  · have h₁ : e b ∉ range j' := fun ⟨a', ha'⟩ => hb ⟨eA.symm a', he (by
      rw [← h, eA.apply_symm_apply, ha'])⟩
    rw [openCollapse_of_notMem h₁, openCollapse_of_notMem hb]
    rfl

variable [TopologicalSpace A] [TopologicalSpace B]

/-- **The collapse onto an open embedding is continuous** (for Hausdorff `B`). -/
theorem continuous_openCollapse [T2Space B] {j : A → B} (hj : IsOpenEmbedding j) :
    Continuous (openCollapse j) := by
  refine continuous_def.2 fun V hV => ?_
  by_cases h : (∞ : OnePoint A) ∈ V
  · obtain ⟨-, hKk⟩ := (OnePoint.isOpen_iff_of_mem h).1 hV
    set K : Set A := ((↑) ⁻¹' V)ᶜ
    have e : V = ((↑) '' K : Set (OnePoint A))ᶜ := by
      ext z
      induction z using OnePoint.rec with
      | infty => simpa using h
      | coe y => simp [K]
    rw [e, preimage_compl, preimage_openCollapse_image_coe hj.injective]
    exact ((hKk.image hj.continuous).isClosed).isOpen_compl
  · have hU := (OnePoint.isOpen_iff_of_notMem h).1 hV
    have e : V = ((↑) '' ((↑) ⁻¹' V : Set A) : Set (OnePoint A)) := by
      ext z
      induction z using OnePoint.rec with
      | infty => simpa using h
      | coe y => simp
    rw [e, preimage_openCollapse_image_coe hj.injective]
    exact hj.isOpenMap _ hU

end OpenCollapse

section OpenCollapseCohomology

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] [LocallyCompactSpace A]
  [T2Space A] [LocallyCompactSpace B] [T2Space B] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (i : ℕ)

/-- **The collapse `B⁺ → A⁺` onto an open embedding `j : A → B`** induces bijections
`Ȟⁱ(A⁺, A⁺ − S; M) → Ȟⁱ(B⁺, B⁺ − j(S); M)`: it is a relative homeomorphism of compact pairs. -/
theorem bijective_cohomologyMap_openCollapse {j : A → B} (hj : IsOpenEmbedding j) (S : Set A)
    {T : Set (OnePoint B)}
    (hT : openCollapse ((↑) ∘ j : A → OnePoint B) ⁻¹' onePointCompl S = T) :
    Function.Bijective (cohomologyMap .rel M i
      (continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hj)) (punit_equivariant _)
      hT.ge).hom := by
  have hcj : Function.Injective ((↑) ∘ j : A → OnePoint B) :=
    OnePoint.coe_injective.comp hj.injective
  have hinf : (∞ : OnePoint B) ∉ range ((↑) ∘ j : A → OnePoint B) := fun ⟨a, ha⟩ =>
    OnePoint.coe_ne_infty _ ha
  refine bijective_cohomologyMap_of_relHomeomorph M i
    (continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hj)) (fun z => ?_) hT ?_
  · induction z using OnePoint.rec with
    | infty => exact ⟨∞, openCollapse_of_notMem hinf⟩
    | coe a => exact ⟨((j a : B) : OnePoint B), openCollapse_apply hcj a⟩
  · subst hT
    have hsub : (openCollapse ((↑) ∘ j : A → OnePoint B) ⁻¹' onePointCompl S)ᶜ ⊆
        range ((↑) ∘ j : A → OnePoint B) := fun b hb => by
      by_contra h
      exact hb (by rw [mem_preimage, openCollapse_of_notMem h]; exact infty_mem_onePointCompl S)
    rintro b₁ hb₁ b₂ hb₂ h
    obtain ⟨a₁, rfl⟩ := hsub hb₁
    obtain ⟨a₂, rfl⟩ := hsub hb₂
    rw [openCollapse_apply hcj, openCollapse_apply hcj] at h
    rw [OnePoint.coe_injective h]

end OpenCollapseCohomology

/-! ### Invariants of good cells in a connected space -/

section Connected

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- **Invariants of good cells in a connected space**: let `P` be a property of the open `n`-cells
of a preconnected space such that every point of an open set lies in a cell with `P` inside it. A
function of the cells with `P` that takes the same value on nested cells is constant. -/
theorem eq_of_isPreconnected_of_forall_exists [PreconnectedSpace X] (P : Set X → Prop)
    (hP : ∀ (x : X) (O : Set X), IsOpen O → x ∈ O → ∃ C, IsOpenCell n C ∧ P C ∧ x ∈ C ∧ C ⊆ O)
    {β : Type*} (f : ∀ U : Set X, IsOpenCell n U → P U → β)
    (hf : ∀ (C U : Set X) (hC : IsOpenCell n C) (hU : IsOpenCell n U) (hPC : P C) (hPU : P U),
      C ⊆ U → f C hC hPC = f U hU hPU)
    {U U' : Set X} (hU : IsOpenCell n U) (hU' : IsOpenCell n U') (hPU : P U) (hPU' : P U') :
    f U hU hPU = f U' hU' hPU' := by
  have hov : ∀ {U U' : Set X} (hU : IsOpenCell n U) (hU' : IsOpenCell n U') (hPU : P U)
      (hPU' : P U') {x : X}, x ∈ U ∩ U' → f U hU hPU = f U' hU' hPU' :=
    fun {U U'} hU hU' hPU hPU' {x} hx => by
    obtain ⟨C, hC, hPC, -, hCU⟩ := hP x _ (hU.isOpen.inter hU'.isOpen) hx
    exact (hf C U hC hU hPC hPU (hCU.trans inter_subset_left)).symm.trans
      (hf C U' hC hU' hPC hPU' (hCU.trans inter_subset_right))
  choose V hV hPV hxV _ using fun x : X => hP x univ isOpen_univ (mem_univ x)
  let g : X → β := fun x => f (V x) (hV x) (hPV x)
  have hg : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).2 fun x => ?_
    filter_upwards [(hV x).isOpen.mem_nhds (hxV x)] with y hy
    exact hov (hV y) (hV x) (hPV y) (hPV x) ⟨hxV y, hy⟩
  obtain ⟨x, hx⟩ := hU.nonempty
  obtain ⟨x', hx'⟩ := hU'.nonempty
  calc f U hU hPU = g x := hov hU (hV x) hPU (hPV x) ⟨hx, hxV x⟩
    _ = g x' := hg.apply_eq_of_preconnectedSpace x x'
    _ = f U' hU' hPU' := hov (hV x') hU' (hPV x') hPU' ⟨hxV x', hx'⟩

end Connected

/-! ### Generators pulled back along a local homeomorphism -/

section Pullback

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
  [LocallyCompactSpace Z] {π : Y → Z}

omit [T2Space Y] [T2Space Z] [LocallyCompactSpace Z] in
/-- Open subsets of sets on which `π` is an open embedding. -/
theorem isOpenEmbedding_restrict_of_subset {C D : Set Y} (hC : IsOpen C) (hCD : C ⊆ D)
    (hD : IsOpenEmbedding (D.domRestrict π)) : IsOpenEmbedding (C.domRestrict π) := by
  have hi : IsOpenEmbedding (inclusion hCD) :=
    ⟨IsEmbedding.inclusion hCD, by
      rw [range_inclusion]
      exact hC.preimage continuous_subtype_val⟩
  exact hD.comp hi

omit [T2Space Y] [T2Space Z] [LocallyCompactSpace Z] in
/-- The image of an open cell on which `π` is an open embedding is an open cell. -/
theorem IsOpenCell.image_of_isOpenEmbedding_restrict {d : ℕ} {C : Set Y} (hC : IsOpenCell d C)
    (h : IsOpenEmbedding (C.domRestrict π)) : IsOpenCell d (π '' C) := by
  obtain ⟨e⟩ := hC.2
  have := isOpenCell_range (h.comp e.symm.isOpenEmbedding)
  rwa [range_comp, e.symm.range_coe, image_univ, range_domRestrict] at this

omit [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
  [LocallyCompactSpace Z] in
theorem preimage_openCollapse_val (C : Set Y) :
    openCollapse ((↑) ∘ (Subtype.val : C → Y)) ⁻¹' onePointCompl (univ : Set C) =
      onePointCompl C := by
  rw [preimage_openCollapse_onePointCompl Subtype.val_injective, image_univ, Subtype.range_coe]

omit [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
  [LocallyCompactSpace Z] in
theorem preimage_openCollapse_restrict {C : Set Y} (h : Function.Injective (C.domRestrict π))
    {V : Set Z} (hCV : π '' C = V) :
    openCollapse ((↑) ∘ C.domRestrict π) ⁻¹' onePointCompl (univ : Set C) = onePointCompl V := by
  rw [preimage_openCollapse_onePointCompl h, image_univ, range_domRestrict, hCV]

variable [LocallyCompactSpace Y] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (d : ℕ)

/-- **Pulling back along a local homeomorphism**: for an open set `C ⊆ Y` on which `π` is an open
embedding and `V = π(C)`, `Ȟᵈ(Z⁺, Z⁺ − V; M) ≅ Ȟᵈ(Y⁺, Y⁺ − C; M)` through the collapses
`Z⁺ → C⁺ ← Y⁺`. -/
def pullbackEquiv {C : Set Y} (hCo : IsOpen C) (hπC : IsOpenEmbedding (C.domRestrict π))
    {V : Set Z} (hCV : π '' C = V) : compactCohomology Z V M d ≃ₗ[R] compactCohomology Y C M d :=
  haveI := hCo.locallyCompactSpace
  (LinearEquiv.ofBijective _ (bijective_cohomologyMap_openCollapse M d hπC univ
    (preimage_openCollapse_restrict hπC.injective hCV))).symm.trans
    (LinearEquiv.ofBijective _ (bijective_cohomologyMap_openCollapse M d
      hCo.isOpenEmbedding_subtypeVal univ (preimage_openCollapse_val C)))

/-- The pulled back class of the image of a class `w` of `C⁺` is the image of `w`. -/
theorem pullbackEquiv_cohomologyMap {C : Set Y} (hCo : IsOpen C)
    (hπC : IsOpenEmbedding (C.domRestrict π)) {V : Set Z} (hCV : π '' C = V)
    (w : compactCohomology C univ M d) :
    pullbackEquiv M d hCo hπC hCV ((cohomologyMap .rel M d
      (continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hπC)) (punit_equivariant _)
      (preimage_openCollapse_restrict hπC.injective hCV).ge).hom w) =
    (cohomologyMap .rel M d
      (continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hCo.isOpenEmbedding_subtypeVal))
      (punit_equivariant _) (preimage_openCollapse_val C).ge).hom w := by
  have := hCo.locallyCompactSpace
  simp only [pullbackEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]
  congr 1
  exact (LinearEquiv.ofBijective _ (bijective_cohomologyMap_openCollapse M d hπC univ
    (preimage_openCollapse_restrict hπC.injective hCV))).symm_apply_apply w

/-- **Pulled back classes and extensions**: for open sets `C' ⊆ C` on which `π` is an open
embedding, pulling back commutes with the extensions. -/
theorem extendMap_pullbackEquiv {C' C : Set Y} (hC'o : IsOpen C') (hCo : IsOpen C) (h : C' ⊆ C)
    (hπC' : IsOpenEmbedding (C'.domRestrict π)) (hπC : IsOpenEmbedding (C.domRestrict π))
    {V' V : Set Z} (hCV' : π '' C' = V') (hCV : π '' C = V) (hVV : V' ⊆ V)
    (z : compactCohomology Z V' M d) :
    (extendMap M d h).hom (pullbackEquiv M d hC'o hπC' hCV' z) =
      pullbackEquiv M d hCo hπC hCV ((extendMap M d hVV).hom z) := by
  have := hCo.locallyCompactSpace
  have := hC'o.locallyCompactSpace
  obtain ⟨w', rfl⟩ := (bijective_cohomologyMap_openCollapse M d hπC' univ
    (preimage_openCollapse_restrict hπC'.injective hCV')).2 z
  rw [pullbackEquiv_cohomologyMap]
  set S : Set C := Subtype.val ⁻¹' C'
  have hk : IsOpenEmbedding (inclusion h) :=
    ⟨IsEmbedding.inclusion h, by
      rw [range_inclusion]
      exact hC'o.preimage continuous_subtype_val⟩
  have hck := continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hk)
  have hcY := continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp
    hCo.isOpenEmbedding_subtypeVal)
  have hcZ := continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hπC)
  have hkS : openCollapse ((↑) ∘ inclusion h : C' → OnePoint C) ⁻¹' onePointCompl univ =
      onePointCompl S := by
    rw [preimage_openCollapse_onePointCompl (inclusion_injective h), image_univ,
      range_inclusion]
    rfl
  have hYS : openCollapse ((↑) ∘ (Subtype.val : C → Y)) ⁻¹' onePointCompl S =
      onePointCompl C' := by
    rw [preimage_openCollapse_onePointCompl Subtype.val_injective, Subtype.image_preimage_coe,
      inter_eq_right.2 h]
  have hZS : openCollapse ((↑) ∘ C.domRestrict π) ⁻¹' onePointCompl S = onePointCompl V' := by
    rw [preimage_openCollapse_onePointCompl hπC.injective, ← hCV']
    change onePointCompl ((π ∘ Subtype.val) '' S) = _
    rw [image_comp, Subtype.image_preimage_coe, inter_eq_right.2 h]
  set u := (cohomologyMap .rel M d hck (punit_equivariant _) hkS.ge).hom w'
  have hY := cohomologyMap_cohomologyMap_apply M d hcY hck
    (continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp
      hC'o.isOpenEmbedding_subtypeVal))
    (fun b => (openCollapse_comp (OnePoint.coe_injective.comp Subtype.val_injective)
      (inclusion_injective h) b).symm) hYS.ge hkS.ge (preimage_openCollapse_val C').ge w'
  have hZ := cohomologyMap_cohomologyMap_apply M d hcZ hck
    (continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hπC'))
    (fun b => (openCollapse_comp (OnePoint.coe_injective.comp hπC.injective)
      (inclusion_injective h) b).symm) hZS.ge hkS.ge
    (preimage_openCollapse_restrict hπC'.injective hCV').ge w'
  rw [← hY, ← hZ, extendMap, extendMap,
    restrictMap_cohomologyMap_apply M d hcY _ hYS.ge ((onePointCompl_mono h).trans hYS.ge),
    restrictMap_cohomologyMap_apply M d hcZ _ hZS.ge ((onePointCompl_mono hVV).trans hZS.ge),
    ← cohomologyMap_restrictMap_apply M d hcY (onePointCompl_mono (subset_univ S))
      (preimage_openCollapse_val C).ge,
    ← cohomologyMap_restrictMap_apply M d hcZ (onePointCompl_mono (subset_univ S))
      (preimage_openCollapse_restrict hπC.injective hCV).ge,
    pullbackEquiv_cohomologyMap]

/-- **Pulled back classes and deck transformations**: for a homeomorphism `σ` of `Y` with
`π ∘ σ = π` and an open set `C` on which `π` is an open embedding, `σ` carries the pulled back
class of `σ(C)` to that of `C`. -/
theorem cohomologyMap_pullbackEquiv_image (σ : Y ≃ₜ Y) (hσ : ∀ y, π (σ y) = π y) {C : Set Y}
    (hCo : IsOpen C) (hπC : IsOpenEmbedding (C.domRestrict π))
    (hπσC : IsOpenEmbedding ((σ '' C).domRestrict π)) {V : Set Z} (hCV : π '' C = V)
    (hσCV : π '' (σ '' C) = V) (z : compactCohomology Z V M d) :
    (cohomologyMap .rel M d σ.onePointCongr.continuous (punit_equivariant _)
      (preimage_onePointCongr_onePointCompl_image σ C).ge).hom
        (pullbackEquiv M d (σ.isOpenMap C hCo) hπσC hσCV z) =
      pullbackEquiv M d hCo hπC hCV z := by
  have hσo : IsOpen (σ '' C) := σ.isOpenMap C hCo
  have := hCo.locallyCompactSpace
  have := hσo.locallyCompactSpace
  obtain ⟨w', rfl⟩ := (bijective_cohomologyMap_openCollapse M d hπσC univ
    (preimage_openCollapse_restrict hπσC.injective hσCV)).2 z
  rw [pullbackEquiv_cohomologyMap]
  set σC : C ≃ₜ σ '' C := σ.image C
  have hcY := continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp
    hCo.isOpenEmbedding_subtypeVal)
  have hcY' := continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp
    hσo.isOpenEmbedding_subtypeVal)
  have hcZ := continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hπC)
  have hcZ' := continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hπσC)
  have huniv : onePointCompl (univ : Set C) ⊆ σC.onePointCongr ⁻¹' onePointCompl univ :=
    onePointCompl_subset_preimage_onePointCongr σC (subset_univ _)
  have hYc : ∀ b, σC.onePointCongr (openCollapse ((↑) ∘ (Subtype.val : C → Y)) b) =
      openCollapse ((↑) ∘ (Subtype.val : σ '' C → Y)) (σ.onePointCongr b) := fun b =>
    (openCollapse_comp_eq (OnePoint.coe_injective.comp Subtype.val_injective)
      (OnePoint.coe_injective.comp Subtype.val_injective) σ.onePointCongr.injective σC
      (fun _ => rfl) b).symm
  have hZc : ∀ b : OnePoint Z, σC.onePointCongr (openCollapse ((↑) ∘ C.domRestrict π) b) =
      openCollapse ((↑) ∘ (⇑σ '' C).domRestrict π) b := fun b =>
    (openCollapse_comp_eq (OnePoint.coe_injective.comp hπC.injective)
      (OnePoint.coe_injective.comp hπσC.injective) (e := id) Function.injective_id σC
      (fun a => by
        change ((π (σ a) : Z) : OnePoint Z) = ((π a : Z) : OnePoint Z)
        rw [hσ]) b).symm
  have hY := cohomologyMap_cohomologyMap_apply M d σ.onePointCongr.continuous hcY'
    (hcY'.comp σ.onePointCongr.continuous) (fun _ => rfl)
    (preimage_onePointCongr_onePointCompl_image σ C).ge (preimage_openCollapse_val _).ge
    ((preimage_onePointCongr_onePointCompl_image σ C).ge.trans
      (preimage_mono (preimage_openCollapse_val _).ge)) w'
  have hY' := cohomologyMap_cohomologyMap_apply M d hcY σC.onePointCongr.continuous
    (hcY'.comp σ.onePointCongr.continuous) hYc (preimage_openCollapse_val C).ge huniv
    ((preimage_onePointCongr_onePointCompl_image σ C).ge.trans
      (preimage_mono (preimage_openCollapse_val _).ge)) w'
  have hZ := cohomologyMap_cohomologyMap_apply M d hcZ σC.onePointCongr.continuous hcZ' hZc
    (preimage_openCollapse_restrict hπC.injective hCV).ge huniv
    (preimage_openCollapse_restrict hπσC.injective hσCV).ge w'
  rw [hY, ← hY', ← hZ, pullbackEquiv_cohomologyMap]

end Pullback

/-! ### Deck transformations act trivially on the top group -/

section Deck

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
  [LocallyCompactSpace Z] [SecondCountableTopology Y] {R : Type v} [CommRing R] {d : ℕ}
  {π : Y → Z}

/-- **Deck transformations of local homeomorphisms into orientable spaces act trivially on the
top group** (Bredon, *Introduction to Compact Transformation Groups*, p. 186, the proof of
Proposition IV.3.11): let `Y` be a connected Hausdorff, second countable space that is locally
Euclidean of dimension `d`, `π : Y → Z` a local homeomorphism (every point has an open
neighbourhood on which `π` is an open embedding) into an `R`-orientable locally compact
Hausdorff space `Z`, and `σ` a homeomorphism of `Y` with `π ∘ σ = π`. Then `σ` acts trivially
on `Ȟᵈ(Y⁺, ∞; R)`. -/
theorem cohomologyMap_onePointCongr_eq_self_of_isOrientable [PreconnectedSpace Y]
    (hY : IsLocallyEuclidean d Y)
    (hπ : ∀ y, ∃ D : Set Y, IsOpen D ∧ y ∈ D ∧ IsOpenEmbedding (D.domRestrict π))
    (hZ : IsOrientable R d Z) (σ : Y ≃ₜ Y) (hσ : ∀ y, π (σ y) = π y)
    (x : cohomology PUnit.{1} (OnePoint Y) {∞} (Smith.fieldCoeff.{v, u} R) d) :
    (cohomologyMap .rel _ d σ.onePointCongr.continuous (punit_equivariant _)
      (singleton_infty_subset_preimage_onePointCongr σ)).hom x = x := by
  have := hY.locallyCompactSpace
  revert x
  set M := Smith.fieldCoeff.{v, u} R
  intro x
  obtain ⟨ε, hε⟩ := hZ
  rcases isEmpty_or_nonempty Y with hYe | ⟨⟨y₀⟩⟩
  · have huniv : ({∞} : Set (OnePoint Y)) = univ := by
      ext z
      induction z using OnePoint.rec with
      | infty => simp
      | coe y => exact isEmptyElim y
    have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) huniv .rel M d
    exact Subsingleton.elim _ _
  -- the cells on which `π` is an open embedding
  set P : Set Y → Prop := fun C => IsOpenEmbedding (C.domRestrict π)
  have hP : ∀ (y : Y) (O : Set Y), IsOpen O → y ∈ O →
      ∃ C, IsOpenCell d C ∧ P C ∧ y ∈ C ∧ C ⊆ O := by
    intro y O hO hy
    obtain ⟨D, hD, hyD, hπD⟩ := hπ y
    obtain ⟨C, hC, hyC, hCDO⟩ := hY.exists_isOpenCell_subset_inter hD hO ⟨hyD, hy⟩
    exact ⟨C, hC, isOpenEmbedding_restrict_of_subset hC.isOpen
      (hCDO.trans inter_subset_left) hπD, hyC, hCDO.trans inter_subset_right⟩
  -- the pulled back generators and their images in `Ȟᵈ(Y⁺, ∞)`
  let g : ∀ C, IsOpenCell d C → P C → compactCohomology Y C M d := fun C hC hPC =>
    pullbackEquiv M d hC.isOpen hPC rfl (ε (π '' C) (hC.image_of_isOpenEmbedding_restrict hPC))
  let f : ∀ C, IsOpenCell d C → P C → cohomology PUnit.{1} (OnePoint Y) {∞} M d :=
    fun C hC hPC => (toInftyMap M d C).hom (g C hC hPC)
  have hf : ∀ (C U : Set Y) (hC : IsOpenCell d C) (hU : IsOpenCell d U) (hPC : P C)
      (hPU : P U), C ⊆ U → f C hC hPC = f U hU hPU := by
    intro C U hC hU hPC hPU hCU
    simp only [f, g]
    rw [← toInftyMap_extendMap_apply M d hCU, extendMap_pullbackEquiv M d hC.isOpen hU.isOpen hCU
      hPC hPU rfl rfl (image_mono hCU), hε.extendMap_eq]
  -- a good cell and its translate
  obtain ⟨C, hC, hPC, -, -⟩ := hP y₀ univ isOpen_univ (mem_univ _)
  have hσC : IsOpenCell d (σ '' C) := hC.image_homeomorph σ
  have hPσC : P (σ '' C) := by
    have e : (⇑σ '' C).domRestrict π = C.domRestrict π ∘ (σ.image C).symm := funext fun p => by
      change π p = π (σ.symm p)
      conv_lhs => rw [← σ.apply_symm_apply (p : Y)]
      rw [hσ]
    change IsOpenEmbedding ((⇑σ '' C).domRestrict π)
    rw [e]
    exact hPC.comp (σ.image C).symm.isOpenEmbedding
  have hVσ : π '' (σ '' C) = π '' C := by
    rw [image_image]
    simp only [hσ]
  have hθ : f (σ '' C) hσC hPσC = f C hC hPC :=
    eq_of_isPreconnected_of_forall_exists P hP f hf hσC hC hPσC hPC
  have hgσ : g (σ '' C) hσC hPσC = pullbackEquiv M d hσC.isOpen hPσC hVσ
      (ε (π '' C) (hC.image_of_isOpenEmbedding_restrict hPC)) := by
    have key : ∀ (V : Set Z) (hV : IsOpenCell d V) (hVe : π '' (σ '' C) = V),
        pullbackEquiv M d hσC.isOpen hPσC hVe (ε V hV) = g (σ '' C) hσC hPσC := by
      intro V hV hVe
      subst hVe
      rfl
    exact (key _ _ hVσ).symm
  have hAC : ({∞} : Set (OnePoint Y)) ⊆ σ.onePointCongr ⁻¹' onePointCompl (σ '' C) :=
    (singleton_infty_subset_preimage_onePointCongr σ).trans
      (preimage_mono (singleton_infty_subset_onePointCompl _))
  -- `σ` fixes the image `θ` of the generator of `C`
  have hfix : (cohomologyMap .rel M d σ.onePointCongr.continuous (punit_equivariant _)
      (singleton_infty_subset_preimage_onePointCongr σ)).hom (f C hC hPC) = f C hC hPC := by
    conv_lhs => rw [← hθ]
    change (cohomologyMap .rel M d σ.onePointCongr.continuous (punit_equivariant _)
      (singleton_infty_subset_preimage_onePointCongr σ)).hom
        ((toInftyMap M d (σ '' C)).hom (g (σ '' C) hσC hPσC)) = (toInftyMap M d C).hom _
    rw [toInftyMap, cohomologyMap_restrictMap_apply M d _ _ _ hAC, toInftyMap,
      ← restrictMap_cohomologyMap_apply M d _ (singleton_infty_subset_onePointCompl C)
        (preimage_onePointCongr_onePointCompl_image σ C).ge hAC, hgσ,
      cohomologyMap_pullbackEquiv_image M d σ hσ hC.isOpen hPC hPσC rfl hVσ]
  -- every class is a multiple of `θ`
  obtain ⟨z, hz⟩ := surjective_toInftyMap M hY hC x
  have hgen : Function.Bijective fun r : R => r • g C hC hPC :=
    bijective_smul_map (hε.bijective _ _) (pullbackEquiv M d hC.isOpen hPC rfl).toLinearMap
      (pullbackEquiv M d hC.isOpen hPC rfl).bijective
  obtain ⟨r, hr⟩ := hgen.2 z
  rw [← hz, ← hr, map_smul, map_smul]
  exact congrArg (r • ·) hfix

end Deck

end TopComb.Cech
