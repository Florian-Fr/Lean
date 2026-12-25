module

public import TopComb.TransformationGroups.InvolutionOrder.ArcsDuality

@[expose] public section

/-!
# Phased spaces with a collared boundary

Let `Y` be a compact Hausdorff space with a phase outside a closed set `F`. A *collar* of `Y`
(`TopComb.PhasedCollar`) is a closed embedding `c : S × [0, 1] → Y` with `c(S × [0, 1))` open such
that all levels `c(·, r)` are maps of phased spaces for one phased structure on the compact space
`S`; `c(S × 0)` is the *boundary* of `Y`. A compact manifold `Y₀` with boundary `S`, a closed set
`F₀` and a phase on `Y₀ ∖ F₀` give such data for `Y = Y₀ ∪ S × [0, 1]`.

Let the interior of `Y` be an oriented manifold of dimension `2m + 2`, `Ȟᵐ⁺¹(Y; k) = 0`, and let
`A`, `O` be closed sets of the circle with `A ∪ O = S¹`. If the restriction
`Ȟᵐ(Y_A; k) → Ȟᵐ(S_A; k)` vanishes, then the classes of `Ȟᵐ(S_O; k)` extend over the maps into
`Y ∖ (Y_A ∪ ∂Y)` that are given by the collar on a subspace
(`TopComb.PhasedCollar.exists_extension`).
-/

noncomputable section

open Set CategoryTheory Topology TopologicalSpace Module unitInterval TauCeti

namespace TopComb

open Cech AlexanderDuality

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]

/-- **A collar of a phased space**: a closed embedding `S × [0, 1] → Y` that is open on
`S × [0, 1)` and whose levels preserve the closed sets and the phases. The level `0` is the
boundary of `Y`. -/
structure PhasedCollar (P : PhasedSpace S) (Q : PhasedSpace Y) where
  /-- The collar. -/
  toMap : C(S × I, Y)
  isClosedEmbedding : IsClosedEmbedding toMap
  isOpen_image : IsOpen (toMap '' {p | p.2 < 1})
  isPhasedMap (r : I) : IsPhasedMap P Q (toMap.comp ⟨fun s => (s, r), by fun_prop⟩)

namespace PhasedCollar

variable {P : PhasedSpace S} {Q : PhasedSpace Y} (c : PhasedCollar P Q)

/-- The level `r` of a collar. -/
abbrev level (r : I) : C(S, Y) :=
  c.toMap.comp ⟨fun s => (s, r), by fun_prop⟩

/-- The boundary `c(S × 0)`. -/
def boundary : Set Y :=
  range (c.level 0)

theorem isClosed_boundary [CompactSpace S] [T2Space Y] : IsClosed c.boundary :=
  (isCompact_range (c.level 0).continuous).isClosed

/-- The interior `Y ∖ c(S × 0)`, an open subset of `Y`. -/
abbrev interior [CompactSpace S] [T2Space Y] : Opens Y :=
  complOpens c.isClosed_boundary

/-- The complement of the open collar `c(S × [0, 1))`. -/
def core : Set Y :=
  (c.toMap '' {p | p.2 < 1})ᶜ

theorem isClosed_core : IsClosed c.core :=
  c.isOpen_image.isClosed_compl

theorem toMap_mem_sector_iff {A : Set Circle} (p : S × I) :
    c.toMap p ∈ Q.sector A ↔ p.1 ∈ P.sector A :=
  (c.isPhasedMap p.2).mem_sector_iff p.1

theorem toMap_mem_boundary_iff (p : S × I) : c.toMap p ∈ c.boundary ↔ p.2 = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    exact (congrArg Prod.snd (c.isClosedEmbedding.injective hs)).symm
  · intro h
    exact ⟨p.1, congrArg c.toMap (Prod.ext rfl h.symm)⟩

theorem toMap_mem_core_iff (p : S × I) : c.toMap p ∈ c.core ↔ p.2 = 1 := by
  rw [core, mem_compl_iff, c.isClosedEmbedding.injective.mem_set_image, mem_ofPred_eq, not_lt]
  exact ⟨fun h => le_antisymm unitInterval.le_one' h, fun h => h.ge⟩

theorem range_union_core : range c.toMap ∪ c.core = univ :=
  eq_univ_of_forall fun _ => or_iff_not_imp_right.2 fun h =>
    image_subset_range _ _ (not_not.1 h)

theorem notMem_boundary_of_mem_core {y : Y} (hy : y ∈ c.core) : y ∉ c.boundary := fun h => by
  obtain ⟨s, hs⟩ := h
  rw [← hs] at hy
  exact zero_ne_one ((c.toMap_mem_core_iff (s, 0)).1 hy)

/-- **Maps along the collar**: a map `γ : [0, 1] → [0, 1]` with `γ(1) = 1` gives a map `Y → Y` that
is `c(s, r) ↦ c(s, γ(r))` on the collar and the identity on the core. -/
theorem exists_along (γ : C(I, I)) (hγ : γ 1 = 1) :
    ∃ G : C(Y, Y), (∀ p, G (c.toMap p) = c.toMap (p.1, γ p.2)) ∧ (∀ y ∈ c.core, G y = y) ∧
      IsPhasedMap Q Q G := by
  classical
  let e := c.isClosedEmbedding.isEmbedding.toHomeomorph
  let G : Y → Y := fun y => if h : y ∈ range c.toMap then
    c.toMap ((e.symm ⟨y, h⟩).1, γ (e.symm ⟨y, h⟩).2) else y
  have h₁ : ∀ p, G (c.toMap p) = c.toMap (p.1, γ p.2) := fun p => by
    have he : e.symm ⟨c.toMap p, mem_range_self p⟩ = p := e.symm_apply_apply p
    simp only [G, dite_eq_left (mem_range_self p), he]
  have h₂ : ∀ y ∈ c.core, G y = y := fun y hy => by
    by_cases h : y ∈ range c.toMap
    · obtain ⟨p, rfl⟩ := h
      have hp := (c.toMap_mem_core_iff p).1 hy
      rw [h₁, hp, hγ, ← hp]
    · exact dite_eq_right h
  have hG : Continuous G := by
    rw [← continuousOn_univ, ← c.range_union_core]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr h₂)
      c.isClosedEmbedding.isClosed_range c.isClosed_core
    rw [continuousOn_iff_continuous_domRestrict]
    have : (range c.toMap).domRestrict G =
        (fun p : S × I => c.toMap (p.1, γ p.2)) ∘ e.symm := by
      funext ⟨y, hy⟩
      exact dite_eq_left hy
    rw [this]
    exact (by fun_prop : Continuous fun p : S × I => c.toMap (p.1, γ p.2)).comp
      e.symm.continuous
  refine ⟨⟨G, hG⟩, h₁, h₂, fun y => ?_, fun y hy => ?_⟩
  · rcases c.range_union_core.ge (mem_univ y) with ⟨p, rfl⟩ | h
    · change G _ ∈ _ ↔ _
      rw [h₁]
      exact ((c.isPhasedMap (γ p.2)).mem_binding_iff p.1).trans
        ((c.isPhasedMap p.2).mem_binding_iff p.1).symm
    · change G _ ∈ _ ↔ _
      rw [h₂ y h]
  · rcases c.range_union_core.ge (mem_univ y) with ⟨p, rfl⟩ | h
    · change Q.phase (G _) = _
      rw [h₁]
      have hp : p.1 ∉ P.binding := fun h => hy (((c.isPhasedMap p.2).mem_binding_iff p.1).2 h)
      exact ((c.isPhasedMap (γ p.2)).phase_eq p.1 hp).trans
        ((c.isPhasedMap p.2).phase_eq p.1 hp).symm
    · change Q.phase (G _) = _
      rw [h₂ y h]

variable [T2Space S] [CompactSpace S] [T2Space Y] [CompactSpace Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology c.interior] [ChartedSpace E c.interior] {m : ℕ}
  (o : HomologicalOrientation c.interior E (m + 1 + 1 + m)) (hE : finrank ℝ E = m + 1 + 1 + m)
  (k : Type) [Field k] {A O : Set Circle}

/-- The restriction `Ȟᵐ(Y_B; k) → Ȟᵐ(S_B; k)` of the classes of a sector to the boundary. -/
abbrev toBoundary (m : ℕ) (B : Set Circle) :
    FieldCohomology k m (Q.sector B) →ₗ[k] FieldCohomology k m (P.sector B) :=
  pullClass k m ((c.isPhasedMap 0).sectorMap B)

omit [T2Space S] [T2Space Y] [CompactSpace Y] [CompactSpace S] in
/-- The core has no cohomology in the degrees in which `Y` has none. -/
theorem subsingleton_core {n : ℕ} (hY : Subsingleton (FieldCohomology k n Y)) :
    Subsingleton (FieldCohomology k n c.core) := by
  obtain ⟨ρ, h₁, h₂, -⟩ := c.exists_along (.const I 1) rfl
  have hρ : ∀ y, ρ y ∈ c.core := fun y => by
    rcases c.range_union_core.ge (mem_univ y) with ⟨p, rfl⟩ | h
    · rw [h₁]
      exact (c.toMap_mem_core_iff _).2 rfl
    · rwa [h₂ y h]
  let r : C(Y, c.core) := ⟨fun y => ⟨ρ y, hρ y⟩, by fun_prop⟩
  let i : C(c.core, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨fun x y => ?_⟩
  have h : ∀ z, pullClass k n i (pullClass k n r z) = z := fun z =>
    (pullClass_pullClass (h := .id _) (fun x => Subtype.ext (h₂ x.1 x.2)) z).trans
      (pullClass_eq_self (fun _ => rfl) z)
  rw [← h x, ← h y, Subsingleton.elim (pullClass k n r x) (pullClass k n r y)]

include o hE in
/-- **Extension of classes off a sector**: let `Y` be a compact phased space with a collar, whose
interior is an oriented manifold of dimension `2m + 2`, with `Ȟᵐ⁺¹(Y; k) = 0`. Let `A ∪ O = S¹`,
`A` closed, and let `Ȟᵐ(Y_A; k) → Ȟᵐ(S_A; k)` vanish. Let `f : Z → Y` be a map that avoids `∂Y` and
`Y_A` and let `i : Z₀ → Z`, `g : Z₀ → S_O` be maps with `f(i(z)) = c(g(z), r)` for a fixed
`0 < r < 1`. Then for every `x ∈ Ȟᵐ(S_O; k)` the class `g^* x` extends to `Z`. -/
theorem exists_extension (hA : IsClosed A) (hAO : A ∪ O = univ)
    (hY : Subsingleton (FieldCohomology k (m + 1) Y))
    (hzero : ∀ x : FieldCohomology k m (Q.sector A), c.toBoundary k m A x = 0)
    {Z Z₀ : Type} [TopologicalSpace Z] [TopologicalSpace Z₀] (f : C(Z, Y))
    (hfb : ∀ z, f z ∉ c.boundary) (hfA : ∀ z, f z ∉ Q.sector A) (i : C(Z₀, Z))
    (g : C(Z₀, P.sector O)) {r : I} (hr₀ : r ≠ 0) (hr₁ : r ≠ 1)
    (hfg : ∀ z, f (i z) = c.toMap (g z, r)) (x : FieldCohomology k m (P.sector O)) :
    ∃ X : FieldCohomology k m Z, pullClass k m i X = pullClass k m g x := by
  have hAc : IsClosed (Q.sector A) := PhasedSpace.isClosed_sector hA
  let C : Set Y := Q.sector A ∪ c.boundary
  let R : Set Y := C ∪ c.core
  have hC : IsClosed C := hAc.union c.isClosed_boundary
  have hR : IsClosed R := hC.union c.isClosed_core
  have hCR : C ⊆ R := subset_union_left
  have heC : ∀ p : S × I, c.toMap p ∈ C ↔ p.2 = 0 ∨ p.1 ∈ P.sector A := fun p => by
    rw [mem_union, c.toMap_mem_sector_iff, c.toMap_mem_boundary_iff, or_comm]
  have heR : ∀ p : S × I, c.toMap p ∈ R ↔ p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ P.sector A := fun p => by
    rw [mem_union, heC, c.toMap_mem_core_iff, or_assoc, or_comm (b := p.2 = 1)]
  have heQ : ∀ s : S, c.toMap (s, 1) ∈ c.core := fun s => (c.toMap_mem_core_iff _).2 rfl
  -- the classes of the core vanish on the top of the collar
  have hinj := injective_restrictMap_of_collar (intField k) m c.isClosedEmbedding
    (PhasedSpace.isClosed_sector (P := P) hA) hC hR hCR subset_union_right
    (univ_subset_iff.1 (c.range_union_core.ge.trans
      (union_subset_union_right _ subset_union_right))) heC heR heQ
    (subsingleton_cohomology_intField k _ (c.subsingleton_core k hY)) (by
      obtain ⟨ρ, h₁, h₂, h₃⟩ := c.exists_along (.const I 1) rfl
      let j : C(P.sector A, ↥(c.core ∩ C)) :=
        ⟨_, (c.isClosedEmbedding.continuous.comp (Continuous.prodMk_left 1)).restrict
          (collar_mapsTo heC heQ)⟩
      refine cohomologyMap_intField_eq_zero j fun u => ?_
      have hρ : ∀ y : Q.sector A, ρ y ∈ c.core ∩ C := fun y => by
        refine ⟨?_, Or.inl ((h₃.mem_sector_iff _).2 y.2)⟩
        rcases c.range_union_core.ge (mem_univ y.1) with ⟨p, hp⟩ | h
        · rw [← hp, h₁]
          exact (c.toMap_mem_core_iff _).2 rfl
        · rwa [h₂ y h]
      let ρA : C(Q.sector A, ↥(c.core ∩ C)) := ⟨fun y => ⟨ρ y, hρ y⟩, by fun_prop⟩
      exact (pullClass_pullClass (f := (c.isPhasedMap 0).sectorMap A) (g := ρA)
        (fun s => Subtype.ext (h₁ _)) u).symm.trans (hzero _))
  -- the open sets of the interior
  let V : Opens c.interior := ⟨Subtype.val ⁻¹' Cᶜ, hC.isOpen_compl.preimage continuous_subtype_val⟩
  let U : Opens c.interior := ⟨Subtype.val ⁻¹' Rᶜ, hR.isOpen_compl.preimage continuous_subtype_val⟩
  have hUV : U ≤ V := preimage_mono (compl_subset_compl.2 hCR)
  have himg : ∀ {D : Set Y}, C ⊆ D →
      (Subtype.val '' (Subtype.val ⁻¹' Dᶜ : Set c.interior)) = Dᶜ := fun {D} hD => by
    refine image_preimage_eq_of_subset fun y hy => ?_
    rw [Subtype.range_coe]
    exact fun h => hy (hD (Or.inr h))
  have hsurj := surjective_cechMap_of_restrictMap c.isClosed_boundary o hE hUV
    (himg subset_rfl) (himg hCR) hCR (m + 1 + 1) m rfl k hinj
  -- the projection of the open collar
  let e := c.isClosedEmbedding.isEmbedding.toHomeomorph
  have hUr : ∀ u : U, u.1.1 ∈ range c.toMap := fun u =>
    (c.range_union_core.ge (mem_univ u.1.1)).resolve_right fun h => u.2 (Or.inr h)
  have hUp : ∀ u : U, (e.symm ⟨u.1.1, hUr u⟩).1 ∈ P.sector O := fun u => by
    by_contra h
    have h' : (e.symm ⟨u.1.1, hUr u⟩).1 ∈ P.sector A :=
      ((PhasedSpace.sector_union_eq_univ (P := P) hAO).ge (mem_univ _)).resolve_right h
    refine u.2 (Or.inl (Or.inl ?_))
    have h'' := (c.toMap_mem_sector_iff (e.symm ⟨u.1.1, hUr u⟩)).2 h'
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨u.1.1, hUr u⟩)) ▸ h''
  let π : C(U, P.sector O) := ⟨fun u => ⟨(e.symm ⟨u.1.1, hUr u⟩).1, hUp u⟩, by fun_prop⟩
  obtain ⟨X, hX⟩ := hsurj (pullClass k m π x)
  let f' : C(Z, V) := ⟨fun z => ⟨⟨f z, hfb z⟩, fun h => h.elim (hfA z) (hfb z)⟩, by fun_prop⟩
  refine ⟨pullClass k m f' X, ?_⟩
  have hg : ∀ z, f (i z) ∉ R := fun z h => by
    rw [hfg] at h
    rcases (heR _).1 h with h | h | h
    · exact hr₀ h
    · exact hr₁ h
    · refine hfA (i z) ?_
      rw [hfg]
      exact (c.toMap_mem_sector_iff _).2 h
  let g' : C(Z₀, U) := ⟨fun z => ⟨⟨f (i z), hfb _⟩, hg z⟩, by fun_prop⟩
  let v : C(U, V) := ⟨Set.inclusion hUV, continuous_inclusion hUV⟩
  have h₁ : pullClass k m i (pullClass k m f' X) = pullClass k m g' (pullClass k m v X) :=
    (pullClass_pullClass (h := f'.comp i) (fun _ => rfl) X).trans
      (pullClass_pullClass (h := f'.comp i) (fun _ => rfl) X).symm
  have h₂ : pullClass k m v X = pullClass k m π x := hX
  rw [h₁, h₂]
  refine pullClass_pullClass (fun z => Subtype.ext ?_) x
  change (e.symm ⟨f (i z), _⟩).1 = (g z : S)
  have : e.symm ⟨f (i z), hUr (g' z)⟩ = ((g z : S), r) := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (hfg z)
  exact congrArg Prod.fst this

end PhasedCollar

end TopComb
