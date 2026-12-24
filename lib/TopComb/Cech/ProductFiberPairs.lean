module

public import TopComb.Cech.OrbitMaps
public import TopComb.Cech.TripleExcision

@[expose] public section

/-!
# Orbit maps of closed pairs

Bredon, *Introduction to Compact Transformation Groups*, Exercise III.7 (p. 167): Corollary
III.7.14 holds for equivariant maps `f : (X, A) → (Y, B)` of closed pairs of paracompact
Hausdorff `G`-spaces (`Cech.orbitMap_cohomology_pair_of_pSubgroups`,
`Cech.orbitMap_cohomology_pair_int_of_pSubgroups`).

**Proof**, following the hint of the book. In the mapping cylinder `M_f` let `C` be the union of
the cylinder over `A` and of `B` (`MappingCylinder.pairCyl`); it is closed and invariant, the
deformation of `M_f` onto `Y` keeps it inside itself, and it meets the bottom face `X` in `A`.
The exact sequence of the triple `(M_f, X ∪ C, C)`, with `Ȟⁱ(M_f, C) ≅ Ȟⁱ(Y, B)` by the
deformation and `Ȟⁱ_{M_f}(X ∪ C, C) ≅ Ȟⁱ(X, A)` by closed excision, shows that
`Ȟⁱ(M_f, X ∪ C) = 0` for `i ≤ n` if and only if `f^* : Ȟⁱ(Y, B) → Ȟⁱ(X, A)` is an isomorphism
for `i < n` and a monomorphism for `i = n` (`Cech.subsingleton_cohomology_pair_iff_of_retraction`).
The same holds for the fixed sets `(M_f)^P` and for the orbit space `M_f/G`, and Theorem III.7.13
for the closed invariant pair `(M_f, X ∪ C)` concludes.
-/

noncomputable section

open Set CategoryTheory Topology TauCeti TauCeti.MappingCylinder MulAction unitInterval
open scoped Pointwise

universe u v w

namespace TopComb

namespace Cech

section Retraction

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- Maps of pairs given by equal functions induce equal maps in cohomology. -/
theorem cohomologyMap_congr_pair {g g' : X → Y} (h : g = g') (hg : Continuous g)
    (hg' : Continuous g') {A : Set X} {B : Set Y} (hA : A ⊆ g ⁻¹' B) (hA' : A ⊆ g' ⁻¹' B)
    (n : ℕ) :
    cohomologyMap (G := PUnit.{1}) .rel M n hg (fun _ _ => rfl) hA =
      cohomologyMap .rel M n hg' (fun _ _ => rfl) hA' := by
  subst h
  rfl

/-- **Retractions of pairs up to homotopy induce isomorphisms**: for a paracompact Hausdorff
space `Z`, `C ⊆ Z`, and maps `j : (Y, B) → (Z, C)`, `r : (Z, C) → (Y, B)` with `r ∘ j = id` and
`j ∘ r ≃ id` by a homotopy keeping `C` inside `C`, the map `r^* : Ȟⁿ(Y, B; M) → Ȟⁿ(Z, C; M)` is
an isomorphism. -/
theorem isIso_cohomologyMap_of_retraction_pair [T2Space Z] [ParacompactSpace Z] {B : Set Y}
    {C : Set Z} (j : C(Y, Z)) (r : C(Z, Y)) (hj : B ⊆ j ⁻¹' C) (hr : C ⊆ r ⁻¹' B)
    (hrj : ∀ y, r (j y) = y) (F : (j.comp r).Homotopy (ContinuousMap.id Z))
    (hF : ∀ t, ∀ z ∈ C, F (t, z) ∈ C) (n : ℕ) :
    IsIso (cohomologyMap (G := PUnit.{1}) .rel M n r.continuous (fun _ _ => rfl) hr) := by
  refine ⟨cohomologyMap .rel M n j.continuous (fun _ _ => rfl) hj, ?_, ?_⟩
  · rw [← cohomologyMap_comp j.continuous (fun _ _ => rfl) r.continuous (fun _ _ => rfl)
      (r.comp j).continuous (fun _ _ => rfl) hj hr (fun y hy => hr (hj hy))]
    exact cohomologyMap_eq_id .rel M n _ _ (funext hrj) _
  · rw [← cohomologyMap_comp r.continuous (fun _ _ => rfl) j.continuous (fun _ _ => rfl)
      (j.comp r).continuous (fun _ _ => rfl) hr hj (fun z hz => hj (hr hz))]
    exact (cohomologyMap_eq_of_homotopy .rel M n F hF _ (fun z hz => hz)).trans
      (cohomologyMap_eq_id .rel M n _ _ rfl _)

/-- Injectivity and surjectivity are preserved along a square with bijective sides. -/
theorem injective_surjective_iff_of_comp {α β γ δ ε : Type*} {u : α → β} {w : γ → δ}
    {a : δ → ε} {b : α → γ} {c : β → ε} (ha : Function.Bijective a) (hb : Function.Bijective b)
    (hc : Function.Bijective c) (h : c ∘ u = a ∘ w ∘ b) :
    (Function.Injective u ↔ Function.Injective w) ∧
      (Function.Surjective u ↔ Function.Surjective w) := by
  refine ⟨⟨fun hu => ?_, fun hw => ?_⟩, ⟨fun hu => ?_, fun hw => ?_⟩⟩
  · intro x y hxy
    obtain ⟨x, rfl⟩ := hb.2 x
    obtain ⟨y, rfl⟩ := hb.2 y
    refine congrArg b (hu (hc.1 ?_))
    change (c ∘ u) x = (c ∘ u) y
    rw [h]
    simp only [Function.comp_apply, hxy]
  · refine Function.Injective.of_comp (f := c) ?_
    rw [h]
    exact ha.1.comp (hw.comp hb.1)
  · intro z
    obtain ⟨x, hx⟩ := hu (Function.surjInv hc.2 (a z))
    refine ⟨b x, ha.1 ?_⟩
    change (a ∘ w ∘ b) x = a z
    rw [← h, Function.comp_apply, hx, Function.surjInv_eq hc.2]
  · have hs : Function.Surjective (c ∘ u) := by
      rw [h]
      exact ha.2.comp (hw.comp hb.2)
    intro z
    obtain ⟨x, hx⟩ := hs (c z)
    exact ⟨x, hc.1 hx⟩

/-- **The exact sequence of a pair in a space retracting onto `(Y, B)`**: let `Z` be a
paracompact Hausdorff space, `C ⊆ Z` closed, `j : (Y, B) → (Z, C)` and `r : (Z, C) → (Y, B)` maps
with `r ∘ j = id` and `j ∘ r ≃ id` by a homotopy keeping `C` inside `C`, and `e : X → Z` a closed
embedding with `e⁻¹(C) = A` and `r ∘ e = f`. Then `Ȟⁱ(Z, e(X) ∪ C; M) = 0` for all `i ≤ n` if and
only if `f^* : Ȟⁱ(Y, B; M) → Ȟⁱ(X, A; M)` is an isomorphism for `i < n` and a monomorphism for
`i = n`. Bredon, *Introduction to Compact Transformation Groups*, Exercise III.7 (p. 167). -/
theorem subsingleton_cohomology_pair_iff_of_retraction [T2Space Z] [ParacompactSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} (hC : IsClosed C) {e : X → Z} (he : IsClosedEmbedding e)
    (heC : e ⁻¹' C = A) (j : C(Y, Z)) (r : C(Z, Y)) (hj : B ⊆ j ⁻¹' C) (hr : C ⊆ r ⁻¹' B)
    (hrj : ∀ y, r (j y) = y) (F : (j.comp r).Homotopy (ContinuousMap.id Z))
    (hF : ∀ t, ∀ z ∈ C, F (t, z) ∈ C) (f : C(X, Y)) (hf : ∀ x, r (e x) = f x)
    (hAB : A ⊆ f ⁻¹' B) (n : ℕ) :
    (∀ i ≤ n, Subsingleton (cohomology PUnit.{1} Z (range e ∪ C) M i)) ↔
      (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i f.continuous (fun _ _ => rfl)
        hAB)) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl) hAB) := by
  have hCD : C ⊆ range e ∪ C := subset_union_right
  have heA : A ⊆ e ⁻¹' C := heC.ge
  have hr' : ∀ i, Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M i r.continuous
      (fun _ _ => rfl) hr).hom := fun i =>
    (ConcreteCategory.isIso_iff_bijective _).1
      (isIso_cohomologyMap_of_retraction_pair M j r hj hr hrj F hF i)
  have hφ := fun i => bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M i he hC hCD
    subset_union_left subset_rfl heC
  have hψ : ∀ i, Function.Bijective
      (cohomologyToIn PUnit.{1} .rel (subset_univ A) M i).hom := fun i =>
    (ConcreteCategory.isIso_iff_bijective _).1 (isIso_cohomologyToIn_univ PUnit.{1} .rel M i A)
  have hfac : ∀ i, ⇑(cohomologyToIn PUnit.{1} .rel (subset_univ A) M i).hom ∘
      ⇑(cohomologyMap (G := PUnit.{1}) .rel M i f.continuous (fun _ _ => rfl) hAB).hom =
      ⇑(cohomologyInMap (G := PUnit.{1}) .rel M i he.continuous (punit_equivariant _)
        (subset_univ A) hCD (fun y _ => subset_union_left (mem_range_self y)) heC.ge).hom ∘
      ⇑(cohomologyToIn PUnit.{1} .rel hCD M i).hom ∘
      ⇑(cohomologyMap (G := PUnit.{1}) .rel M i r.continuous (fun _ _ => rfl) hr).hom := by
    intro i
    have h₁ := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := i)
      (A := A) (B := C) (C := B) he.continuous (fun _ _ => rfl) r.continuous (fun _ _ => rfl)
      (r.continuous.comp he.continuous) (fun _ _ => rfl) heA hr (fun x hx => hr (heA hx))
    have h₂ := cohomologyMap_comp_cohomologyToIn (k := .rel) (M := M) (n := i) he.continuous
      (punit_equivariant _) (hBA := subset_univ A) (hBA' := hCD)
      (fun y _ => subset_union_left (mem_range_self y)) heA
    have hfe : ⇑f = ⇑r ∘ e := funext fun x => (hf x).symm
    have key : cohomologyMap (G := PUnit.{1}) .rel M i f.continuous (fun _ _ => rfl) hAB ≫
        cohomologyToIn PUnit.{1} .rel (subset_univ A) M i =
        cohomologyMap (G := PUnit.{1}) .rel M i r.continuous (fun _ _ => rfl) hr ≫
        cohomologyToIn PUnit.{1} .rel hCD M i ≫
        cohomologyInMap (G := PUnit.{1}) .rel M i he.continuous (punit_equivariant _)
          (subset_univ A) hCD (fun y _ => subset_union_left (mem_range_self y)) heC.ge := by
      rw [cohomologyMap_congr_pair M hfe f.continuous (r.continuous.comp he.continuous) hAB
        (fun x hx => hr (heA hx)) i, h₁, Category.assoc, h₂]
    have := congrArg (fun φ => ⇑(ModuleCat.Hom.hom φ)) key
    simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_assoc] using this
  have hiff := fun i => injective_surjective_iff_of_comp (hφ i) (hr' i) (hψ i) (hfac i)
  simp only [ConcreteCategory.isIso_iff_bijective, ModuleCat.mono_iff_injective]
  change _ ↔ (∀ i < n, Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M i f.continuous
      (fun _ _ => rfl) hAB).hom) ∧
    Function.Injective (cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl)
      hAB).hom
  simp only [Function.Bijective, fun i => (hiff i).1, fun i => (hiff i).2]
  -- the exact sequence of the triple `(Z, e(X) ∪ C, C)`
  have ex₁ := fun i => exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hCD M i
  have ex₂ := fun i => exact_cohomologyToIn_connecting PUnit.{1} .rel hCD M i
  have ex₃ := fun i => exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hCD M i
  have inj₀ := injective_cohomologyMapOfSubset_zero (G := PUnit.{1}) .rel hCD M
  constructor
  · intro h
    have hρ : ∀ i ≤ n, Function.Injective (cohomologyToIn PUnit.{1} .rel hCD M i).hom :=
      fun i hi => by
        have := h i hi
        refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
        obtain ⟨x, rfl⟩ := ((ex₁ i) y).1 hy
        rw [Subsingleton.elim x 0, map_zero]
    refine ⟨fun i hi => ⟨hρ i hi.le, fun y => ?_⟩, hρ n le_rfl⟩
    have := h (i + 1) hi
    exact ((ex₂ i) y).1 (Subsingleton.elim _ _)
  · rintro ⟨h, hn⟩ i hi
    have hρ : Function.Injective (cohomologyToIn PUnit.{1} .rel hCD M i).hom := by
      rcases hi.lt_or_eq with hi | rfl
      exacts [(h i hi).1, hn]
    have ha : Function.Injective (cohomologyMapOfSubset PUnit.{1} .rel hCD M i).hom := by
      cases i with
      | zero => exact inj₀
      | succ i =>
        refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
        obtain ⟨y, rfl⟩ := ((ex₃ i) x).1 hx
        obtain ⟨z, rfl⟩ := (h i (by omega)).2 y
        exact ((ex₂ i) _).2 ⟨z, rfl⟩
    refine ⟨fun x y => ha ?_⟩
    have hz : ∀ x, (cohomologyMapOfSubset PUnit.{1} .rel hCD M i).hom x = 0 :=
      fun x => hρ (by rw [map_zero]; exact ((ex₁ i) _).2 ⟨x, rfl⟩)
    rw [hz, hz]

end Retraction

end Cech

namespace MappingCylinder

section PairCyl

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- **The cylinder of a pair**: for `A ⊆ X` and `B ⊆ Y`, the union of the cylinder `I × A` over
`A` and of the points of `B` in the mapping cylinder `M_f`. -/
def pairCyl (A : Set X) (B : Set Y) : Set (MappingCylinder f) :=
  mkCyl f '' (univ ×ˢ A) ∪ mkBase f '' B

variable {f} {A : Set X} {B : Set Y}

theorem mkCyl_mem_pairCyl_iff (hAB : A ⊆ f ⁻¹' B) {s : I} {x : X} :
    mkCyl f (s, x) ∈ pairCyl f A B ↔ x ∈ A ∨ (s = 1 ∧ f x ∈ B) := by
  constructor
  · rintro (⟨⟨t, a⟩, ⟨-, ha⟩, h⟩ | ⟨b, hb, h⟩)
    · rcases mkCyl_eq_mkCyl_iff.1 h with ⟨-, rfl⟩ | ⟨-, hs, hfa⟩
      · exact Or.inl ha
      · refine Or.inr ⟨hs, ?_⟩
        rw [← hfa]
        exact hAB ha
    · obtain ⟨hs, rfl⟩ := mkCyl_eq_mkBase_iff.1 h.symm
      exact Or.inr ⟨hs, hb⟩
  · rintro (hx | ⟨rfl, hx⟩)
    · exact Or.inl ⟨(s, x), ⟨trivial, hx⟩, rfl⟩
    · exact Or.inr ⟨f x, hx, (mkCyl_one x).symm⟩

theorem mkBase_mem_pairCyl_iff (hAB : A ⊆ f ⁻¹' B) {y : Y} :
    mkBase f y ∈ pairCyl f A B ↔ y ∈ B := by
  constructor
  · rintro (⟨⟨t, a⟩, ⟨-, ha⟩, h⟩ | ⟨b, hb, h⟩)
    · obtain ⟨-, rfl⟩ := mkCyl_eq_mkBase_iff.1 h
      exact hAB ha
    · rwa [← mkBase_injective h]
  · intro hy
    exact Or.inr ⟨y, hy, rfl⟩

/-- **The cylinder of a closed pair is closed.** -/
theorem isClosed_pairCyl (hA : IsClosed A) (hB : IsClosed B) (hAB : A ⊆ f ⁻¹' B) :
    IsClosed (pairCyl f A B) := by
  refine isClosed_of_preimages ?_ ?_
  · have : mkCyl f ⁻¹' pairCyl f A B =
        Prod.snd ⁻¹' A ∪ (Prod.fst ⁻¹' {1} ∩ Prod.snd ⁻¹' (f ⁻¹' B)) := by
      ext ⟨s, x⟩
      exact mkCyl_mem_pairCyl_iff hAB
    rw [this]
    exact (hA.preimage continuous_snd).union ((isClosed_singleton.preimage continuous_fst).inter
      (hB.preimage (f.continuous.comp continuous_snd)))
  · have : mkBase f ⁻¹' pairCyl f A B = B := by
      ext y
      exact mkBase_mem_pairCyl_iff hAB
    rw [this]
    exact hB

/-- **The cylinder of a pair meets the bottom face in `A`.** -/
theorem preimage_incl_pairCyl (hAB : A ⊆ f ⁻¹' B) : incl f ⁻¹' pairCyl f A B = A := by
  ext x
  rw [mem_preimage, incl_apply, mkCyl_mem_pairCyl_iff hAB]
  exact ⟨fun h => h.resolve_right fun h' => absurd (congrArg Subtype.val h'.1) (by simp),
    Or.inl⟩

theorem proj_mem_of_mem_pairCyl (hAB : A ⊆ f ⁻¹' B) {m : MappingCylinder f}
    (hm : m ∈ pairCyl f A B) : proj f m ∈ B := by
  rcases hm with ⟨⟨t, a⟩, ⟨-, ha⟩, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [proj_mkCyl]
    exact hAB ha
  · rw [proj_mkBase]
    exact hb

theorem slideMap_mem_pairCyl (t : I) {m : MappingCylinder f} (hm : m ∈ pairCyl f A B) :
    slideMap f t m ∈ pairCyl f A B := by
  rcases hm with ⟨⟨s, a⟩, ⟨-, ha⟩, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [slideMap_mkCyl]
    exact Or.inl ⟨(max s t, a), ⟨trivial, ha⟩, rfl⟩
  · rw [slideMap_mkBase]
    exact Or.inr ⟨b, hb, rfl⟩

/-- **The deformation of `M_f` onto `Y` keeps the cylinder of a pair inside itself.** -/
theorem slide_symm_mem_pairCyl (t : I) {m : MappingCylinder f} (hm : m ∈ pairCyl f A B) :
    (slide f).symm (t, m) ∈ pairCyl f A B := by
  rw [ContinuousMap.Homotopy.symm_apply, slide_apply]
  exact slideMap_mem_pairCyl _ hm

/-- **The cylinder of an invariant pair is invariant.** -/
theorem smul_pairCyl_subset {G : Type*} [Group G] [MulAction G X] [MulAction G Y]
    [ContinuousConstSMul G X] [ContinuousConstSMul G Y] (φ : EquivariantMap G X Y)
    (hA : ∀ g : G, g • A ⊆ A) (hB : ∀ g : G, g • B ⊆ B) (g : G) :
    g • pairCyl φ.toContinuousMap A B ⊆ pairCyl φ.toContinuousMap A B := by
  rintro _ ⟨m, hm, rfl⟩
  rcases hm with ⟨⟨s, a⟩, ⟨-, ha⟩, rfl⟩ | ⟨b, hb, rfl⟩
  · change g • mkCyl φ.toContinuousMap (s, a) ∈ _
    rw [smul_mkCyl]
    exact Or.inl ⟨(s, g • a), ⟨trivial, hA g (smul_mem_smul_set ha)⟩, rfl⟩
  · change g • mkBase φ.toContinuousMap b ∈ _
    rw [smul_mkBase]
    exact Or.inr ⟨g • b, hB g (smul_mem_smul_set hb), rfl⟩

end PairCyl

end MappingCylinder

namespace Cech

open MappingCylinder

section Orbit

variable {G : Type v} [Group G] {W V : Type u} [MulAction G W] [MulAction G V]

/-- The image of an invariant set in the orbit space has the set as its full preimage. -/
theorem preimage_image_mk_of_smul_subset {S : Set W} (hS : ∀ g : G, g • S ⊆ S) :
    Quotient.mk (orbitRel G W) ⁻¹' (Quotient.mk (orbitRel G W) '' S) = S := by
  refine (subset_preimage_image _ _).antisymm' ?_
  rintro m ⟨s, hs, hsm⟩
  obtain ⟨g, hg⟩ := Quotient.exact hsm.symm
  rw [← hg]
  exact hS g (smul_mem_smul_set hs)

theorem isClosed_image_mk_of_smul_subset [TopologicalSpace W] [ContinuousConstSMul G W]
    {S : Set W} (hSc : IsClosed S) (hS : ∀ g : G, g • S ⊆ S) :
    IsClosed (Quotient.mk (orbitRel G W) '' S) := by
  rw [← (isOpenQuotientMap_quotientMk (Γ := G) (T := W)).isQuotientMap.isClosed_preimage,
    preimage_image_mk_of_smul_subset hS]
  exact hSc

/-- The orbit map of an equivariant map of pairs is a map of pairs. -/
theorem image_mk_subset_preimage_orbitMap (f : W → V) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    {A : Set W} {B : Set V} (hAB : A ⊆ f ⁻¹' B) :
    Quotient.mk (orbitRel G W) '' A ⊆
      GCovering.orbitMap G f hf ⁻¹' (Quotient.mk (orbitRel G V) '' B) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨f x, hAB hx, rfl⟩

/-- The map of fixed sets of an equivariant map of pairs is a map of pairs. -/
theorem preimage_val_subset_fixedPointsMap [TopologicalSpace W] [TopologicalSpace V]
    (P : Subgroup G) (f : C(W, V)) (hf : ∀ (g : G) x, f (g • x) = g • f x) {A : Set W}
    {B : Set V} (hAB : A ⊆ f ⁻¹' B) :
    Subtype.val ⁻¹' A ⊆ ⇑(fixedPointsMap P f hf) ⁻¹' (Subtype.val ⁻¹' B) :=
  fun _ hx => hAB hx

end Orbit

section Cylinder

variable {G : Type v} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
  [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
  {R : Type w} [CommRing R] {A : Set X} {B : Set Y}

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
/-- **The exact sequence of the pair `(M_f, X ∪ C)`**: for a map `f : (X, A) → (Y, B)` of closed
pairs of paracompact Hausdorff spaces, `Ȟⁱ(M_f, X ∪ C; M) = 0` for all `i ≤ n`, `C` the cylinder
of the pair, if and only if `f^* : Ȟⁱ(Y, B; M) → Ȟⁱ(X, A; M)` is an isomorphism for `i < n` and a
monomorphism for `i = n`. Bredon, *Introduction to Compact Transformation Groups*, hint to
Exercise III.7 (p. 168). -/
theorem subsingleton_cohomology_mappingCylinder_pair_iff (M : ModuleCat.{max u w} R)
    (f : C(X, Y)) (hA : IsClosed A) (hB : IsClosed B) (hAB : A ⊆ f ⁻¹' B) (n : ℕ) :
    (∀ i ≤ n, Subsingleton (cohomology PUnit.{1} (MappingCylinder f)
      (range (incl f) ∪ pairCyl f A B) M i)) ↔
      (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i f.continuous (fun _ _ => rfl)
        hAB)) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl) hAB) :=
  subsingleton_cohomology_pair_iff_of_retraction.{u, w} M (isClosed_pairCyl hA hB hAB)
    isClosedEmbedding_incl (preimage_incl_pairCyl hAB) (mkBase f) (proj f)
    (fun _ hy => (mkBase_mem_pairCyl_iff hAB).2 hy) (fun _ hm => proj_mem_of_mem_pairCyl hAB hm)
    proj_mkBase (slide f).symm (fun t _ hm => slide_symm_mem_pairCyl t hm) f
    (fun x => by rw [incl_apply, proj_mkCyl]) hAB n

/-- **The exact sequence of `((M_f)^P, X^P ∪ C^P)`** for an equivariant map
`f : (X, A) → (Y, B)` of closed pairs of paracompact Hausdorff `G`-spaces and a subgroup `P`:
`Ȟⁱ((M_f)^P, X^P ∪ C^P; M) = 0` for all `i ≤ n` if and only if
`(f^P)^* : Ȟⁱ(Y^P, B^P; M) → Ȟⁱ(X^P, A^P; M)` is an isomorphism for `i < n` and a monomorphism
for `i = n`. -/
theorem subsingleton_cohomology_fixedPoints_mappingCylinder_pair_iff (φ : EquivariantMap G X Y)
    (P : Subgroup G) (M : ModuleCat.{max u w} R) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ⊆ φ ⁻¹' B) (n : ℕ) :
    (∀ i ≤ n, Subsingleton (cohomology PUnit.{1}
      ↥(fixedPoints P (MappingCylinder φ.toContinuousMap))
      (Subtype.val ⁻¹' (range (incl φ.toContinuousMap) ∪ pairCyl φ.toContinuousMap A B)) M i)) ↔
      (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i
        (fixedPointsMap P φ.toContinuousMap φ.map_smul').continuous (fun _ _ => rfl)
        (preimage_val_subset_fixedPointsMap P φ.toContinuousMap φ.map_smul' hAB))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel M n
        (fixedPointsMap P φ.toContinuousMap φ.map_smul').continuous (fun _ _ => rfl)
        (preimage_val_subset_fixedPointsMap P φ.toContinuousMap φ.map_smul' hAB)) := by
  have : ParacompactSpace (fixedPoints P (MappingCylinder φ.toContinuousMap)) :=
    (isClosed_fixedPoints_of_continuousConstSMul
      (M := P)).isClosedEmbedding_subtypeVal.paracompactSpace
  rw [preimage_union, ← range_fixedIncl φ P]
  refine subsingleton_cohomology_pair_iff_of_retraction.{u, w} M (A := Subtype.val ⁻¹' A)
    (B := Subtype.val ⁻¹' B) ((isClosed_pairCyl hA hB hAB).preimage continuous_subtype_val)
    (isClosedEmbedding_fixedIncl φ P) ?_ (fixedBase φ P) (fixedProj φ P)
    (fun _ hy => (mkBase_mem_pairCyl_iff hAB).2 hy) (fun _ hm => proj_mem_of_mem_pairCyl hAB hm)
    (fun y => Subtype.ext (proj_mkBase _)) (fixedSlide φ P)
    (fun t _ hz => slide_symm_mem_pairCyl t hz) (fixedPointsMap P φ.toContinuousMap φ.map_smul')
    (fun x => Subtype.ext (by simp [incl_apply, proj_mkCyl])) _ n
  ext x
  change incl φ.toContinuousMap x.1 ∈ pairCyl φ.toContinuousMap A B ↔ x.1 ∈ A
  rw [← mem_preimage, preimage_incl_pairCyl hAB]

/-- **The exact sequence of `(M_f/G, X/G ∪ C/G)`** for an equivariant map `f : (X, A) → (Y, B)`
of closed invariant pairs of paracompact Hausdorff `G`-spaces, `G` finite:
`Ȟⁱ(M_f/G, X/G ∪ C/G; M) = 0` for all `i ≤ n` if and only if
`(f/G)^* : Ȟⁱ(Y/G, B/G; M) → Ȟⁱ(X/G, A/G; M)` is an isomorphism for `i < n` and a monomorphism
for `i = n`. -/
theorem subsingleton_cohomology_orbits_mappingCylinder_pair_iff [Finite G]
    (φ : EquivariantMap G X Y) (M : ModuleCat.{max u w} R) (hA : IsClosed A) (hB : IsClosed B)
    (hAi : ∀ g : G, g • A ⊆ A) (hBi : ∀ g : G, g • B ⊆ B) (hAB : A ⊆ φ ⁻¹' B) (n : ℕ) :
    (∀ i ≤ n, Subsingleton (cohomology PUnit.{1}
      (orbitRel.Quotient G (MappingCylinder φ.toContinuousMap))
      (Quotient.mk _ '' (range (incl φ.toContinuousMap) ∪ pairCyl φ.toContinuousMap A B)) M i)) ↔
      (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i
        (GCovering.continuous_orbitMap φ.continuous φ.map_smul') (fun _ _ => rfl)
        (image_mk_subset_preimage_orbitMap φ φ.map_smul' hAB))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel M n
        (GCovering.continuous_orbitMap φ.continuous φ.map_smul') (fun _ _ => rfl)
        (image_mk_subset_preimage_orbitMap φ φ.map_smul' hAB)) := by
  have := t2Space_orbitRel_quotient_of_finite (G := G) (X := MappingCylinder φ.toContinuousMap)
  have := paracompactSpace_orbitRel_quotient_of_finite (G := G)
    (X := MappingCylinder φ.toContinuousMap)
  have hCi := smul_pairCyl_subset φ hAi hBi
  rw [image_union, ← range_orbitIncl φ]
  refine subsingleton_cohomology_pair_iff_of_retraction.{u, w} M (A := Quotient.mk _ '' A)
    (B := Quotient.mk _ '' B) (isClosed_image_mk_of_smul_subset (isClosed_pairCyl hA hB hAB) hCi)
    (isClosedEmbedding_orbitIncl φ) ?_ (orbitBase φ) (orbitProj φ) ?_ ?_
    (orbitProj_orbitBase φ) (orbitSlide φ) ?_
    ⟨GCovering.orbitMap G φ.toContinuousMap φ.map_smul',
      GCovering.continuous_orbitMap φ.continuous φ.map_smul'⟩
    (orbitProj_orbitIncl φ) _ n
  · ext x
    induction x using Quotient.inductionOn with
    | h x =>
      change Quotient.mk (orbitRel G (MappingCylinder φ.toContinuousMap))
          (incl φ.toContinuousMap x) ∈ Quotient.mk _ '' pairCyl φ.toContinuousMap A B ↔
        Quotient.mk (orbitRel G X) x ∈ Quotient.mk _ '' A
      rw [← mem_preimage (f := Quotient.mk _), preimage_image_mk_of_smul_subset hCi,
        ← mem_preimage (f := Quotient.mk _), preimage_image_mk_of_smul_subset hAi, ← mem_preimage,
        preimage_incl_pairCyl hAB]
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨mkBase φ.toContinuousMap y, (mkBase_mem_pairCyl_iff hAB).2 hy, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact ⟨proj φ.toContinuousMap m, proj_mem_of_mem_pairCyl hAB hm, rfl⟩
  · rintro t _ ⟨m, hm, rfl⟩
    exact ⟨_, slide_symm_mem_pairCyl t hm, rfl⟩

end Cylinder

section Pairs

variable {G : Type v} [Group G] [Finite G] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
  [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
  {A : Set X} {B : Set Y}

omit [Finite G] [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y] in
/-- The union of the bottom face and of the cylinder of an invariant pair is invariant. -/
theorem smul_range_incl_union_pairCyl_subset (φ : EquivariantMap G X Y)
    (hAi : ∀ g : G, g • A ⊆ A) (hBi : ∀ g : G, g • B ⊆ B) (g : G) :
    g • (range (incl φ.toContinuousMap) ∪ pairCyl φ.toContinuousMap A B) ⊆
      range (incl φ.toContinuousMap) ∪ pairCyl φ.toContinuousMap A B := by
  rw [smul_set_union]
  exact union_subset_union (smul_range_incl_subset φ g) (smul_pairCyl_subset φ hAi hBi g)

/-- **Exercise III.7, mod `p`** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise III.7, p. 167; Corollary III.7.14 for pairs): let `f : (X, A) → (Y, B)` be an
equivariant map of closed invariant pairs of paracompact Hausdorff spaces with an action of a
finite group `G`, and let `p` be a prime. If `(f^P)^* : Ȟⁱ(Y^P, B^P; M) → Ȟⁱ(X^P, A^P; M)` is an
isomorphism for `i < n` and a monomorphism for `i = n` for all `p`-subgroups `P` of `G`, then so
is `(f/G)^* : Ȟⁱ(Y/G, B/G; M) → Ȟⁱ(X/G, A/G; M)`, for every `ℤ_p`-module `M`. -/
theorem orbitMap_cohomology_pair_of_pSubgroups (p : ℕ) [Fact p.Prime]
    (M : ModuleCat.{u} (ZMod p)) (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hA : IsClosed A) (hB : IsClosed B) (hAi : ∀ g : G, g • A ⊆ A) (hBi : ∀ g : G, g • B ⊆ B)
    (hAB : A ⊆ f ⁻¹' B) (n : ℕ)
    (h : ∀ P : Subgroup G, IsPGroup p P →
      (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i
        (fixedPointsMap P f hf).continuous (fun _ _ => rfl)
        (preimage_val_subset_fixedPointsMap P f hf hAB))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel M n (fixedPointsMap P f hf).continuous
        (fun _ _ => rfl) (preimage_val_subset_fixedPointsMap P f hf hAB))) :
    (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i
      (GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
      (image_mk_subset_preimage_orbitMap f hf hAB))) ∧
    Mono (cohomologyMap (G := PUnit.{1}) .rel M n
      (GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
      (image_mk_subset_preimage_orbitMap f hf hAB)) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : EquivariantMap G X Y, φ.toContinuousMap = f := ⟨⟨f, hf⟩, rfl⟩
  have hfix := fun P hP =>
    (subsingleton_cohomology_fixedPoints_mappingCylinder_pair_iff φ P M hA hB hAB n).2 (h P hP)
  exact (subsingleton_cohomology_orbits_mappingCylinder_pair_iff φ M hA hB hAi hBi hAB n).1
    (subsingleton_quotient_cohomology_of_pSubgroups (G := G)
      (X := MappingCylinder φ.toContinuousMap)
      (isClosed_range_incl.union (isClosed_pairCyl hA hB hAB))
      (smul_range_incl_union_pairCyl_subset φ hAi hBi) p M hfix)

/-- **Exercise III.7, integral clause** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise III.7, p. 167): if the hypothesis of the mod `p` clause
(`TopComb.Cech.orbitMap_cohomology_pair_of_pSubgroups`) holds for every prime `p` and
`f^* : Ȟⁱ(Y, B; ℤ) → Ȟⁱ(X, A; ℤ)` is an isomorphism for `i < n` and a monomorphism for `i = n`,
then so is `(f/G)^* : Ȟⁱ(Y/G, B/G; ℤ) → Ȟⁱ(X/G, A/G; ℤ)`. -/
theorem orbitMap_cohomology_pair_int_of_pSubgroups (f : C(X, Y))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (hA : IsClosed A) (hB : IsClosed B)
    (hAi : ∀ g : G, g • A ⊆ A) (hBi : ∀ g : G, g • B ⊆ B) (hAB : A ⊆ f ⁻¹' B) (n : ℕ)
    (h : ∀ p : ℕ, p.Prime → ∀ P : Subgroup G, IsPGroup p P →
      (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) i
        (fixedPointsMap P f hf).continuous (fun _ _ => rfl)
        (preimage_val_subset_fixedPointsMap P f hf hAB))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n
        (fixedPointsMap P f hf).continuous (fun _ _ => rfl)
        (preimage_val_subset_fixedPointsMap P f hf hAB)))
    (hZ : (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} i f.continuous
        (fun _ _ => rfl) hAB)) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} n f.continuous (fun _ _ => rfl)
        hAB)) :
    (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} i
      (GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
      (image_mk_subset_preimage_orbitMap f hf hAB))) ∧
    Mono (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} n
      (GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
      (image_mk_subset_preimage_orbitMap f hf hAB)) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : EquivariantMap G X Y, φ.toContinuousMap = f := ⟨⟨f, hf⟩, rfl⟩
  have hfix := fun p (hp : p.Prime) P hP =>
    (subsingleton_cohomology_fixedPoints_mappingCylinder_pair_iff φ P
      (Smith.fieldCoeff.{0, u} (ZMod p)) hA hB hAB n).2 (h p hp P hP)
  have hint :=
    (subsingleton_cohomology_mappingCylinder_pair_iff intCoeff.{u} φ.toContinuousMap hA hB hAB
      n).2 hZ
  exact (subsingleton_cohomology_orbits_mappingCylinder_pair_iff φ intCoeff.{u} hA hB hAi hBi
    hAB n).1
    (subsingleton_quotient_cohomology_int_of_pSubgroups (G := G)
      (X := MappingCylinder φ.toContinuousMap)
      (isClosed_range_incl.union (isClosed_pairCyl hA hB hAB))
      (smul_range_incl_union_pairCyl_subset φ hAi hBi) hfix hint)

end Pairs

end Cech

end TopComb
