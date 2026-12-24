module

public import TopComb.Cech.ClosedUnionSequence
public import TopComb.Cech.OrbitCylinderCohomology
public import TopComb.Cech.MappingCylinderSequence
public import TopComb.EulerCharacteristic.Additivity

@[expose] public section

/-!
# Maps with acyclic fibres in Čech cohomology

The Vietoris–Begle mapping theorem for compact Hausdorff spaces, in a relative form: let
`p : X → Y` be a map of compact Hausdorff spaces and `B ⊆ Y` a closed set such that every fibre
`p⁻¹(y)`, `y ∉ B`, has the Čech cohomology of a point. Then `Ȟⁿ(Y, B; C) ≅ Ȟⁿ(X, p⁻¹B; C)` for all
`n` (`Cech.cohomologyEquivOfAcyclicFibres`).

The proof has two steps.

* **A local criterion for vanishing** (`Cech.subsingleton_cohomology_of_fibres`): let `π : Z → Y` be
  a map of compact Hausdorff spaces and `A ⊆ Z` closed. If `Ȟⁱ(π⁻¹(y), A ∩ π⁻¹(y)) = 0` for all `y`
  and `i`, then `Ȟⁿ(Z, A) = 0` for all `n`. By tautness a class vanishes over a neighbourhood of
  every point of `Y`; finitely many of them cover `Y`, and the Mayer–Vietoris sequence together with
  the case `n - 1` shows that a class which vanishes over two closed sets vanishes over their union.
* The criterion is applied to the projection of the mapping cylinder `M_p → Y` and
  `A = X ∪ π⁻¹(B)`, whose fibre over `y ∉ B` is the cone on `p⁻¹(y)` relative to its base.
-/

noncomputable section

open Set Topology CategoryTheory TauCeti TauCeti.MappingCylinder TopComb.MappingCylinder
  unitInterval

universe u v

namespace TopComb.Cech

variable {R : Type v} [CommRing R] (C : ModuleCat.{max u v} R)

section Local

/-- **The pullback of a class of `(Z, A)`** along a map `g : Z' → Z`, a class of
`(Z', g⁻¹(A))`. -/
def pullClass {Z Z' : Type u} [TopologicalSpace Z] [TopologicalSpace Z'] (n : ℕ) {g : Z' → Z}
    (hg : Continuous g) (A : Set Z) :
    cohomology PUnit.{1} Z A C n →ₗ[R] cohomology PUnit.{1} Z' (g ⁻¹' A) C n :=
  (cohomologyMap .rel C n hg (fun _ _ => rfl) subset_rfl).hom

theorem pullClass_pullClass {Z Z' Z'' : Type u} [TopologicalSpace Z] [TopologicalSpace Z']
    [TopologicalSpace Z''] (n : ℕ) {g : Z' → Z} (hg : Continuous g) {k : Z'' → Z'}
    (hk : Continuous k) (A : Set Z) (x : cohomology PUnit.{1} Z A C n) :
    pullClass C n hk (g ⁻¹' A) (pullClass C n hg A x) = pullClass C n (hg.comp hk) A x :=
  cohomologyMap_apply_comp hk hg (hg.comp hk) (fun _ => rfl) subset_rfl subset_rfl subset_rfl x

/-- The cohomology groups of a space relative to equal subsets. -/
def cohomologyEquivOfEq {Z : Type u} [TopologicalSpace Z] (n : ℕ) {A B : Set Z} (h : A = B) :
    cohomology PUnit.{1} Z A C n ≃ₗ[R] cohomology PUnit.{1} Z B C n := by
  subst h
  exact LinearEquiv.refl R _

variable {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]

/-- **Vanishing near a closed set**: if `Ȟⁿ(F, A ∩ F) = 0` for a closed set `F`, then every class of
`(Z, A)` vanishes on a closed neighbourhood of `F`. -/
theorem exists_nhds_pullClass_eq_zero {A F : Set Z} (hA : IsClosed A) (hF : IsClosed F) (n : ℕ)
    (h : Subsingleton (cohomology PUnit.{1} ↥F (Subtype.val ⁻¹' A) C n))
    (x : cohomology PUnit.{1} Z A C n) :
    ∃ N ∈ 𝓝ˢ F, ∀ (Z' : Type u) [TopologicalSpace Z'] (g : Z' → Z) (hg : Continuous g),
      (∀ z, g z ∈ N) → pullClass C n hg A x = 0 := by
  have hAF : IsClosed (A ∪ F) := hA.union hF
  have : CompactSpace ↥F := isCompact_iff_compactSpace.1 hF.isCompact
  have : CompactSpace ↥(A ∪ F) := isCompact_iff_compactSpace.1 hAF.isCompact
  have hsub : Subsingleton
      (cohomologyIn PUnit.{1} Z (subset_union_left : A ⊆ A ∪ F) C n) := by
    have e₁ := (cohomologyInIsoOfClosedPair (subset_union_left : A ⊆ A ∪ F) C n hAF).toLinearEquiv
    have e₂ := relHomeomorphEquiv C n (g := (inclusion subset_union_right : ↥F → ↥(A ∪ F)))
      (continuous_inclusion _) (A := Subtype.val ⁻¹' A) (hA.preimage continuous_subtype_val)
      (eq_univ_of_forall fun z => z.2.elim (fun h => Or.inr h) fun h => Or.inl ⟨⟨z, h⟩, rfl⟩)
      (inclusion_injective _).injOn
    have : Subsingleton (cohomology PUnit.{1} ↥F ((inclusion subset_union_right : ↥F → ↥(A ∪ F)) ⁻¹'
      (Subtype.val ⁻¹' A)) C n) := h
    exact (e₁.trans e₂).toEquiv.subsingleton
  obtain ⟨x', rfl⟩ := (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel
    (subset_union_left : A ⊆ A ∪ F) C n x).1 (Subsingleton.elim _ _)
  obtain ⟨N, hN, y, rfl⟩ := (tautSystem_union A F).exists_restrictMap_eq C n x'
  refine ⟨N, hN.2, fun Z' _ g hg hgN => ?_⟩
  have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) (rfl : (univ : Set Z') = univ)
    .rel C n
  have hAN : A ⊆ A ∪ N := subset_union_left
  have e₁ : (cohomologyMapOfSubset PUnit.{1} .rel (subset_union_left : A ⊆ A ∪ F) C n).hom
      ((restrictMap C n ((tautSystem_union A F).le (subset_of_mem_nhdsSet hN.2))).hom y) =
        (cohomologyMap (G := PUnit.{1}) .rel C n continuous_id (fun _ _ => rfl)
          (show A ⊆ id ⁻¹' (A ∪ N) from hAN)).hom y := by
    rw [cohomologyMap_id_eq_restrict C n hAN]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (restrictMap_comp C n
      (subset_union_left : A ⊆ A ∪ F) ((tautSystem_union A F).le (subset_of_mem_nhdsSet hN.2))
        hAN)) y
  have hgAN : g ⁻¹' A ⊆ g ⁻¹' (A ∪ N) := fun z hz => Or.inl hz
  rw [e₁]
  refine (cohomologyMap_apply_comp hg continuous_id hg (fun _ => rfl) hAN subset_rfl hgAN
    y).trans ?_
  have huniv : (univ : Set Z') ⊆ g ⁻¹' (A ∪ N) := fun z _ => Or.inr (hgN z)
  rw [← cohomologyMap_apply_comp continuous_id hg hg (fun _ => rfl) huniv
    (subset_univ (g ⁻¹' A)) hgAN y,
    Subsingleton.elim ((cohomologyMap .rel C n hg _ huniv).hom y) 0, map_zero]

/-- **A class which vanishes on two closed pieces vanishes**, if the cohomology of the intersection
vanishes in the degree below. -/
theorem eq_zero_of_pullClass_eq_zero {A C₁ C₂ : Set Z} (hA : IsClosed A) (h₁ : IsClosed C₁)
    (h₂ : IsClosed C₂) (hcov : C₁ ∪ C₂ = univ) (n : ℕ)
    (h : ∀ m, m + 1 = n → Subsingleton (cohomology PUnit.{1} ↥(C₁ ∩ C₂) (Subtype.val ⁻¹' A) C m))
    (x : cohomology PUnit.{1} Z A C n)
    (hx₁ : pullClass C n (continuous_subtype_val : Continuous (Subtype.val : ↥C₁ → Z)) A x = 0)
    (hx₂ : pullClass C n (continuous_subtype_val : Continuous (Subtype.val : ↥C₂ → Z)) A x = 0) :
    x = 0 := by
  have hx : mvToProd A C₁ C₂ C n x = 0 := Prod.ext hx₁ hx₂
  cases n with
  | zero => exact injective_mvToProd_zero hA h₁ h₂ hcov C (hx.trans (map_zero _).symm)
  | succ m =>
    obtain ⟨z, rfl⟩ := (exact_mvConnecting_mvToProd hA h₁ h₂ hcov C m x).1 hx
    have := h m rfl
    rw [Subsingleton.elim z 0, map_zero]

end Local

section Fibres

variable {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

/-- **The local criterion for vanishing**, with the hypothesis on all models of the fibres. -/
theorem subsingleton_cohomology_of_fibre_models (n : ℕ) : ∀ (Z : Type u) [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] (π : Z → Y) (_ : Continuous π) (A : Set Z) (_ : IsClosed A)
    (_ : ∀ (y : Y) (F : Type u) [TopologicalSpace F] [CompactSpace F] [T2Space F] (g : F → Z),
      Continuous g → Function.Injective g → range g = π ⁻¹' {y} →
        ∀ i, Subsingleton (cohomology PUnit.{1} F (g ⁻¹' A) C i)),
    Subsingleton (cohomology PUnit.{1} Z A C n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Z _ _ _ π hπ A hA h
  -- a class vanishing over closed neighbourhoods of all points of `Y` vanishes
  suffices key : ∀ x : cohomology PUnit.{1} Z A C n, x = 0 from
    ⟨fun x x' => (key x).trans (key x').symm⟩
  intro x
  let P : Set Y → Prop := fun S => ∃ T : Set Y, IsClosed T ∧ S ⊆ T ∧
    pullClass C n (continuous_subtype_val : Continuous (Subtype.val : ↥(π ⁻¹' T) → Z)) A x = 0
  have hP : P univ := by
    refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
    · refine ⟨∅, isClosed_empty, subset_rfl, ?_⟩
      have : IsEmpty ↥(π ⁻¹' (∅ : Set Y)) := ⟨fun z => z.2⟩
      have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1})
        ((Subtype.val : ↥(π ⁻¹' (∅ : Set Y)) → Z) ⁻¹' A) .rel C n
      exact Subsingleton.elim _ _
    · rintro S S' hSS' ⟨T, hT, hS'T, hx⟩
      exact ⟨T, hT, hSS'.trans hS'T, hx⟩
    · rintro S S' ⟨T, hT, hST, hx⟩ ⟨T', hT', hST', hx'⟩
      refine ⟨T ∪ T', hT.union hT', union_subset_union hST hST', ?_⟩
      have hW : IsClosed (π ⁻¹' (T ∪ T')) := (hT.union hT').preimage hπ
      have : CompactSpace ↥(π ⁻¹' (T ∪ T')) := isCompact_iff_compactSpace.1 hW.isCompact
      have hπ' : Continuous fun z : ↥(π ⁻¹' (T ∪ T')) => π z := hπ.comp continuous_subtype_val
      have hC₁ : IsClosed ((fun z : ↥(π ⁻¹' (T ∪ T')) => π z) ⁻¹' T) := hT.preimage hπ'
      have hC₂ : IsClosed ((fun z : ↥(π ⁻¹' (T ∪ T')) => π z) ⁻¹' T') := hT'.preimage hπ'
      refine eq_zero_of_pullClass_eq_zero C (hA.preimage continuous_subtype_val) hC₁ hC₂
        (eq_univ_of_forall fun z => z.2) n (fun m hm => ?_) _ ?_ ?_
      · have hI := hC₁.inter hC₂
        have : CompactSpace ↥((fun z : ↥(π ⁻¹' (T ∪ T')) => π z) ⁻¹' T ∩
          (fun z : ↥(π ⁻¹' (T ∪ T')) => π z) ⁻¹' T') := isCompact_iff_compactSpace.1 hI.isCompact
        refine ih m (by omega) _ (fun z => π z.1.1) (hπ'.comp continuous_subtype_val) _
          ((hA.preimage continuous_subtype_val).preimage continuous_subtype_val)
          fun y F _ _ _ g hg hinj hr i => ?_
        by_cases hy : y ∈ T ∩ T'
        · refine h y F (fun z => (g z).1.1)
            (continuous_subtype_val.comp (continuous_subtype_val.comp hg))
            (Subtype.val_injective.comp (Subtype.val_injective.comp hinj)) ?_ i
          ext z
          constructor
          · rintro ⟨f, rfl⟩
            exact hr.le ⟨f, rfl⟩
          · intro hz
            have hz' : π z = y := hz
            have h₁ : π z ∈ T := hz'.symm ▸ hy.1
            have h₂ : π z ∈ T' := hz'.symm ▸ hy.2
            obtain ⟨f, hf⟩ := hr.ge (show (⟨⟨z, Or.inl h₁⟩, h₁, h₂⟩ :
              ↥((fun z : ↥(π ⁻¹' (T ∪ T')) => π z) ⁻¹' T ∩
                (fun z : ↥(π ⁻¹' (T ∪ T')) => π z) ⁻¹' T')) ∈ _ from hz')
            exact ⟨f, congrArg (fun w => w.1.1) hf⟩
        · have : IsEmpty F := ⟨fun f => hy (by
            have hf : π (g f).1.1 = y := hr.le ⟨f, rfl⟩
            exact hf ▸ (g f).2)⟩
          exact subsingleton_cohomology_of_isEmpty _ .rel C i
      · rw [pullClass_pullClass]
        have e := pullClass_pullClass C n (continuous_subtype_val :
          Continuous (Subtype.val : ↥(π ⁻¹' T) → Z)) (k := fun z : ↥((fun z : ↥(π ⁻¹' (T ∪ T')) =>
            π z) ⁻¹' T) => (⟨z.1.1, z.2⟩ : ↥(π ⁻¹' T))) (by fun_prop) A x
        rw [hx, map_zero] at e
        exact e.symm
      · rw [pullClass_pullClass]
        have e := pullClass_pullClass C n (continuous_subtype_val :
          Continuous (Subtype.val : ↥(π ⁻¹' T') → Z)) (k := fun z : ↥((fun z : ↥(π ⁻¹' (T ∪ T')) =>
            π z) ⁻¹' T') => (⟨z.1.1, z.2⟩ : ↥(π ⁻¹' T'))) (by fun_prop) A x
        rw [hx', map_zero] at e
        exact e.symm
    · intro y _
      have hF : IsClosed (π ⁻¹' {y}) := isClosed_singleton.preimage hπ
      have : CompactSpace ↥(π ⁻¹' {y}) := isCompact_iff_compactSpace.1 hF.isCompact
      obtain ⟨N, hN, hxN⟩ := exists_nhds_pullClass_eq_zero C hA hF n
        (h y _ Subtype.val continuous_subtype_val Subtype.val_injective Subtype.range_coe n) x
      -- a closed neighbourhood of `y` whose preimage lies in `N`
      have hmem : (π '' (interior N)ᶜ)ᶜ ∈ 𝓝 y := by
        refine (isOpen_interior.isClosed_compl.isCompact.image hπ).isClosed.isOpen_compl.mem_nhds
          ?_
        rintro ⟨z, hz, hzy⟩
        exact hz (subset_interior_iff_mem_nhdsSet.2 hN hzy)
      obtain ⟨T, hTy, hTc, hT⟩ := exists_mem_nhds_isClosed_subset hmem
      refine ⟨T, mem_nhdsWithin_of_mem_nhds hTy, T, hTc, subset_rfl, hxN _ _ _ fun z => ?_⟩
      by_contra hz
      exact hT z.2 ⟨z, fun hz' => hz (interior_subset hz'), rfl⟩
  obtain ⟨T, -, hT, hx⟩ := hP
  have e := pullClass_pullClass C n (continuous_subtype_val :
    Continuous (Subtype.val : ↥(π ⁻¹' T) → Z)) (k := fun z : Z => ⟨z, hT trivial⟩)
      (by fun_prop) A x
  rw [hx, map_zero] at e
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_eq_id (k := .rel) (M := C)
    (n := n) continuous_id (fun _ _ => rfl) rfl (subset_rfl : A ⊆ id ⁻¹' A))) x).symm.trans e.symm

/-- **The local criterion for vanishing**: let `π : Z → Y` be a map of compact Hausdorff spaces and
`A ⊆ Z` a closed set with `Ȟⁱ(π⁻¹(y), A ∩ π⁻¹(y)) = 0` for all `y` and `i`. Then `Ȟⁿ(Z, A) = 0` for
all `n`. -/
theorem subsingleton_cohomology_of_fibres {Z : Type u} [TopologicalSpace Z] [CompactSpace Z]
    [T2Space Z] {π : Z → Y} (hπ : Continuous π) {A : Set Z} (hA : IsClosed A)
    (h : ∀ y i, Subsingleton (cohomology PUnit.{1} ↥(π ⁻¹' {y}) (Subtype.val ⁻¹' A) C i)) (n : ℕ) :
    Subsingleton (cohomology PUnit.{1} Z A C n) := by
  refine subsingleton_cohomology_of_fibre_models C n Z π hπ A hA fun y F _ _ _ g hg hinj hr i => ?_
  have hgy : ∀ f, g f ∈ π ⁻¹' {y} := fun f => hr.le ⟨f, rfl⟩
  let e₀ : F ≃ ↥(π ⁻¹' {y}) := Equiv.ofBijective (fun f => ⟨g f, hgy f⟩)
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun z => by
      obtain ⟨f, hf⟩ := hr.ge z.2
      exact ⟨f, Subtype.ext hf⟩⟩
  let e : F ≃ₜ ↥(π ⁻¹' {y}) := Continuous.homeoOfEquivCompactToT2 (f := e₀) (hg.subtype_mk hgy)
  have := h y i
  exact (cohomologyIsoOfHomeomorph .rel C i e (A := g ⁻¹' A) (B := Subtype.val ⁻¹' A)
    rfl).toLinearEquiv.symm.toEquiv.subsingleton

end Fibres

section MappingCylinder

variable {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
  [CompactSpace Y] [T2Space Y]

/-- **Spaces with the Čech cohomology of a point**, for coefficients `C`: the map to a point induces
isomorphisms in all degrees. -/
def IsAcyclicFor (F : Type u) [TopologicalSpace F] : Prop :=
  ∀ i, IsIso (cohomologyMap (G := PUnit.{1}) .rel C i
    (ContinuousMap.const F PUnit.unit.{u + 1}).continuous (fun _ _ => rfl)
      (empty_subset (⇑(ContinuousMap.const F PUnit.unit.{u + 1}) ⁻¹' ∅)))

/-- The cone on a fibre `p⁻¹(y)` in the mapping cylinder, relative to its base, has no cohomology if
the fibre has the cohomology of a point. -/
theorem subsingleton_cohomology_cylinder_fibre (p : C(X, Y)) (y : Y)
    (h : IsAcyclicFor C ↥(p ⁻¹' {y})) (i : ℕ) :
    Subsingleton (cohomology PUnit.{1} ↥(proj p ⁻¹' {y})
      (Subtype.val ⁻¹' range (incl p)) C i) := by
  have : CompactSpace (MappingCylinder p) := MappingCylinder.compactSpace p
  have hS : IsClosed (proj p ⁻¹' {y}) := isClosed_singleton.preimage (proj p).continuous
  have hF : IsClosed (p ⁻¹' {y}) := isClosed_singleton.preimage p.continuous
  have : CompactSpace ↥(proj p ⁻¹' {y}) := isCompact_iff_compactSpace.1 hS.isCompact
  have : CompactSpace ↥(p ⁻¹' {y}) := isCompact_iff_compactSpace.1 hF.isCompact
  have hin : ∀ x : ↥(p ⁻¹' {y}), incl p x.1 ∈ proj p ⁻¹' {y} := fun x => by
    rw [mem_preimage, incl_apply, proj_mkCyl]; exact x.2
  let e : ↥(p ⁻¹' {y}) → ↥(proj p ⁻¹' {y}) := fun x => ⟨incl p x.1, hin x⟩
  have hec : Continuous e := ((incl p).continuous.comp continuous_subtype_val).subtype_mk hin
  have he : IsClosedEmbedding e := hec.isClosedEmbedding fun a b hab =>
    Subtype.ext (isClosedEmbedding_incl.injective (congrArg Subtype.val hab))
  have hby : mkBase p y ∈ proj p ⁻¹' {y} := by rw [mem_preimage, proj_mkBase]; rfl
  let j : C(PUnit.{u + 1}, ↥(proj p ⁻¹' {y})) := ContinuousMap.const _ ⟨mkBase p y, hby⟩
  let r : C(↥(proj p ⁻¹' {y}), PUnit.{u + 1}) := ContinuousMap.const _ PUnit.unit
  have hproj : ∀ (t : I) (m : MappingCylinder p), proj p (slide p (t, m)) = proj p m := by
    intro t m
    rw [slide_apply]
    induction m using ind with
    | cyl q => rw [slideMap_mkCyl, proj_mkCyl, proj_mkCyl]
    | base z => rw [slideMap_mkBase]
  have hsl : ∀ q : I × ↥(proj p ⁻¹' {y}), slide p (q.1, q.2.1) ∈ proj p ⁻¹' {y} := fun q => by
    rw [mem_preimage, hproj]; exact q.2.2
  let H : (ContinuousMap.id ↥(proj p ⁻¹' {y})).Homotopy (j.comp r) :=
    { toFun := fun q => ⟨slide p (q.1, q.2.1), hsl q⟩
      continuous_toFun := ((slide p).continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk hsl
      map_zero_left := fun m => Subtype.ext ((slide p).map_zero_left m.1)
      map_one_left := fun m => Subtype.ext <| ((slide p).map_one_left m.1).trans
        (congrArg (mkBase p) m.2) }
  have key := (subsingleton_cohomology_iff_of_retraction.{u, v} C he j r (fun _ => rfl) H.symm
    (ContinuousMap.const _ PUnit.unit) (fun _ => rfl) i).2
    ⟨fun i _ => h i, have := h i; inferInstance⟩ i le_rfl
  have hr : range e = Subtype.val ⁻¹' range (incl p) := by
    ext m
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
    · rintro ⟨x, hx⟩
      have hxy : p x = y := by
        have h₁ : proj p (incl p x) = y := by rw [hx]; exact m.2
        rwa [incl_apply, proj_mkCyl] at h₁
      exact ⟨⟨x, hxy⟩, Subtype.ext hx⟩
  rwa [hr] at key

/-- **The relative Vietoris–Begle mapping theorem**: let `p : X → Y` be a map of compact Hausdorff
spaces and `B ⊆ Y` closed. If every fibre over `Y ∖ B` has the Čech cohomology of a point, then
`Ȟⁿ(Y, B; C) ≅ Ȟⁿ(X, p⁻¹(B); C)`. -/
def cohomologyEquivOfAcyclicFibres (p : C(X, Y)) {B : Set Y} (hB : IsClosed B)
    (h : ∀ y ∉ B, IsAcyclicFor C ↥(p ⁻¹' {y})) (n : ℕ) :
    cohomology PUnit.{1} Y B C n ≃ₗ[R] cohomology PUnit.{1} X (p ⁻¹' B) C n :=
  have hcM : CompactSpace (MappingCylinder p) := MappingCylinder.compactSpace p
  let B' : Set (MappingCylinder p) := proj p ⁻¹' B
  have hB' : IsClosed B' := hB.preimage (proj p).continuous
  let A : Set (MappingCylinder p) := B' ∪ range (incl p)
  have hA : IsClosed A := hB'.union isClosed_range_incl
  have hvan : ∀ i, Subsingleton (cohomology PUnit.{1} (MappingCylinder p) A C i) :=
    subsingleton_cohomology_of_fibres C (proj p).continuous hA fun y i => by
      by_cases hy : y ∈ B
      · refine subsingleton_cohomology_of_eq_univ (eq_univ_of_forall fun m => Or.inl ?_) .rel C i
        have hm : proj p m.1 = y := m.2
        rw [mem_preimage, hm]; exact hy
      · have e : (Subtype.val ⁻¹' A : Set ↥(proj p ⁻¹' {y})) = Subtype.val ⁻¹' range (incl p) :=
          Subset.antisymm (fun m hm => hm.resolve_left fun hm' => hy (by
            have hm₁ : proj p m.1 = y := m.2
            rw [← hm₁]; exact hm')) fun m hm => Or.inr hm
        rw [e]
        exact subsingleton_cohomology_cylinder_fibre C p y (h y hy) i
  have hcA : CompactSpace ↥A := isCompact_iff_compactSpace.1 hA.isCompact
  let g : X → ↥A := fun x => ⟨incl p x, Or.inr ⟨x, rfl⟩⟩
  have hg : Continuous g := (incl p).continuous.subtype_mk _
  have hbij : Function.Bijective
      (cohomologyToIn PUnit.{1} .rel (subset_union_left : B' ⊆ A) C n).hom := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
    · obtain ⟨z, rfl⟩ := (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel
        (subset_union_left : B' ⊆ A) C n x).1 hx
      have := hvan n
      rw [Subsingleton.elim z 0, map_zero]
    · have := hvan (n + 1)
      exact (exact_cohomologyToIn_connecting PUnit.{1} .rel (subset_union_left : B' ⊆ A) C n x).1
        (Subsingleton.elim _ _)
  have hgB : g ⁻¹' (Subtype.val ⁻¹' B') = p ⁻¹' B := by
    ext x
    change proj p (incl p x) ∈ B ↔ p x ∈ B
    rw [incl_apply, proj_mkCyl]
  ((cohomologyIsoMappingCylinder C n p (B := B') (K := B)
      (fun y hy => by rw [mem_preimage, mem_preimage, proj_mkBase]; exact hy) subset_rfl
      (fun t m hm => by
        change proj p (slide p (t, m)) ∈ B
        rw [slide_apply]
        change proj p m ∈ B at hm
        induction m using ind with
        | cyl q => rwa [slideMap_mkCyl, proj_mkCyl, ← proj_mkCyl (f := p) q]
        | base z => rwa [slideMap_mkBase])).toLinearEquiv.symm.trans
    (LinearEquiv.ofBijective _ hbij)).trans <|
  ((cohomologyInIsoOfClosedPair (subset_union_left : B' ⊆ A) C n hA).toLinearEquiv.trans
    (relHomeomorphEquiv C n (g := g) hg (A := Subtype.val ⁻¹' B')
      (hB'.preimage continuous_subtype_val)
      (eq_univ_of_forall fun a => a.2.elim (fun h => Or.inr h) fun ⟨x, hx⟩ =>
        Or.inl ⟨x, Subtype.ext hx⟩)
      (fun a _ b _ hab => isClosedEmbedding_incl.injective (congrArg Subtype.val hab)))).trans
  (cohomologyEquivOfEq C n hgB)

end MappingCylinder

end TopComb.Cech
