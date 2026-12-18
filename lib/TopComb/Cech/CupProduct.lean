module

public import TopComb.Smith.CupNaturality
public import TopComb.Cech.Sequence
public import TopComb.Cech.Bockstein

@[expose] public section

/-!
# Cup products in Čech cohomology

Bredon, *Introduction to Compact Transformation Groups*, uses the cup product in Čech cohomology
in Section III.10 (p. 162 and Lemma III.10.8, p. 163). For a `G`-space `X`, subsets
`A, B, C ⊆ X` with `C ⊆ A ∪ B` and an `R`-bilinear pairing `μ : M₁ × M₂ → M₃`, the products
`Hᵖ(K(𝒰), K(𝒰|A); M₁) × H^q(K(𝒰), K(𝒰|B); M₂) → Hⁿ(K(𝒰), K(𝒰|C); M₃)`, `p + q = n`, of the
nerves (`Smith.cupHom`, Alexander–Whitney) commute with refinement projections
(`Smith.cupHom_naturality`), so they induce the cup product
`Ȟᵖ(X, A; M₁) × Ȟ^q(X, B; M₂) → Ȟⁿ(X, C; M₃)` (`Cech.cup`). On classes from the nerve of one
covering it is the product of the nerve (`Cech.cup_toCohomology_self`).

* bilinear by construction; associative for pairings satisfying an associativity law
  (`Cech.cup_assoc`);
* the unit `1 ∈ Ȟ⁰(X; R)` (`Cech.one`, `Cech.one_cup`, `Cech.cup_one`), with the module
  pairing `Smith.smulPairing R M : R × M → M`, so that `Ȟ*(X; R)` acts on `Ȟ*(X, A; M)` for every
  `R`-module `M`; for `R = ℤ` (`Cech.intCoeff`) on `Ȟ*(X, A; M)` for every abelian group `M`;
* naturality for equivariant maps (`Cech.cohomologyMap_cup`), for the maps `j^*` of inclusions
  of subsets (`Cech.cohomologyMapOfSubset_cup`), and for coefficient homomorphisms compatible
  with the pairings (`Cech.coefficientMap_cup`);
* powers `αᵏ ∈ Ȟ^{ik}(X; R)` (`Cech.cupPow`) and their vanishing on finitistic spaces
  (`Cech.cupPow_cup_eq_zero`), which is Lemma III.10.8.

Every class of `Ȟⁿ(X, A; M)` comes from the nerve of a covering
(`Cech.exists_rep_toCohomology`), for any coefficients.
-/

noncomputable section

open Set CategoryTheory Limits

namespace TopComb.Cech

universe u v

open GCovering

section Representatives

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {k : NerveKind} {A : Set X} {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R} {n : ℕ}

/-- A class of a nerve and its pullback to a refinement have the same image in Čech
cohomology. -/
theorem toCohomology_projection_apply {𝒱 𝒰 : GCovering G X} {π : 𝒱.Vertex → 𝒰.Vertex}
    (h : 𝒱.Refines 𝒰) (hπ : IsProjection 𝒱 𝒰 π)
    (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve k A) R M n) :
    (toCohomology k A M n 𝒱).hom ((hπ.cohomologyMap k A M n).hom x) =
      (toCohomology k A M n 𝒰).hom x := by
  have e := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (IsProjection.cohomologyMap_comp_toCohomology h hπ)) x
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using e

/-- The cohomology maps of composite refinement projections, on elements. -/
theorem GCovering.IsProjection.cohomologyMap_apply_apply {𝒲 𝒱 𝒰 : GCovering G X}
    {π : 𝒱.Vertex → 𝒰.Vertex} {τ : 𝒲.Vertex → 𝒱.Vertex} (hπ : IsProjection 𝒱 𝒰 π)
    (hτ : IsProjection 𝒲 𝒱 τ) (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve k A) R M n) :
    (hτ.cohomologyMap k A M n).hom ((hπ.cohomologyMap k A M n).hom x) =
      ((hπ.comp hτ).cohomologyMap k A M n).hom x := by
  rw [IsProjection.cohomologyMap_comp k A M n hπ hτ, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- A class of the nerve of `𝒰` also comes from the nerve of every refinement of `𝒰`. -/
theorem exists_toCohomology_eq_of_refines {𝒰 𝒲 : GCovering G X} (h : 𝒲.Refines 𝒰)
    (a : Smith.relCohomology 𝒰.nerve (𝒰.subnerve k A) R M n) :
    ∃ b, (toCohomology k A M n 𝒲).hom b = (toCohomology k A M n 𝒰).hom a :=
  ⟨_, toCohomology_projection_apply h h.isProjection_projection a⟩

/-- **Every class of `Ȟⁿ(X, A; M)` comes from the nerve of a covering**, for any ring `R` and
module `M`: the images of the nerves are directed and generate the colimit. -/
theorem exists_rep_toCohomology (x : cohomology G X A M n k) :
    ∃ (𝒰 : GCovering G X) (y : Smith.relCohomology 𝒰.nerve (𝒰.subnerve k A) R M n),
      (toCohomology k A M n 𝒰).hom y = x := by
  let S : GCovering G X → Submodule R (cohomology G X A M n k) :=
    fun 𝒰 => LinearMap.range (toCohomology k A M n 𝒰).hom
  have hdir : Directed (· ≤ ·) S := fun 𝒰 𝒱 =>
    ⟨𝒰.inf 𝒱, fun _ ⟨y, hy⟩ => hy ▸ (exists_toCohomology_eq_of_refines (inf_refines_left 𝒰 𝒱) y),
      fun _ ⟨y, hy⟩ => hy ▸ (exists_toCohomology_eq_of_refines (inf_refines_right 𝒰 𝒱) y)⟩
  have key : ModuleCat.ofHom (iSup S).mkQ = 0 := by
    refine cohomology_hom_ext fun 𝒰 => ?_
    rw [Limits.comp_zero]
    ext y
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_iSup_of_mem 𝒰 ⟨y, rfl⟩
  have hx : (iSup S).mkQ x = 0 := by
    have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) x
    simpa only [ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.zero_apply] using e
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_iSup_of_directed S hdir] at hx
  obtain ⟨𝒰, y, hy⟩ := hx
  exact ⟨𝒰, y, hy⟩

end Representatives

section Nerve

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- **The subcomplexes of the nerve and the product**: for `C ⊆ A ∪ B`, every face of `K(𝒰|C)`
lies in `K(𝒰|A)` or in `K(𝒰|B)`. -/
theorem GCovering.cupCompatible (𝒰 : GCovering G X) {A B C : Set X} (hC : C ⊆ A ∪ B) :
    Smith.CupCompatible 𝒰.nerve (𝒰.subnerve .rel A) (𝒰.subnerve .rel B)
      (𝒰.subnerve .rel C) := by
  intro s _ hs
  obtain ⟨hne, x, hx, hxC⟩ := mem_nerveRel.1 hs
  rcases hC hxC with hA | hB
  · exact Or.inl (mem_nerveRel.2 ⟨hne, x, hx, hA⟩)
  · exact Or.inr (mem_nerveRel.2 ⟨hne, x, hx, hB⟩)

/-- `K(𝒰|∅)` has no faces. -/
theorem GCovering.notMem_subnerve_rel_empty (𝒰 : GCovering G X) (s : Finset 𝒰.Vertex) :
    s ∉ 𝒰.subnerve .rel (∅ : Set X) := fun hs => by
  obtain ⟨-, x, -, hx⟩ := mem_nerveRel.1 hs
  exact hx

variable {H : Type*} [Group H] {Y : Type u} [TopologicalSpace Y] [MulAction H Y]
  {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)

/-- **The products of the nerves commute with projections along a map** `f : X → Y`. -/
theorem GCovering.IsProjectionAlong.cohomologyMap_cupHom {f : X → Y} {𝒱 : GCovering G X}
    {𝒰 : GCovering H Y} {π : 𝒱.Vertex → 𝒰.Vertex} (hπ : IsProjectionAlong f 𝒱 𝒰 π)
    {A B C : Set Y} {A' B' C' : Set X} (hC : C ⊆ A ∪ B) (hC' : C' ⊆ A' ∪ B')
    (hA : A' ⊆ f ⁻¹' A) (hB : B' ⊆ f ⁻¹' B) (hCC : C' ⊆ f ⁻¹' C) {p q n : ℕ} (h : p + q = n)
    (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p)
    (y : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel B) R M₂ q) :
    (hπ.cohomologyMap .rel hCC M₃ n).hom (Smith.cupHom μ (𝒰.cupCompatible hC) h x y) =
      Smith.cupHom μ (𝒱.cupCompatible hC') h ((hπ.cohomologyMap .rel hA M₁ p).hom x)
        ((hπ.cohomologyMap .rel hB M₂ q).hom y) :=
  Smith.cupHom_naturality μ hπ.simplicialMap _ _ _ _ _ h x y

/-- **The products of the nerves commute with refinement projections.** -/
theorem GCovering.IsProjection.cohomologyMap_cupHom {𝒱 𝒰 : GCovering G X}
    {π : 𝒱.Vertex → 𝒰.Vertex} (hπ : IsProjection 𝒱 𝒰 π) {A B C : Set X} (hC : C ⊆ A ∪ B)
    {p q n : ℕ} (h : p + q = n) (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p)
    (y : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel B) R M₂ q) :
    (hπ.cohomologyMap .rel C M₃ n).hom (Smith.cupHom μ (𝒰.cupCompatible hC) h x y) =
      Smith.cupHom μ (𝒱.cupCompatible hC) h ((hπ.cohomologyMap .rel A M₁ p).hom x)
        ((hπ.cohomologyMap .rel B M₂ q).hom y) :=
  IsProjectionAlong.cohomologyMap_cupHom (f := id) μ hπ hC hC subset_rfl subset_rfl subset_rfl
    h x y

/-- **The image of the product of pulled-back classes does not depend on the covering**: for
coverings `𝒲, 𝒲'` with projections to `𝒰` and `𝒱`, the images in `Ȟⁿ(X, C; M₃)` of the
products of the pulled-back classes agree. -/
theorem toCohomology_cupHom_eq {A B C : Set X} (hC : C ⊆ A ∪ B) {p q n : ℕ} (h : p + q = n)
    {𝒰 𝒱 𝒲 𝒲' : GCovering G X} {π : 𝒲.Vertex → 𝒰.Vertex} {ρ : 𝒲.Vertex → 𝒱.Vertex}
    {π' : 𝒲'.Vertex → 𝒰.Vertex} {ρ' : 𝒲'.Vertex → 𝒱.Vertex} (hπ : IsProjection 𝒲 𝒰 π)
    (hρ : IsProjection 𝒲 𝒱 ρ) (hπ' : IsProjection 𝒲' 𝒰 π') (hρ' : IsProjection 𝒲' 𝒱 ρ')
    (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p)
    (y : Smith.relCohomology 𝒱.nerve (𝒱.subnerve .rel B) R M₂ q) :
    (toCohomology .rel C M₃ n 𝒲).hom (Smith.cupHom μ (𝒲.cupCompatible hC) h
        ((hπ.cohomologyMap .rel A M₁ p).hom x) ((hρ.cohomologyMap .rel B M₂ q).hom y)) =
      (toCohomology .rel C M₃ n 𝒲').hom (Smith.cupHom μ (𝒲'.cupCompatible hC) h
        ((hπ'.cohomologyMap .rel A M₁ p).hom x) ((hρ'.cohomologyMap .rel B M₂ q).hom y)) := by
  have h₁ := inf_refines_left 𝒲 𝒲'
  have h₂ := inf_refines_right 𝒲 𝒲'
  have ht := h₁.isProjection_projection
  have ht' := h₂.isProjection_projection
  rw [← toCohomology_projection_apply h₁ ht, ← toCohomology_projection_apply h₂ ht',
    IsProjection.cohomologyMap_cupHom μ ht hC h, IsProjection.cohomologyMap_cupHom μ ht' hC h,
    IsProjection.cohomologyMap_apply_apply hπ ht, IsProjection.cohomologyMap_apply_apply hρ ht,
    IsProjection.cohomologyMap_apply_apply hπ' ht', IsProjection.cohomologyMap_apply_apply hρ' ht',
    IsProjection.cohomologyMap_eq .rel A M₁ p (hπ.comp ht) (hπ'.comp ht'),
    IsProjection.cohomologyMap_eq .rel B M₂ q (hρ.comp ht) (hρ'.comp ht')]

end Nerve

section Product

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
  {A B C : Set X} (hC : C ⊆ A ∪ B) {p q n : ℕ} (h : p + q = n)

/-- The product with a class of the nerve of `𝒰`, on the cohomology of the nerve of `𝒱`,
computed on `𝒰 ⊓ 𝒱`. -/
def cupInner (𝒰 : GCovering G X) (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p)
    (𝒱 : GCovering G X) :
    Smith.relCohomology 𝒱.nerve (𝒱.subnerve .rel B) R M₂ q ⟶ cohomology G X C M₃ n :=
  ModuleCat.ofHom ((toCohomology .rel C M₃ n (𝒰.inf 𝒱)).hom ∘ₗ
    Smith.cupHom μ ((𝒰.inf 𝒱).cupCompatible hC) h
      (((inf_refines_left 𝒰 𝒱).isProjection_projection.cohomologyMap .rel A M₁ p).hom x) ∘ₗ
    ((inf_refines_right 𝒰 𝒱).isProjection_projection.cohomologyMap .rel B M₂ q).hom)

theorem cupInner_apply (𝒰 : GCovering G X)
    (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p) (𝒱 : GCovering G X)
    (y : Smith.relCohomology 𝒱.nerve (𝒱.subnerve .rel B) R M₂ q) :
    (cupInner μ hC h 𝒰 x 𝒱).hom y = (toCohomology .rel C M₃ n (𝒰.inf 𝒱)).hom
      (Smith.cupHom μ ((𝒰.inf 𝒱).cupCompatible hC) h
        (((inf_refines_left 𝒰 𝒱).isProjection_projection.cohomologyMap .rel A M₁ p).hom x)
        (((inf_refines_right 𝒰 𝒱).isProjection_projection.cohomologyMap .rel B M₂ q).hom y)) :=
  rfl

/-- The product with a class of the nerve of `𝒰` as a cocone. -/
def cupInnerCocone (𝒰 : GCovering G X)
    (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p) :
    Cocone (cohomologyDiagram G X .rel B M₂ q) where
  pt := cohomology G X C M₃ n
  ι :=
    { app := cupInner μ hC h 𝒰 x
      naturality := fun 𝒱 𝒱' hV => by
        have hr := (leOfHom hV).isProjection_projection
        refine ModuleCat.hom_ext (LinearMap.ext fun
          (y : Smith.relCohomology 𝒱.nerve (𝒱.subnerve .rel B) R M₂ q) => ?_)
        change (cupInner μ hC h 𝒰 x 𝒱').hom ((hr.cohomologyMap .rel B M₂ q).hom y) =
          (cupInner μ hC h 𝒰 x 𝒱).hom y
        rw [cupInner_apply, cupInner_apply, IsProjection.cohomologyMap_apply_apply hr]
        exact toCohomology_cupHom_eq μ hC h _ _ _ _ x y }

/-- The product with a class of the nerve of `𝒰`, on Čech cohomology. -/
def cupOuterFun (𝒰 : GCovering G X)
    (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p) :
    cohomology G X B M₂ q ⟶ cohomology G X C M₃ n :=
  colimit.desc _ (cupInnerCocone μ hC h 𝒰 x)

theorem toCohomology_cupOuterFun (𝒰 : GCovering G X)
    (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p) (𝒱 : GCovering G X)
    (y : Smith.relCohomology 𝒱.nerve (𝒱.subnerve .rel B) R M₂ q) :
    (cupOuterFun μ hC h 𝒰 x).hom ((toCohomology .rel B M₂ q 𝒱).hom y) =
      (cupInner μ hC h 𝒰 x 𝒱).hom y :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (colimit.ι_desc (cupInnerCocone μ hC h 𝒰 x) 𝒱)) y

theorem cupOuterFun_add (𝒰 : GCovering G X)
    (x x' : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p) :
    cupOuterFun μ hC h 𝒰 (x + x') = cupOuterFun μ hC h 𝒰 x + cupOuterFun μ hC h 𝒰 x' := by
  refine cohomology_hom_ext fun 𝒱 => ?_
  ext y
  simp only [ModuleCat.hom_comp, ModuleCat.hom_add, LinearMap.comp_apply, LinearMap.add_apply]
  rw [toCohomology_cupOuterFun, toCohomology_cupOuterFun, toCohomology_cupOuterFun]
  simp only [cupInner_apply, map_add, LinearMap.add_apply]

theorem cupOuterFun_smul (𝒰 : GCovering G X) (r : R)
    (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p) :
    cupOuterFun μ hC h 𝒰 (r • x) = r • cupOuterFun μ hC h 𝒰 x := by
  refine cohomology_hom_ext fun 𝒱 => ?_
  ext y
  simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [toCohomology_cupOuterFun, toCohomology_cupOuterFun]
  simp only [cupInner_apply, map_smul, LinearMap.smul_apply]

theorem cupOuterFun_projection {𝒰 𝒰' : GCovering G X} {r : 𝒰'.Vertex → 𝒰.Vertex}
    (hr : IsProjection 𝒰' 𝒰 r) (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p) :
    cupOuterFun μ hC h 𝒰' ((hr.cohomologyMap .rel A M₁ p).hom x) = cupOuterFun μ hC h 𝒰 x := by
  refine cohomology_hom_ext fun 𝒱 => ?_
  ext y
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [toCohomology_cupOuterFun, toCohomology_cupOuterFun, cupInner_apply, cupInner_apply,
    IsProjection.cohomologyMap_apply_apply hr]
  exact toCohomology_cupHom_eq μ hC h _ _ _ _ x y

/-- The product with the classes of the nerve of `𝒰`, as a linear map. -/
def cupOuter (𝒰 : GCovering G X) : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p ⟶
    ModuleCat.of R (cohomology G X B M₂ q →ₗ[R] cohomology G X C M₃ n) :=
  ModuleCat.ofHom
    { toFun := fun x => (cupOuterFun μ hC h 𝒰 x).hom
      map_add' := fun (x x' : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p) =>
        (congrArg ModuleCat.Hom.hom (cupOuterFun_add μ hC h 𝒰 x x')).trans (ModuleCat.hom_add _ _)
      map_smul' := fun r (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p) =>
        (congrArg ModuleCat.Hom.hom (cupOuterFun_smul μ hC h 𝒰 r x)).trans
          (ModuleCat.hom_smul _ _) }

/-- The products with the classes of the nerves as a cocone. -/
def cupOuterCocone : Cocone (cohomologyDiagram G X .rel A M₁ p) where
  pt := ModuleCat.of R (cohomology G X B M₂ q →ₗ[R] cohomology G X C M₃ n)
  ι :=
    { app := cupOuter μ hC h
      naturality := fun 𝒰 𝒰' hU => by
        have hr := (leOfHom hU).isProjection_projection
        refine ModuleCat.hom_ext (LinearMap.ext fun
          (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p) => ?_)
        change (cupOuterFun μ hC h 𝒰' ((hr.cohomologyMap .rel A M₁ p).hom x)).hom =
          (cupOuterFun μ hC h 𝒰 x).hom
        rw [cupOuterFun_projection] }

/-- **The cup product in Čech cohomology** `Ȟᵖ(X, A; M₁) × Ȟ^q(X, B; M₂) → Ȟⁿ(X, C; M₃)`,
`p + q = n`, `C ⊆ A ∪ B`, for an `R`-bilinear pairing `μ : M₁ × M₂ → M₃` (Bredon, *Introduction
to Compact Transformation Groups*, p. 162): induced by the Alexander–Whitney products of the
nerves. -/
def cup : cohomology G X A M₁ p →ₗ[R] cohomology G X B M₂ q →ₗ[R] cohomology G X C M₃ n :=
  (colimit.desc _ (cupOuterCocone μ hC h)).hom

theorem cup_toCohomology_toCohomology (𝒰 : GCovering G X)
    (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p) (𝒱 : GCovering G X)
    (y : Smith.relCohomology 𝒱.nerve (𝒱.subnerve .rel B) R M₂ q) :
    cup μ hC h ((toCohomology .rel A M₁ p 𝒰).hom x) ((toCohomology .rel B M₂ q 𝒱).hom y) =
      (cupInner μ hC h 𝒰 x 𝒱).hom y := by
  have e : cup μ hC h ((toCohomology .rel A M₁ p 𝒰).hom x) = (cupOuterFun μ hC h 𝒰 x).hom :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (colimit.ι_desc (cupOuterCocone μ hC h) 𝒰)) x
  rw [e, toCohomology_cupOuterFun]

/-- **The cup product of classes of nerves**: for a covering `𝒲` with refinement projections
`π` to `𝒰` and `ρ` to `𝒱`, the product of the images of `x` and `y` is the image of
`π^*x ∪ ρ^*y`. -/
theorem cup_toCohomology {𝒰 𝒱 𝒲 : GCovering G X} {π : 𝒲.Vertex → 𝒰.Vertex}
    {ρ : 𝒲.Vertex → 𝒱.Vertex} (hπ : IsProjection 𝒲 𝒰 π) (hρ : IsProjection 𝒲 𝒱 ρ)
    (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p)
    (y : Smith.relCohomology 𝒱.nerve (𝒱.subnerve .rel B) R M₂ q) :
    cup μ hC h ((toCohomology .rel A M₁ p 𝒰).hom x) ((toCohomology .rel B M₂ q 𝒱).hom y) =
      (toCohomology .rel C M₃ n 𝒲).hom (Smith.cupHom μ (𝒲.cupCompatible hC) h
        ((hπ.cohomologyMap .rel A M₁ p).hom x) ((hρ.cohomologyMap .rel B M₂ q).hom y)) := by
  rw [cup_toCohomology_toCohomology, cupInner_apply]
  exact toCohomology_cupHom_eq μ hC h _ _ _ _ x y

/-- **The cup product of classes of one nerve** is the image of their product in the nerve. -/
theorem cup_toCohomology_self (𝒰 : GCovering G X)
    (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M₁ p)
    (y : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel B) R M₂ q) :
    cup μ hC h ((toCohomology .rel A M₁ p 𝒰).hom x) ((toCohomology .rel B M₂ q 𝒰).hom y) =
      (toCohomology .rel C M₃ n 𝒰).hom (Smith.cupHom μ (𝒰.cupCompatible hC) h x y) := by
  rw [cup_toCohomology μ hC h (isProjection_id 𝒰) (isProjection_id 𝒰),
    cohomologyMap_isProjection_id, cohomologyMap_isProjection_id]
  rfl

end Product

section Properties

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R}

/-- Two classes come from the nerve of one covering. -/
theorem exists_rep_toCohomology₂ {A B : Set X} {M N : ModuleCat.{max u v} R} {p q : ℕ}
    (x : cohomology G X A M p) (y : cohomology G X B N q) :
    ∃ (𝒲 : GCovering G X) (a : Smith.relCohomology 𝒲.nerve (𝒲.subnerve .rel A) R M p)
      (b : Smith.relCohomology 𝒲.nerve (𝒲.subnerve .rel B) R N q),
      (toCohomology .rel A M p 𝒲).hom a = x ∧ (toCohomology .rel B N q 𝒲).hom b = y := by
  obtain ⟨𝒰, a₀, rfl⟩ := exists_rep_toCohomology x
  obtain ⟨𝒱, b₀, rfl⟩ := exists_rep_toCohomology y
  obtain ⟨a, ha⟩ := exists_toCohomology_eq_of_refines (inf_refines_left 𝒰 𝒱) a₀
  obtain ⟨b, hb⟩ := exists_toCohomology_eq_of_refines (inf_refines_right 𝒰 𝒱) b₀
  exact ⟨_, a, b, ha, hb⟩

/-- **Associativity of the cup product**, for pairings with
`μ (μ₁₂ a b) c = μ' a (μ₂₃ b c)`: `(x ∪ y) ∪ z = x ∪ (y ∪ z)`. -/
theorem cup_assoc {A B C D₁ D₂ E : Set X} (hD₁ : D₁ ⊆ A ∪ B) (hD₂ : D₂ ⊆ B ∪ C)
    (hE : E ⊆ D₁ ∪ C) (hE' : E ⊆ A ∪ D₂) {M₁₂ M₂₃ M : ModuleCat.{max u v} R}
    (μ₁₂ : M₁ →ₗ[R] M₂ →ₗ[R] M₁₂) (μ₂₃ : M₂ →ₗ[R] M₃ →ₗ[R] M₂₃) (μ : M₁₂ →ₗ[R] M₃ →ₗ[R] M)
    (μ' : M₁ →ₗ[R] M₂₃ →ₗ[R] M) (hμ : ∀ a b c, μ (μ₁₂ a b) c = μ' a (μ₂₃ b c))
    {p q r m s n : ℕ} (hm : p + q = m) (hn : m + r = n) (hs : q + r = s) (hn' : p + s = n)
    (x : cohomology G X A M₁ p) (y : cohomology G X B M₂ q) (z : cohomology G X C M₃ r) :
    cup μ hE hn (cup μ₁₂ hD₁ hm x y) z = cup μ' hE' hn' x (cup μ₂₃ hD₂ hs y z) := by
  obtain ⟨𝒰, a₀, b₀, rfl, rfl⟩ := exists_rep_toCohomology₂ x y
  obtain ⟨𝒱, c₀, rfl⟩ := exists_rep_toCohomology z
  obtain ⟨a, ha⟩ := exists_toCohomology_eq_of_refines (inf_refines_left 𝒰 𝒱) a₀
  obtain ⟨b, hb⟩ := exists_toCohomology_eq_of_refines (inf_refines_left 𝒰 𝒱) b₀
  obtain ⟨c, hc⟩ := exists_toCohomology_eq_of_refines (inf_refines_right 𝒰 𝒱) c₀
  rw [← ha, ← hb, ← hc, cup_toCohomology_self, cup_toCohomology_self, cup_toCohomology_self,
    cup_toCohomology_self, Smith.cupHom_assoc μ₁₂ μ₂₃ μ μ' hμ _ _ _ (𝒰.inf 𝒱 |>.cupCompatible hE')
      hm hn hs hn']

variable (G X R) in
/-- **The unit** `1 ∈ Ȟ⁰(X; R)`: the image of the unit class of the nerve of any covering
(`Cech.toCohomology_unitClass`). -/
def one : cohomology G X (∅ : Set X) (Smith.fieldCoeff.{v, u} R) 0 :=
  (toCohomology .rel ∅ _ 0 (Classical.arbitrary (GCovering G X))).hom
    (Smith.unitClass _ _ R (notMem_subnerve_rel_empty _))

/-- The pullback of the unit class to a refinement is the unit class. -/
theorem GCovering.IsProjection.cohomologyMap_unitClass {𝒱 𝒰 : GCovering G X}
    {π : 𝒱.Vertex → 𝒰.Vertex} (hπ : IsProjection 𝒱 𝒰 π) :
    (hπ.cohomologyMap .rel ∅ (Smith.fieldCoeff.{v, u} R) 0).hom
        (Smith.unitClass _ _ R (notMem_subnerve_rel_empty 𝒰)) =
      Smith.unitClass _ _ R (notMem_subnerve_rel_empty 𝒱) :=
  Smith.cohomologyMap_unitClass _ _ _ _

/-- **The unit class of every nerve represents the unit.** -/
theorem toCohomology_unitClass (𝒰 : GCovering G X) :
    (toCohomology .rel ∅ (Smith.fieldCoeff.{v, u} R) 0 𝒰).hom
      (Smith.unitClass _ _ R (notMem_subnerve_rel_empty 𝒰)) = one G X R := by
  have h₁ := inf_refines_left 𝒰 (Classical.arbitrary (GCovering G X))
  have h₂ := inf_refines_right 𝒰 (Classical.arbitrary (GCovering G X))
  rw [one, ← toCohomology_projection_apply h₁ h₁.isProjection_projection,
    ← toCohomology_projection_apply h₂ h₂.isProjection_projection,
    IsProjection.cohomologyMap_unitClass, IsProjection.cohomologyMap_unitClass]

/-- **The unit is a left unit**: `1 ∪ y = y` for `y ∈ Ȟ^q(X, B; M)`, with the module pairing
`R × M → M`. -/
theorem one_cup {B : Set X} {M : ModuleCat.{max u v} R} {q : ℕ} (y : cohomology G X B M q) :
    cup (Smith.smulPairing R M) (subset_union_right : B ⊆ ∅ ∪ B) (zero_add q) (one G X R) y =
      y := by
  obtain ⟨𝒰, b, rfl⟩ := exists_rep_toCohomology y
  rw [← toCohomology_unitClass 𝒰, cup_toCohomology_self,
    Smith.cupHom_unitClass (notMem_subnerve_rel_empty 𝒰)]

/-- **The unit is a right unit**: `x ∪ 1 = x` for `x ∈ Ȟᵖ(X, A; R)`. -/
theorem cup_one {A : Set X} {p : ℕ} (x : cohomology G X A (Smith.fieldCoeff.{v, u} R) p) :
    cup (Smith.smulPairing R _) (subset_union_left : A ⊆ A ∪ ∅) (add_zero p) x (one G X R) =
      x := by
  obtain ⟨𝒰, a, rfl⟩ := exists_rep_toCohomology x
  rw [← toCohomology_unitClass 𝒰, cup_toCohomology_self,
    Smith.cupHom_unitClass_right (notMem_subnerve_rel_empty 𝒰)]

/-- **Naturality of the cup product for equivariant maps** `f : (X, A', B', C') →
(Y, A, B, C)`: `f^*(x ∪ y) = f^*x ∪ f^*y` (Bredon, p. 162). -/
theorem cohomologyMap_cup {Y : Type u} [TopologicalSpace Y] [MulAction G Y] {f : X → Y}
    (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x) (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    {A B C : Set Y} {A' B' C' : Set X} (hC : C ⊆ A ∪ B) (hC' : C' ⊆ A' ∪ B')
    (hA : A' ⊆ f ⁻¹' A) (hB : B' ⊆ f ⁻¹' B) (hCC : C' ⊆ f ⁻¹' C) {p q n : ℕ} (h : p + q = n)
    (x : cohomology G Y A M₁ p) (y : cohomology G Y B M₂ q) :
    (cohomologyMap .rel M₃ n hf hfe hCC).hom (cup μ hC h x y) =
      cup μ hC' h ((cohomologyMap .rel M₁ p hf hfe hA).hom x)
        ((cohomologyMap .rel M₂ q hf hfe hB).hom y) := by
  obtain ⟨𝒰, a, b, rfl, rfl⟩ := exists_rep_toCohomology₂ x y
  have hπ := isProjectionAlong_comapProjection hf hfe 𝒰
  have e : ∀ {D : Set Y} {D' : Set X} {M : ModuleCat.{max u v} R} {m : ℕ} (hD : D' ⊆ f ⁻¹' D)
      (z : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel D) R M m),
      (cohomologyMap .rel M m hf hfe hD).hom ((toCohomology .rel D M m 𝒰).hom z) =
        (toCohomology .rel D' M m (𝒰.comap f hf hfe)).hom
          ((hπ.cohomologyMap .rel hD M m).hom z) := fun hD z => by
    have e := LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (toCohomology_comp_cohomologyMap hf hfe hπ hD)) z
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using e
  rw [cup_toCohomology_self, e, e, e, cup_toCohomology_self,
    IsProjectionAlong.cohomologyMap_cupHom μ hπ hC hC' hA hB hCC h]

/-- **The cup product commutes with the maps of inclusions of subsets**: for `A' ⊆ A`,
`B' ⊆ B`, `C' ⊆ C`, `j^*(x ∪ y) = j^*x ∪ j^*y`. -/
theorem cohomologyMapOfSubset_cup (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {A B C A' B' C' : Set X}
    (hC : C ⊆ A ∪ B) (hC' : C' ⊆ A' ∪ B') (hA : A' ⊆ A) (hB : B' ⊆ B) (hCC : C' ⊆ C)
    {p q n : ℕ} (h : p + q = n) (x : cohomology G X A M₁ p) (y : cohomology G X B M₂ q) :
    (cohomologyMapOfSubset G .rel hCC M₃ n).hom (cup μ hC h x y) =
      cup μ hC' h ((cohomologyMapOfSubset G .rel hA M₁ p).hom x)
        ((cohomologyMapOfSubset G .rel hB M₂ q).hom y) := by
  obtain ⟨𝒰, a, b, rfl, rfl⟩ := exists_rep_toCohomology₂ x y
  have e : ∀ {D D' : Set X} {M : ModuleCat.{max u v} R} {m : ℕ} (hD : D' ⊆ D)
      (z : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel D) R M m),
      (cohomologyMapOfSubset G .rel hD M m).hom ((toCohomology .rel D M m 𝒰).hom z) =
        (toCohomology .rel D' M m 𝒰).hom ((Smith.cohomologyMap
          (Smith.tripleProjection R (𝒰.subnerve_mono (k := .rel) hD)) M m).hom z) :=
      fun hD z => by
    have e := LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (toCohomology_cohomologyMapOfSubset .rel hD _ _ 𝒰)) z
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using e
  rw [cup_toCohomology_self, e, e, e, cup_toCohomology_self]
  exact congrArg _ (Smith.cupHom_naturality μ (PreAbstractSimplicialComplex.SimplicialMap.id _)
    (𝒰.cupCompatible hC) (𝒰.cupCompatible hC') _ _ _ h a b)

/-- **The cup product commutes with coefficient homomorphisms** compatible with the pairings:
`g₃(x ∪ y) = g₁ x ∪ g₂ y` when `μ'(g₁ a, g₂ b) = g₃(μ(a, b))`. -/
theorem coefficientMap_cup {N₁ N₂ N₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (μ' : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (g₁ : M₁ ⟶ N₁) (g₂ : M₂ ⟶ N₂) (g₃ : M₃ ⟶ N₃)
    (hμ : ∀ a b, μ' (g₁.hom a) (g₂.hom b) = g₃.hom (μ a b)) {A B C : Set X} (hC : C ⊆ A ∪ B)
    {p q n : ℕ} (h : p + q = n) (x : cohomology G X A M₁ p) (y : cohomology G X B M₂ q) :
    (coefficientMap .rel C g₃ n).hom (cup μ hC h x y) =
      cup μ' hC h ((coefficientMap .rel A g₁ p).hom x) ((coefficientMap .rel B g₂ q).hom y) := by
  obtain ⟨𝒰, a, b, rfl, rfl⟩ := exists_rep_toCohomology₂ x y
  have e : ∀ {D : Set X} {M N : ModuleCat.{max u v} R} {m : ℕ} (g : M ⟶ N)
      (z : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel D) R M m),
      (coefficientMap .rel D g m).hom ((toCohomology .rel D M m 𝒰).hom z) =
        (toCohomology .rel D N m 𝒰).hom ((HomologicalComplex.homologyMap
          ((Smith.relChainComplex 𝒰.nerve (𝒰.subnerve .rel D) R).linearYonedaObjMap R g)
            m).hom z) := fun g z => by
    have e := LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (toCohomology_coefficientMap .rel _ g _ 𝒰)) z
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using e
  rw [cup_toCohomology_self, e, e, e, cup_toCohomology_self,
    Smith.cupHom_coefficients μ μ' g₁ g₂ g₃ hμ]

end Properties

section Powers

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {R : Type v} [CommRing R]

/-- **Powers** `αᵏ ∈ Ȟ^{ik}(X; R)` of `α ∈ Ȟⁱ(X; R)`: `α⁰ = 1`, `αᵏ⁺¹ = αᵏ ∪ α`. -/
def cupPow {i : ℕ} (α : cohomology G X (∅ : Set X) (Smith.fieldCoeff.{v, u} R) i) :
    (k : ℕ) → cohomology G X (∅ : Set X) (Smith.fieldCoeff.{v, u} R) (i * k)
  | 0 => one G X R
  | k + 1 => cup (Smith.smulPairing R _) (empty_subset _) rfl (cupPow α k) α

/-- The powers of a class of a nerve are classes of that nerve. -/
theorem exists_toCohomology_cupPow {i : ℕ} {𝒰 : GCovering G X}
    (a : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel ∅) R (Smith.fieldCoeff.{v, u} R) i)
    (k : ℕ) : ∃ c, (toCohomology .rel ∅ _ (i * k) 𝒰).hom c =
      cupPow ((toCohomology .rel ∅ _ i 𝒰).hom a) k := by
  induction k with
  | zero => exact ⟨_, toCohomology_unitClass 𝒰⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨Smith.cupHom (Smith.smulPairing R _) (𝒰.cupCompatible (empty_subset _)) rfl c a, ?_⟩
    rw [cupPow, ← hc, cup_toCohomology_self]
    rfl

/-- **Lemma III.10.8 of Bredon** (*Introduction to Compact Transformation Groups*, p. 163): on a
finitistic space `X`, for `α ∈ Ȟⁱ(X; R)` with `i > 0` and `β ∈ Ȟʲ(X, B; M)`, `αᵏ ∪ β = 0` for
all large `k`. -/
theorem cupPow_cup_eq_zero (hX : Finitistic X) {B : Set X} {M : ModuleCat.{max u v} R}
    {i j : ℕ} (hi : 0 < i)
    (α : cohomology PUnit.{1} X (∅ : Set X) (Smith.fieldCoeff.{v, u} R) i)
    (β : cohomology PUnit.{1} X B M j) :
    ∃ N, ∀ k, N ≤ k →
      cup (Smith.smulPairing R M) (subset_union_right : B ⊆ ∅ ∪ B) rfl (cupPow α k) β = 0 := by
  obtain ⟨𝒰, a₀, b₀, rfl, rfl⟩ := exists_rep_toCohomology₂ α β
  obtain ⟨𝒱, h𝒱, d, hd⟩ := hX 𝒰
  obtain ⟨a, ha⟩ := exists_toCohomology_eq_of_refines h𝒱 a₀
  obtain ⟨b, hb⟩ := exists_toCohomology_eq_of_refines h𝒱 b₀
  refine ⟨d + 1, fun k hk => ?_⟩
  obtain ⟨c, hc⟩ := exists_toCohomology_cupPow a k
  rw [← ha, ← hb, ← hc, cup_toCohomology_self,
    Smith.relCohomology_eq_zero_of_dimLE hd (n := i * k + j)
      (by have := Nat.le_mul_of_pos_left k hi; omega) (Smith.cupHom _ _ _ c b), map_zero]

end Powers

end TopComb.Cech
