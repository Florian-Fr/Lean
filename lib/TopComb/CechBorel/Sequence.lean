module

public import TopComb.CechBorel.TupleSequence
public import TopComb.CechBorel.Cohomology
public import TopComb.Cech.ExactColimit

@[expose] public section

/-!
# Exact sequences in Čech–Borel cohomology

* `CechBorel.cohomologyInConnecting` and `CechBorel.exact_restrict_restrict`,
  `CechBorel.exact_restrict_connecting`, `CechBorel.exact_connecting_restrict`: for sets
  `C ⊆ B ⊆ A` of points of `X` with `B` invariant, the exact sequence
  `⋯ → Ȟⁿ_G(A, B) → Ȟⁿ_G(A, C) → Ȟⁿ_G(B, C) → Ȟⁿ⁺¹_G(A, B) → ⋯`. For `A = X` it is the sequence of
  the triple `(X, B, C)`, and for `C = ∅` in addition the sequence of the pair `(X, B)`. The
  sequence is natural in equivariant maps
  (`CechBorel.cohomologyInConnecting_naturality`).
* `CechBorel.coeffCohomologyConnecting` and `CechBorel.exact_coeff_coeff`,
  `CechBorel.exact_coeff_connecting`, `CechBorel.exact_connecting_coeff`: a short exact sequence
  `0 → ρ₁ → ρ₂ → ρ₃ → 0` of representations gives the exact sequence
  `⋯ → Ȟⁿ_G(A, B; ρ₁) → Ȟⁿ_G(A, B; ρ₂) → Ȟⁿ_G(A, B; ρ₃) → Ȟⁿ⁺¹_G(A, B; ρ₁) → ⋯`, because `G` acts
  freely on the vertices of the Borel nerves.
-/

noncomputable section

open CategoryTheory Limits Finset Finsupp TopComb.Smith TopComb.Cech TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section NerveNaturality

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G₁ X] [MulAction G₂ Y] {α : G₁ →* G₂} {f : X → Y}
  {R : Type v} [CommRing R] {𝒱 : GCovering G₁ X} {𝒰 : GCovering G₂ Y} {p : 𝒱.Vertex → 𝒰.Vertex}

section

variable {M₁ M₂ : ModuleCat.{max u v} R} {ρ₁ : Representation R G₁ M₁}
  {ρ₂ : Representation R G₂ M₂} {A B C : Set X} {A' B' C' : Set Y}

/-- Restriction commutes with the maps of Borel projections. -/
theorem nerveMap_restrict (hp : IsBorelProjection α f 𝒱 𝒰 p) {A₀ B₀ : Set X} {A₀' B₀' : Set Y}
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (hA₀ : A₀ ⊆ f ⁻¹' A₀') (hB₀ : B₀ ⊆ f ⁻¹' B₀')
    (φ : CoeffHom α ρ₂ ρ₁) (h₁ : A₀ ⊆ A) (h₂ : B₀ ⊆ B) (h₁' : A₀' ⊆ A') (h₂' : B₀' ⊆ B') (n : ℕ) :
    restrictCohomology ρ₂ (borelNerve_mono 𝒰 h₁') (borelNerve_mono 𝒰 h₂') n ≫
        nerveMap hp hA₀ hB₀ φ n =
      nerveMap hp hA hB φ n ≫
        restrictCohomology ρ₁ (borelNerve_mono 𝒱 h₁) (borelNerve_mono 𝒱 h₂) n :=
  restrictCohomology_naturality α (Prod.map p α) hp.map_borelVertex_smul (hp.carries hA)
    (hp.carries hB) (hp.carries hA₀) (hp.carries hB₀) φ.toLinearMap φ.map_smul'
    (borelNerve_mono 𝒱 h₁) (borelNerve_mono 𝒱 h₂) (borelNerve_mono 𝒰 h₁')
    (borelNerve_mono 𝒰 h₂') n

/-- **The connecting map of the Borel nerves** of sets `C ⊆ B ⊆ A` with `B` invariant. -/
abbrev nerveConnecting {G : Type} [Group G] [MulAction G X] {M : ModuleCat.{max u v} R}
    (ρ : Representation R G M) (𝒰 : GCovering G X) (hBA : B ⊆ A) (hCB : C ⊆ B)
    (hB : ∀ g : G, g • B ⊆ B) (n : ℕ) :
    nerveCohomology 𝒰 B C ρ n ⟶ nerveCohomology 𝒰 A B ρ (n + 1) :=
  tripleConnecting ρ (borelNerve_mono 𝒰 hBA) (borelNerve_mono 𝒰 hCB)
    (fun g _ _ => spans_borelNerve_smul hB g) n

/-- The connecting map of the Borel nerves commutes with the maps of Borel projections. -/
theorem nerveMap_connecting (hp : IsBorelProjection α f 𝒱 𝒰 p) (hA : A ⊆ f ⁻¹' A')
    (hB : B ⊆ f ⁻¹' B') (hC : C ⊆ f ⁻¹' C') (φ : CoeffHom α ρ₂ ρ₁) (hBA : B ⊆ A) (hCB : C ⊆ B)
    (hBinv : ∀ g : G₁, g • B ⊆ B) (hBA' : B' ⊆ A') (hCB' : C' ⊆ B')
    (hBinv' : ∀ g : G₂, g • B' ⊆ B') (n : ℕ) :
    nerveConnecting ρ₂ 𝒰 hBA' hCB' hBinv' n ≫ nerveMap hp hA hB φ (n + 1) =
      nerveMap hp hB hC φ n ≫ nerveConnecting ρ₁ 𝒱 hBA hCB hBinv n :=
  tripleConnecting_naturality α (Prod.map p α) hp.map_borelVertex_smul (hp.carries hA)
    (hp.carries hB) (hp.carries hC) φ.toLinearMap φ.map_smul' (borelNerve_mono 𝒱 hBA)
    (borelNerve_mono 𝒱 hCB) (fun g _ _ => spans_borelNerve_smul hBinv g) (borelNerve_mono 𝒰 hBA')
    (borelNerve_mono 𝒰 hCB') (fun g _ _ => spans_borelNerve_smul hBinv' g) n

end

variable {M₁ M₂ M₃ M₁' M₂' M₃' : ModuleCat.{max u v} R} {ρ₁ : Representation R G₁ M₁}
  {ρ₂ : Representation R G₁ M₂} {ρ₃ : Representation R G₁ M₃} {ρ₁' : Representation R G₂ M₁'}
  {ρ₂' : Representation R G₂ M₂'} {ρ₃' : Representation R G₂ M₃'} {A B : Set X} {A' B' : Set Y}

/-- **Change of coefficients** on the Borel nerves. -/
abbrev nerveCoeffMap {G : Type} [Group G] [MulAction G X] (𝒰 : GCovering G X) (A B : Set X)
    {M M' : ModuleCat.{max u v} R} {ρ : Representation R G M} {ρ' : Representation R G M'}
    (φ : CoeffHom (MonoidHom.id G) ρ ρ') (n : ℕ) :
    nerveCohomology 𝒰 A B ρ n ⟶ nerveCohomology 𝒰 A B ρ' n :=
  coeffTupleMap (borelNerve 𝒰 A) (borelNerve 𝒰 B) φ.toLinearMap φ.map_smul' n

/-- Changes of coefficients commute with the maps of Borel projections. -/
theorem nerveMap_coeffMap (hp : IsBorelProjection α f 𝒱 𝒰 p) (hA : A ⊆ f ⁻¹' A')
    (hB : B ⊆ f ⁻¹' B') (φ₁ : CoeffHom α ρ₁' ρ₁) (φ₂ : CoeffHom α ρ₂' ρ₂)
    (ψ : CoeffHom (MonoidHom.id G₁) ρ₁ ρ₂) (ψ' : CoeffHom (MonoidHom.id G₂) ρ₁' ρ₂')
    (h : ∀ m, φ₂.toLinearMap (ψ'.toLinearMap m) = ψ.toLinearMap (φ₁.toLinearMap m)) (n : ℕ) :
    nerveCoeffMap 𝒰 A' B' ψ' n ≫ nerveMap hp hA hB φ₂ n =
      nerveMap hp hA hB φ₁ n ≫ nerveCoeffMap 𝒱 A B ψ n :=
  coeffTupleMap_naturality α (Prod.map p α) hp.map_borelVertex_smul (hp.carries hA)
    (hp.carries hB) φ₁.toLinearMap φ₁.map_smul' φ₂.toLinearMap φ₂.map_smul' ψ.toLinearMap
    ψ.map_smul' ψ'.toLinearMap ψ'.map_smul' h n

/-- **Short exact sequences of representations**. -/
structure CoeffExact {G : Type} [Group G] {ρ₁ : Representation R G M₁}
    {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
    (i : CoeffHom (MonoidHom.id G) ρ₁ ρ₂) (q : CoeffHom (MonoidHom.id G) ρ₂ ρ₃) : Prop where
  /-- The first map is injective. -/
  injective : Function.Injective i.toLinearMap
  /-- The sequence is exact in the middle. -/
  exact : Function.Exact i.toLinearMap q.toLinearMap
  /-- The second map is surjective. -/
  surjective : Function.Surjective q.toLinearMap

/-- **The connecting map of coefficients on the Borel nerves**, for invariant `A` and `B`. -/
abbrev nerveCoeffConnecting {G : Type} [Group G] [MulAction G X] (𝒰 : GCovering G X)
    {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
    {i : CoeffHom (MonoidHom.id G) ρ₁ ρ₂} {q : CoeffHom (MonoidHom.id G) ρ₂ ρ₃}
    (h : CoeffExact i q) (hA : ∀ g : G, g • A ⊆ A) (hB : ∀ g : G, g • B ⊆ B) (n : ℕ) :
    nerveCohomology 𝒰 A B ρ₃ n ⟶ nerveCohomology 𝒰 A B ρ₁ (n + 1) :=
  coeffConnecting (K := borelNerve 𝒰 A) (L := borelNerve 𝒰 B) i.toLinearMap i.map_smul'
    q.toLinearMap q.map_smul' h.injective h.exact h.surjective
    (fun g _ _ => spans_borelNerve_smul hA g) (fun g _ _ => spans_borelNerve_smul hB g)
    (fun g _ w _ _ h => (borelVertex_smul_eq_iff g (w 0)).1 (congrFun h 0)) n

/-- The connecting maps of coefficients commute with the maps of Borel projections. -/
theorem nerveMap_coeffConnecting (hp : IsBorelProjection α f 𝒱 𝒰 p)
    {i : CoeffHom (MonoidHom.id G₁) ρ₁ ρ₂} {q : CoeffHom (MonoidHom.id G₁) ρ₂ ρ₃}
    {i' : CoeffHom (MonoidHom.id G₂) ρ₁' ρ₂'} {q' : CoeffHom (MonoidHom.id G₂) ρ₂' ρ₃'}
    (h : CoeffExact i q) (h' : CoeffExact i' q') (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    (hAinv : ∀ g : G₁, g • A ⊆ A) (hBinv : ∀ g : G₁, g • B ⊆ B)
    (hAinv' : ∀ g : G₂, g • A' ⊆ A') (hBinv' : ∀ g : G₂, g • B' ⊆ B') (φ₁ : CoeffHom α ρ₁' ρ₁)
    (φ₂ : CoeffHom α ρ₂' ρ₂) (φ₃ : CoeffHom α ρ₃' ρ₃)
    (h₁₂ : ∀ m, φ₂.toLinearMap (i'.toLinearMap m) = i.toLinearMap (φ₁.toLinearMap m))
    (h₂₃ : ∀ m, φ₃.toLinearMap (q'.toLinearMap m) = q.toLinearMap (φ₂.toLinearMap m)) (n : ℕ) :
    nerveCoeffConnecting 𝒰 h' hAinv' hBinv' n ≫ nerveMap hp hA hB φ₁ (n + 1) =
      nerveMap hp hA hB φ₃ n ≫ nerveCoeffConnecting 𝒱 h hAinv hBinv n :=
  coeffConnecting_naturality i.toLinearMap i.map_smul' q.toLinearMap q.map_smul' i'.toLinearMap
    i'.map_smul' q'.toLinearMap q'.map_smul' h.injective h.exact h.surjective h'.injective
    h'.exact h'.surjective (fun g _ _ => spans_borelNerve_smul hAinv g)
    (fun g _ _ => spans_borelNerve_smul hBinv g)
    (fun g _ w _ _ h => (borelVertex_smul_eq_iff g (w 0)).1 (congrFun h 0))
    (fun g _ _ => spans_borelNerve_smul hAinv' g) (fun g _ _ => spans_borelNerve_smul hBinv' g)
    (fun g _ w _ _ h => (borelVertex_smul_eq_iff g (w 0)).1 (congrFun h 0)) α (Prod.map p α)
    hp.map_borelVertex_smul (hp.carries hA) (hp.carries hB) φ₁.toLinearMap φ₁.map_smul'
    φ₂.toLinearMap φ₂.map_smul' φ₃.toLinearMap φ₃.map_smul' h₁₂ h₂₃ n

end NerveNaturality

section Restriction

variable {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R} {A A' B B' C : Set X}
  (ρ : Representation R G M) (n : ℕ)

/-- Restriction on the cohomology of the Borel nerves, natural in the covering. -/
def cohomologyInDiagramRestrict (hA : A' ⊆ A) (hB : B' ⊆ B) :
    cohomologyInDiagram A B ρ n ⟶ cohomologyInDiagram A' B' ρ n where
  app 𝒰 := restrictCohomology ρ (borelNerve_mono 𝒰 hA) (borelNerve_mono 𝒰 hB) n
  naturality _ _ h := (nerveMap_restrict (isBorelProjection_projection (leOfHom h)) subset_rfl
    subset_rfl subset_rfl subset_rfl (CoeffHom.id ρ) hA hB hA hB n).symm

/-- **Restriction to smaller subsets**: the map `Ȟⁿ_G(A, B; ρ) → Ȟⁿ_G(A', B'; ρ)` for `A' ⊆ A`
and `B' ⊆ B`, all formed in `X`. -/
def cohomologyInRestrict (hA : A' ⊆ A) (hB : B' ⊆ B) :
    cohomologyIn A B ρ n ⟶ cohomologyIn A' B' ρ n :=
  colimMap (cohomologyInDiagramRestrict ρ n hA hB)

variable {ρ n}

@[reassoc]
theorem toCohomologyIn_restrict (hA : A' ⊆ A) (hB : B' ⊆ B) (𝒰 : GCovering G X) :
    toCohomologyIn A B ρ n 𝒰 ≫ cohomologyInRestrict ρ n hA hB =
      restrictCohomology ρ (borelNerve_mono 𝒰 hA) (borelNerve_mono 𝒰 hB) n ≫
        toCohomologyIn A' B' ρ n 𝒰 :=
  ι_colimMap _ _

/-- Restriction to smaller subsets is the map of the identity of `X`. -/
theorem cohomologyInMap_eq_restrict (hA : A' ⊆ A) (hB : B' ⊆ B) :
    cohomologyInMap (MonoidHom.id G) continuous_id (fun _ _ => rfl) hA hB (CoeffHom.id ρ) n =
      cohomologyInRestrict ρ n hA hB :=
  cohomologyIn_hom_ext fun 𝒰 => (toCohomologyIn_cohomologyInMap continuous_id (fun _ _ => rfl)
    (isBorelProjection_id 𝒰) hA hB (CoeffHom.id ρ) n).trans (toCohomologyIn_restrict hA hB 𝒰).symm

end Restriction

section Triple

variable {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R} {A B C : Set X}
  (ρ : Representation R G M) (hBA : B ⊆ A) (hCB : C ⊆ B) (hB : ∀ g : G, g • B ⊆ B) (n : ℕ)

/-- The connecting maps of the Borel nerves, natural in the covering. -/
def cohomologyInDiagramConnecting :
    cohomologyInDiagram B C ρ n ⟶ cohomologyInDiagram A B ρ (n + 1) where
  app 𝒰 := nerveConnecting ρ 𝒰 hBA hCB hB n
  naturality _ _ h := (nerveMap_connecting (isBorelProjection_projection (leOfHom h)) subset_rfl
    subset_rfl subset_rfl (CoeffHom.id ρ) hBA hCB hB hBA hCB hB n).symm

/-- **The connecting map** `δ : Ȟⁿ_G(B, C; ρ) → Ȟⁿ⁺¹_G(A, B; ρ)` of sets `C ⊆ B ⊆ A` with `B`
invariant. -/
def cohomologyInConnecting : cohomologyIn B C ρ n ⟶ cohomologyIn A B ρ (n + 1) :=
  colimMap (cohomologyInDiagramConnecting ρ hBA hCB hB n)

variable {ρ n}

/-- `δ` on the cohomology of the Borel nerves of `𝒰`. -/
@[reassoc]
theorem toCohomologyIn_connecting (𝒰 : GCovering G X) :
    toCohomologyIn B C ρ n 𝒰 ≫ cohomologyInConnecting ρ hBA hCB hB n =
      nerveConnecting ρ 𝒰 hBA hCB hB n ≫ toCohomologyIn A B ρ (n + 1) 𝒰 :=
  ι_colimMap _ _

variable (ρ n)

include hB in
/-- **The exact sequence of a triple**: `Ȟⁿ_G(A, B) → Ȟⁿ_G(A, C) → Ȟⁿ_G(B, C)` is exact. -/
theorem exact_restrict_restrict :
    Function.Exact (cohomologyInRestrict ρ n (subset_refl A) hCB).hom
      (cohomologyInRestrict ρ n hBA (subset_refl C)).hom :=
  exact_colimMap (cohomologyInDiagramRestrict ρ n (subset_refl A) hCB)
    (cohomologyInDiagramRestrict ρ n hBA (subset_refl C))
    fun 𝒰 => exact_triple₂ ρ (borelNerve_mono 𝒰 hBA) (borelNerve_mono 𝒰 hCB)
    (fun g _ _ => spans_borelNerve_smul hB g) n

/-- **The exact sequence of a triple**: `Ȟⁿ_G(A, C) → Ȟⁿ_G(B, C) → Ȟⁿ⁺¹_G(A, B)` is exact. -/
theorem exact_restrict_connecting :
    Function.Exact (cohomologyInRestrict ρ n hBA (subset_refl C)).hom
      (cohomologyInConnecting ρ hBA hCB hB n).hom :=
  exact_colimMap (cohomologyInDiagramRestrict ρ n hBA (subset_refl C))
    (cohomologyInDiagramConnecting ρ hBA hCB hB n)
    fun 𝒰 => exact_triple₃ ρ (borelNerve_mono 𝒰 hBA) (borelNerve_mono 𝒰 hCB)
    (fun g _ _ => spans_borelNerve_smul hB g) n

/-- **The exact sequence of a triple**: `Ȟⁿ_G(B, C) → Ȟⁿ⁺¹_G(A, B) → Ȟⁿ⁺¹_G(A, C)` is exact. -/
theorem exact_connecting_restrict :
    Function.Exact (cohomologyInConnecting ρ hBA hCB hB n).hom
      (cohomologyInRestrict ρ (n + 1) (subset_refl A) hCB).hom :=
  exact_colimMap (cohomologyInDiagramConnecting ρ hBA hCB hB n)
    (cohomologyInDiagramRestrict ρ (n + 1) (subset_refl A) hCB)
    fun 𝒰 => exact_triple₁ ρ (borelNerve_mono 𝒰 hBA) (borelNerve_mono 𝒰 hCB)
    (fun g _ _ => spans_borelNerve_smul hB g) n

end Triple

section TripleNaturality

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G₁ X] [MulAction G₂ Y] {α : G₁ →* G₂} {f : X → Y}
  {R : Type v} [CommRing R] {M₁ M₂ : ModuleCat.{max u v} R} {ρ₁ : Representation R G₁ M₁}
  {ρ₂ : Representation R G₂ M₂} {A B C : Set X} {A' B' C' : Set Y}

/-- **Naturality of the exact sequence of a triple**: `δ` commutes with the maps of an equivariant
map `f` and of equivariant coefficients. -/
theorem cohomologyInConnecting_naturality (hf : Continuous f)
    (hfe : ∀ g x, f (g • x) = α g • f x) (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    (hC : C ⊆ f ⁻¹' C') (φ : CoeffHom α ρ₂ ρ₁) (hBA : B ⊆ A) (hCB : C ⊆ B)
    (hBinv : ∀ g : G₁, g • B ⊆ B) (hBA' : B' ⊆ A') (hCB' : C' ⊆ B')
    (hBinv' : ∀ g : G₂, g • B' ⊆ B') (n : ℕ) :
    cohomologyInConnecting ρ₂ hBA' hCB' hBinv' n ≫ cohomologyInMap α hf hfe hA hB φ (n + 1) =
      cohomologyInMap α hf hfe hB hC φ n ≫ cohomologyInConnecting ρ₁ hBA hCB hBinv n := by
  refine cohomologyIn_hom_ext fun 𝒰 => ?_
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong hf hfe 𝒰
  rw [toCohomologyIn_connecting_assoc, toCohomologyIn_cohomologyInMap hf hfe hp,
    toCohomologyIn_cohomologyInMap_assoc hf hfe hp, toCohomologyIn_connecting, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ _) (nerveMap_connecting hp hA hB hC φ hBA hCB hBinv hBA' hCB' hBinv' n)

/-- Restriction commutes with the maps of equivariant maps. -/
theorem cohomologyInRestrict_naturality {A₀ B₀ : Set X} {A₀' B₀' : Set Y} (hf : Continuous f)
    (hfe : ∀ g x, f (g • x) = α g • f x) (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    (hA₀ : A₀ ⊆ f ⁻¹' A₀') (hB₀ : B₀ ⊆ f ⁻¹' B₀') (φ : CoeffHom α ρ₂ ρ₁) (h₁ : A₀ ⊆ A)
    (h₂ : B₀ ⊆ B) (h₁' : A₀' ⊆ A') (h₂' : B₀' ⊆ B') (n : ℕ) :
    cohomologyInRestrict ρ₂ n h₁' h₂' ≫ cohomologyInMap α hf hfe hA₀ hB₀ φ n =
      cohomologyInMap α hf hfe hA hB φ n ≫ cohomologyInRestrict ρ₁ n h₁ h₂ := by
  refine cohomologyIn_hom_ext fun 𝒰 => ?_
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong hf hfe 𝒰
  rw [toCohomologyIn_restrict_assoc, toCohomologyIn_cohomologyInMap hf hfe hp,
    toCohomologyIn_cohomologyInMap_assoc hf hfe hp, toCohomologyIn_restrict, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ _) (nerveMap_restrict hp hA hB hA₀ hB₀ φ h₁ h₂ h₁' h₂' n)

end TripleNaturality

section Pair

variable {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R} {A : Set X}
  (ρ : Representation R G M) (hA : ∀ g : G, g • A ⊆ A) (n : ℕ)

include hA in
/-- **The exact sequence of a `G`-pair `(X, A)`**: `Ȟⁿ_G(X, A) → Ȟⁿ_G(X) → Ȟⁿ_G(A)` is exact,
where the cohomology of `A` is formed in `X`. -/
theorem exact_pair₂ :
    Function.Exact (cohomologyInRestrict ρ n (subset_refl Set.univ) (Set.empty_subset A)).hom
      (cohomologyInRestrict ρ n (Set.subset_univ A) (subset_refl ∅)).hom :=
  exact_restrict_restrict ρ (Set.subset_univ A) (Set.empty_subset A) hA n

/-- **The exact sequence of a `G`-pair `(X, A)`**: `Ȟⁿ_G(X) → Ȟⁿ_G(A) → Ȟⁿ⁺¹_G(X, A)` is
exact. -/
theorem exact_pair₃ :
    Function.Exact (cohomologyInRestrict ρ n (Set.subset_univ A) (subset_refl ∅)).hom
      (cohomologyInConnecting ρ (Set.subset_univ A) (Set.empty_subset A) hA n).hom :=
  exact_restrict_connecting ρ (Set.subset_univ A) (Set.empty_subset A) hA n

/-- **The exact sequence of a `G`-pair `(X, A)`**: `Ȟⁿ_G(A) → Ȟⁿ⁺¹_G(X, A) → Ȟⁿ⁺¹_G(X)` is
exact. -/
theorem exact_pair₁ :
    Function.Exact (cohomologyInConnecting ρ (Set.subset_univ A) (Set.empty_subset A) hA n).hom
      (cohomologyInRestrict ρ (n + 1) (subset_refl Set.univ) (Set.empty_subset A)).hom :=
  exact_connecting_restrict ρ (Set.subset_univ A) (Set.empty_subset A) hA n

end Pair

section Coefficients

variable {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R} {ρ₁ : Representation R G M₁}
  {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃} (A B : Set X)

/-- Change of coefficients on the cohomology of the Borel nerves, natural in the covering. -/
def coeffDiagramMap (φ : CoeffHom (MonoidHom.id G) ρ₁ ρ₂) (n : ℕ) :
    cohomologyInDiagram A B ρ₁ n ⟶ cohomologyInDiagram A B ρ₂ n where
  app 𝒰 := nerveCoeffMap 𝒰 A B φ n
  naturality _ _ h := (nerveMap_coeffMap (isBorelProjection_projection (leOfHom h)) subset_rfl
    subset_rfl (CoeffHom.id ρ₁) (CoeffHom.id ρ₂) φ φ (fun _ => rfl) n).symm

/-- **Change of coefficients** `Ȟⁿ_G(A, B; ρ₁) → Ȟⁿ_G(A, B; ρ₂)` for an equivariant linear
map. -/
def coeffCohomologyMap (φ : CoeffHom (MonoidHom.id G) ρ₁ ρ₂) (n : ℕ) :
    cohomologyIn A B ρ₁ n ⟶ cohomologyIn A B ρ₂ n :=
  colimMap (coeffDiagramMap A B φ n)

variable {A B}

@[reassoc]
theorem toCohomologyIn_coeffCohomologyMap (φ : CoeffHom (MonoidHom.id G) ρ₁ ρ₂) (n : ℕ)
    (𝒰 : GCovering G X) :
    toCohomologyIn A B ρ₁ n 𝒰 ≫ coeffCohomologyMap A B φ n =
      nerveCoeffMap 𝒰 A B φ n ≫ toCohomologyIn A B ρ₂ n 𝒰 :=
  ι_colimMap _ _

/-- Change of coefficients is the map of the identity of `X`. -/
theorem cohomologyInMap_eq_coeffCohomologyMap (φ : CoeffHom (MonoidHom.id G) ρ₁ ρ₂) (n : ℕ) :
    cohomologyInMap (MonoidHom.id G) continuous_id (fun _ _ => rfl) (subset_refl A)
      (subset_refl B) φ n = coeffCohomologyMap A B φ n :=
  cohomologyIn_hom_ext fun 𝒰 => (toCohomologyIn_cohomologyInMap continuous_id (fun _ _ => rfl)
    (isBorelProjection_id 𝒰) (subset_refl A) (subset_refl B) φ n).trans
      (toCohomologyIn_coeffCohomologyMap φ n 𝒰).symm

variable (A B)
variable {i : CoeffHom (MonoidHom.id G) ρ₁ ρ₂} {q : CoeffHom (MonoidHom.id G) ρ₂ ρ₃}
  (h : CoeffExact i q) (hA : ∀ g : G, g • A ⊆ A) (hB : ∀ g : G, g • B ⊆ B)

/-- The connecting maps of the coefficients on the cohomology of the Borel nerves, natural in the
covering. -/
def coeffDiagramConnecting (n : ℕ) :
    cohomologyInDiagram A B ρ₃ n ⟶ cohomologyInDiagram A B ρ₁ (n + 1) where
  app 𝒰 := nerveCoeffConnecting 𝒰 h hA hB n
  naturality _ _ hle := (nerveMap_coeffConnecting (isBorelProjection_projection (leOfHom hle)) h h
    subset_rfl subset_rfl hA hB hA hB (CoeffHom.id ρ₁) (CoeffHom.id ρ₂) (CoeffHom.id ρ₃)
    (fun _ => rfl) (fun _ => rfl) n).symm

/-- **The connecting map of a short exact sequence of representations**
`0 → ρ₁ → ρ₂ → ρ₃ → 0`: `Ȟⁿ_G(A, B; ρ₃) → Ȟⁿ⁺¹_G(A, B; ρ₁)`, for invariant `A` and `B`. -/
def coeffCohomologyConnecting (n : ℕ) :
    cohomologyIn A B ρ₃ n ⟶ cohomologyIn A B ρ₁ (n + 1) :=
  colimMap (coeffDiagramConnecting A B h hA hB n)

variable {A B}

@[reassoc]
theorem toCohomologyIn_coeffConnecting (n : ℕ) (𝒰 : GCovering G X) :
    toCohomologyIn A B ρ₃ n 𝒰 ≫ coeffCohomologyConnecting A B h hA hB n =
      nerveCoeffConnecting 𝒰 h hA hB n ≫
        toCohomologyIn A B ρ₁ (n + 1) 𝒰 :=
  ι_colimMap _ _

include h hA hB

/-- **The exact sequence of coefficients**: `Ȟⁿ_G(ρ₁) → Ȟⁿ_G(ρ₂) → Ȟⁿ_G(ρ₃)` is exact. -/
theorem exact_coeff_coeff (n : ℕ) :
    Function.Exact (coeffCohomologyMap A B i n).hom (coeffCohomologyMap A B q n).hom :=
  exact_colimMap (coeffDiagramMap A B i n)
    (coeffDiagramMap A B q n) fun _ => exact_coeff₂ _ _ _ _ h.injective h.exact h.surjective
    (fun g _ _ => spans_borelNerve_smul hA g) (fun g _ _ => spans_borelNerve_smul hB g)
    (fun g _ w _ _ h => (borelVertex_smul_eq_iff g (w 0)).1 (congrFun h 0)) n

/-- **The exact sequence of coefficients**: `Ȟⁿ_G(ρ₂) → Ȟⁿ_G(ρ₃) → Ȟⁿ⁺¹_G(ρ₁)` is exact. -/
theorem exact_coeff_connecting (n : ℕ) :
    Function.Exact (coeffCohomologyMap A B q n).hom
      (coeffCohomologyConnecting A B h hA hB n).hom :=
  exact_colimMap (coeffDiagramMap A B q n)
    (coeffDiagramConnecting A B h hA hB n)
    fun _ => exact_coeff₃ _ _ _ _ h.injective h.exact h.surjective
    (fun g _ _ => spans_borelNerve_smul hA g) (fun g _ _ => spans_borelNerve_smul hB g)
    (fun g _ w _ _ h => (borelVertex_smul_eq_iff g (w 0)).1 (congrFun h 0)) n

/-- **The exact sequence of coefficients**: `Ȟⁿ_G(ρ₃) → Ȟⁿ⁺¹_G(ρ₁) → Ȟⁿ⁺¹_G(ρ₂)` is exact. -/
theorem exact_connecting_coeff (n : ℕ) :
    Function.Exact (coeffCohomologyConnecting A B h hA hB n).hom
      (coeffCohomologyMap A B i (n + 1)).hom :=
  exact_colimMap (coeffDiagramConnecting A B h hA hB n)
    (coeffDiagramMap A B i (n + 1)) fun _ => exact_coeff₁ _ _ _ _ h.injective h.exact h.surjective
    (fun g _ _ => spans_borelNerve_smul hA g) (fun g _ _ => spans_borelNerve_smul hB g)
    (fun g _ w _ _ h => (borelVertex_smul_eq_iff g (w 0)).1 (congrFun h 0)) n

end Coefficients

end TopComb.CechBorel
