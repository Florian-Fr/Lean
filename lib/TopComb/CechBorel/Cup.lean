module

public import TopComb.CechBorel.TupleCup
public import TopComb.CechBorel.Sequence

@[expose] public section

/-!
# Cup products in Čech–Borel cohomology

A pairing `μ : M₁ × M₂ → M₃` of representations of `G` induces the products
`Ȟᵖ_G(A, B₁; ρ₁) × Ȟ^q_G(A, B₂; ρ₂) → Ȟⁿ_G(A, B₃; ρ₃)`, `p + q = n`, for `B₃ ⊆ B₁ ∪ B₂`
(`CechBorel.cup`), hence in particular for `B₂ = ∅` and for `B₁ = B₂ = B₃`. On the Borel nerves they
are the Alexander–Whitney products of cochains, which are compatible with projections.

* `CechBorel.cup_toCohomologyIn`: the product on the classes of a covering.
* `CechBorel.cohomologyInMap_cup`: naturality in maps equivariant along a homomorphism of groups.
* `CechBorel.cup_assoc`, `CechBorel.one_cup`, `CechBorel.cup_one`: associativity and unit.

With `ρ₁` the trivial representation on the ring and `X` replaced by a point, these products contain
the structure of the cohomology of `BG` as a ring and of `Ȟ_G^*(X, A)` as a module over it.
-/

noncomputable section

open CategoryTheory Limits TopComb.Smith TopComb.Cech TopComb.Cech.GCovering

namespace TopComb.CechBorel

universe u v

/-- Tuples of `N(𝒰|B₃)`, `B₃ ⊆ B₁ ∪ B₂`, are tuples of `N(𝒰|B₁)` or of `N(𝒰|B₂)`. -/
theorem cupSpans_borelNerve {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
    (𝒰 : GCovering G X) {B₁ B₂ B₃ : Set X} (hB : B₃ ⊆ B₁ ∪ B₂) :
    CupSpans (borelNerve 𝒰 B₁) (borelNerve 𝒰 B₂) (borelNerve 𝒰 B₃) := by
  intro n w hw
  obtain ⟨x, hx, h⟩ := spans_borelNerve.1 hw
  exact (hB hx).imp (fun hx => spans_borelNerve.2 ⟨x, hx, h⟩)
    fun hx => spans_borelNerve.2 ⟨x, hx, h⟩

section Nerve

variable {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R} {ρ₁ : Representation R G M₁}
  {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃} {A B₁ B₂ B₃ : Set X}

/-- **The product in the cohomology of a Borel nerve.** -/
def nerveCup (μ : CoeffPairing ρ₁ ρ₂ ρ₃) (𝒰 : GCovering G X) (A : Set X) (hB : B₃ ⊆ B₁ ∪ B₂)
    {p q n : ℕ} (h : p + q = n) :
    nerveCohomology 𝒰 A B₁ ρ₁ p →ₗ[R] nerveCohomology 𝒰 A B₂ ρ₂ q →ₗ[R]
      nerveCohomology 𝒰 A B₃ ρ₃ n :=
  tupleCohomologyCup (K := borelNerve 𝒰 A) μ (cupSpans_borelNerve 𝒰 hB) h

end Nerve

section Naturality

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G₁ X] [MulAction G₂ Y] {α : G₁ →* G₂} {f : X → Y}
  {R : Type v} [CommRing R] {M₁ M₂ M₃ M₁' M₂' M₃' : ModuleCat.{max u v} R}
  {ρ₁ : Representation R G₁ M₁} {ρ₂ : Representation R G₁ M₂} {ρ₃ : Representation R G₁ M₃}
  {ρ₁' : Representation R G₂ M₁'} {ρ₂' : Representation R G₂ M₂'}
  {ρ₃' : Representation R G₂ M₃'} {A B₁ B₂ B₃ : Set X} {A' B₁' B₂' B₃' : Set Y}

/-- **Products are compatible with Borel projections.** -/
theorem nerveMap_nerveCup {𝒱 : GCovering G₁ X} {𝒰 : GCovering G₂ Y} {r : 𝒱.Vertex → 𝒰.Vertex}
    (hr : IsBorelProjection α f 𝒱 𝒰 r) (μ : CoeffPairing ρ₁ ρ₂ ρ₃)
    (μ' : CoeffPairing ρ₁' ρ₂' ρ₃') (hB : B₃ ⊆ B₁ ∪ B₂) (hB' : B₃' ⊆ B₁' ∪ B₂')
    (hA : A ⊆ f ⁻¹' A') (h₁ : B₁ ⊆ f ⁻¹' B₁') (h₂ : B₂ ⊆ f ⁻¹' B₂') (h₃ : B₃ ⊆ f ⁻¹' B₃')
    (φ₁ : CoeffHom α ρ₁' ρ₁) (φ₂ : CoeffHom α ρ₂' ρ₂) (φ₃ : CoeffHom α ρ₃' ρ₃)
    (hμ : ∀ a b, φ₃.toLinearMap (μ'.toLinearMap a b) =
      μ.toLinearMap (φ₁.toLinearMap a) (φ₂.toLinearMap b))
    {p q n : ℕ} (h : p + q = n) (x : nerveCohomology 𝒰 A' B₁' ρ₁' p)
    (y : nerveCohomology 𝒰 A' B₂' ρ₂' q) :
    (nerveMap hr hA h₃ φ₃ n).hom (nerveCup μ' 𝒰 A' hB' h x y) =
      nerveCup μ 𝒱 A hB h ((nerveMap hr hA h₁ φ₁ p).hom x) ((nerveMap hr hA h₂ φ₂ q).hom y) :=
  tupleCohomologyCup_naturality μ (cupSpans_borelNerve 𝒱 hB) μ' (cupSpans_borelNerve 𝒰 hB') α
    (Prod.map r α) hr.map_borelVertex_smul (hr.carries hA) (hr.carries h₁) (hr.carries h₂)
    (hr.carries h₃) φ₁.toLinearMap φ₁.map_smul' φ₂.toLinearMap φ₂.map_smul' φ₃.toLinearMap
    φ₃.map_smul' hμ h x y

end Naturality

section Cup

variable {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R} {ρ₁ : Representation R G M₁}
  {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃} {A B₁ B₂ B₃ : Set X}

theorem cohomologyInDiagram_map_nerveCup (μ : CoeffPairing ρ₁ ρ₂ ρ₃) (hB : B₃ ⊆ B₁ ∪ B₂)
    {p q n : ℕ} (h : p + q = n) {𝒰 𝒱 : GCovering G X} (g : 𝒰 ⟶ 𝒱)
    (x : (cohomologyInDiagram A B₁ ρ₁ p).obj 𝒰) (y : (cohomologyInDiagram A B₂ ρ₂ q).obj 𝒰) :
    ((cohomologyInDiagram A B₃ ρ₃ n).map g).hom (nerveCup μ 𝒰 A hB h x y) =
      nerveCup μ 𝒱 A hB h (((cohomologyInDiagram A B₁ ρ₁ p).map g).hom x)
        (((cohomologyInDiagram A B₂ ρ₂ q).map g).hom y) :=
  nerveMap_nerveCup (isBorelProjection_projection (leOfHom g)) μ μ hB hB subset_rfl subset_rfl
    subset_rfl subset_rfl (CoeffHom.id ρ₁) (CoeffHom.id ρ₂) (CoeffHom.id ρ₃) (fun _ _ => rfl) h x y

/-- **The cup product in Čech–Borel cohomology**
`Ȟᵖ_G(A, B₁; ρ₁) × Ȟ^q_G(A, B₂; ρ₂) → Ȟⁿ_G(A, B₃; ρ₃)`, `p + q = n`, `B₃ ⊆ B₁ ∪ B₂`. -/
def cup (μ : CoeffPairing ρ₁ ρ₂ ρ₃) (A : Set X) (hB : B₃ ⊆ B₁ ∪ B₂) {p q n : ℕ} (h : p + q = n) :
    cohomologyIn A B₁ ρ₁ p →ₗ[R] cohomologyIn A B₂ ρ₂ q →ₗ[R] cohomologyIn A B₃ ρ₃ n :=
  colimitPairing (F₁ := cohomologyInDiagram A B₁ ρ₁ p) (F₂ := cohomologyInDiagram A B₂ ρ₂ q)
    (F₃ := cohomologyInDiagram A B₃ ρ₃ n) (fun 𝒰 => nerveCup μ 𝒰 A hB h)
    fun _ _ g x y => (cohomologyInDiagram_map_nerveCup μ hB h g x y).symm

/-- **The product of two classes of a covering.** -/
theorem cup_toCohomologyIn (μ : CoeffPairing ρ₁ ρ₂ ρ₃) (hB : B₃ ⊆ B₁ ∪ B₂) {p q n : ℕ}
    (h : p + q = n) (𝒰 : GCovering G X) (x : nerveCohomology 𝒰 A B₁ ρ₁ p)
    (y : nerveCohomology 𝒰 A B₂ ρ₂ q) :
    cup μ A hB h ((toCohomologyIn A B₁ ρ₁ p 𝒰).hom x) ((toCohomologyIn A B₂ ρ₂ q 𝒰).hom y) =
      (toCohomologyIn A B₃ ρ₃ n 𝒰).hom (nerveCup μ 𝒰 A hB h x y) :=
  colimitPairing_ι (F₁ := cohomologyInDiagram A B₁ ρ₁ p) (F₂ := cohomologyInDiagram A B₂ ρ₂ q)
    (F₃ := cohomologyInDiagram A B₃ ρ₃ n) (fun 𝒰 => nerveCup μ 𝒰 A hB h)
    (fun _ _ g x y => (cohomologyInDiagram_map_nerveCup μ hB h g x y).symm) 𝒰 x y

/-- A class of a covering is a class of every refinement. -/
theorem exists_toCohomologyIn_eq_of_refines {M : ModuleCat.{max u v} R} {ρ : Representation R G M}
    {B : Set X} {n : ℕ} {𝒰 𝒱 : GCovering G X} (h : 𝒱.Refines 𝒰) (x : nerveCohomology 𝒰 A B ρ n) :
    ∃ y : nerveCohomology 𝒱 A B ρ n,
      (toCohomologyIn A B ρ n 𝒱).hom y = (toCohomologyIn A B ρ n 𝒰).hom x :=
  ⟨_, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (nerveMap_toCohomologyIn h (isBorelProjection_projection h) subset_rfl subset_rfl)) x⟩

/-- **Two classes come from a common covering.** -/
theorem exists_toCohomologyIn_eq₂ {p q : ℕ} (x : cohomologyIn A B₁ ρ₁ p)
    (y : cohomologyIn A B₂ ρ₂ q) :
    ∃ (𝒰 : GCovering G X) (x' : nerveCohomology 𝒰 A B₁ ρ₁ p) (y' : nerveCohomology 𝒰 A B₂ ρ₂ q),
      (toCohomologyIn A B₁ ρ₁ p 𝒰).hom x' = x ∧ (toCohomologyIn A B₂ ρ₂ q 𝒰).hom y' = y := by
  obtain ⟨𝒰, x₀, rfl⟩ := exists_toCohomologyIn_eq x
  obtain ⟨𝒱, y₀, rfl⟩ := exists_toCohomologyIn_eq y
  obtain ⟨x', hx⟩ := exists_toCohomologyIn_eq_of_refines (inf_refines_left 𝒰 𝒱) x₀
  obtain ⟨y', hy⟩ := exists_toCohomologyIn_eq_of_refines (inf_refines_right 𝒰 𝒱) y₀
  exact ⟨_, x', y', hx, hy⟩

end Cup

section CupNaturality

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G₁ X] [MulAction G₂ Y] {α : G₁ →* G₂} {f : X → Y}
  {R : Type v} [CommRing R] {M₁ M₂ M₃ M₁' M₂' M₃' : ModuleCat.{max u v} R}
  {ρ₁ : Representation R G₁ M₁} {ρ₂ : Representation R G₁ M₂} {ρ₃ : Representation R G₁ M₃}
  {ρ₁' : Representation R G₂ M₁'} {ρ₂' : Representation R G₂ M₂'}
  {ρ₃' : Representation R G₂ M₃'} {A B₁ B₂ B₃ : Set X} {A' B₁' B₂' B₃' : Set Y}

/-- **Naturality of the product**: `f^*(x ∪ y) = f^*x ∪ f^*y` for a map `f` equivariant along
`α : G₁ → G₂` and compatible pairings of the coefficients. -/
theorem cohomologyInMap_cup (hf : Continuous f) (hfe : ∀ g x, f (g • x) = α g • f x)
    (μ : CoeffPairing ρ₁ ρ₂ ρ₃) (μ' : CoeffPairing ρ₁' ρ₂' ρ₃') (hB : B₃ ⊆ B₁ ∪ B₂)
    (hB' : B₃' ⊆ B₁' ∪ B₂') (hA : A ⊆ f ⁻¹' A') (h₁ : B₁ ⊆ f ⁻¹' B₁') (h₂ : B₂ ⊆ f ⁻¹' B₂')
    (h₃ : B₃ ⊆ f ⁻¹' B₃') (φ₁ : CoeffHom α ρ₁' ρ₁) (φ₂ : CoeffHom α ρ₂' ρ₂)
    (φ₃ : CoeffHom α ρ₃' ρ₃) (hμ : ∀ a b, φ₃.toLinearMap (μ'.toLinearMap a b) =
      μ.toLinearMap (φ₁.toLinearMap a) (φ₂.toLinearMap b))
    {p q n : ℕ} (h : p + q = n) (x : cohomologyIn A' B₁' ρ₁' p) (y : cohomologyIn A' B₂' ρ₂' q) :
    (cohomologyInMap α hf hfe hA h₃ φ₃ n).hom (cup μ' A' hB' h x y) =
      cup μ A hB h ((cohomologyInMap α hf hfe hA h₁ φ₁ p).hom x)
        ((cohomologyInMap α hf hfe hA h₂ φ₂ q).hom y) := by
  obtain ⟨𝒰, x, y, rfl, rfl⟩ := exists_toCohomologyIn_eq₂ x y
  obtain ⟨r, hr⟩ := exists_isBorelProjection_comapAlong hf hfe 𝒰
  have e₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_cohomologyInMap hf hfe hr hA h₁ φ₁ p)) x
  have e₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_cohomologyInMap hf hfe hr hA h₂ φ₂ q)) y
  have e₃ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_cohomologyInMap hf hfe hr hA h₃ φ₃ n)) (nerveCup μ' 𝒰 A' hB' h x y)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    at e₁ e₂ e₃
  rw [cup_toCohomologyIn, e₁, e₂, e₃, cup_toCohomologyIn,
    nerveMap_nerveCup hr μ μ' hB hB' hA h₁ h₂ h₃ φ₁ φ₂ φ₃ hμ]

end CupNaturality

section Ring

variable {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R] {M₁ M₂ M₃ M₁₂ M₂₃ M₁₂₃ : ModuleCat.{max u v} R}
  {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
  {ρ₁₂ : Representation R G M₁₂} {ρ₂₃ : Representation R G M₂₃} {ρ₁₂₃ : Representation R G M₁₂₃}
  {A B₁ B₂ B₃ B₁₂ B₂₃ B₁₂₃ : Set X}

/-- **Associativity of the product.** -/
theorem cup_assoc (μ₁₂ : CoeffPairing ρ₁ ρ₂ ρ₁₂) (μ : CoeffPairing ρ₁₂ ρ₃ ρ₁₂₃)
    (μ₂₃ : CoeffPairing ρ₂ ρ₃ ρ₂₃) (μ' : CoeffPairing ρ₁ ρ₂₃ ρ₁₂₃)
    (hμ : ∀ a b c, μ.toLinearMap (μ₁₂.toLinearMap a b) c =
      μ'.toLinearMap a (μ₂₃.toLinearMap b c))
    (h₁₂ : B₁₂ ⊆ B₁ ∪ B₂) (h₁₂₃ : B₁₂₃ ⊆ B₁₂ ∪ B₃) (h₂₃ : B₂₃ ⊆ B₂ ∪ B₃)
    (h₁₂₃' : B₁₂₃ ⊆ B₁ ∪ B₂₃) {p q r m s n : ℕ} (hm : p + q = m) (hn : m + r = n)
    (hs : q + r = s) (hn' : p + s = n) (x : cohomologyIn A B₁ ρ₁ p) (y : cohomologyIn A B₂ ρ₂ q)
    (z : cohomologyIn A B₃ ρ₃ r) :
    cup μ A h₁₂₃ hn (cup μ₁₂ A h₁₂ hm x y) z = cup μ' A h₁₂₃' hn' x (cup μ₂₃ A h₂₃ hs y z) := by
  obtain ⟨𝒰, x, y, rfl, rfl⟩ := exists_toCohomologyIn_eq₂ x y
  obtain ⟨𝒱, z, rfl⟩ := exists_toCohomologyIn_eq z
  obtain ⟨x', hx⟩ := exists_toCohomologyIn_eq_of_refines (inf_refines_left 𝒰 𝒱) x
  obtain ⟨y', hy⟩ := exists_toCohomologyIn_eq_of_refines (inf_refines_left 𝒰 𝒱) y
  obtain ⟨z', hz⟩ := exists_toCohomologyIn_eq_of_refines (inf_refines_right 𝒰 𝒱) z
  rw [← hx, ← hy, ← hz, cup_toCohomologyIn, cup_toCohomologyIn, cup_toCohomologyIn,
    cup_toCohomologyIn]
  exact congrArg _ (tupleCohomologyCup_assoc μ₁₂ μ μ₂₃ μ' hμ _ _ _ _ hm hn hs hn' x' y' z')

variable {M : ModuleCat.{max u v} R} {ρ : Representation R G M} {B : Set X}

theorem not_spans_borelNerve_empty (𝒰 : GCovering G X) {n : ℕ}
    {w : Fin (n + 1) → 𝒰.Vertex × G} : ¬ Spans (borelNerve 𝒰 (∅ : Set X)) w :=
  fun h => let ⟨_, hx, _⟩ := spans_borelNerve.1 h; hx

/-- **The constant class** `m ∈ Ȟ⁰_G(A, ∅; ρ)` of an invariant element `m` of the coefficients, on
the covering `𝒰`. -/
def constClass (A : Set X) (m : M) (hm : ∀ g, ρ g m = m) (𝒰 : GCovering G X) :
    nerveCohomology 𝒰 A ∅ ρ 0 :=
  cocycleClass (borelNerve 𝒰 A) (borelNerve 𝒰 ∅) ρ 0
    (constCocycle (not_spans_borelNerve_empty 𝒰) m hm)

/-- The covering of `X` by `X` alone. -/
def topCovering (G : Type) (X : Type u) [Group G] [MulAction G X] [TopologicalSpace X] :
    GCovering G X where
  sets := {Set.univ}
  isOpen := by
    rintro _ rfl
    exact isOpen_univ
  sUnion_eq := Set.sUnion_singleton _
  smul_mem := by
    rintro g _ rfl
    exact Set.smul_set_univ
  eq_of_inter := by
    rintro g _ rfl -
    exact Set.smul_set_univ

/-- **The unit classes** `m ∈ Ȟ⁰_G(A, ∅; ρ)` for the invariant elements `m` of the coefficients. -/
def unitClass (A : Set X) (m : M) (hm : ∀ g, ρ g m = m) : cohomologyIn A ∅ ρ 0 :=
  (toCohomologyIn A ∅ ρ 0 (topCovering G X)).hom (constClass A m hm _)

theorem nerveMap_constClass {G₁ G₂ : Type} [Group G₁] [Group G₂] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G₁ X] [MulAction G₂ Y] {α : G₁ →* G₂}
    {f : X → Y} {N₁ N₂ : ModuleCat.{max u v} R} {σ₁ : Representation R G₁ N₁}
    {σ₂ : Representation R G₂ N₂} {𝒱 : GCovering G₁ X} {𝒰 : GCovering G₂ Y}
    {r : 𝒱.Vertex → 𝒰.Vertex} (hr : IsBorelProjection α f 𝒱 𝒰 r) {A : Set X} {A' : Set Y}
    (hA : A ⊆ f ⁻¹' A') (h₀ : (∅ : Set X) ⊆ f ⁻¹' ∅) (φ : CoeffHom α σ₂ σ₁) (m : N₂)
    (hm : ∀ g, σ₂ g m = m) (hm' : ∀ g, σ₁ g (φ.toLinearMap m) = φ.toLinearMap m) :
    (nerveMap hr hA h₀ φ 0).hom (constClass A' m hm 𝒰) = constClass A (φ.toLinearMap m) hm' 𝒱 :=
  (tupleCohomologyMap_cocycleClass _ _ _ _ _ _ _ _ _).trans rfl

/-- **The unit class on every covering.** -/
theorem toCohomologyIn_constClass (A : Set X) (m : M) (hm : ∀ g, ρ g m = m) (𝒰 : GCovering G X) :
    (toCohomologyIn A ∅ ρ 0 𝒰).hom (constClass A m hm 𝒰) = unitClass A m hm := by
  have h : 𝒰.Refines (topCovering G X) := fun U _ => ⟨_, rfl, Set.subset_univ U⟩
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (nerveMap_toCohomologyIn (A := A)
    (B := ∅) (ρ := ρ) (n := 0) h (isBorelProjection_projection h) subset_rfl subset_rfl))
      (constClass A m hm _)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  exact (congrArg _ (nerveMap_constClass (isBorelProjection_projection h) subset_rfl subset_rfl
    (CoeffHom.id ρ) m hm hm).symm).trans e

/-- **The unit acts as the identity** from the left. -/
theorem one_cup (μ : CoeffPairing ρ₁ ρ ρ) (m : M₁) (hm : ∀ g, ρ₁ g m = m)
    (hμ : ∀ a, μ.toLinearMap m a = a) (hB : B ⊆ ∅ ∪ B) {q : ℕ} (x : cohomologyIn A B ρ q) :
    cup μ A hB (zero_add q) (unitClass A m hm) x = x := by
  obtain ⟨𝒰, x, rfl⟩ := exists_toCohomologyIn_eq x
  rw [← toCohomologyIn_constClass A m hm 𝒰, cup_toCohomologyIn]
  exact congrArg _ (one_tupleCohomologyCup μ (not_spans_borelNerve_empty 𝒰) m hm hμ _ x)

/-- **The unit acts as the identity** from the right. -/
theorem cup_one (μ : CoeffPairing ρ ρ₁ ρ) (m : M₁) (hm : ∀ g, ρ₁ g m = m)
    (hμ : ∀ a, μ.toLinearMap a m = a) (hB : B ⊆ B ∪ ∅) {p : ℕ} (x : cohomologyIn A B ρ p) :
    cup μ A hB (add_zero p) x (unitClass A m hm) = x := by
  obtain ⟨𝒰, x, rfl⟩ := exists_toCohomologyIn_eq x
  rw [← toCohomologyIn_constClass A m hm 𝒰, cup_toCohomologyIn]
  exact congrArg _ (tupleCohomologyCup_one μ (not_spans_borelNerve_empty 𝒰) m hm hμ _ x)

end Ring

end TopComb.CechBorel
