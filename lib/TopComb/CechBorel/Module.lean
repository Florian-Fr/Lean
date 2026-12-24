module

public import TopComb.CechBorel.Cup

@[expose] public section

/-!
# Čech–Borel cohomology as a module over the cohomology of `BG`

The Čech–Borel cohomology of a point is the cohomology of `G`, that is, of the classifying space
`BG`. Its classes act on `Ȟ_G^*(A, B; ρ)` by the cup product with their pullback along `X → pt`
(Bredon, *Introduction to Compact Transformation Groups*, Section VII.1, p. 371).

* `CechBorel.classifyingCohomology G R n`: the groups `Hⁿ(BG; R)`.
* `CechBorel.act`, `CechBorel.act_act`, `CechBorel.one_act`: the action and its laws.
* `CechBorel.cohomologyInMap_act`: maps of `G`-spaces and restrictions are linear.
* `CechBorel.fibreMap`: the map `Ȟⁿ_G(A, B; ρ) → Ȟⁿ(A, B; M)` that forgets the action, the
  restriction to the fibre of `X ×_G EG → BG`, and `CechBorel.fibreMap_cup`: it is multiplicative.
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech

namespace TopComb.CechBorel

universe u v

section Coefficients

variable {G : Type} [Group G] {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}

/-- **The action of the ring on the coefficients** as a pairing `R × M → M`. -/
def scalarPairing (ρ : Representation R G M) :
    CoeffPairing (trivialCoeff G (fieldCoeff.{v, u} R)) ρ ρ where
  toLinearMap := LinearMap.lsmul R M ∘ₗ ULift.moduleEquiv.toLinearMap
  map_smul' g a b := (map_smul (ρ g) a.down b).symm

theorem scalarPairing_apply (ρ : Representation R G M) (a : fieldCoeff.{v, u} R) (m : M) :
    (scalarPairing ρ).toLinearMap a m = a.down • m :=
  rfl

/-- A pairing invariant under `G` is invariant along every homomorphism to `G`. -/
def CoeffPairing.restrict {H : Type} [Group H] (α : H →* G) {M₁ M₂ M₃ : ModuleCat.{max u v} R}
    {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
    (μ : CoeffPairing ρ₁ ρ₂ ρ₃) :
    CoeffPairing (ρ₁.comp α) (ρ₂.comp α) (ρ₃.comp α) :=
  ⟨μ.toLinearMap, fun g => μ.map_smul' (α g)⟩

/-- The coefficients of the group `H`, for a homomorphism `α : H → G`. -/
def CoeffHom.restrict {H : Type} [Group H] (α : H →* G) (ρ : Representation R G M) :
    CoeffHom α ρ (ρ.comp α) :=
  ⟨LinearMap.id, fun _ _ => rfl⟩

end Coefficients

section Point

variable (G : Type) [Group G] (R : Type v) [CommRing R]

/-- **The cohomology of the classifying space** `Hⁿ(BG; R)`, as the Čech–Borel cohomology of a
point. -/
abbrev classifyingCohomology (n : ℕ) : ModuleCat.{max u v} R :=
  cohomologyIn (G := G) (X := PUnit.{u + 1}) Set.univ ∅ (trivialCoeff G (fieldCoeff.{v, u} R)) n

/-- The product of `H^*(BG; R)`. -/
abbrev classifyingCup {p q n : ℕ} (h : p + q = n) : classifyingCohomology.{u} G R p →ₗ[R]
    classifyingCohomology.{u} G R q →ₗ[R] classifyingCohomology.{u} G R n :=
  cup (scalarPairing _) Set.univ (Set.empty_subset _) h

/-- The class `1 ∈ H⁰(BG; R)`. -/
def classifyingOne : classifyingCohomology.{u} G R 0 :=
  unitClass Set.univ (ULift.up 1) fun _ => rfl

variable {G R} {X : Type u} [MulAction G X] [TopologicalSpace X]

/-- **The characteristic map** `Hⁿ(BG; R) → Ȟⁿ_G(A, ∅; R)`, induced by `X → pt`. -/
def fromPoint (A : Set X) (n : ℕ) : classifyingCohomology.{u} G R n ⟶
    cohomologyIn A ∅ (trivialCoeff G (fieldCoeff.{v, u} R)) n :=
  cohomologyInMap (MonoidHom.id G) (f := fun _ : X => PUnit.unit) continuous_const
    (fun _ _ => rfl) (Set.subset_univ _) (Set.empty_subset _) (CoeffHom.id _) n

/-- The characteristic map preserves the unit. -/
theorem fromPoint_one (A : Set X) : (fromPoint A 0).hom (classifyingOne.{u} G R) =
    unitClass A (ULift.up 1) fun _ => rfl := by
  obtain ⟨r, hr⟩ := exists_isBorelProjection_comapAlong (α := MonoidHom.id G)
    (f := fun _ : X => PUnit.unit.{u + 1}) continuous_const (fun _ _ => rfl)
    (topCovering G PUnit.{u + 1})
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_cohomologyInMap continuous_const (fun _ _ => rfl) hr (Set.subset_univ A)
      (Set.empty_subset _) (CoeffHom.id (trivialCoeff G (fieldCoeff.{v, u} R))) 0))
    (constClass Set.univ (ULift.up 1) (fun _ => rfl) _)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at e
  have e' := nerveMap_constClass (A := A) (A' := Set.univ) hr (Set.subset_univ A)
    (Set.empty_subset _) (CoeffHom.id (trivialCoeff G (fieldCoeff.{v, u} R))) (ULift.up 1)
    (fun _ => rfl) fun _ => rfl
  rw [e'] at e
  exact e.trans (toCohomologyIn_constClass A (ρ := trivialCoeff G (fieldCoeff.{v, u} R))
    (ULift.up 1) (fun _ => rfl) _)

/-- The characteristic map is multiplicative. -/
theorem fromPoint_cup (A : Set X) {p q n : ℕ} (h : p + q = n)
    (a : classifyingCohomology.{u} G R p) (b : classifyingCohomology.{u} G R q) :
    (fromPoint A n).hom (classifyingCup G R h a b) =
      cup (scalarPairing _) A (Set.empty_subset _) h ((fromPoint A p).hom a)
        ((fromPoint A q).hom b) :=
  cohomologyInMap_cup _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => rfl) h a b

variable {M : ModuleCat.{max u v} R} {ρ : Representation R G M} {A B : Set X}

/-- **The action of `H^*(BG; R)`** on `Ȟ_G^*(A, B; ρ)`: the product with the pullback of a class
along `X → pt`. -/
def act (A B : Set X) (ρ : Representation R G M) {p q n : ℕ} (h : p + q = n) :
    classifyingCohomology.{u} G R p →ₗ[R] cohomologyIn A B ρ q →ₗ[R] cohomologyIn A B ρ n :=
  cup (scalarPairing ρ) A Set.subset_union_right h ∘ₗ (fromPoint A p).hom

theorem act_apply {p q n : ℕ} (h : p + q = n) (a : classifyingCohomology.{u} G R p)
    (x : cohomologyIn A B ρ q) :
    act A B ρ h a x = cup (scalarPairing ρ) A Set.subset_union_right h ((fromPoint A p).hom a) x :=
  rfl

/-- **The unit acts as the identity.** -/
theorem one_act {q : ℕ} (x : cohomologyIn A B ρ q) :
    act A B ρ (zero_add q) (classifyingOne G R) x = x := by
  rw [act_apply, fromPoint_one]
  exact one_cup _ _ _ (fun a => one_smul R a) _ x

/-- **Associativity of the action**: `a · (b · x) = (a ∪ b) · x`. -/
theorem act_act {p q r s m n : ℕ} (hs : q + r = s) (hn : p + s = n) (hm : p + q = m)
    (hn' : m + r = n) (a : classifyingCohomology.{u} G R p) (b : classifyingCohomology.{u} G R q)
    (x : cohomologyIn A B ρ r) :
    act A B ρ hn a (act A B ρ hs b x) = act A B ρ hn' (classifyingCup G R hm a b) x := by
  rw [act_apply, act_apply, act_apply, fromPoint_cup]
  exact (cup_assoc _ _ _ _ (fun (a b : fieldCoeff.{v, u} R) (c : M) =>
    mul_smul a.down b.down c) _ _ _ _ hm hn' hs hn _ _ x).symm

/-- **The action on a product**: `(a · x) ∪ y = a · (x ∪ y)`. -/
theorem act_cup {M₁ M₂ M₃ : ModuleCat.{max u v} R} {ρ₁ : Representation R G M₁}
    {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃} {B₁ B₂ B₃ : Set X}
    (μ : CoeffPairing ρ₁ ρ₂ ρ₃) (hB : B₃ ⊆ B₁ ∪ B₂) {p q r s m n : ℕ} (hm : p + q = m)
    (hn : m + r = n) (hs : q + r = s) (hn' : p + s = n) (a : classifyingCohomology.{u} G R p)
    (x : cohomologyIn A B₁ ρ₁ q) (y : cohomologyIn A B₂ ρ₂ r) :
    cup μ A hB hn (act A B₁ ρ₁ hm a x) y = act A B₃ ρ₃ hn' a (cup μ A hB hs x y) := by
  rw [act_apply, act_apply]
  exact cup_assoc _ _ _ _ (fun (a : fieldCoeff.{v, u} R) b c =>
    LinearMap.map_smul₂ μ.toLinearMap a.down b c) _ _ _ _ hm hn hs hn' _ x y

/-- **Maps of `G`-spaces are linear over `H^*(BG; R)`**, `f^*(a · y) = a · f^*y`. This contains the
restrictions to invariant subsets and the maps of coefficients. -/
theorem cohomologyInMap_act {Y : Type u} [MulAction G Y] [TopologicalSpace Y] {f : X → Y}
    {A' B' : Set Y} {M' : ModuleCat.{max u v} R} {ρ' : Representation R G M'}
    (hf : Continuous f) (hfe : ∀ (g : G) (x : X), f (g • x) = MonoidHom.id G g • f x)
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (φ : CoeffHom (MonoidHom.id G) ρ' ρ) {p q n : ℕ}
    (h : p + q = n) (a : classifyingCohomology.{u} G R p) (y : cohomologyIn A' B' ρ' q) :
    (cohomologyInMap (MonoidHom.id G) hf hfe hA hB φ n).hom (act A' B' ρ' h a y) =
      act A B ρ h a ((cohomologyInMap (MonoidHom.id G) hf hfe hA hB φ q).hom y) := by
  have e : fromPoint (G := G) (R := R) A p = fromPoint A' p ≫ cohomologyInMap (MonoidHom.id G) hf
      hfe hA (Set.empty_subset _) (CoeffHom.id _) p :=
    cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G) (f := f)
      (f' := fun _ : Y => PUnit.unit.{u + 1}) hf hfe continuous_const (fun _ _ => rfl)
      continuous_const (fun _ _ => rfl) hA (Set.empty_subset _) (Set.subset_univ _)
      (Set.empty_subset _) (Set.subset_univ _) (Set.empty_subset _) (CoeffHom.id _)
      (CoeffHom.id _) p
  rw [act_apply, act_apply, e, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact cohomologyInMap_cup hf hfe (scalarPairing ρ) (scalarPairing ρ') _ _ hA
    (Set.empty_subset _) hB hB (CoeffHom.id _) φ φ (fun a b => map_smul φ.toLinearMap a.down b) h
    _ y

end Point

section Fibre

variable {G : Type} [Group G] {X : Type u} [MulAction G X] [TopologicalSpace X] {R : Type v}
  [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R} {A B₁ B₂ B₃ : Set X}

/-- **The restriction to the fibre** `Ȟⁿ_G(A, B; ρ) → Ȟⁿ(A, B; M)`: the map of the identity of `X`
along the homomorphism from the trivial group to `G`. -/
def fibreMap (A B : Set X) (ρ : Representation R G M₁) (n : ℕ) : cohomologyIn A B ρ n ⟶
    cohomologyIn (G := PUnit.{1}) A B (ρ.comp (1 : PUnit.{1} →* G)) n :=
  cohomologyInMap (1 : PUnit.{1} →* G) (f := id) continuous_id
    (fun _ x => (one_smul G x).symm : ∀ (g : PUnit.{1}) (x : X),
      id (g • x) = (1 : PUnit.{1} →* G) g • id x)
    subset_rfl subset_rfl (CoeffHom.restrict _ ρ) n

/-- **The restriction to the fibre is multiplicative.** -/
theorem fibreMap_cup {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
    {ρ₃ : Representation R G M₃} (μ : CoeffPairing ρ₁ ρ₂ ρ₃) (hB : B₃ ⊆ B₁ ∪ B₂) {p q n : ℕ}
    (h : p + q = n) (x : cohomologyIn A B₁ ρ₁ p) (y : cohomologyIn A B₂ ρ₂ q) :
    (fibreMap A B₃ ρ₃ n).hom (cup μ A hB h x y) =
      cup (μ.restrict 1) A hB h ((fibreMap A B₁ ρ₁ p).hom x) ((fibreMap A B₂ ρ₂ q).hom y) :=
  cohomologyInMap_cup (α := 1) continuous_id _ (μ.restrict 1) μ hB hB subset_rfl
    subset_rfl subset_rfl subset_rfl (CoeffHom.restrict 1 ρ₁) (CoeffHom.restrict 1 ρ₂)
    (CoeffHom.restrict 1 ρ₃) (fun _ _ => rfl) h x y

end Fibre

end TopComb.CechBorel
