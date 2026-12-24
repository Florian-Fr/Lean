module

public import TopComb.EquivariantHomotopy.AdmissibleStable.ConeSequences
public import TopComb.EquivariantHomotopy.StableTheory.HomologyTheories

/-!
# The graded stable groups over a class of representations

Let `𝒜` be a class of complex representations of a group `G`. For pointed `G`-spaces `X` and `Y` the
groups `ω_nᴳ(X; Y)`, `n ∈ ℤ`, over the class `𝒜` are `TopComb.GradedStableClassesOver 𝒜 hx₀ hy₀ n`:
the group `ω₀ᴳ(S^n ∧ X; Y)` for `n > 0` and `ω₀ᴳ(X; S^{-n} ∧ Y)` for `n < 0`
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 140–141).

* `TopComb.GradedStableClassesOver.mapHom`: functoriality.
* `TopComb.GradedStableClassesOver.suspendRight`, `TopComb.GradedStableClassesOver.suspendLeft`: the
  suspension isomorphisms (6.5) and (6.6) of the book, p. 143. They are natural.
* `TopComb.GradedStableClassesOver.exact_right`, `TopComb.GradedStableClassesOver.exact_left`: the
  exact sequences (6.3) of a mapping cone.
* `TopComb.stableHomologyOver`, `TopComb.stableCohomologyOver`: the groups form an unstable
  equivariant homology theory in `Y` and an unstable equivariant cohomology theory in `X`.
* `TopComb.GradedStableClassesOver.topEquiv`, `TopComb.GradedStableClassesOver.discreteEquiv`: the
  comparison with `TopComb.GradedStableClasses`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology OnePoint TauCeti

universe u v

namespace TopComb

open AdmissibleReps MappingCone

variable {G : Type v} [Group G]
  {X X' X'' Y Y' Y'' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace X'] [MulAction G X'] {x₀' : X'} [TopologicalSpace X''] [MulAction G X'']
  {x₀'' : X''} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} [TopologicalSpace Y'] [MulAction G Y']
  {y₀' : Y'} [TopologicalSpace Y''] [MulAction G Y''] {y₀'' : Y''}

/-- **The groups `ω_nᴳ(X; Y)` over a class of representations** (T. tom Dieck, *Transformation
Groups*, p. 140–141): `ω₀ᴳ(S^n ∧ X; Y)` for `n > 0`, `ω₀ᴳ(X; Y)` for `n = 0` and
`ω₀ᴳ(X; S^{-n} ∧ Y)` for `n < 0`. The group `ω_Gⁿ(X; Y)` is the group for `-n`. -/
def GradedStableClassesOver (𝒜 : AdmissibleReps G) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) : ℤ → Type _
  | .ofNat 0 => StableClassesOver 𝒜 hx₀ hy₀
  | .ofNat (n + 1) => StableClassesOver 𝒜 (trivialBase (n + 1) hx₀) hy₀
  | .negSucc n => StableClassesOver 𝒜 hx₀ (trivialBase (n + 1) hy₀)

variable {𝒜 ℬ : AdmissibleReps G}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hx₀' : ∀ g : G, g • x₀' = x₀'} {hx₀'' : ∀ g : G, g • x₀'' = x₀''}
  {hy₀ : ∀ g : G, g • y₀ = y₀} {hy₀' : ∀ g : G, g • y₀' = y₀'} {hy₀'' : ∀ g : G, g • y₀'' = y₀''}

instance instAddCommGroupGradedOver : ∀ n : ℤ, AddCommGroup (GradedStableClassesOver 𝒜 hx₀ hy₀ n)
  | .ofNat 0 => inferInstanceAs (AddCommGroup (StableClassesOver 𝒜 hx₀ hy₀))
  | .ofNat (n + 1) =>
    inferInstanceAs (AddCommGroup (StableClassesOver 𝒜 (trivialBase (n + 1) hx₀) hy₀))
  | .negSucc n =>
    inferInstanceAs (AddCommGroup (StableClassesOver 𝒜 hx₀ (trivialBase (n + 1) hy₀)))

namespace StableClassesOver

section Congr

variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup C]
  [NormedSpace ℝ C] [DistribMulAction G A] [DistribMulAction G B] [DistribMulAction G C]

/-- The isomorphism `ω₀ᴳ(S^A ∧ S^B ∧ X; Y) ≅ ω₀ᴳ(S^C ∧ X; Y)` of an isomorphism `A ⊕ B ≅ C`. -/
def congrLeft (k : (A × B) ≃ₗ[ℝ] C) (hk : ∀ (g : G) p, k (g • p) = g • k p) :
    StableClassesOver 𝒜 (suspBase A (suspBase B hx₀)) hy₀ ≃+
      StableClassesOver 𝒜 (suspBase C hx₀) hy₀ :=
  homeoEquiv (sphereSumInv hx₀ k hk) (.id G y₀) (sphereSumMap hx₀ k hk) (.id G y₀)
    (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _) (fun _ ↦ rfl) fun _ ↦ rfl

/-- The isomorphism `ω₀ᴳ(X; S^A ∧ S^B ∧ Y) ≅ ω₀ᴳ(X; S^C ∧ Y)` of an isomorphism `A ⊕ B ≅ C`. -/
def congrRight (k : (A × B) ≃ₗ[ℝ] C) (hk : ∀ (g : G) p, k (g • p) = g • k p) :
    StableClassesOver 𝒜 hx₀ (suspBase A (suspBase B hy₀)) ≃+
      StableClassesOver 𝒜 hx₀ (suspBase C hy₀) :=
  homeoEquiv (.id G x₀) (sphereSumMap hy₀ k hk) (.id G x₀) (sphereSumInv hy₀ k hk)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _)

end Congr

variable (𝒜 hx₀ hy₀) in
/-- The suspension isomorphism `σ₁ : ω₀ᴳ(X; Y) ≅ ω₀ᴳ(S¹ ∧ X; S¹ ∧ Y)`. -/
def suspendOneEquiv : StableClassesOver 𝒜 hx₀ hy₀ ≃+
    StableClassesOver 𝒜 (trivialBase 1 hx₀) (trivialBase 1 hy₀) :=
  suspendEquiv (memReal_trivialRep 1)

end StableClassesOver

namespace GradedStableClassesOver

/-! ### Suspension isomorphisms -/

variable (𝒜 hx₀ hy₀) in
/-- **The suspension isomorphism** `σ : ω_nᴳ(X; Y) ≅ ω_{n+1}ᴳ(X; S¹ ∧ Y)` (T. tom Dieck,
*Transformation Groups*, (6.5), p. 143): for `n < 0` it is the identity, up to the identification
`S^{-n} = S^{-n-1} ∧ S¹`, and for `n ≥ 0` it is given by the map `σ₁`. -/
def suspendRight : ∀ n : ℤ, GradedStableClassesOver 𝒜 hx₀ hy₀ n ≃+
    GradedStableClassesOver 𝒜 hx₀ (trivialBase 1 hy₀) (n + 1)
  | .ofNat 0 => StableClassesOver.suspendOneEquiv 𝒜 hx₀ hy₀
  | .ofNat (n + 1) => (StableClassesOver.suspendOneEquiv 𝒜 (trivialBase (n + 1) hx₀) hy₀).trans
      (StableClassesOver.congrLeft (trivialSum' G (n + 1)) fun _ _ ↦ rfl)
  | .negSucc 0 => AddEquiv.refl _
  | .negSucc (n + 1) => (StableClassesOver.congrRight (trivialSum G (n + 1) 1) fun _ _ ↦ rfl).symm

variable (𝒜 hx₀ hy₀) in
/-- **The suspension isomorphism** `ω_{n+1}ᴳ(X; Y) ≅ ω_nᴳ(S¹ ∧ X; Y)`, which in the upper notation
is `ω_Gᵐ(X; Y) ≅ ω_G^{m+1}(S¹ ∧ X; Y)` for `m = -(n + 1)` (T. tom Dieck, *Transformation Groups*,
(6.6), p. 143). -/
def suspendLeft : ∀ n : ℤ, GradedStableClassesOver 𝒜 hx₀ hy₀ (n + 1) ≃+
    GradedStableClassesOver 𝒜 (trivialBase 1 hx₀) hy₀ n
  | .ofNat 0 => AddEquiv.refl _
  | .ofNat (n + 1) => (StableClassesOver.congrLeft (trivialSum G (n + 1) 1) fun _ _ ↦ rfl).symm
  | .negSucc 0 => StableClassesOver.suspendOneEquiv 𝒜 hx₀ hy₀
  | .negSucc (n + 1) => (StableClassesOver.suspendOneEquiv 𝒜 hx₀ (trivialBase (n + 1) hy₀)).trans
      (StableClassesOver.congrRight (trivialSum' G (n + 1)) fun _ _ ↦ rfl)

/-! ### Functoriality -/

/-- **The homomorphism `ω_nᴳ(X; Y) → ω_nᴳ(X'; Y')`** of pointed `G`-maps `α : X' → X` and
`β : Y → Y'`. -/
def mapHom (α : PointedEquivariantMap G X' X x₀' x₀) (β : PointedEquivariantMap G Y Y' y₀ y₀') :
    ∀ n : ℤ, GradedStableClassesOver 𝒜 hx₀ hy₀ n →+ GradedStableClassesOver 𝒜 hx₀' hy₀' n
  | .ofNat 0 => StableClassesOver.mapHom α β
  | .ofNat (n + 1) => StableClassesOver.mapHom (repSmashMap hx₀' hx₀ (TrivialRep G (n + 1)) α) β
  | .negSucc n => StableClassesOver.mapHom α (repSmashMap hy₀ hy₀' (TrivialRep G (n + 1)) β)

theorem mapHom_id (n : ℤ) : mapHom (.id G x₀) (.id G y₀) n =
    AddMonoidHom.id (GradedStableClassesOver 𝒜 hx₀ hy₀ n) :=
  match n with
  | .ofNat 0 => StableClassesOver.mapHom_id
  | .ofNat (_ + 1) => (congrArg (StableClassesOver.mapHom · (.id G y₀)) repSmashMap_id).trans
      StableClassesOver.mapHom_id
  | .negSucc _ => (congrArg (StableClassesOver.mapHom (.id G x₀)) repSmashMap_id).trans
      StableClassesOver.mapHom_id

theorem mapHom_comp (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (α' : PointedEquivariantMap G X'' X' x₀'' x₀')
    (β' : PointedEquivariantMap G Y' Y'' y₀' y₀'') (n : ℤ) :
    (mapHom α' β' n : GradedStableClassesOver 𝒜 hx₀' hy₀' n →+
        GradedStableClassesOver 𝒜 hx₀'' hy₀'' n).comp
      (mapHom α β n : GradedStableClassesOver 𝒜 hx₀ hy₀ n →+ _) =
        mapHom (α.comp α') (β'.comp β) n :=
  match n with
  | .ofNat 0 => StableClassesOver.mapHom_comp α β α' β'
  | .ofNat (_ + 1) => (StableClassesOver.mapHom_comp _ β _ β').trans
      (congrArg (StableClassesOver.mapHom · _) (repSmashMap_comp _ _).symm)
  | .negSucc _ => (StableClassesOver.mapHom_comp α _ α' _).trans
      (congrArg (StableClassesOver.mapHom _) (repSmashMap_comp _ _).symm)

theorem mapHom_congr {α α' : PointedEquivariantMap G X' X x₀' x₀}
    {β β' : PointedEquivariantMap G Y Y' y₀ y₀'} (hα : PointedEquivariantHomotopic α α')
    (hβ : PointedEquivariantHomotopic β β') (n : ℤ) :
    (mapHom α β n : GradedStableClassesOver 𝒜 hx₀ hy₀ n →+
      GradedStableClassesOver 𝒜 hx₀' hy₀' n) = mapHom α' β' n :=
  match n with
  | .ofNat 0 => StableClassesOver.mapHom_congr hα hβ
  | .ofNat (_ + 1) => StableClassesOver.mapHom_congr (repSmashMap_homotopic hα) hβ
  | .negSucc _ => StableClassesOver.mapHom_congr hα (repSmashMap_homotopic hβ)

/-- **Naturality of the suspension isomorphisms** `ω_nᴳ(X; Y) ≅ ω_{n+1}ᴳ(X; S¹ ∧ Y)`. -/
theorem suspendRight_mapHom (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (n : ℤ) (z : GradedStableClassesOver 𝒜 hx₀ hy₀ n) :
    suspendRight 𝒜 hx₀' hy₀' n (mapHom α β n z) =
      mapHom α (repSmashMap hy₀ hy₀' (TrivialRep G 1) β) (n + 1) (suspendRight 𝒜 hx₀ hy₀ n z) :=
  match n with
  | .ofNat 0 => StableClassesOver.suspendHom_mapHom _ α β z
  | .ofNat (n + 1) => by
    refine (congrArg (StableClassesOver.mapHom _ _)
      (StableClassesOver.suspendHom_mapHom _ _ β z)).trans ?_
    refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans
      (Eq.trans ?_ (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm)
    rw [sphereSumInv_naturality]
    rfl
  | .negSucc 0 => rfl
  | .negSucc (n + 1) => by
    refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans
      (Eq.trans ?_ (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm)
    rw [← sphereSumInv_naturality]
    rfl

/-- **Naturality of the suspension isomorphisms** `ω_{n+1}ᴳ(X; Y) ≅ ω_nᴳ(S¹ ∧ X; Y)`. -/
theorem suspendLeft_mapHom (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (n : ℤ)
    (z : GradedStableClassesOver 𝒜 hx₀ hy₀ (n + 1)) :
    suspendLeft 𝒜 hx₀' hy₀' n (mapHom α β (n + 1) z) =
      mapHom (repSmashMap hx₀' hx₀ (TrivialRep G 1) α) β n (suspendLeft 𝒜 hx₀ hy₀ n z) :=
  match n with
  | .ofNat 0 => rfl
  | .ofNat (n + 1) => by
    refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans
      (Eq.trans ?_ (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm)
    rw [sphereSumMap_naturality]
    rfl
  | .negSucc 0 => StableClassesOver.suspendHom_mapHom _ α β z
  | .negSucc (n + 1) => by
    refine (congrArg (StableClassesOver.mapHom _ _)
      (StableClassesOver.suspendHom_mapHom _ α _ z)).trans ?_
    refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans
      (Eq.trans ?_ (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm)
    rw [← sphereSumMap_naturality]
    rfl

/-! ### The exact sequences of a mapping cone -/

section Exact

variable {A : Type*} [TopologicalSpace A] [MulAction G A] {a₀ : A}
  {ha₀ : ∀ g : G, g • a₀ = a₀} (f : PointedEquivariantMap G X Y x₀ y₀)

/-- **Proposition (6.3), first sequence** of T. tom Dieck, *Transformation Groups*, p. 142, for the
spectrum of spheres: `ω_nᴳ(A; X) → ω_nᴳ(A; Y) → ω_nᴳ(A; C(f))` is exact for each `n`. -/
theorem exact_right (n : ℤ) : Function.Exact
    (mapHom (.id G a₀) f n : GradedStableClassesOver 𝒜 ha₀ hx₀ n →+
      GradedStableClassesOver 𝒜 ha₀ hy₀ n)
    (mapHom (.id G a₀) (incl hx₀ f) n : _ →+
      GradedStableClassesOver 𝒜 ha₀ (smul_base hx₀ f) n) :=
  match n with
  | .ofNat 0 => StableClassesOver.exact_right f
  | .ofNat (n + 1) => by
    have h := StableClassesOver.exact_right (𝒜 := 𝒜) (ha₀ := trivialBase (n + 1) ha₀)
      (hx₀ := hx₀) (hy₀ := hy₀) f
    rw [← repSmashMap_id (hx₀ := ha₀)] at h
    exact h
  | .negSucc n => StableClassesOver.exact_right_smash f (TrivialRep G (n + 1))

/-- **Proposition (6.3), second sequence** of T. tom Dieck, *Transformation Groups*, p. 142, for the
spectrum of spheres: `ω_nᴳ(C(f); A) → ω_nᴳ(Y; A) → ω_nᴳ(X; A)` is exact for each `n`. -/
theorem exact_left (n : ℤ) : Function.Exact
    (mapHom (incl hx₀ f) (.id G a₀) n : GradedStableClassesOver 𝒜 (smul_base hx₀ f) ha₀ n →+
      GradedStableClassesOver 𝒜 hy₀ ha₀ n)
    (mapHom f (.id G a₀) n : _ →+ GradedStableClassesOver 𝒜 hx₀ ha₀ n) :=
  match n with
  | .ofNat 0 => StableClassesOver.exact_left f
  | .ofNat (n + 1) => StableClassesOver.exact_left_smash f (TrivialRep G (n + 1))
  | .negSucc n => by
    have h := StableClassesOver.exact_left (𝒜 := 𝒜) (ha₀ := trivialBase (n + 1) ha₀)
      (hx₀ := hx₀) (hy₀ := hy₀) f
    rw [← repSmashMap_id (hx₀ := ha₀)] at h
    exact h

end Exact

/-! ### Change of the class and comparison -/

/-- The homomorphism of the graded groups for classes `𝒜 ≤ ℬ`. -/
def inclusion (h : 𝒜 ≤ ℬ) : ∀ n : ℤ,
    GradedStableClassesOver 𝒜 hx₀ hy₀ n →+ GradedStableClassesOver ℬ hx₀ hy₀ n
  | .ofNat 0 => StableClassesOver.inclusion h
  | .ofNat (_ + 1) => StableClassesOver.inclusion h
  | .negSucc _ => StableClassesOver.inclusion h

theorem inclusion_mapHom (h : 𝒜 ≤ ℬ) (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (n : ℤ) (z : GradedStableClassesOver 𝒜 hx₀ hy₀ n) :
    inclusion h n (mapHom α β n z : GradedStableClassesOver 𝒜 hx₀' hy₀' n) =
      mapHom α β n (inclusion h n z) :=
  match n with
  | .ofNat 0 => StableClassesOver.inclusion_mapHom h α β z
  | .ofNat (_ + 1) => StableClassesOver.inclusion_mapHom h _ β z
  | .negSucc _ => StableClassesOver.inclusion_mapHom h α _ z

variable (𝒜 hx₀ hy₀) in
/-- The homomorphism from the graded groups over a class to the graded groups over all
representations. -/
def toGraded : ∀ n : ℤ, GradedStableClassesOver 𝒜 hx₀ hy₀ n →+ GradedStableClasses hx₀ hy₀ n
  | .ofNat 0 => StableClassesOver.toStableClasses 𝒜 hx₀ hy₀
  | .ofNat (_ + 1) => StableClassesOver.toStableClasses 𝒜 _ hy₀
  | .negSucc _ => StableClassesOver.toStableClasses 𝒜 hx₀ _

theorem toGraded_mapHom (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (n : ℤ) (z : GradedStableClassesOver 𝒜 hx₀ hy₀ n) :
    toGraded 𝒜 hx₀' hy₀' n (mapHom α β n z) = gradedMapHom α β n (toGraded 𝒜 hx₀ hy₀ n z) :=
  match n with
  | .ofNat 0 => StableClassesOver.toStableClasses_mapHom α β z
  | .ofNat (_ + 1) => StableClassesOver.toStableClasses_mapHom _ β z
  | .negSucc _ => StableClassesOver.toStableClasses_mapHom α _ z

theorem bijective_toGraded (h : 𝒜 = ⊤) (n : ℤ) : Function.Bijective (toGraded 𝒜 hx₀ hy₀ n) := by
  subst h
  exact match n with
    | .ofNat 0 => StableClassesOver.bijective_toStableClasses_top
    | .ofNat (_ + 1) => StableClassesOver.bijective_toStableClasses_top
    | .negSucc _ => StableClassesOver.bijective_toStableClasses_top

variable (hx₀ hy₀) in
/-- **The comparison**: over the class of all representations the graded groups are
`TopComb.GradedStableClasses`. -/
def topEquiv (n : ℤ) : GradedStableClassesOver ⊤ hx₀ hy₀ n ≃+ GradedStableClasses hx₀ hy₀ n :=
  AddEquiv.ofBijective (toGraded ⊤ hx₀ hy₀ n) (bijective_toGraded rfl n)

variable (hx₀ hy₀) in
/-- **The comparison for discrete groups**, in particular for finite groups: the graded groups over
the continuous representations are `TopComb.GradedStableClasses`. -/
def discreteEquiv [TopologicalSpace G] [DiscreteTopology G] (n : ℤ) :
    GradedStableClassesOver (continuous G) hx₀ hy₀ n ≃+ GradedStableClasses hx₀ hy₀ n :=
  AddEquiv.ofBijective (toGraded (continuous G) hx₀ hy₀ n)
    (bijective_toGraded continuous_eq_top n)

/-- The identification of the groups `ω_mᴳ(X; Y)` and `ω_nᴳ(X; Y)` for `m = n`. -/
def congr {m n : ℤ} (h : m = n) :
    GradedStableClassesOver 𝒜 hx₀ hy₀ m ≃+ GradedStableClassesOver 𝒜 hx₀ hy₀ n :=
  h ▸ AddEquiv.refl _

theorem congr_mapHom (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') {m n : ℤ} (h : m = n)
    (z : GradedStableClassesOver 𝒜 hx₀ hy₀ m) :
    (congr h (mapHom α β m z) : GradedStableClassesOver 𝒜 hx₀' hy₀' n) =
      mapHom α β n (congr h z) := by
  subst h
  rfl

variable (𝒜 hx₀ hy₀) in
/-- The suspension isomorphism `ω_Gⁿ(X; Y) ≅ ω_Gⁿ⁺¹(S¹ ∧ X; Y)`, where `ω_Gⁿ = ω_{-n}ᴳ`. -/
def cohomologySuspend (n : ℤ) : GradedStableClassesOver 𝒜 hx₀ hy₀ (-n) ≃+
    GradedStableClassesOver 𝒜 (trivialBase 1 hx₀) hy₀ (-(n + 1)) :=
  (congr (by ring)).trans (suspendLeft 𝒜 hx₀ hy₀ (-(n + 1)))

end GradedStableClassesOver

/-! ### Homology theories -/

section Theories

open PointedGSpace

variable (𝒜) (C : ObjectProperty (PointedGSpace.{u} G))

/-- **Stable homotopy over a class of representations as a homology theory** (T. tom Dieck,
*Transformation Groups*, p. 141–145): for each pointed `G`-space `A` the functors `Y ↦ ω_nᴳ(A; Y)`
form an unstable equivariant homology theory. -/
def stableHomologyOver (A : PointedGSpace.{u} G) : UnstableHomologyTheory.{u, v, max u v} C where
  h n :=
    { obj := fun Y ↦ .of (GradedStableClassesOver 𝒜 A.smul_pt Y.obj.smul_pt n)
      map := fun f ↦ AddCommGrpCat.ofHom
        (GradedStableClassesOver.mapHom (.id G A.pt) (map f.hom) n)
      map_id := fun _ ↦ congrArg AddCommGrpCat.ofHom (GradedStableClassesOver.mapHom_id n)
      map_comp := fun {_ Y _} f g ↦ congrArg AddCommGrpCat.ofHom
        (GradedStableClassesOver.mapHom_comp (hx₀' := A.smul_pt) (hy₀' := Y.obj.smul_pt)
          (.id G A.pt) (map f.hom) (.id G A.pt) (map g.hom) n).symm }
  σ n Y _ := AddCommGrpCat.ofHom
    (GradedStableClassesOver.suspendRight 𝒜 A.smul_pt Y.obj.smul_pt n).toAddMonoidHom
  σ_naturality n _ _ f _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    GradedStableClassesOver.suspendRight_mapHom (.id G A.pt) (map f.hom) n z)
  homotopy_invariance n _ _ _ _ hfg := congrArg AddCommGrpCat.ofHom
    (GradedStableClassesOver.mapHom_congr (.refl _) hfg n)
  isIso_σ n Y _ := isIso_ofHom_addEquiv
    (GradedStableClassesOver.suspendRight 𝒜 A.smul_pt Y.obj.smul_pt n)
  exact n _ _ f _ := GradedStableClassesOver.exact_right (map f.hom) n

/-- **Stable homotopy over a class of representations as a cohomology theory** (T. tom Dieck,
*Transformation Groups*, p. 141–145): for each pointed `G`-space `A` the functors
`X ↦ ω_Gⁿ(X; A) = ω_{-n}ᴳ(X; A)` form an unstable equivariant cohomology theory. -/
def stableCohomologyOver (A : PointedGSpace.{u} G) :
    UnstableCohomologyTheory.{u, v, max u v} C where
  h n :=
    { obj := fun X ↦ .of (GradedStableClassesOver 𝒜 X.unop.obj.smul_pt A.smul_pt (-n))
      map := fun f ↦ AddCommGrpCat.ofHom
        (GradedStableClassesOver.mapHom (map f.unop.hom) (.id G A.pt) (-n))
      map_id := fun _ ↦ congrArg AddCommGrpCat.ofHom (GradedStableClassesOver.mapHom_id (-n))
      map_comp := fun {_ Y _} f g ↦ congrArg AddCommGrpCat.ofHom
        (GradedStableClassesOver.mapHom_comp (hx₀' := Y.unop.obj.smul_pt) (hy₀' := A.smul_pt)
          (map f.unop.hom) (.id G A.pt) (map g.unop.hom) (.id G A.pt) (-n)).symm }
  σ n X _ := AddCommGrpCat.ofHom (GradedStableClassesOver.cohomologySuspend 𝒜 X.obj.smul_pt
    A.smul_pt n).toAddMonoidHom
  σ_naturality n _ _ f _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (congrArg (GradedStableClassesOver.suspendLeft _ _ _ _)
      (GradedStableClassesOver.congr_mapHom (map f.hom) (.id G A.pt) (by ring) z)).trans
        (GradedStableClassesOver.suspendLeft_mapHom (map f.hom) (.id G A.pt) (-(n + 1)) _))
  homotopy_invariance n _ _ _ _ hfg := congrArg AddCommGrpCat.ofHom
    (GradedStableClassesOver.mapHom_congr hfg (.refl _) (-n))
  isIso_σ n X _ := isIso_ofHom_addEquiv
    (GradedStableClassesOver.cohomologySuspend 𝒜 X.obj.smul_pt A.smul_pt n)
  exact n _ _ f _ := GradedStableClassesOver.exact_left (map f.hom) (-n)

end Theories

end TopComb
