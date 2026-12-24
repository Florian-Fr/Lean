module

public import TopComb.EquivariantHomotopy.StableCohomotopy.CohomotopySuspension
public import TopComb.EquivariantHomotopy.StableTheoryLie.HomotopyTheory

/-!
# Suspension isomorphisms of stable cohomotopy over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group, and `Y` a pointed `G`-space. For
`a ∈ R × ℤ`, with the Grothendieck group `R` of `𝒜`, let `ω_Gᵃ(X; Y) = ω₀ᴳ(S^U ∧ X; S^V ∧ Y)`, where
`(U, V)` is a pair of representations of the degree `U - V = -a`. This file contains the suspension
isomorphisms

`ω_Gᵃ(X; Y) ≅ ω_G^{a+E}(S^E ∧ X; Y)`

(`TopComb.StableOver.cosuspend`) and the relations between them (T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, p. 144–145). It is the dual of
`TopComb.EquivariantHomotopy.StableTheoryLie.HomotopyTheory`:

* `StableClassesOver.mapHom_sphereSumInv_shift`: the shift maps and the homeomorphisms
  `S^N ∧ X ≅ S^U ∧ S^E ∧ X`, for `U ⊕ E ≅ N`;
* `DegreePairOver.pullSum`, `DegreePairOver.pullSum_transition`: the isomorphisms
  `ω₀ᴳ(S^U ∧ S^E ∧ X; S^V ∧ Y) ≅ ω₀ᴳ(S^N ∧ X; S^V ∧ Y)`;
* `cosuspend_prod`, `cosuspend_twist`, `cosuspend_congr`: the relations.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti CategoryTheory

universe u v

namespace TopComb

open PointedGSpace DegreePairOver
open AdmissibleReps (prod_mem)

section Rep

variable {G : Type*} [Group G] {𝒜 : AdmissibleReps G} {A U V U' V' E N N' : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] [DistribMulAction G U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V]
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [FiniteDimensional ℝ U'] [DistribMulAction G U']
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [DistribMulAction G V']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DistribMulAction G E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [DistribMulAction G N]
  [NormedAddCommGroup N'] [NormedSpace ℝ N'] [DistribMulAction G N']
  {K X : Type*} [TopologicalSpace K] [MulAction G K] {k₀ : K} {hk₀ : ∀ g : G, g • k₀ = k₀}
  [TopologicalSpace X] [MulAction G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀}

variable (φ : (A × U) ≃ₗ[ℝ] U') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
  (ψ : (A × V) ≃ₗ[ℝ] V') (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)

/-- **The shift maps are compatible with the homeomorphisms** `S^N ∧ K ≅ S^U ∧ S^E ∧ K` of
isomorphisms `U ⊕ E ≅ N`. -/
theorem StableClassesOver.mapHom_sphereSumInv_shift {μ : (U × E) ≃ₗ[ℝ] N}
    {hμ : ∀ (g : G) p, μ (g • p) = g • μ p} {μ' : (U' × E) ≃ₗ[ℝ] N'}
    {hμ' : ∀ (g : G) p, μ' (g • p) = g • μ' p} (χ : (A × N) ≃ₗ[ℝ] N')
    (hχ : ∀ (g : G) p, χ (g • p) = g • χ p)
    (h : ∀ a u e, χ (a, μ (u, e)) = μ' (φ (a, u), e))
    (z : StableClassesOver 𝒜 (suspBase U (suspBase E hk₀)) (suspBase V hx₀)) :
    (StableClassesOver.mapHom (sphereSumInv hk₀ μ' hμ') (.id G Smash.base)
      (shift φ hφ ψ hψ z : StableClassesOver 𝒜 (suspBase U' (suspBase E hk₀)) (suspBase V' hx₀)) :
        StableClassesOver 𝒜 (suspBase N' hk₀) (suspBase V' hx₀)) =
      shift χ hχ ψ hψ (StableClassesOver.mapHom (sphereSumInv hk₀ μ hμ) (.id G Smash.base) z :
        StableClassesOver 𝒜 (suspBase N hk₀) (suspBase V hx₀)) := by
  rw [shift_apply, shift_apply, suspendHom_mapHom, repSmashMap_id]
  refine (mapHom_mapHom _ _ _ _ _).trans (Eq.trans ?_ (mapHom_mapHom _ _ _ _ _).symm)
  refine congrArg (fun k ↦ StableClassesOver.mapHom k (sphereSumMap hx₀ ψ hψ) _) ?_
  refine Subtype.ext (EquivariantMap.ext fun y ↦ ?_)
  obtain ⟨y, rfl⟩ := (sphereSumHomeomorph hk₀ μ').surjective y
  obtain ⟨w, rfl⟩ := (sphereSumHomeomorph (suspBase E hk₀) φ).surjective y
  have h1 := congrArg (fun k : PointedEquivariantMap G (RepSuspension G A (suspBase U
    (suspBase E hk₀))) (RepSuspension G N' hk₀) Smash.base Smash.base ↦
      (repSmashMap (suspBase N hk₀) (suspBase U (suspBase E hk₀)) A (sphereSumInv hk₀ μ hμ)).1
        ((sphereSumInv hk₀ χ hχ).1 (k.1 w))) (sphereSumMap_comp_repSmashMap hk₀ (hφ := hφ)
          (hμ := hμ) (hμ' := hμ') χ hχ h)
  refine Eq.trans ?_ h1
  refine (congrArg (sphereSumInv (suspBase E hk₀) φ hφ).1
    ((sphereSumHomeomorph hk₀ μ').symm_apply_apply _)).trans
      (((sphereSumHomeomorph (suspBase E hk₀) φ).symm_apply_apply w).trans ?_)
  refine Eq.trans ?_ (congrArg (repSmashMap (suspBase N hk₀) (suspBase U (suspBase E hk₀)) A
    (sphereSumInv hk₀ μ hμ)).1 ((sphereSumHomeomorph hk₀ χ).symm_apply_apply _)).symm
  induction w using Smash.mk_induction with
  | h a w => exact (congrArg (Smash.mk a) ((sphereSumHomeomorph hk₀ μ).symm_apply_apply w)).symm

end Rep

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G}

/-! ### Suspensions of the first variable -/

namespace DegreePairOver

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DistribMulAction G E] (m : MarkingOver 𝒜 E) (X Y : PointedGSpace.{u} G)

/-- **The isomorphism** `ω₀ᴳ(S^U ∧ S^E ∧ X; S^V ∧ Y) ≅ ω₀ᴳ(S^N ∧ X; S^V ∧ Y)` of an isomorphism
`U ⊕ E ≅ N`. -/
def pullSum (V : GradedRepOver 𝒜) {U N : GradedRepOver 𝒜} (μ : SumIsoOver U m.gr N) :
    Classes ((suspension E).obj X) Y (U, V) ≃+ Classes X Y (N, V) :=
  StableClassesOver.homeoEquiv (sphereSumInv X.smul_pt (m.lin μ) (m.lin_smul μ)) (.id G Smash.base)
    (sphereSumMap X.smul_pt (m.lin μ) (m.lin_smul μ)) (.id G Smash.base)
      (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _) (fun _ ↦ rfl) (fun _ ↦ rfl)

variable {X Y}

theorem pullSum_apply (V : GradedRepOver 𝒜) {U N : GradedRepOver 𝒜} (μ : SumIsoOver U m.gr N)
    (z : Classes ((suspension E).obj X) Y (U, V)) : pullSum m X Y V μ z =
      StableClassesOver.mapHom (sphereSumInv X.smul_pt (m.lin μ) (m.lin_smul μ))
          (.id G Smash.base) z :=
  rfl

/-- **The canonical isomorphisms are compatible with the isomorphisms** `U ⊕ E ≅ N`. -/
theorem pullSum_transition {U U' V V' N N' : GradedRepOver 𝒜} (μ : SumIsoOver U m.gr N)
    (μ' : SumIsoOver U' m.gr N') (h : degree (U, V) = degree (U', V'))
    (h' : degree (N, V) = degree (N', V')) (z : Classes ((suspension E).obj X) Y (U, V)) :
    pullSum m X Y V' μ' (transition ((suspension E).obj X) Y h z) =
      transition X Y h' (pullSum m X Y V μ z) := by
  obtain ⟨⟨N₀, N₁⟩, ⟨D⟩, ⟨D'⟩⟩ := exists_common h
  let ν := GradedRepOver.toSum N₀ m.gr
  obtain ⟨χ, hχ⟩ := SumIso.exists_middle D.φ μ ν
  obtain ⟨χ', hχ'⟩ := SumIso.exists_middle D'.φ μ' ν
  let F : DegreeHomOver (N, V) (GradedRepOver.sum N₀ m.gr, N₁) := ⟨D.A, χ, D.ψ⟩
  let F' : DegreeHomOver (N', V') (GradedRepOver.sum N₀ m.gr, N₁) := ⟨D'.A, χ', D'.ψ⟩
  refine eq_transition h' F F' ?_
  have h1 := StableClassesOver.mapHom_sphereSumInv_shift (hk₀ := X.smul_pt) (hx₀ := Y.smul_pt)
    D.φ.lin D.φ.lin_smul D.ψ.lin D.ψ.lin_smul (hμ := m.lin_smul μ) (hμ' := m.lin_smul ν)
    χ.lin χ.lin_smul (fun a v e ↦ hχ a v (m.iso e)) z
  have h2 := StableClassesOver.mapHom_sphereSumInv_shift (hk₀ := X.smul_pt) (hx₀ := Y.smul_pt)
    D'.φ.lin D'.φ.lin_smul D'.ψ.lin D'.ψ.lin_smul (hμ := m.lin_smul μ') (hμ' := m.lin_smul ν)
    χ'.lin χ'.lin_smul (fun a v e ↦ hχ' a v (m.iso e)) (transition _ Y h z)
  refine h2.symm.trans (Eq.trans (congrArg _ ?_) h1)
  exact transition_spec h D D' z

end DegreePairOver

namespace StableOver

/-- **A pair of representations for the cohomological degree `a`**: a pair `(U, V)` with
`U - V = -a`. -/
def copairOf (a : 𝒜.RepGroup × ℤ) : DegreePairOver 𝒜 := pairOf (-a)

theorem degree_copairOf (a : 𝒜.RepGroup × ℤ) : (copairOf a).degree = -a := degree_pairOf _

theorem degree_copairOf_eq {a b : 𝒜.RepGroup × ℤ} (h : a = b) :
    (copairOf a).degree = (copairOf b).degree := by rw [h]

section Suspend

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DistribMulAction G E] (m : MarkingOver 𝒜 E)
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [DistribMulAction G E']
  (m' : MarkingOver 𝒜 E') (X Y : PointedGSpace.{u} G) {a b c : 𝒜.RepGroup × ℤ}

omit [FiniteDimensional ℝ E] in
theorem degree_pullSum (h : a + m.gr.degree = b) {N : GradedRepOver 𝒜}
    (μ : SumIsoOver (copairOf b).1 m.gr N) :
    (copairOf a).degree = DegreePairOver.degree (N, (copairOf b).2) := by
  change _ = N.degree - (copairOf b).2.degree
  have h1 : (copairOf b).1.degree - (copairOf b).2.degree = -b := degree_copairOf b
  rw [degree_copairOf, ← GradedRepOver.degree_add μ, add_sub_right_comm, h1, ← h]
  abel

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem degree_pullSum_pullSum (h : a + m.gr.degree = b) (h' : b + m'.gr.degree = c)
    {B N : GradedRepOver 𝒜} (μ : SumIsoOver (copairOf c).1 m'.gr B) (μ' : SumIsoOver B m.gr N) :
    (copairOf a).degree = DegreePairOver.degree (N, (copairOf c).2) := by
  have h1 : (copairOf c).1.degree - (copairOf c).2.degree = -c := degree_copairOf c
  change _ = N.degree - (copairOf c).2.degree
  rw [degree_copairOf, ← GradedRepOver.degree_add μ', ← GradedRepOver.degree_add μ,
      add_sub_right_comm, add_sub_right_comm,
    h1, ← h', ← h]
  abel

/-- **The suspension isomorphism** `ω_Gᵃ(X; Y) ≅ ω_G^{a+E}(S^E ∧ X; Y)`. -/
def cosuspend (h : a + m.gr.degree = b) :
    Classes X Y (copairOf a) ≃+ Classes ((suspension E).obj X) Y (copairOf b) :=
  (transition X Y (degree_pullSum m h (GradedRepOver.toSum _ _))).trans
    (pullSum m X Y (copairOf b).2 (GradedRepOver.toSum _ _)).symm

variable {X Y}

/-- The characterization of the suspension isomorphism. -/
theorem pullSum_cosuspend (h : a + m.gr.degree = b) {N : GradedRepOver 𝒜}
    (μ : SumIsoOver (copairOf b).1 m.gr N) (z : Classes X Y (copairOf a)) :
    pullSum m X Y (copairOf b).2 μ (cosuspend m X Y h z) =
      transition X Y (degree_pullSum m h μ) z := by
  have h1 := pullSum_transition (X := X) (Y := Y) m (GradedRepOver.toSum (copairOf b).1 m.gr) μ rfl
    ((degree_pullSum m h (GradedRepOver.toSum _ _)).symm.trans (degree_pullSum m h μ))
    (cosuspend m X Y h z)
  refine (congrArg (pullSum m X Y (copairOf b).2 μ) (transition_refl _ _).symm).trans
    (h1.trans ?_)
  refine (congrArg (transition X Y _) (AddEquiv.apply_symm_apply (pullSum m X Y (copairOf b).2
    (GradedRepOver.toSum (copairOf b).1 m.gr)) _)).trans (transition_trans _ _ _)

/-- The characterization of the composite of two suspension isomorphisms. -/
theorem pullSum_pullSum_cosuspend (h : a + m.gr.degree = b) (h' : b + m'.gr.degree = c)
    {B N : GradedRepOver 𝒜} (μ : SumIsoOver (copairOf c).1 m'.gr B) (μ' : SumIsoOver B m.gr N)
    (hN : (copairOf a).degree = DegreePairOver.degree (N, (copairOf c).2))
    (z : Classes X Y (copairOf a)) :
    pullSum m X Y (copairOf c).2 μ' (pullSum m' _ Y (copairOf c).2 μ
      (cosuspend m' _ Y h' (cosuspend m X Y h z))) = transition X Y hN z := by
  let ν := GradedRepOver.toSum (copairOf b).1 m.gr
  have h1 := pullSum_transition (X := X) (Y := Y) m (U := (copairOf b).1) (V := (copairOf b).2)
    ν μ' (degree_pullSum m' h' μ) ((degree_pullSum m h ν).symm.trans hN) (cosuspend m X Y h z)
  exact (congrArg (pullSum m X Y (copairOf c).2 μ') (pullSum_cosuspend m' h' μ _)).trans
    (h1.trans ((congrArg (transition X Y _) (pullSum_cosuspend m h ν z)).trans
      (transition_trans _ _ _)))

theorem transition_eq_of_pullSum {U U' V V' N N' : GradedRepOver 𝒜} (μ : SumIsoOver U m.gr N)
    (μ' : SumIsoOver U' m.gr N') (e : degree (U, V) = degree (U', V'))
    (e' : degree (N, V) = degree (N', V')) {w : Classes ((suspension E).obj X) Y (U, V)}
    {w' : Classes ((suspension E).obj X) Y (U', V')}
    (h : transition X Y e' (pullSum m X Y V μ w) = pullSum m X Y V' μ' w') :
    transition ((suspension E).obj X) Y e w = w' :=
  (pullSum m X Y V' μ').injective ((pullSum_transition m μ μ' e e' w).trans h)

end Suspend

/-! ### Induced homomorphisms -/

section ClassesComap

variable {Y : PointedGSpace.{u} G}

/-- The homomorphism `f^* : ω₀ᴳ(S^U ∧ X'; S^V ∧ Y) → ω₀ᴳ(S^U ∧ X; S^V ∧ Y)`. -/
def classesComap (P : DegreePairOver 𝒜) {X X' : PointedGSpace.{u} G} (f : X ⟶ X') :
    Classes X' Y P →+ Classes X Y P :=
  StableClassesOver.mapHom (repSmashMap X.smul_pt X'.smul_pt P.1.Space (map f)) (.id G Smash.base)

theorem classesComap_id (P : DegreePairOver 𝒜) (X : PointedGSpace.{u} G) (z : Classes X Y P) :
    classesComap P (𝟙 X) z = z :=
  (congrArg (fun k ↦ StableClassesOver.mapHom k (.id G Smash.base) z)
    (repSmashMap_id (hx₀ := X.smul_pt) (V := P.1.Space))).trans
        (DFunLike.congr_fun StableClassesOver.mapHom_id z)

theorem classesComap_comp (P : DegreePairOver 𝒜) {X X' X'' : PointedGSpace.{u} G} (f : X ⟶ X')
    (g : X' ⟶ X'') (z : Classes X'' Y P) :
    classesComap P (f ≫ g) z = classesComap P f (classesComap P g z) := by
  have h1 : repSmashMap X.smul_pt X''.smul_pt P.1.Space (map (f ≫ g)) =
      (repSmashMap X'.smul_pt X''.smul_pt P.1.Space (map g)).comp
        (repSmashMap X.smul_pt X'.smul_pt P.1.Space (map f)) :=
    repSmashMap_comp (hx₀ := X.smul_pt) (hx₀' := X'.smul_pt) (hx₀'' := X''.smul_pt) (map g) (map f)
  have h2 := StableClassesOver.mapHom_mapHom (hx₀' := suspBase P.1.Space X'.smul_pt)
    (hx₀'' := suspBase P.1.Space X.smul_pt) (hy₀' := suspBase P.2.Space Y.smul_pt)
    (hy₀'' := suspBase P.2.Space Y.smul_pt)
    (repSmashMap X'.smul_pt X''.smul_pt P.1.Space (map g)) (.id G Smash.base)
    (repSmashMap X.smul_pt X'.smul_pt P.1.Space (map f)) (.id G Smash.base) z
  rw [← h1] at h2
  exact h2.symm

/-- The canonical isomorphisms are natural. -/
theorem transition_classesComap {P Q : DegreePairOver 𝒜} (h : P.degree = Q.degree)
    {X X' : PointedGSpace.{u} G} (f : X ⟶ X') (z : Classes X' Y P) :
    transition X Y h (classesComap P f z) = classesComap Q f (transition X' Y h z) := by
  have h1 := transition_map h f (𝟙 Y) z
  have h2 : ∀ W : GradedRepOver 𝒜, repSmashMap Y.smul_pt Y.smul_pt W.Space (map (𝟙 Y)) =
      .id G Smash.base := fun W ↦ repSmashMap_id
  rw [h2, h2] at h1
  exact h1

/-- **The suspension isomorphisms are natural.** -/
theorem cosuspend_naturality {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : MarkingOver 𝒜 E)
    {a b : 𝒜.RepGroup × ℤ} (h : a + m.gr.degree = b) {X X' : PointedGSpace.{u} G} (f : X ⟶ X')
    (z : Classes X' Y (copairOf a)) :
    cosuspend m X Y h (classesComap (copairOf a) f z) =
      classesComap (copairOf b) ((suspension E).map f) (cosuspend m X' Y h z) := by
  let ν := GradedRepOver.toSum (copairOf b).1 m.gr
  refine (pullSum m X Y (copairOf b).2 ν).injective ((pullSum_cosuspend m h ν _).trans ?_)
  refine (transition_classesComap _ f z).trans
    ((congrArg _ (pullSum_cosuspend m h ν z).symm).trans ?_)
  refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans
    (Eq.trans ?_ (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm)
  exact congrArg (fun k ↦ StableClassesOver.mapHom k _ _)
    (sphereSumInv_naturality (m.lin ν) (m.lin_smul ν) (map f)).symm

/-- The composite of the maps `f^*` and of the isomorphisms `U ⊕ E ≅ N`. -/
theorem pullSum_classesComap {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : MarkingOver 𝒜 E)
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [DistribMulAction G E']
    (m' : MarkingOver 𝒜 E') {X W : PointedGSpace.{u} G} {U V B N : GradedRepOver 𝒜}
    (μ : SumIsoOver U m'.gr B) (μ' : SumIsoOver B m.gr N)
    (f : (suspension E').obj ((suspension E).obj X) ⟶ W)
    (F : PointedEquivariantMap G (RepSuspension G U.Space W.smul_pt)
      (RepSuspension G N.Space X.smul_pt) Smash.base Smash.base)
    (F' : PointedEquivariantMap G (RepSuspension G N.Space X.smul_pt)
      (RepSuspension G U.Space W.smul_pt) Smash.base Smash.base) (hF : ∀ z, F'.1 (F.1 z) = z)
    (h : F.comp (repSmashMap (PointedGSpace.smul_pt _) W.smul_pt U.Space (map f)) =
      (sphereSumMap X.smul_pt (m.lin μ') (m.lin_smul μ')).comp
        (sphereSumMap (suspBase E X.smul_pt) (m'.lin μ) (m'.lin_smul μ)))
    (z : Classes W Y (U, V)) :
    pullSum m X Y V μ' (pullSum m' _ Y V μ (classesComap (U, V) f z)) =
      StableClassesOver.mapHom F' (.id G Smash.base) z := by
  refine (congrArg _ (StableClassesOver.mapHom_mapHom _ _ _ _ _)).trans
    ((StableClassesOver.mapHom_mapHom _ _ _ _ _).trans ?_)
  refine congrArg (fun k ↦ StableClassesOver.mapHom k (.id G Smash.base) z) ?_
  exact PointedEquivariantMap.comp_inverse_eq
    (b' := (sphereSumInv (suspBase E X.smul_pt) (m'.lin μ) (m'.lin_smul μ)).comp
      (sphereSumInv X.smul_pt (m.lin μ') (m.lin_smul μ'))) hF
    (fun z ↦ (congrArg (sphereSumMap X.smul_pt (m.lin μ') (m.lin_smul μ')).1
      (Homeomorph.apply_symm_apply (sphereSumHomeomorph (suspBase E X.smul_pt) (m'.lin μ)) _)).trans
        (Homeomorph.apply_symm_apply (sphereSumHomeomorph X.smul_pt (m.lin μ')) z)) h

end ClassesComap

/-! ### Relations between the suspension isomorphisms -/

section Relations

variable {X Y : PointedGSpace.{u} G} {a b c d : 𝒜.RepGroup × ℤ}

/-- The comparison of two elements after two of the isomorphisms `U ⊕ E ≅ N`. -/
theorem transition_eq_of_pullSum₂ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : MarkingOver 𝒜 E)
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [DistribMulAction G E']
    (m' : MarkingOver 𝒜 E') {U U' V V' B B' N N' : GradedRepOver 𝒜}
    (μ : SumIsoOver U m'.gr B) (ν : SumIsoOver B m.gr N) (μ' : SumIsoOver U' m'.gr B')
    (ν' : SumIsoOver B' m.gr N') (e : degree (U, V) = degree (U', V')) {P : DegreePairOver 𝒜}
    (hN : P.degree = degree (N, V)) (hN' : P.degree = degree (N', V'))
    {w : Classes ((suspension E').obj ((suspension E).obj X)) Y (U, V)}
    {w' : Classes ((suspension E').obj ((suspension E).obj X)) Y (U', V')} (z : Classes X Y P)
    (h : pullSum m X Y V ν (pullSum m' _ Y V μ w) = transition X Y hN z)
    (h' : pullSum m X Y V' ν' (pullSum m' _ Y V' μ' w') = transition X Y hN' z) :
    transition _ Y e w = w' := by
  have e' : degree (B, V) = degree (B', V') := by
    have h1 : U.degree - V.degree = U'.degree - V'.degree := e
    change B.degree - V.degree = B'.degree - V'.degree
    rw [← GradedRepOver.degree_add μ, ← GradedRepOver.degree_add μ', add_sub_right_comm,
        add_sub_right_comm, h1]
  refine transition_eq_of_pullSum m' μ μ' e e' ?_
  refine transition_eq_of_pullSum m ν ν' e' (hN.symm.trans hN') ?_
  rw [h, h', transition_trans]

/-- **The suspension isomorphisms and sums of representations.** -/
theorem cosuspend_prod {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (h : a +
    (repMarking hV).gr.degree = b)
    (h' : b + (repMarking hU).gr.degree = c) (h'' : a + (repMarking (prod_mem hU hV)).gr.degree = d)
    (e : (copairOf c).degree = (copairOf d).degree) (z : Classes X Y (copairOf a)) :
    transition _ Y e (cosuspend (repMarking hU) _ Y h' (cosuspend (repMarking hV) X Y h z)) =
      classesComap (copairOf d) (suspensionProd U V X)
        (cosuspend (repMarking (prod_mem hU hV)) X Y h'' z) := by
  let μ₁ := GradedRepOver.toSum (copairOf d).1 (repMarking hU).gr
  let μ₂ := GradedRepOver.toSum (GradedRepOver.sum (copairOf d).1 (repMarking hU).gr)
      (repMarking hV).gr
  let ν₁ := GradedRepOver.toSum (copairOf c).1 (repMarking hU).gr
  let ν₂ := GradedRepOver.toSum (GradedRepOver.sum (copairOf c).1 (repMarking hU).gr)
      (repMarking hV).gr
  let κ : SumIsoOver (repMarking hU).gr (repMarking hV).gr (repMarking (prod_mem hU hV)).gr :=
    ⟨.refl ℂ _, fun _ _ ↦ rfl, rfl⟩
  obtain ⟨χ, hχ⟩ := SumIso.exists_middle μ₁ κ μ₂
  have hN := degree_pullSum (b := d) (repMarking (prod_mem hU hV)) h'' χ
  refine transition_eq_of_pullSum₂ (repMarking hV) (repMarking hU) ν₁ ν₂ μ₁ μ₂ e
    (degree_pullSum_pullSum (repMarking hV) (repMarking hU) h h' ν₁ ν₂) hN z
    (pullSum_pullSum_cosuspend (repMarking hV) (repMarking hU) h h' ν₁ ν₂ _ z) ?_
  refine Eq.trans ?_ (pullSum_cosuspend _ h'' χ z)
  refine (pullSum_classesComap (repMarking hV)
    (repMarking hU) μ₁ μ₂ (suspensionProd U V X) (sphereSumMap X.smul_pt _
      ((repMarking (prod_mem hU hV)).lin_smul χ)) (sphereSumInv X.smul_pt _
        ((repMarking (prod_mem hU hV)).lin_smul χ)) (Homeomorph.symm_apply_apply _) ?_ _)
  refine Smash.map_ext fun v y ↦ ?_
  induction y using smash₂_induction with
  | h u w x =>
    refine (congrArg (fun y ↦ (sphereSumMap X.smul_pt ((repMarking (prod_mem hU hV)).lin χ)
      ((repMarking (prod_mem hU hV)).lin_smul χ)).1 (Smash.mk v y))
          (sphereSumHomeomorph_mk X.smul_pt
        (LinearEquiv.refl ℝ (U × V)) u w x)).trans ?_
    refine (sphereSumHomeomorph_mk X.smul_pt _ v _ x).trans ?_
    refine Eq.trans ?_ (congrArg (sphereSumMap X.smul_pt ((repMarking hV).lin μ₂)
      ((repMarking hV).lin_smul μ₂)).1 (sphereSumHomeomorph_mk (suspBase V X.smul_pt)
        ((repMarking hU).lin μ₁) v u (Smash.mk w x))).symm
    refine Eq.trans ?_ (sphereSumHomeomorph_mk X.smul_pt _ _ w x).symm
    refine congrArg (Smash.mk · x) (sphereAdd_assoc _ _ _ _ (fun v u w ↦ ?_) v u w)
    refine Eq.trans (congrArg (fun p ↦ χ.lin (v, p)) ?_) (hχ v (u, 0) (w, 0))
    exact Prod.ext rfl (funext fun i : Fin 0 ↦ i.elim0)

/-- The exchange of the spheres `S¹` and `S^V` and the isomorphisms `U ⊕ E ≅ N`. -/
theorem pullSum_twist {V : ComplexRep G} (hV : V ∈ 𝒜) {A B C D E : GradedRepOver 𝒜}
    (κ : SumIsoOver A (lineMarking 𝒜).gr C) (χ : SumIsoOver C (repMarking hV).gr D)
    (μ₁ : SumIsoOver A (repMarking hV).gr E) (μ₂ : SumIsoOver E (lineMarking 𝒜).gr D)
    (h : ∀ a b f, μ₂.lin (μ₁.lin (a, f), b) = χ.lin (κ.lin (a, b), f))
    (z : Classes ((suspension V).obj ((suspension (TrivialRep G 1)).obj X)) Y (A, B)) :
    pullSum (repMarking hV) X Y B χ (pullSum (lineMarking 𝒜) _ Y B κ
      (classesComap (A, B) (suspensionTwist V X) z)) =
        pullSum (lineMarking 𝒜) X Y B μ₂ (pullSum (repMarking hV) _ Y B μ₁ z) := by
  let F₁ := sphereSumMap (suspBase (TrivialRep G 1) X.smul_pt) _ ((repMarking hV).lin_smul μ₁)
  let F₂ := sphereSumMap X.smul_pt _ ((lineMarking 𝒜).lin_smul μ₂)
  let F₁' := sphereSumInv (suspBase (TrivialRep G 1) X.smul_pt) _ ((repMarking hV).lin_smul μ₁)
  let F₂' := sphereSumInv X.smul_pt _ ((lineMarking 𝒜).lin_smul μ₂)
  have h1 : ∀ z, (F₁'.comp F₂').1 ((F₂.comp F₁).1 z) = z := fun z ↦
    (congrArg F₁'.1 (Homeomorph.symm_apply_apply (sphereSumHomeomorph X.smul_pt
      ((lineMarking 𝒜).lin μ₂)) (F₁.1 z))).trans (Homeomorph.symm_apply_apply (sphereSumHomeomorph
        (suspBase (TrivialRep G 1) X.smul_pt) ((repMarking hV).lin μ₁)) z)
  have h2 : pullSum (lineMarking 𝒜) X Y B μ₂ (pullSum (repMarking hV) _ Y B μ₁ z) =
      StableClassesOver.mapHom (F₁'.comp F₂') (.id G Smash.base) z :=
    StableClassesOver.mapHom_mapHom F₁' (.id G Smash.base) F₂' (.id G Smash.base) z
  exact (pullSum_classesComap (repMarking hV) (lineMarking 𝒜) κ χ (suspensionTwist V X)
    (F₂.comp F₁) (F₁'.comp F₂') h1 (sphereSumMap_comp_twist V κ χ μ₁ μ₂ h) z).trans h2.symm

/-- **The two suspension isomorphisms** for `V` and for `ℝ` **commute** up to the exchange of the
two spheres. -/
theorem cosuspend_twist {V : ComplexRep G} (hV : V ∈ 𝒜) (h : a + (lineMarking 𝒜).gr.degree = b)
    (h' : b + (repMarking hV).gr.degree = c) {b' : 𝒜.RepGroup × ℤ}
    (k : a + (repMarking hV).gr.degree = b') (k' : b' + (lineMarking 𝒜).gr.degree = d)
    (e : (copairOf c).degree = (copairOf d).degree) (z : Classes X Y (copairOf a)) :
    transition _ Y e (classesComap (copairOf c) (suspensionTwist V X)
        (cosuspend (repMarking hV) _ Y h' (cosuspend (lineMarking 𝒜) X Y h z))) =
      cosuspend (lineMarking 𝒜) _ Y k' (cosuspend (repMarking hV) X Y k z) := by
  let μ₁ := GradedRepOver.toSum (copairOf c).1 (repMarking hV).gr
  let ν₁ := GradedRepOver.toSum (copairOf d).1 (lineMarking 𝒜).gr
  let ν₂ := GradedRepOver.toSum (GradedRepOver.sum (copairOf d).1 (lineMarking 𝒜).gr)
      (repMarking hV).gr
  let κ := GradedRepOver.toSum (copairOf c).1 (lineMarking 𝒜).gr
  let χ := GradedRepOver.toSum (GradedRepOver.sum (copairOf c).1 (lineMarking 𝒜).gr)
      (repMarking hV).gr
  obtain ⟨μ₂, hχ⟩ := SumIso.exists_swap rfl κ χ μ₁
  refine transition_eq_of_pullSum₂ (repMarking hV) (lineMarking 𝒜) κ χ ν₁ ν₂ e
    (degree_pullSum_pullSum (lineMarking 𝒜) (repMarking hV) h h' μ₁ μ₂)
    (degree_pullSum_pullSum (repMarking hV) (lineMarking 𝒜) k k' ν₁ ν₂) z ?_
    (pullSum_pullSum_cosuspend (repMarking hV) (lineMarking 𝒜) k k' ν₁ ν₂ _ z)
  refine Eq.trans ?_ (pullSum_pullSum_cosuspend (lineMarking 𝒜) (repMarking hV) h h' μ₁ μ₂ _ z)
  exact pullSum_twist hV κ χ μ₁ μ₂ hχ _

/-- **The suspension isomorphisms and isomorphisms of representations.** -/
theorem cosuspend_congr {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (i : U ≃ₗ[ℂ] V)
    (hi : ∀ (g : G) u, i (g • u) = g • i u) (h : a + (repMarking hU).gr.degree = b)
    (h' : a + (repMarking hV).gr.degree = c) (e : (copairOf c).degree = (copairOf b).degree)
    (z : Classes X Y (copairOf a)) :
    transition _ Y e (classesComap (copairOf c) (suspensionCongr i hi X)
        (cosuspend (repMarking hV) X Y h' z)) = cosuspend (repMarking hU) X Y h z := by
  let μ := GradedRepOver.toSum (copairOf c).1 (repMarking hV).gr
  let μ' := GradedRepOver.toSum (copairOf b).1 (repMarking hU).gr
  let χ : SumIsoOver (copairOf c).1 (repMarking hU).gr _ := μ.precompRight i hi
  have hd : a + (repMarking hU).gr.degree = c := by
    rw [← h', degree_repMarking, degree_repMarking, AdmissibleReps.classOf_congr ⟨i, hi⟩ hU hV]
  have hN := degree_pullSum (repMarking hU) hd χ
  refine transition_eq_of_pullSum (repMarking hU) χ μ' e
    (hN.symm.trans (degree_pullSum _ h μ')) ?_
  refine Eq.trans (congrArg _ ?_) ((transition_trans hN _ z).trans
    (pullSum_cosuspend _ h μ' z).symm)
  refine Eq.trans ?_ (pullSum_cosuspend (repMarking hV) h' μ z)
  refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans ?_
  refine congrArg (fun k ↦ StableClassesOver.mapHom k (.id G Smash.base) _) ?_
  refine PointedEquivariantMap.comp_inverse_eq
    (f := sphereSumMap X.smul_pt _ ((repMarking hV).lin_smul μ))
    (b := sphereSumMap X.smul_pt _ ((repMarking hU).lin_smul χ))
    (Homeomorph.symm_apply_apply (sphereSumHomeomorph X.smul_pt ((repMarking hV).lin μ)))
    (Homeomorph.apply_symm_apply (sphereSumHomeomorph X.smul_pt ((repMarking hU).lin χ))) ?_
  refine Smash.map_ext fun v y ↦ ?_
  induction y using Smash.mk_induction with
  | h u x =>
    refine (sphereSumHomeomorph_mk X.smul_pt ((repMarking hV).lin μ) v (OnePoint.map i u) x).trans
      (Eq.trans ?_ (sphereSumHomeomorph_mk X.smul_pt ((repMarking hU).lin χ) v u x).symm)
    refine congrArg (Smash.mk · x) ?_
    cases v with
    | infty => rfl
    | coe v =>
      cases u with
      | infty => rfl
      | coe u => rfl

end Relations

end StableOver

end TopComb
