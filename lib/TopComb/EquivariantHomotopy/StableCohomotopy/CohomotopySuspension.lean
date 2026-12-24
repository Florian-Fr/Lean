module

public import TopComb.EquivariantHomotopy.StableTheories.StableHomotopyTheory

/-!
# Suspension isomorphisms of stable equivariant cohomotopy

Let `G` be a finite group and `Y` a pointed `G`-space. For `a ∈ R(G) × ℤ` let
`ω_Gᵃ(X; Y) = ω₀ᴳ(S^U ∧ X; S^V ∧ Y)`, where `(U, V)` is a pair of representations of the degree
`U - V = -a`. This file contains the suspension isomorphisms

`ω_Gᵃ(X; Y) ≅ ω_G^{a+E}(S^E ∧ X; Y)`

(`cosuspend`) and the relations between them (T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, p. 144–145). It is the dual of `TopComb.EquivariantHomotopy.StableTheories.VirtualDegrees`
and `TopComb.EquivariantHomotopy.StableTheories.StableHomotopyTheory`:

* `StableClasses.map_sphereSumInv_shift`: the shift maps and the homeomorphisms
  `S^N ∧ X ≅ S^U ∧ S^E ∧ X`, for `U ⊕ E ≅ N`;
* `DegreePair.pullSum`, `DegreePair.pullSum_transition`: the isomorphisms
  `ω₀ᴳ(S^U ∧ S^E ∧ X; S^V ∧ Y) ≅ ω₀ᴳ(S^N ∧ X; S^V ∧ Y)`;
* `cosuspend_prod`, `cosuspend_twist`, `cosuspend_congr`: the relations.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti CategoryTheory

universe u v

namespace TopComb

open PointedGSpace DegreePair

/-! ### Inverses of the homeomorphisms `S^V ∧ S^E ∧ X ≅ S^N ∧ X` -/

section Inverse

variable {G : Type*} [Group G]

/-- If `f ∘ a = b` for bijections `f`, `b` with the inverses `f'`, `b'`, then `a ∘ b' = f'`. -/
theorem PointedEquivariantMap.comp_inverse_eq {X Y Z : Type*} [TopologicalSpace X] [MulAction G X]
    [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Z] [MulAction G Z] {x₀ : X} {y₀ : Y}
    {z₀ : Z} {f : PointedEquivariantMap G Y Z y₀ z₀} {f' : PointedEquivariantMap G Z Y z₀ y₀}
    {b : PointedEquivariantMap G X Z x₀ z₀} {b' : PointedEquivariantMap G Z X z₀ x₀}
    {a : PointedEquivariantMap G X Y x₀ y₀} (hf : ∀ y, f'.1 (f.1 y) = y)
    (hb : ∀ z, b.1 (b'.1 z) = z) (h : f.comp a = b) : a.comp b' = f' := by
  refine Subtype.ext (EquivariantMap.ext fun z ↦ (hf _).symm.trans (congrArg f'.1 ?_))
  exact (congrArg (fun k : PointedEquivariantMap G X Z x₀ z₀ ↦ k.1 (b'.1 z)) h).trans (hb z)

end Inverse

/-! ### Shift maps -/

section Rep

variable {G : Type*} [Group G] {A U V U' V' E N N' : Type*}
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

variable (hk₀) in
/-- The homeomorphisms `S^A ∧ S^U ∧ S^E ∧ K → S^{N'} ∧ K` of the two ways to add the
representations agree. -/
theorem sphereSumMap_comp_repSmashMap {φ : (A × U) ≃ₗ[ℝ] U'}
    {hφ : ∀ (g : G) p, φ (g • p) = g • φ p} {μ : (U × E) ≃ₗ[ℝ] N}
    {hμ : ∀ (g : G) p, μ (g • p) = g • μ p} {μ' : (U' × E) ≃ₗ[ℝ] N'}
    {hμ' : ∀ (g : G) p, μ' (g • p) = g • μ' p} (χ : (A × N) ≃ₗ[ℝ] N')
    (hχ : ∀ (g : G) p, χ (g • p) = g • χ p)
    (h : ∀ a u e, χ (a, μ (u, e)) = μ' (φ (a, u), e)) :
    (sphereSumMap hk₀ χ hχ).comp (repSmashMap (suspBase U (suspBase E hk₀)) (suspBase N hk₀) A
      (sphereSumMap hk₀ μ hμ)) =
        (sphereSumMap hk₀ μ' hμ').comp (sphereSumMap (suspBase E hk₀) φ hφ) := by
  refine Smash.map_ext fun a w ↦ ?_
  induction w using smash₂_induction with
  | h v e x =>
    refine Eq.trans ?_ (congrArg (sphereSumMap hk₀ μ' hμ').1
      (sphereSumHomeomorph_mk (suspBase E hk₀) φ a v (Smash.mk e x))).symm
    refine Eq.trans ?_ (sphereSumHomeomorph_mk hk₀ μ' _ e x).symm
    refine (congrArg (fun y ↦ (sphereSumMap hk₀ χ hχ).1 (Smash.mk a y))
      (sphereSumHomeomorph_mk hk₀ μ v e x)).trans ?_
    refine (sphereSumHomeomorph_mk hk₀ χ a _ x).trans ?_
    exact congrArg (Smash.mk · x) (sphereAdd_assoc χ μ μ' φ h a v e)

variable (φ : (A × U) ≃ₗ[ℝ] U') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
  (ψ : (A × V) ≃ₗ[ℝ] V') (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)

/-- **The shift maps are compatible with the homeomorphisms** `S^N ∧ K ≅ S^U ∧ S^E ∧ K` of
isomorphisms `U ⊕ E ≅ N`. -/
theorem StableClasses.map_sphereSumInv_shift {μ : (U × E) ≃ₗ[ℝ] N}
    {hμ : ∀ (g : G) p, μ (g • p) = g • μ p} {μ' : (U' × E) ≃ₗ[ℝ] N'}
    {hμ' : ∀ (g : G) p, μ' (g • p) = g • μ' p} (χ : (A × N) ≃ₗ[ℝ] N')
    (hχ : ∀ (g : G) p, χ (g • p) = g • χ p)
    (h : ∀ a u e, χ (a, μ (u, e)) = μ' (φ (a, u), e))
    (z : StableClasses (suspBase U (suspBase E hk₀)) (suspBase V hx₀)) :
    (StableClasses.map (sphereSumInv hk₀ μ' hμ') (.id G Smash.base)
      (shift φ hφ ψ hψ z : StableClasses (suspBase U' (suspBase E hk₀)) (suspBase V' hx₀)) :
        StableClasses (suspBase N' hk₀) (suspBase V' hx₀)) =
      shift χ hχ ψ hψ (StableClasses.map (sphereSumInv hk₀ μ hμ) (.id G Smash.base) z :
        StableClasses (suspBase N hk₀) (suspBase V hx₀)) := by
  rw [shift_apply, shift_apply, suspend_map, repSmashMap_id]
  refine (map_map _ _ _ _ _).trans (Eq.trans ?_ (map_map _ _ _ _ _).symm)
  refine congrArg (fun k ↦ StableClasses.map k (sphereSumMap hx₀ ψ hψ) _) ?_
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

variable {G : Type v} [Group G]

/-! ### Suspensions of the first variable -/

namespace DegreePair

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DistribMulAction G E] (m : Marking (G := G) E) (X Y : PointedGSpace.{u} G)

/-- **The isomorphism** `ω₀ᴳ(S^U ∧ S^E ∧ X; S^V ∧ Y) ≅ ω₀ᴳ(S^N ∧ X; S^V ∧ Y)` of an isomorphism
`U ⊕ E ≅ N`. -/
def pullSum (V : GradedRep G) {U N : GradedRep G} (μ : SumIso U m.rep N) :
    Classes ((suspension E).obj X) Y (U, V) ≃+ Classes X Y (N, V) :=
  AddEquiv.ofBijective (StableClasses.mapHom (sphereSumInv X.smul_pt (m.lin μ) (m.lin_smul μ))
    (.id G Smash.base))
    (StableClasses.bijective_map _ _ (sphereSumMap X.smul_pt (m.lin μ) (m.lin_smul μ))
      (.id G Smash.base) (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _)
        (fun _ ↦ rfl) (fun _ ↦ rfl))

variable {X Y}

theorem pullSum_apply (V : GradedRep G) {U N : GradedRep G} (μ : SumIso U m.rep N)
    (z : Classes ((suspension E).obj X) Y (U, V)) : pullSum m X Y V μ z =
      StableClasses.map (sphereSumInv X.smul_pt (m.lin μ) (m.lin_smul μ)) (.id G Smash.base) z :=
  rfl

/-- **The canonical isomorphisms are compatible with the isomorphisms** `U ⊕ E ≅ N`. -/
theorem pullSum_transition [Finite G] {U U' V V' N N' : GradedRep G} (μ : SumIso U m.rep N)
    (μ' : SumIso U' m.rep N') (h : degree (U, V) = degree (U', V'))
    (h' : degree (N, V) = degree (N', V')) (z : Classes ((suspension E).obj X) Y (U, V)) :
    pullSum m X Y V' μ' (transition ((suspension E).obj X) Y h z) =
      transition X Y h' (pullSum m X Y V μ z) := by
  obtain ⟨⟨N₀, N₁⟩, ⟨D⟩, ⟨D'⟩⟩ := exists_common h
  let ν := SumIso.toSum N₀ m.rep
  obtain ⟨χ, hχ⟩ := SumIso.exists_middle D.φ μ ν
  obtain ⟨χ', hχ'⟩ := SumIso.exists_middle D'.φ μ' ν
  let F : DegreeHom (N, V) (SumIso.sum N₀ m.rep, N₁) := ⟨D.A, χ, D.ψ⟩
  let F' : DegreeHom (N', V') (SumIso.sum N₀ m.rep, N₁) := ⟨D'.A, χ', D'.ψ⟩
  refine eq_transition h' F F' ?_
  have h1 := StableClasses.map_sphereSumInv_shift (hk₀ := X.smul_pt) (hx₀ := Y.smul_pt)
    D.φ.lin D.φ.lin_smul D.ψ.lin D.ψ.lin_smul (hμ := m.lin_smul μ) (hμ' := m.lin_smul ν)
    χ.lin χ.lin_smul (fun a v e ↦ hχ a v (m.iso e)) z
  have h2 := StableClasses.map_sphereSumInv_shift (hk₀ := X.smul_pt) (hx₀ := Y.smul_pt)
    D'.φ.lin D'.φ.lin_smul D'.ψ.lin D'.ψ.lin_smul (hμ := m.lin_smul μ') (hμ' := m.lin_smul ν)
    χ'.lin χ'.lin_smul (fun a v e ↦ hχ' a v (m.iso e)) (transition _ Y h z)
  refine h2.symm.trans (Eq.trans (congrArg _ ?_) h1)
  exact transition_spec h D D' z

end DegreePair

variable [Finite G]

/-- **A pair of representations for the cohomological degree `a`**: a pair `(U, V)` with
`U - V = -a`. -/
def copairOf (a : repRing ℂ G × ℤ) : DegreePair G := pairOf (-a)

theorem degree_copairOf (a : repRing ℂ G × ℤ) : (copairOf a).degree = -a := degree_pairOf _

theorem degree_copairOf_eq {a b : repRing ℂ G × ℤ} (h : a = b) :
    (copairOf a).degree = (copairOf b).degree := by rw [h]

section Suspend

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DistribMulAction G E] (m : Marking (G := G) E)
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [DistribMulAction G E']
  (m' : Marking (G := G) E') (X Y : PointedGSpace.{u} G) {a b c : repRing ℂ G × ℤ}

omit [FiniteDimensional ℝ E] in
theorem degree_pullSum (h : a + m.rep.degree = b) {N : GradedRep G}
    (μ : SumIso (copairOf b).1 m.rep N) :
    (copairOf a).degree = DegreePair.degree (N, (copairOf b).2) := by
  change _ = N.degree - (copairOf b).2.degree
  have h1 : (copairOf b).1.degree - (copairOf b).2.degree = -b := degree_copairOf b
  rw [degree_copairOf, ← μ.degree_add, add_sub_right_comm, h1, ← h]
  abel

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem degree_pullSum_pullSum (h : a + m.rep.degree = b) (h' : b + m'.rep.degree = c)
    {B N : GradedRep G} (μ : SumIso (copairOf c).1 m'.rep B) (μ' : SumIso B m.rep N) :
    (copairOf a).degree = DegreePair.degree (N, (copairOf c).2) := by
  have h1 : (copairOf c).1.degree - (copairOf c).2.degree = -c := degree_copairOf c
  change _ = N.degree - (copairOf c).2.degree
  rw [degree_copairOf, ← μ'.degree_add, ← μ.degree_add, add_sub_right_comm, add_sub_right_comm,
    h1, ← h', ← h]
  abel

/-- **The suspension isomorphism** `ω_Gᵃ(X; Y) ≅ ω_G^{a+E}(S^E ∧ X; Y)`. -/
def cosuspend (h : a + m.rep.degree = b) :
    Classes X Y (copairOf a) ≃+ Classes ((suspension E).obj X) Y (copairOf b) :=
  (transition X Y (degree_pullSum m h (SumIso.toSum _ _))).trans
    (pullSum m X Y (copairOf b).2 (SumIso.toSum _ _)).symm

variable {X Y}

/-- The characterization of the suspension isomorphism. -/
theorem pullSum_cosuspend (h : a + m.rep.degree = b) {N : GradedRep G}
    (μ : SumIso (copairOf b).1 m.rep N) (z : Classes X Y (copairOf a)) :
    pullSum m X Y (copairOf b).2 μ (cosuspend m X Y h z) =
      transition X Y (degree_pullSum m h μ) z := by
  have h1 := pullSum_transition (X := X) (Y := Y) m (SumIso.toSum (copairOf b).1 m.rep) μ rfl
    ((degree_pullSum m h (SumIso.toSum _ _)).symm.trans (degree_pullSum m h μ))
    (cosuspend m X Y h z)
  refine (congrArg (pullSum m X Y (copairOf b).2 μ) (transition_refl _ _).symm).trans
    (h1.trans ?_)
  refine (congrArg (transition X Y _) (AddEquiv.apply_symm_apply (pullSum m X Y (copairOf b).2
    (SumIso.toSum (copairOf b).1 m.rep)) _)).trans (transition_trans _ _ _)

/-- The characterization of the composite of two suspension isomorphisms. -/
theorem pullSum_pullSum_cosuspend (h : a + m.rep.degree = b) (h' : b + m'.rep.degree = c)
    {B N : GradedRep G} (μ : SumIso (copairOf c).1 m'.rep B) (μ' : SumIso B m.rep N)
    (hN : (copairOf a).degree = DegreePair.degree (N, (copairOf c).2))
    (z : Classes X Y (copairOf a)) :
    pullSum m X Y (copairOf c).2 μ' (pullSum m' _ Y (copairOf c).2 μ
      (cosuspend m' _ Y h' (cosuspend m X Y h z))) = transition X Y hN z := by
  let ν := SumIso.toSum (copairOf b).1 m.rep
  have h1 := pullSum_transition (X := X) (Y := Y) m (U := (copairOf b).1) (V := (copairOf b).2)
    ν μ' (degree_pullSum m' h' μ) ((degree_pullSum m h ν).symm.trans hN) (cosuspend m X Y h z)
  exact (congrArg (pullSum m X Y (copairOf c).2 μ') (pullSum_cosuspend m' h' μ _)).trans
    (h1.trans ((congrArg (transition X Y _) (pullSum_cosuspend m h ν z)).trans
      (transition_trans _ _ _)))

theorem transition_eq_of_pullSum {U U' V V' N N' : GradedRep G} (μ : SumIso U m.rep N)
    (μ' : SumIso U' m.rep N') (e : degree (U, V) = degree (U', V'))
    (e' : degree (N, V) = degree (N', V')) {w : Classes ((suspension E).obj X) Y (U, V)}
    {w' : Classes ((suspension E).obj X) Y (U', V')}
    (h : transition X Y e' (pullSum m X Y V μ w) = pullSum m X Y V' μ' w') :
    transition ((suspension E).obj X) Y e w = w' :=
  (pullSum m X Y V' μ').injective ((pullSum_transition m μ μ' e e' w).trans h)

end Suspend

/-! ### Induced homomorphisms -/

section ClassesComap

variable {Y : PointedGSpace.{u} G}

omit [Finite G] in
/-- The homomorphism `f^* : ω₀ᴳ(S^U ∧ X'; S^V ∧ Y) → ω₀ᴳ(S^U ∧ X; S^V ∧ Y)`. -/
def classesComap (P : DegreePair G) {X X' : PointedGSpace.{u} G} (f : X ⟶ X') :
    Classes X' Y P →+ Classes X Y P :=
  StableClasses.mapHom (repSmashMap X.smul_pt X'.smul_pt P.1.Space (map f)) (.id G Smash.base)

omit [Finite G] in
theorem classesComap_id (P : DegreePair G) (X : PointedGSpace.{u} G) (z : Classes X Y P) :
    classesComap P (𝟙 X) z = z :=
  (congrArg (fun k ↦ StableClasses.map k (.id G Smash.base) z)
    (repSmashMap_id (hx₀ := X.smul_pt) (V := P.1.Space))).trans (StableClasses.map_id z)

omit [Finite G] in
theorem classesComap_comp (P : DegreePair G) {X X' X'' : PointedGSpace.{u} G} (f : X ⟶ X')
    (g : X' ⟶ X'') (z : Classes X'' Y P) :
    classesComap P (f ≫ g) z = classesComap P f (classesComap P g z) := by
  have h1 : repSmashMap X.smul_pt X''.smul_pt P.1.Space (map (f ≫ g)) =
      (repSmashMap X'.smul_pt X''.smul_pt P.1.Space (map g)).comp
        (repSmashMap X.smul_pt X'.smul_pt P.1.Space (map f)) :=
    repSmashMap_comp (hx₀ := X.smul_pt) (hx₀' := X'.smul_pt) (hx₀'' := X''.smul_pt) (map g) (map f)
  have h2 := StableClasses.map_map (hx₀' := suspBase P.1.Space X'.smul_pt)
    (hx₀'' := suspBase P.1.Space X.smul_pt) (hy₀' := suspBase P.2.Space Y.smul_pt)
    (hy₀'' := suspBase P.2.Space Y.smul_pt)
    (repSmashMap X'.smul_pt X''.smul_pt P.1.Space (map g)) (.id G Smash.base)
    (repSmashMap X.smul_pt X'.smul_pt P.1.Space (map f)) (.id G Smash.base) z
  rw [← h1] at h2
  exact h2.symm

/-- The canonical isomorphisms are natural. -/
theorem transition_classesComap {P Q : DegreePair G} (h : P.degree = Q.degree)
    {X X' : PointedGSpace.{u} G} (f : X ⟶ X') (z : Classes X' Y P) :
    transition X Y h (classesComap P f z) = classesComap Q f (transition X' Y h z) := by
  have h1 := transition_map h f (𝟙 Y) z
  have h2 : ∀ W : GradedRep G, repSmashMap Y.smul_pt Y.smul_pt W.Space (map (𝟙 Y)) =
      .id G Smash.base := fun W ↦ repSmashMap_id
  rw [h2, h2] at h1
  exact h1

/-- **The suspension isomorphisms are natural.** -/
theorem cosuspend_naturality {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : Marking (G := G) E)
    {a b : repRing ℂ G × ℤ} (h : a + m.rep.degree = b) {X X' : PointedGSpace.{u} G} (f : X ⟶ X')
    (z : Classes X' Y (copairOf a)) :
    cosuspend m X Y h (classesComap (copairOf a) f z) =
      classesComap (copairOf b) ((suspension E).map f) (cosuspend m X' Y h z) := by
  let ν := SumIso.toSum (copairOf b).1 m.rep
  refine (pullSum m X Y (copairOf b).2 ν).injective ((pullSum_cosuspend m h ν _).trans ?_)
  refine (transition_classesComap _ f z).trans
    ((congrArg _ (pullSum_cosuspend m h ν z).symm).trans ?_)
  refine (StableClasses.map_map _ _ _ _ _).trans
    (Eq.trans ?_ (StableClasses.map_map _ _ _ _ _).symm)
  exact congrArg (fun k ↦ StableClasses.map k _ _)
    (sphereSumInv_naturality (m.lin ν) (m.lin_smul ν) (map f)).symm

omit [Finite G] in
/-- The composite of the maps `f^*` and of the isomorphisms `U ⊕ E ≅ N`. -/
theorem pullSum_classesComap {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : Marking (G := G) E)
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [DistribMulAction G E']
    (m' : Marking (G := G) E') {X W : PointedGSpace.{u} G} {U V B N : GradedRep G}
    (μ : SumIso U m'.rep B) (μ' : SumIso B m.rep N)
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
      StableClasses.map F' (.id G Smash.base) z := by
  refine (congrArg _ (StableClasses.map_map _ _ _ _ _)).trans
    ((StableClasses.map_map _ _ _ _ _).trans ?_)
  refine congrArg (fun k ↦ StableClasses.map k (.id G Smash.base) z) ?_
  exact PointedEquivariantMap.comp_inverse_eq
    (b' := (sphereSumInv (suspBase E X.smul_pt) (m'.lin μ) (m'.lin_smul μ)).comp
      (sphereSumInv X.smul_pt (m.lin μ') (m.lin_smul μ'))) hF
    (fun z ↦ (congrArg (sphereSumMap X.smul_pt (m.lin μ') (m.lin_smul μ')).1
      (Homeomorph.apply_symm_apply (sphereSumHomeomorph (suspBase E X.smul_pt) (m'.lin μ)) _)).trans
        (Homeomorph.apply_symm_apply (sphereSumHomeomorph X.smul_pt (m.lin μ')) z)) h

end ClassesComap

/-! ### Relations between the suspension isomorphisms -/

section Relations

variable {X Y : PointedGSpace.{u} G} {a b c d : repRing ℂ G × ℤ}

/-- The comparison of two elements after two of the isomorphisms `U ⊕ E ≅ N`. -/
theorem transition_eq_of_pullSum₂ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : Marking (G := G) E)
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [DistribMulAction G E']
    (m' : Marking (G := G) E') {U U' V V' B B' N N' : GradedRep G}
    (μ : SumIso U m'.rep B) (ν : SumIso B m.rep N) (μ' : SumIso U' m'.rep B')
    (ν' : SumIso B' m.rep N') (e : degree (U, V) = degree (U', V')) {P : DegreePair G}
    (hN : P.degree = degree (N, V)) (hN' : P.degree = degree (N', V'))
    {w : Classes ((suspension E').obj ((suspension E).obj X)) Y (U, V)}
    {w' : Classes ((suspension E').obj ((suspension E).obj X)) Y (U', V')} (z : Classes X Y P)
    (h : pullSum m X Y V ν (pullSum m' _ Y V μ w) = transition X Y hN z)
    (h' : pullSum m X Y V' ν' (pullSum m' _ Y V' μ' w') = transition X Y hN' z) :
    transition _ Y e w = w' := by
  have e' : degree (B, V) = degree (B', V') := by
    have h1 : U.degree - V.degree = U'.degree - V'.degree := e
    change B.degree - V.degree = B'.degree - V'.degree
    rw [← μ.degree_add, ← μ'.degree_add, add_sub_right_comm, add_sub_right_comm, h1]
  refine transition_eq_of_pullSum m' μ μ' e e' ?_
  refine transition_eq_of_pullSum m ν ν' e' (hN.symm.trans hN') ?_
  rw [h, h', transition_trans]

/-- **The suspension isomorphisms and sums of representations.** -/
theorem cosuspend_prod (U V : ComplexRep G) (h : a + (repMarking V).rep.degree = b)
    (h' : b + (repMarking U).rep.degree = c) (h'' : a + (repMarking (U.prod V)).rep.degree = d)
    (e : (copairOf c).degree = (copairOf d).degree) (z : Classes X Y (copairOf a)) :
    transition _ Y e (cosuspend (repMarking U) _ Y h' (cosuspend (repMarking V) X Y h z)) =
      classesComap (copairOf d) (suspensionProd U V X)
        (cosuspend (repMarking (U.prod V)) X Y h'' z) := by
  let μ₁ := SumIso.toSum (copairOf d).1 (repMarking U).rep
  let μ₂ := SumIso.toSum (SumIso.sum (copairOf d).1 (repMarking U).rep) (repMarking V).rep
  let ν₁ := SumIso.toSum (copairOf c).1 (repMarking U).rep
  let ν₂ := SumIso.toSum (SumIso.sum (copairOf c).1 (repMarking U).rep) (repMarking V).rep
  let κ : SumIso (repMarking U).rep (repMarking V).rep (repMarking (U.prod V)).rep :=
    ⟨.refl ℂ _, fun _ _ ↦ rfl, rfl⟩
  obtain ⟨χ, hχ⟩ := SumIso.exists_middle μ₁ κ μ₂
  have hN := degree_pullSum (b := d) (repMarking (U.prod V)) h'' χ
  refine transition_eq_of_pullSum₂ (repMarking V) (repMarking U) ν₁ ν₂ μ₁ μ₂ e
    (degree_pullSum_pullSum (repMarking V) (repMarking U) h h' ν₁ ν₂) hN z
    (pullSum_pullSum_cosuspend (repMarking V) (repMarking U) h h' ν₁ ν₂ _ z) ?_
  refine Eq.trans ?_ (pullSum_cosuspend _ h'' χ z)
  refine (pullSum_classesComap (repMarking V)
    (repMarking U) μ₁ μ₂ (suspensionProd U V X) (sphereSumMap X.smul_pt _
      ((repMarking (U.prod V)).lin_smul χ)) (sphereSumInv X.smul_pt _
        ((repMarking (U.prod V)).lin_smul χ)) (Homeomorph.symm_apply_apply _) ?_ _)
  refine Smash.map_ext fun v y ↦ ?_
  induction y using smash₂_induction with
  | h u w x =>
    refine (congrArg (fun y ↦ (sphereSumMap X.smul_pt ((repMarking (U.prod V)).lin χ)
      ((repMarking (U.prod V)).lin_smul χ)).1 (Smash.mk v y)) (sphereSumHomeomorph_mk X.smul_pt
        (LinearEquiv.refl ℝ (U × V)) u w x)).trans ?_
    refine (sphereSumHomeomorph_mk X.smul_pt _ v _ x).trans ?_
    refine Eq.trans ?_ (congrArg (sphereSumMap X.smul_pt ((repMarking V).lin μ₂)
      ((repMarking V).lin_smul μ₂)).1 (sphereSumHomeomorph_mk (suspBase V X.smul_pt)
        ((repMarking U).lin μ₁) v u (Smash.mk w x))).symm
    refine Eq.trans ?_ (sphereSumHomeomorph_mk X.smul_pt _ _ w x).symm
    refine congrArg (Smash.mk · x) (sphereAdd_assoc _ _ _ _ (fun v u w ↦ ?_) v u w)
    refine Eq.trans (congrArg (fun p ↦ χ.lin (v, p)) ?_) (hχ v (u, 0) (w, 0))
    exact Prod.ext rfl (funext fun i : Fin 0 ↦ i.elim0)

omit [Finite G] in
/-- The homeomorphisms `S^A ∧ S¹ ∧ S^V ∧ X → S^D ∧ X` of the two orders of the suspensions. -/
theorem sphereSumMap_comp_twist (V : ComplexRep G) {A C D E : GradedRep G}
    (κ : SumIso A (lineMarking G).rep C) (χ : SumIso C (repMarking V).rep D)
    (μ₁ : SumIso A (repMarking V).rep E) (μ₂ : SumIso E (lineMarking G).rep D)
    (h : ∀ a b f, μ₂.lin (μ₁.lin (a, f), b) = χ.lin (κ.lin (a, b), f)) :
    ((sphereSumMap X.smul_pt _ ((lineMarking G).lin_smul μ₂)).comp (sphereSumMap
      (suspBase (TrivialRep G 1) X.smul_pt) _ ((repMarking V).lin_smul μ₁))).comp
        (repSmashMap (suspBase (TrivialRep G 1) (suspBase V X.smul_pt))
          (suspBase V (suspBase (TrivialRep G 1) X.smul_pt)) A.Space (map (suspensionTwist V X))) =
      (sphereSumMap X.smul_pt _ ((repMarking V).lin_smul χ)).comp (sphereSumMap
        (suspBase V X.smul_pt) _ ((lineMarking G).lin_smul κ)) := by
  refine Smash.map_ext fun v y ↦ ?_
  induction y using smash₂_induction with
  | h t w x =>
    refine (congrArg (fun y ↦ (sphereSumMap X.smul_pt ((lineMarking G).lin μ₂)
      ((lineMarking G).lin_smul μ₂)).1 ((sphereSumMap (suspBase (TrivialRep G 1) X.smul_pt)
        ((repMarking V).lin μ₁) ((repMarking V).lin_smul μ₁)).1 (Smash.mk v y)))
          (twistMap_mk X.smul_pt t w x)).trans ?_
    refine (congrArg (sphereSumMap X.smul_pt ((lineMarking G).lin μ₂)
      ((lineMarking G).lin_smul μ₂)).1 (sphereSumHomeomorph_mk (suspBase (TrivialRep G 1)
        X.smul_pt) ((repMarking V).lin μ₁) v w (Smash.mk t x))).trans ?_
    refine (sphereSumHomeomorph_mk X.smul_pt _ _ t x).trans ?_
    refine Eq.trans ?_ (congrArg (sphereSumMap X.smul_pt ((repMarking V).lin χ)
      ((repMarking V).lin_smul χ)).1 (sphereSumHomeomorph_mk (suspBase V X.smul_pt)
        ((lineMarking G).lin κ) v t (Smash.mk w x))).symm
    refine Eq.trans ?_ (sphereSumHomeomorph_mk X.smul_pt _ _ w x).symm
    refine congrArg (Smash.mk · x) ?_
    cases v with
    | infty => rfl
    | coe v =>
      cases w with
      | infty => exact (sphereAdd_infty_right _ _).symm
      | coe w =>
        cases t with
        | infty => rfl
        | coe t => exact congrArg OnePoint.some (h v (0, t) (w, 0))

omit [Finite G] in
/-- The exchange of the spheres `S¹` and `S^V` and the isomorphisms `U ⊕ E ≅ N`. -/
theorem pullSum_twist (V : ComplexRep G) {A B C D E : GradedRep G}
    (κ : SumIso A (lineMarking G).rep C) (χ : SumIso C (repMarking V).rep D)
    (μ₁ : SumIso A (repMarking V).rep E) (μ₂ : SumIso E (lineMarking G).rep D)
    (h : ∀ a b f, μ₂.lin (μ₁.lin (a, f), b) = χ.lin (κ.lin (a, b), f))
    (z : Classes ((suspension V).obj ((suspension (TrivialRep G 1)).obj X)) Y (A, B)) :
    pullSum (repMarking V) X Y B χ (pullSum (lineMarking G) _ Y B κ
      (classesComap (A, B) (suspensionTwist V X) z)) =
        pullSum (lineMarking G) X Y B μ₂ (pullSum (repMarking V) _ Y B μ₁ z) := by
  let F₁ := sphereSumMap (suspBase (TrivialRep G 1) X.smul_pt) _ ((repMarking V).lin_smul μ₁)
  let F₂ := sphereSumMap X.smul_pt _ ((lineMarking G).lin_smul μ₂)
  let F₁' := sphereSumInv (suspBase (TrivialRep G 1) X.smul_pt) _ ((repMarking V).lin_smul μ₁)
  let F₂' := sphereSumInv X.smul_pt _ ((lineMarking G).lin_smul μ₂)
  have h1 : ∀ z, (F₁'.comp F₂').1 ((F₂.comp F₁).1 z) = z := fun z ↦
    (congrArg F₁'.1 (Homeomorph.symm_apply_apply (sphereSumHomeomorph X.smul_pt
      ((lineMarking G).lin μ₂)) (F₁.1 z))).trans (Homeomorph.symm_apply_apply (sphereSumHomeomorph
        (suspBase (TrivialRep G 1) X.smul_pt) ((repMarking V).lin μ₁)) z)
  have h2 : pullSum (lineMarking G) X Y B μ₂ (pullSum (repMarking V) _ Y B μ₁ z) =
      StableClasses.map (F₁'.comp F₂') (.id G Smash.base) z :=
    StableClasses.map_map F₁' (.id G Smash.base) F₂' (.id G Smash.base) z
  exact (pullSum_classesComap (repMarking V) (lineMarking G) κ χ (suspensionTwist V X)
    (F₂.comp F₁) (F₁'.comp F₂') h1 (sphereSumMap_comp_twist V κ χ μ₁ μ₂ h) z).trans h2.symm

/-- **The two suspension isomorphisms** for `V` and for `ℝ` **commute** up to the exchange of the
two spheres. -/
theorem cosuspend_twist (V : ComplexRep G) (h : a + (lineMarking G).rep.degree = b)
    (h' : b + (repMarking V).rep.degree = c) {b' : repRing ℂ G × ℤ}
    (k : a + (repMarking V).rep.degree = b') (k' : b' + (lineMarking G).rep.degree = d)
    (e : (copairOf c).degree = (copairOf d).degree) (z : Classes X Y (copairOf a)) :
    transition _ Y e (classesComap (copairOf c) (suspensionTwist V X)
        (cosuspend (repMarking V) _ Y h' (cosuspend (lineMarking G) X Y h z))) =
      cosuspend (lineMarking G) _ Y k' (cosuspend (repMarking V) X Y k z) := by
  let μ₁ := SumIso.toSum (copairOf c).1 (repMarking V).rep
  let ν₁ := SumIso.toSum (copairOf d).1 (lineMarking G).rep
  let ν₂ := SumIso.toSum (SumIso.sum (copairOf d).1 (lineMarking G).rep) (repMarking V).rep
  let κ := SumIso.toSum (copairOf c).1 (lineMarking G).rep
  let χ := SumIso.toSum (SumIso.sum (copairOf c).1 (lineMarking G).rep) (repMarking V).rep
  obtain ⟨μ₂, hχ⟩ := SumIso.exists_swap rfl κ χ μ₁
  refine transition_eq_of_pullSum₂ (repMarking V) (lineMarking G) κ χ ν₁ ν₂ e
    (degree_pullSum_pullSum (lineMarking G) (repMarking V) h h' μ₁ μ₂)
    (degree_pullSum_pullSum (repMarking V) (lineMarking G) k k' ν₁ ν₂) z ?_
    (pullSum_pullSum_cosuspend (repMarking V) (lineMarking G) k k' ν₁ ν₂ _ z)
  refine Eq.trans ?_ (pullSum_pullSum_cosuspend (lineMarking G) (repMarking V) h h' μ₁ μ₂ _ z)
  exact pullSum_twist V κ χ μ₁ μ₂ hχ _

/-- **The suspension isomorphisms and isomorphisms of representations.** -/
theorem cosuspend_congr {U V : ComplexRep G} (i : U ≃ₗ[ℂ] V)
    (hi : ∀ (g : G) u, i (g • u) = g • i u) (h : a + (repMarking U).rep.degree = b)
    (h' : a + (repMarking V).rep.degree = c) (e : (copairOf c).degree = (copairOf b).degree)
    (z : Classes X Y (copairOf a)) :
    transition _ Y e (classesComap (copairOf c) (suspensionCongr i hi X)
        (cosuspend (repMarking V) X Y h' z)) = cosuspend (repMarking U) X Y h z := by
  let μ := SumIso.toSum (copairOf c).1 (repMarking V).rep
  let μ' := SumIso.toSum (copairOf b).1 (repMarking U).rep
  let χ : SumIso (copairOf c).1 (repMarking U).rep _ := μ.precompRight i hi
  have hd : a + (repMarking U).rep.degree = c := by
    rw [← h', degree_repMarking, degree_repMarking, ComplexRep.repClass_congr i hi]
  have hN := degree_pullSum (repMarking U) hd χ
  refine transition_eq_of_pullSum (repMarking U) χ μ' e
    (hN.symm.trans (degree_pullSum _ h μ')) ?_
  refine Eq.trans (congrArg _ ?_) ((transition_trans hN _ z).trans
    (pullSum_cosuspend _ h μ' z).symm)
  refine Eq.trans ?_ (pullSum_cosuspend (repMarking V) h' μ z)
  refine (StableClasses.map_map _ _ _ _ _).trans ?_
  refine congrArg (fun k ↦ StableClasses.map k (.id G Smash.base) _) ?_
  refine PointedEquivariantMap.comp_inverse_eq
    (f := sphereSumMap X.smul_pt _ ((repMarking V).lin_smul μ))
    (b := sphereSumMap X.smul_pt _ ((repMarking U).lin_smul χ))
    (Homeomorph.symm_apply_apply (sphereSumHomeomorph X.smul_pt ((repMarking V).lin μ)))
    (Homeomorph.apply_symm_apply (sphereSumHomeomorph X.smul_pt ((repMarking U).lin χ))) ?_
  refine Smash.map_ext fun v y ↦ ?_
  induction y using Smash.mk_induction with
  | h u x =>
    refine (sphereSumHomeomorph_mk X.smul_pt ((repMarking V).lin μ) v (OnePoint.map i u) x).trans
      (Eq.trans ?_ (sphereSumHomeomorph_mk X.smul_pt ((repMarking U).lin χ) v u x).symm)
    refine congrArg (Smash.mk · x) ?_
    cases v with
    | infty => rfl
    | coe v =>
      cases u with
      | infty => rfl
      | coe u => rfl

end Relations

end TopComb
