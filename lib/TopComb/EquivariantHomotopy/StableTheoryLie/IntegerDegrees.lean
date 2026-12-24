module

public import TopComb.EquivariantHomotopy.StableCohomotopy.CohomotopyTheory
public import TopComb.EquivariantHomotopy.AdmissibleStable.GradedGroups
public import TopComb.EquivariantHomotopy.StableTheoryLie.Additivity

/-!
# The integral degrees of the stable theories over a class of representations

Let `𝒜` be a class of complex representations of a group `G` with the Grothendieck group `R`, for
example the class of the continuous representations of a compact Lie group. In the degrees
`(0, n) ∈ R × ℤ` the stable homology theory `ω_aᴳ(K; X)` agrees with the graded groups `ω_nᴳ(K; X)`,
`n ∈ ℤ`, of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 140–141, naturally in `X`
(`TopComb.stableHomotopyTheoryOverIntEquiv`), and the stable cohomology theory `ω_Gᵃ(X; Y)` agrees
with the groups `ω_Gⁿ(X; Y) = ω_{-n}ᴳ(X; Y)` (`TopComb.stableCohomotopyTheoryOverIntEquiv`).

As a consequence, the unstable homology theory of the groups `ω_nᴳ(K; -)`, `n ∈ ℤ`, is additive for
each compact pointed `G`-space `K` (`TopComb.isAdditive_stableHomologyOver`).
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint CategoryTheory TauCeti

universe u v

namespace TopComb

open PointedGSpace DegreePairOver

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G}

namespace StableOver

variable (𝒜) in
/-- The pair `(ℝⁿ, 0)` for `n ≥ 0` and `(0, ℝ⁻ⁿ)` for `n < 0`. -/
def integerPairOver : ℤ → DegreePairOver 𝒜
  | .ofNat n => (⟨⟨.zero G, n⟩, AdmissibleReps.zero_mem⟩, ⟨⟨.zero G, 0⟩, AdmissibleReps.zero_mem⟩)
  | .negSucc n =>
    (⟨⟨.zero G, 0⟩, AdmissibleReps.zero_mem⟩, ⟨⟨.zero G, n + 1⟩, AdmissibleReps.zero_mem⟩)

theorem degree_integerPairOver (n : ℤ) :
    (integerPairOver 𝒜 n).degree = AddMonoidHom.inr 𝒜.RepGroup ℤ n := by
  refine Prod.ext (by cases n <;> exact sub_self _) ?_
  cases n with
  | ofNat n => exact sub_zero _
  | negSucc n => exact zero_sub _

variable (G) in
/-- The zero representation `0 ⊕ ℝ⁰`. -/
abbrev ZeroRep : Type := GradedRep.Space (⟨.zero G, 0⟩ : GradedRep G)

theorem memReal_zeroRep : AdmissibleReps.MemReal 𝒜 (ZeroRep G) :=
  GradedRepOver.memReal (⟨⟨.zero G, 0⟩, AdmissibleReps.zero_mem⟩ : GradedRepOver 𝒜)

variable {K X : PointedGSpace.{u} G}

variable (K X) in
/-- The isomorphism `ω_nᴳ(K; X) ≅ ω₀ᴳ(S^U ∧ K; S^V ∧ X)` for the pair
`(U, V) = integerPairOver 𝒜 n`. -/
def gradedToClassesOver : ∀ n : ℤ, GradedStableClassesOver 𝒜 K.smul_pt X.smul_pt n →+
    Classes K X (integerPairOver 𝒜 n)
  | .ofNat 0 => StableClassesOver.suspendHom (ZeroRep G)
  | .ofNat (n + 1) => (StableClassesOver.mapHom (sphereSumInv K.smul_pt (integerSum G (n + 1))
      (integerSum_smul _)) (.id G Smash.base)).comp (StableClassesOver.suspendHom (ZeroRep G))
  | .negSucc n => (StableClassesOver.mapHom (.id G Smash.base) (sphereSumMap X.smul_pt
      (integerSum G (n + 1)) (integerSum_smul _))).comp (StableClassesOver.suspendHom (ZeroRep G))

theorem bijective_gradedToClassesOver (n : ℤ) :
    Function.Bijective (gradedToClassesOver (𝒜 := 𝒜) K X n) :=
  match n with
  | .ofNat 0 => StableClassesOver.bijective_suspendHom memReal_zeroRep
  | .ofNat (n + 1) => (StableClassesOver.congrLeft (integerSum G (n + 1))
      (integerSum_smul _)).bijective.comp (StableClassesOver.bijective_suspendHom memReal_zeroRep)
  | .negSucc n => (StableClassesOver.congrRight (integerSum G (n + 1))
      (integerSum_smul _)).bijective.comp (StableClassesOver.bijective_suspendHom memReal_zeroRep)

/-- The isomorphisms `ω_nᴳ(K; X) ≅ ω₀ᴳ(S^U ∧ K; S^V ∧ X)` are natural in the second variable. -/
theorem gradedToClassesOver_map {Y : PointedGSpace.{u} G} (f : X ⟶ Y) (n : ℤ)
    (z : GradedStableClassesOver 𝒜 K.smul_pt X.smul_pt n) :
    gradedToClassesOver K Y n (GradedStableClassesOver.mapHom (.id G K.pt) (map f) n z) =
      classesMap (integerPairOver 𝒜 n) f (gradedToClassesOver K X n z) :=
  match n with
  | .ofNat 0 => by
    have h1 := StableClassesOver.suspendHom_mapHom (𝒜 := 𝒜) (A := ZeroRep G)
      (hx₀ := K.smul_pt) (hx₀' := K.smul_pt) (hy₀ := X.smul_pt) (hy₀' := Y.smul_pt)
      (.id G K.pt) (map f) z
    rw [repSmashMap_id] at h1
    exact h1
  | .ofNat (n + 1) => by
    have h1 := StableClassesOver.suspendHom_mapHom (𝒜 := 𝒜) (A := ZeroRep G)
      (hx₀ := trivialBase (n + 1) K.smul_pt) (hx₀' := trivialBase (n + 1) K.smul_pt)
      (hy₀ := X.smul_pt) (hy₀' := Y.smul_pt) (.id G Smash.base) (map f) z
    rw [repSmashMap_id] at h1
    have h2 : (GradedStableClassesOver.mapHom (.id G K.pt) (map f) (.ofNat (n + 1)) :
        GradedStableClassesOver 𝒜 K.smul_pt X.smul_pt _ →+ GradedStableClassesOver 𝒜 K.smul_pt
            Y.smul_pt _) =
          StableClassesOver.mapHom (.id G Smash.base) (map f) :=
      congrArg (fun k ↦ StableClassesOver.mapHom k (map f)) repSmashMap_id
    refine (congrArg (gradedToClassesOver K Y (.ofNat (n + 1))) (DFunLike.congr_fun h2 z)).trans ?_
    refine (congrArg (StableClassesOver.mapHom (sphereSumInv K.smul_pt (integerSum G (n + 1))
      (integerSum_smul _)) (.id G Smash.base)) h1).trans ?_
    refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans
      (Eq.trans ?_ (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm)
    rfl
  | .negSucc n => by
    have h1 := StableClassesOver.suspendHom_mapHom (𝒜 := 𝒜) (A := ZeroRep G)
      (hx₀ := K.smul_pt) (hx₀' := K.smul_pt) (hy₀ := trivialBase (n + 1) X.smul_pt)
      (hy₀' := trivialBase (n + 1) Y.smul_pt) (.id G K.pt)
      (repSmashMap X.smul_pt Y.smul_pt (TrivialRep G (n + 1)) (map f)) z
    rw [repSmashMap_id] at h1
    refine (congrArg (StableClassesOver.mapHom (.id G Smash.base) (sphereSumMap Y.smul_pt
      (integerSum G (n + 1)) (integerSum_smul _))) h1).trans ?_
    refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans
      (Eq.trans ?_ (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm)
    exact congrArg (fun k ↦ StableClassesOver.mapHom (.id G Smash.base) k _)
      (sphereSumMap_naturality (integerSum G (n + 1)) (integerSum_smul _) (map f)).symm

/-- The isomorphisms `ω_nᴳ(X; Y) ≅ ω₀ᴳ(S^U ∧ X; S^V ∧ Y)` are natural in the first variable. -/
theorem gradedToClassesOver_comap {X X' Y : PointedGSpace.{u} G} (f : X ⟶ X') (n : ℤ)
    (z : GradedStableClassesOver 𝒜 X'.smul_pt Y.smul_pt n) :
    gradedToClassesOver X Y n (GradedStableClassesOver.mapHom (map f) (.id G Y.pt) n z) =
      classesComap (integerPairOver 𝒜 n) f (gradedToClassesOver X' Y n z) :=
  match n with
  | .ofNat 0 => by
    have h1 := StableClassesOver.suspendHom_mapHom (𝒜 := 𝒜) (A := ZeroRep G)
      (hx₀ := X'.smul_pt) (hx₀' := X.smul_pt) (hy₀ := Y.smul_pt) (hy₀' := Y.smul_pt)
      (map f) (.id G Y.pt) z
    rw [repSmashMap_id] at h1
    exact h1
  | .ofNat (n + 1) => by
    have h1 := StableClassesOver.suspendHom_mapHom (𝒜 := 𝒜) (A := ZeroRep G)
      (hx₀ := trivialBase (n + 1) X'.smul_pt) (hx₀' := trivialBase (n + 1) X.smul_pt)
      (hy₀ := Y.smul_pt) (hy₀' := Y.smul_pt)
      (repSmashMap X.smul_pt X'.smul_pt (TrivialRep G (n + 1)) (map f)) (.id G Y.pt) z
    rw [repSmashMap_id] at h1
    refine (congrArg (StableClassesOver.mapHom (sphereSumInv X.smul_pt (integerSum G (n + 1))
      (integerSum_smul _)) (.id G Smash.base)) h1).trans ?_
    refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans
      (Eq.trans ?_ (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm)
    exact congrArg (fun k ↦ StableClassesOver.mapHom k (.id G Smash.base) _)
      (sphereSumInv_naturality (integerSum G (n + 1)) (integerSum_smul _) (map f))
  | .negSucc n => by
    have h1 := StableClassesOver.suspendHom_mapHom (𝒜 := 𝒜) (A := ZeroRep G)
      (hx₀ := X'.smul_pt) (hx₀' := X.smul_pt) (hy₀ := trivialBase (n + 1) Y.smul_pt)
      (hy₀' := trivialBase (n + 1) Y.smul_pt) (map f) (.id G Smash.base) z
    rw [repSmashMap_id] at h1
    have h2 : (GradedStableClassesOver.mapHom (map f) (.id G Y.pt) (.negSucc n) :
        GradedStableClassesOver 𝒜 X'.smul_pt Y.smul_pt _ →+ GradedStableClassesOver 𝒜 X.smul_pt
            Y.smul_pt _) =
          StableClassesOver.mapHom (map f) (.id G Smash.base) :=
      congrArg (fun k ↦ StableClassesOver.mapHom (map f) k) repSmashMap_id
    refine (congrArg (gradedToClassesOver X Y (.negSucc n)) (DFunLike.congr_fun h2 z)).trans ?_
    refine (congrArg (StableClassesOver.mapHom (.id G Smash.base) (sphereSumMap Y.smul_pt
      (integerSum G (n + 1)) (integerSum_smul _))) h1).trans ?_
    refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans
      (Eq.trans ?_ (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm)
    rfl

variable {C : ObjectProperty (PointedGSpace.{u} G)}

variable (K) in
/-- **The groups in the integral degrees**: `h_{(0, n)}(X) ≅ ω_nᴳ(K; X)`. -/
def _root_.TopComb.stableHomotopyTheoryOverIntEquiv (n : ℤ) (X : C.FullSubcategory) :
    GradedStableClassesOver 𝒜 K.smul_pt X.obj.smul_pt n ≃+
      ((stableHomotopyTheoryOver 𝒜 C K).h ((stableHomotopyTheoryOver 𝒜 C K).ι n)).obj X :=
  (AddEquiv.ofBijective _ (bijective_gradedToClassesOver n)).trans
    (stableHomotopyTheoryOverEquiv K _ (degree_integerPairOver n) X).symm

/-- The isomorphisms `h_{(0, n)}(X) ≅ ω_nᴳ(K; X)` are natural in `X`. -/
theorem _root_.TopComb.stableHomotopyTheoryOverIntEquiv_map (n : ℤ) {X Y : C.FullSubcategory}
    (f : X ⟶ Y) (z : GradedStableClassesOver 𝒜 K.smul_pt X.obj.smul_pt n) :
    stableHomotopyTheoryOverIntEquiv K n Y
        (GradedStableClassesOver.mapHom (.id G K.pt) (map f.hom) n z) =
      ((stableHomotopyTheoryOver 𝒜 C K).h ((stableHomotopyTheoryOver 𝒜 C K).ι n)).map f
        (stableHomotopyTheoryOverIntEquiv K n X z) := by
  let θ := fun X : C.FullSubcategory ↦
    stableHomotopyTheoryOverEquiv K _ (degree_integerPairOver (𝒜 := 𝒜) n) X
  refine (θ Y).injective ?_
  have h1 : ∀ (X : C.FullSubcategory) z, θ X (stableHomotopyTheoryOverIntEquiv K n X z) =
      gradedToClassesOver K X.obj n z := fun X z ↦ (θ X).apply_symm_apply _
  refine (h1 Y _).trans ((gradedToClassesOver_map f.hom n z).trans ?_)
  rw [← h1 X z]
  exact (stableHomotopyTheoryOverEquiv_map K _ (degree_integerPairOver n) f _).symm

variable {Y : PointedGSpace.{u} G}

theorem degree_integerPairOver_neg (n : ℤ) :
    (integerPairOver 𝒜 (-n)).degree = -AddMonoidHom.inr 𝒜.RepGroup ℤ n := by
  rw [degree_integerPairOver, map_neg]

variable (Y) in
/-- **The groups in the integral degrees**: `h^{(0, n)}(X) ≅ ω_Gⁿ(X; Y)`, where
`ω_Gⁿ(X; Y) = ω_{-n}ᴳ(X; Y)`. -/
def _root_.TopComb.stableCohomotopyTheoryOverIntEquiv (n : ℤ) (X : C.FullSubcategory) :
    GradedStableClassesOver 𝒜 X.obj.smul_pt Y.smul_pt (-n) ≃+
      ((stableCohomotopyTheoryOver 𝒜 C Y).h ((stableCohomotopyTheoryOver 𝒜 C Y).ι n)).obj
        (.op X) :=
  (AddEquiv.ofBijective _ (bijective_gradedToClassesOver (-n))).trans
    (stableCohomotopyTheoryOverEquiv Y _ (degree_integerPairOver_neg n) X).symm

/-- The isomorphisms `h^{(0, n)}(X) ≅ ω_Gⁿ(X; Y)` are natural in `X`. -/
theorem _root_.TopComb.stableCohomotopyTheoryOverIntEquiv_map (n : ℤ) {X X' : C.FullSubcategory}
    (f : X ⟶ X') (z : GradedStableClassesOver 𝒜 X'.obj.smul_pt Y.smul_pt (-n)) :
    stableCohomotopyTheoryOverIntEquiv Y n X
        (GradedStableClassesOver.mapHom (map f.hom) (.id G Y.pt) (-n) z) =
      ((stableCohomotopyTheoryOver 𝒜 C Y).h ((stableCohomotopyTheoryOver 𝒜 C Y).ι n)).map f.op
        (stableCohomotopyTheoryOverIntEquiv Y n X' z) := by
  let θ := fun X : C.FullSubcategory ↦
    stableCohomotopyTheoryOverEquiv Y _ (degree_integerPairOver_neg (𝒜 := 𝒜) n) X
  refine (θ X).injective ?_
  have h1 : ∀ (X : C.FullSubcategory) z, θ X (stableCohomotopyTheoryOverIntEquiv Y n X z) =
      gradedToClassesOver X.obj Y (-n) z := fun X z ↦ (θ X).apply_symm_apply _
  refine (h1 X _).trans ((gradedToClassesOver_comap f.hom (-n) z).trans ?_)
  rw [← h1 X' z]
  exact (stableCohomotopyTheoryOverEquiv_map Y _ (degree_integerPairOver_neg n) f _).symm

end StableOver

/-- **The groups `ω_nᴳ(K; -)` form an additive homology theory**: for a compact pointed `G`-space
`K` the unstable homology theory of the groups `ω_nᴳ(K; -)`, `n ∈ ℤ`, over a class of
representations takes arbitrary wedges of pointed `G`-spaces to direct sums. -/
theorem isAdditive_stableHomologyOver {G : Type u} [Group G] (𝒜 : AdmissibleReps G)
    (C : ObjectProperty (PointedGSpace.{u} G)) (K : PointedGSpace.{u} G) [CompactSpace K] :
    (stableHomologyOver 𝒜 C K).IsAdditive := by
  have h1 : (stableHomologyOver 𝒜 ⊤ K).IsAdditive :=
    UnstableHomologyTheory.isAdditive_of_finiteRetract _ (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
      fun n J X hX z ↦ by
        let W : (⊤ : ObjectProperty (PointedGSpace.{u} G)).FullSubcategory :=
          ⟨wedge fun j ↦ (X j).obj, trivial⟩
        let P : DegreePairOver 𝒜 :=
          StableOver.pairOf ((stableHomotopyTheoryOver 𝒜 ⊤ K).ι n)
        have hK := compactSpace_repSuspension P.1.Space K.smul_pt
        obtain ⟨F, hF⟩ := StableClassesOver.exists_finiteRetract_eq (suspBase P.1.Space K.smul_pt)
          (fun j ↦ (X j).obj) P.2.Space (stableHomotopyTheoryOverIntEquiv K n W z)
        exact ⟨F, (stableHomotopyTheoryOverIntEquiv K n W).injective
          ((stableHomotopyTheoryOverIntEquiv_map n (X := W) (Y := W)
            (ObjectProperty.homMk (finiteRetract (fun j ↦ (X j).obj) F)) z).trans hF)⟩
  exact fun n J X _ ↦ h1 n J (fun j ↦ ⟨(X j).obj, trivial⟩) trivial

end TopComb
