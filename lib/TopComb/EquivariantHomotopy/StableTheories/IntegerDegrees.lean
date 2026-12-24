module

public import TopComb.EquivariantHomotopy.StableTheories.StableHomotopyWedges

/-!
# The integral degrees of stable equivariant homotopy

In the degrees `(0, n) ∈ R(G) × ℤ` the stable homology theory `ω_aᴳ(K; X)` agrees with the graded
groups `ω_nᴳ(K; X)`, `n ∈ ℤ`, of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
p. 140–141 (`TopComb.stableHomotopyTheoryIntEquiv`), naturally in `X`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint CategoryTheory TauCeti

universe u v

namespace TopComb

open PointedGSpace DegreePair

variable {G : Type v} [Group G]

variable (G) in
/-- The pair `(ℝⁿ, 0)` for `n ≥ 0` and `(0, ℝ⁻ⁿ)` for `n < 0`. -/
def integerPair : ℤ → DegreePair G
  | .ofNat n => (⟨.zero G, n⟩, ⟨.zero G, 0⟩)
  | .negSucc n => (⟨.zero G, 0⟩, ⟨.zero G, n + 1⟩)

theorem degree_integerPair (n : ℤ) :
    (integerPair G n).degree = AddMonoidHom.inr (repRing ℂ G) ℤ n := by
  refine Prod.ext (by cases n <;> exact sub_self _) ?_
  cases n with
  | ofNat n => exact sub_zero _
  | negSucc n => exact zero_sub _

variable (G) in
/-- The isomorphism `0 ⊕ ℝⁿ ≅ ℝⁿ`. -/
def integerSum (n : ℕ) : (GradedRep.Space (⟨.zero G, 0⟩ : GradedRep G) × TrivialRep G n) ≃ₗ[ℝ]
    GradedRep.Space (⟨.zero G, n⟩ : GradedRep G) where
  toFun p := (p.1.1, p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ((p.1, 0), p.2)
  left_inv _ := Prod.ext (Prod.ext rfl (funext fun i : Fin 0 ↦ i.elim0)) rfl
  right_inv _ := rfl

theorem integerSum_smul (n : ℕ) (g : G) (p) : integerSum G n (g • p) = g • integerSum G n p := rfl

/-- The suspension `ω₀ᴳ(X; Y) → ω₀ᴳ(S^A ∧ X; S^A ∧ Y)` with the zero representation `A = 0 ⊕ ℝ⁰`. -/
def zeroSuspend {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
    (hx₀ : ∀ g : G, g • x₀ = x₀) [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
    (hy₀ : ∀ g : G, g • y₀ = y₀) : StableClasses hx₀ hy₀ →+
      StableClasses (suspBase (GradedRep.Space (⟨.zero G, 0⟩ : GradedRep G)) hx₀)
        (suspBase (GradedRep.Space (⟨.zero G, 0⟩ : GradedRep G)) hy₀) :=
  AddMonoidHom.mk' (StableClasses.suspend _) (StableClasses.suspend_add _)

variable {K X : PointedGSpace.{u} G}

variable (K X) in
/-- The isomorphism `ω_nᴳ(K; X) ≅ ω₀ᴳ(S^U ∧ K; S^V ∧ X)` for the pair `(U, V) = integerPair G n`. -/
def gradedToClasses : ∀ n : ℤ, GradedStableClasses K.smul_pt X.smul_pt n →+
    Classes K X (integerPair G n)
  | .ofNat 0 => zeroSuspend K.smul_pt X.smul_pt
  | .ofNat (n + 1) => (StableClasses.mapHom (sphereSumInv K.smul_pt (integerSum G (n + 1))
      (integerSum_smul _)) (.id G Smash.base)).comp
        (zeroSuspend (trivialBase (n + 1) K.smul_pt) X.smul_pt)
  | .negSucc n => (StableClasses.mapHom (.id G Smash.base) (sphereSumMap X.smul_pt
      (integerSum G (n + 1)) (integerSum_smul _))).comp
        (zeroSuspend K.smul_pt (trivialBase (n + 1) X.smul_pt))

theorem bijective_gradedToClasses (n : ℤ) : Function.Bijective (gradedToClasses K X n) :=
  match n with
  | .ofNat 0 => StableClasses.bijective_suspend _
  | .ofNat (n + 1) => (StableClasses.bijective_map (sphereSumInv K.smul_pt (integerSum G (n + 1))
      (integerSum_smul _)) (.id G Smash.base) (sphereSumMap K.smul_pt (integerSum G (n + 1))
        (integerSum_smul _)) (.id G Smash.base) (Homeomorph.symm_apply_apply _)
          (Homeomorph.apply_symm_apply _) (fun _ ↦ rfl) fun _ ↦ rfl).comp
            (StableClasses.bijective_suspend (GradedRep.Space (⟨.zero G, 0⟩ : GradedRep G)))
  | .negSucc n => (StableClasses.bijective_map (.id G Smash.base) (sphereSumMap X.smul_pt
      (integerSum G (n + 1)) (integerSum_smul _)) (.id G Smash.base) (sphereSumInv X.smul_pt
        (integerSum G (n + 1)) (integerSum_smul _)) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _)).comp
            (StableClasses.bijective_suspend (GradedRep.Space (⟨.zero G, 0⟩ : GradedRep G)))

theorem gradedToClasses_map {Y : PointedGSpace.{u} G} (f : X ⟶ Y) (n : ℤ)
    (z : GradedStableClasses K.smul_pt X.smul_pt n) :
    gradedToClasses K Y n (gradedMapHom (.id G K.pt) (map f) n z) =
      classesMap (integerPair G n) f (gradedToClasses K X n z) :=
  match n with
  | .ofNat 0 => by
    have h1 := StableClasses.suspend_map (A := GradedRep.Space (⟨.zero G, 0⟩ : GradedRep G))
      (hx₀ := K.smul_pt) (hx₀' := K.smul_pt) (hy₀ := X.smul_pt) (hy₀' := Y.smul_pt)
      (.id G K.pt) (map f) z
    rw [repSmashMap_id] at h1
    exact h1
  | .ofNat (n + 1) => by
    have h1 := StableClasses.suspend_map (A := GradedRep.Space (⟨.zero G, 0⟩ : GradedRep G))
      (hx₀ := trivialBase (n + 1) K.smul_pt) (hx₀' := trivialBase (n + 1) K.smul_pt)
      (hy₀ := X.smul_pt) (hy₀' := Y.smul_pt) (.id G Smash.base) (map f) z
    rw [repSmashMap_id] at h1
    have h2 : (gradedMapHom (.id G K.pt) (map f) (.ofNat (n + 1)) :
        GradedStableClasses K.smul_pt X.smul_pt _ →+ GradedStableClasses K.smul_pt Y.smul_pt _) =
          StableClasses.mapHom (.id G Smash.base) (map f) :=
      congrArg (fun k ↦ StableClasses.mapHom k (map f)) repSmashMap_id
    refine (congrArg (gradedToClasses K Y (.ofNat (n + 1))) (DFunLike.congr_fun h2 z)).trans ?_
    refine (congrArg (StableClasses.map (sphereSumInv K.smul_pt (integerSum G (n + 1))
      (integerSum_smul _)) (.id G Smash.base)) h1).trans ?_
    refine (StableClasses.map_map _ _ _ _ _).trans
      (Eq.trans ?_ (StableClasses.map_map _ _ _ _ _).symm)
    rfl
  | .negSucc n => by
    have h1 := StableClasses.suspend_map (A := GradedRep.Space (⟨.zero G, 0⟩ : GradedRep G))
      (hx₀ := K.smul_pt) (hx₀' := K.smul_pt) (hy₀ := trivialBase (n + 1) X.smul_pt)
      (hy₀' := trivialBase (n + 1) Y.smul_pt) (.id G K.pt)
      (repSmashMap X.smul_pt Y.smul_pt (TrivialRep G (n + 1)) (map f)) z
    rw [repSmashMap_id] at h1
    refine (congrArg (StableClasses.map (.id G Smash.base) (sphereSumMap Y.smul_pt
      (integerSum G (n + 1)) (integerSum_smul _))) h1).trans ?_
    refine (StableClasses.map_map _ _ _ _ _).trans
      (Eq.trans ?_ (StableClasses.map_map _ _ _ _ _).symm)
    exact congrArg (fun k ↦ StableClasses.map (.id G Smash.base) k _)
      (sphereSumMap_naturality (integerSum G (n + 1)) (integerSum_smul _) (map f)).symm

variable [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}

variable (K) in
/-- **The groups in the integral degrees**: `h_{(0, n)}(X) ≅ ω_nᴳ(K; X)`. -/
def stableHomotopyTheoryIntEquiv (n : ℤ) (X : C.FullSubcategory) :
    GradedStableClasses K.smul_pt X.obj.smul_pt n ≃+
      ((stableHomotopyTheory C K).h ((stableHomotopyTheory C K).ι n)).obj X :=
  (AddEquiv.ofBijective _ (bijective_gradedToClasses n)).trans
    (stableHomotopyTheoryEquiv K _ (degree_integerPair n) X).symm

/-- The isomorphisms `h_{(0, n)}(X) ≅ ω_nᴳ(K; X)` are natural in `X`. -/
theorem stableHomotopyTheoryIntEquiv_map (n : ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (z : GradedStableClasses K.smul_pt X.obj.smul_pt n) :
    stableHomotopyTheoryIntEquiv K n Y (gradedMapHom (.id G K.pt) (map f.hom) n z) =
      ((stableHomotopyTheory C K).h ((stableHomotopyTheory C K).ι n)).map f
        (stableHomotopyTheoryIntEquiv K n X z) := by
  let e := (degree_pairOf (AddMonoidHom.inr (repRing ℂ G) ℤ n)).trans
    (degree_integerPair (G := G) n).symm
  refine (transition K Y.obj e).injective ?_
  have h1 : ∀ (X : C.FullSubcategory) z, transition K X.obj e
      (stableHomotopyTheoryIntEquiv K n X z) = gradedToClasses K X.obj n z := fun X z ↦
    AddEquiv.apply_symm_apply (transition K X.obj e) _
  refine (h1 Y _).trans ((gradedToClasses_map f.hom n z).trans ?_)
  rw [← h1 X z]
  have h2 := transition_map e (𝟙 K) f.hom (stableHomotopyTheoryIntEquiv K n X z)
  have h3 : ∀ W : GradedRep G, repSmashMap K.smul_pt K.smul_pt W.Space (map (𝟙 K)) =
      .id G Smash.base := fun W ↦ repSmashMap_id
  rw [h3, h3] at h2
  exact h2.symm

end TopComb
