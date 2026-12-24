module

public import TopComb.EquivariantHomotopy.StableTheories.VirtualDegrees

/-!
# Stable equivariant homotopy as a stable homology theory

Let `G` be a finite group and `K` a pointed `G`-space. The groups `ω_aᴳ(K; X)`, for
`a ∈ R(G) × ℤ`, form a stable equivariant homology theory in `X`
(`TopComb.stableHomotopyTheory`), in the sense of T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, (6.8), p. 144–145. For `K = S⁰` this is stable equivariant homotopy.

For `a = U - V`, with representations `U = U₀ ⊕ ℝᵐ` and `V = V₀ ⊕ ℝⁿ`, the group is
`ω₀ᴳ(S^U ∧ K; S^V ∧ X)`. The definition uses a chosen pair `(U, V)` for each `a`; the group for any
other pair is canonically isomorphic (`TopComb.stableHomotopyTheoryEquiv`).
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti CategoryTheory

universe u v

namespace TopComb

open PointedGSpace DegreePair

variable {G : Type v} [Group G] [Finite G]

/-- A pair of representations of degree `a`. -/
@[irreducible]
def pairOf (a : repRing ℂ G × ℤ) : DegreePair G := (exists_degree_eq a).choose

theorem degree_pairOf (a : repRing ℂ G × ℤ) : (pairOf a).degree = a := by
  rw [pairOf]
  exact (exists_degree_eq a).choose_spec

/-! ### The suspension isomorphisms -/

section Suspend

variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DistribMulAction G E] (m : Marking (G := G) E)
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [DistribMulAction G E']
  (m' : Marking (G := G) E')
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [DistribMulAction G E'']
  (m'' : Marking (G := G) E'') (K X : PointedGSpace.{u} G) {a b c : repRing ℂ G × ℤ}

omit [FiniteDimensional ℝ E] in
theorem degree_pushSum (h : a + m.rep.degree = b) {N : GradedRep G}
    (μ : SumIso (pairOf b).2 m.rep N) :
    (pairOf a).degree = DegreePair.degree ((pairOf b).1, N) := by
  change _ = (pairOf b).1.degree - N.degree
  have h1 : (pairOf b).1.degree - (pairOf b).2.degree = b := degree_pairOf b
  rw [degree_pairOf, ← μ.degree_add, ← sub_sub, h1, ← h, add_sub_cancel_right]

/-- **The suspension isomorphism** `ω_aᴳ(K; X) ≅ ω_{a+E}ᴳ(K; S^E ∧ X)`. -/
def degreeSuspend (h : a + m.rep.degree = b) :
    Classes K X (pairOf a) ≃+ Classes K ((suspension E).obj X) (pairOf b) :=
  (transition K X (degree_pushSum m h (SumIso.toSum _ _))).trans
    (pushSum K X m (pairOf b).1 (SumIso.toSum _ _)).symm

variable {K X}

/-- The characterization of the suspension isomorphism. -/
theorem pushSum_degreeSuspend (h : a + m.rep.degree = b) {N : GradedRep G}
    (μ : SumIso (pairOf b).2 m.rep N) (z : Classes K X (pairOf a)) :
    pushSum K X m (pairOf b).1 μ (degreeSuspend m K X h z) =
      transition K X (degree_pushSum m h μ) z := by
  have h1 := pushSum_transition (K := K) (X := X) m (SumIso.toSum (pairOf b).2 m.rep) μ rfl
    ((degree_pushSum m h (SumIso.toSum _ _)).symm.trans (degree_pushSum m h μ))
    (degreeSuspend m K X h z)
  refine (congrArg (pushSum K X m (pairOf b).1 μ) (transition_refl _ _).symm).trans
    (h1.trans ?_)
  refine (congrArg (transition K X _) (AddEquiv.apply_symm_apply (pushSum K X m (pairOf b).1
    (SumIso.toSum (pairOf b).2 m.rep)) _)).trans (transition_trans _ _ _)

/-- The characterization of the composite of two suspension isomorphisms. -/
theorem pushSum_pushSum_degreeSuspend (h : a + m.rep.degree = b) (h' : b + m'.rep.degree = c)
    {B N : GradedRep G} (μ : SumIso (pairOf c).2 m'.rep B) (μ' : SumIso B m.rep N)
    (hN : (pairOf a).degree = DegreePair.degree ((pairOf c).1, N)) (z : Classes K X (pairOf a)) :
    pushSum K X m (pairOf c).1 μ' (pushSum K _ m' (pairOf c).1 μ
      (degreeSuspend m' K _ h' (degreeSuspend m K X h z))) = transition K X hN z := by
  let ν := SumIso.toSum (pairOf b).2 m.rep
  have h1 := pushSum_transition (K := K) (X := X) m (U := (pairOf b).1) (V := (pairOf b).2) ν μ'
    (degree_pushSum m' h' μ) ((degree_pushSum m h ν).symm.trans hN) (degreeSuspend m K X h z)
  exact (congrArg (pushSum K X m (pairOf c).1 μ') (pushSum_degreeSuspend m' h' μ _)).trans
    (h1.trans ((congrArg (transition K X _) (pushSum_degreeSuspend m h ν z)).trans
      (transition_trans _ _ _)))

/-- The suspension isomorphisms are natural. -/
theorem degreeSuspend_naturality (h : a + m.rep.degree = b) {X' : PointedGSpace.{u} G} (f : X ⟶ X')
    (z : Classes K X (pairOf a)) :
    degreeSuspend m K X' h (StableClasses.map (.id G Smash.base)
      (repSmashMap X.smul_pt X'.smul_pt (pairOf a).2.Space (map f)) z) =
        StableClasses.map (.id G Smash.base) (repSmashMap (suspBase E X.smul_pt)
          (suspBase E X'.smul_pt) (pairOf b).2.Space (map ((suspension E).map f)))
            (degreeSuspend m K X h z) := by
  let ν := SumIso.toSum (pairOf b).2 m.rep
  refine (pushSum K X' m (pairOf b).1 ν).injective
    ((pushSum_degreeSuspend m h ν _).trans ?_)
  have h1 := transition_map (degree_pushSum m h ν) (𝟙 K) f z
  have h2 : ∀ W : GradedRep G, repSmashMap K.smul_pt K.smul_pt W.Space (map (𝟙 K)) =
      .id G Smash.base := fun W ↦ repSmashMap_id
  rw [h2, h2] at h1
  refine h1.trans ((congrArg _ (pushSum_degreeSuspend m h ν z).symm).trans ?_)
  refine (StableClasses.map_map _ _ _ _ _).trans
    (Eq.trans ?_ (StableClasses.map_map _ _ _ _ _).symm)
  exact congrArg (fun k ↦ StableClasses.map _ k _)
    (sphereSumMap_naturality (m.lin ν) (m.lin_smul ν) (map f))

omit [Finite G] in
/-- The composite of two of the isomorphisms `V ⊕ E ≅ N`. -/
theorem pushSum_pushSum {U V B N : GradedRep G} (μ : SumIso V m'.rep B) (μ' : SumIso B m.rep N)
    (z : Classes K ((suspension E').obj ((suspension E).obj X)) (U, V)) :
    pushSum K X m U μ' (pushSum K _ m' U μ z) = StableClasses.map (.id G Smash.base)
      ((sphereSumMap X.smul_pt (m.lin μ') (m.lin_smul μ')).comp
        (sphereSumMap (suspBase E X.smul_pt) (m'.lin μ) (m'.lin_smul μ))) z :=
  StableClasses.map_map _ _ _ _ _

end Suspend

/-! ### Markings -/

/-- The marking of a complex representation. -/
def repMarking (V : ComplexRep G) : Marking (G := G) V.carrier where
  rep := ⟨V, 0⟩
  iso :=
    { toFun := fun v ↦ (v, 0)
      map_add' := fun _ _ ↦ Prod.ext rfl (add_zero _).symm
      map_smul' := fun _ _ ↦ Prod.ext rfl (smul_zero _).symm
      invFun := Prod.fst
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Prod.ext rfl (funext fun i : Fin 0 ↦ i.elim0) }
  map_smul _ _ := rfl

variable (G) in
/-- The marking of the trivial representation `ℝ`. -/
def lineMarking : Marking (G := G) (TrivialRep G 1) where
  rep := ⟨.zero G, 1⟩
  iso :=
    { toFun := fun v ↦ (0, v)
      map_add' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
      map_smul' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
      invFun := Prod.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl }
  map_smul _ _ := rfl

omit [Finite G] in
theorem degree_repMarking (V : ComplexRep G) :
    (repMarking V).rep.degree = AddMonoidHom.inl (repRing ℂ G) ℤ V.repClass :=
  Prod.ext rfl Nat.cast_zero

theorem degree_lineMarking :
    (lineMarking G).rep.degree = AddMonoidHom.inr (repRing ℂ G) ℤ 1 :=
  Prod.ext (ComplexRepClass.toRepRing (G := G)).map_zero Nat.cast_one

/-! ### Induced homomorphisms -/

section ClassesMap

variable (K : PointedGSpace.{u} G)

variable {K} in
/-- The homomorphism `f_* : ω₀ᴳ(S^U ∧ K; S^V ∧ X) → ω₀ᴳ(S^U ∧ K; S^V ∧ Y)`. -/
def classesMap (P : DegreePair G) {X Y : PointedGSpace.{u} G} (f : X ⟶ Y) :
    Classes K X P →+ Classes K Y P :=
  StableClasses.mapHom (.id G Smash.base) (repSmashMap X.smul_pt Y.smul_pt P.2.Space (map f))

omit [Finite G] in
theorem classesMap_id (P : DegreePair G) (X : PointedGSpace.{u} G) (z : Classes K X P) :
    classesMap P (𝟙 X) z = z :=
  (congrArg (fun k ↦ StableClasses.map (.id G Smash.base) k z)
    (repSmashMap_id (hx₀ := X.smul_pt) (V := P.2.Space))).trans (StableClasses.map_id z)

omit [Finite G] in
theorem classesMap_comp (P : DegreePair G) {X Y Z : PointedGSpace.{u} G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : Classes K X P) : classesMap P (f ≫ g) z = classesMap P g (classesMap P f z) := by
  have h1 : repSmashMap X.smul_pt Z.smul_pt P.2.Space (map (f ≫ g)) =
      (repSmashMap Y.smul_pt Z.smul_pt P.2.Space (map g)).comp
        (repSmashMap X.smul_pt Y.smul_pt P.2.Space (map f)) :=
    repSmashMap_comp (hx₀ := X.smul_pt) (hx₀' := Y.smul_pt) (hx₀'' := Z.smul_pt) (map g) (map f)
  have h2 := StableClasses.map_map (hx₀' := suspBase P.1.Space K.smul_pt)
    (hx₀'' := suspBase P.1.Space K.smul_pt) (hy₀' := suspBase P.2.Space Y.smul_pt)
    (hy₀'' := suspBase P.2.Space Z.smul_pt) (.id G Smash.base)
    (repSmashMap X.smul_pt Y.smul_pt P.2.Space (map f)) (.id G Smash.base)
    (repSmashMap Y.smul_pt Z.smul_pt P.2.Space (map g)) z
  rw [← h1] at h2
  exact h2.symm

end ClassesMap

/-! ### Relations between the suspension isomorphisms -/

section Relations

omit [Finite G] in
/-- The extension of an associativity relation to one-point compactifications. -/
theorem sphereAdd_assoc {A B C D E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (χ : (A × E) ≃ₗ[ℝ] F) (μ : (B × C) ≃ₗ[ℝ] E)
    (μ' : (D × C) ≃ₗ[ℝ] F) (ψ : (A × B) ≃ₗ[ℝ] D)
    (h : ∀ a b c, χ (a, μ (b, c)) = μ' (ψ (a, b), c)) (a : OnePoint A) (b : OnePoint B)
    (c : OnePoint C) :
    sphereAdd χ (a, sphereAdd μ (b, c)) = sphereAdd μ' (sphereAdd ψ (a, b), c) := by
  cases a with
  | infty => rfl
  | coe a =>
    cases b with
    | infty => rfl
    | coe b =>
      cases c with
      | infty => rfl
      | coe c => exact congrArg OnePoint.some (h a b c)

variable {K X : PointedGSpace.{u} G} {a b c d : repRing ℂ G × ℤ}

theorem transition_eq_of_pushSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : Marking (G := G) E)
    {U U' V V' N N' : GradedRep G} (μ : SumIso V m.rep N)
    (μ' : SumIso V' m.rep N') (e : degree (U, V) = degree (U', V'))
    (e' : degree (U, N) = degree (U', N')) {w : Classes K ((suspension E).obj X) (U, V)}
    {w' : Classes K ((suspension E).obj X) (U', V')}
    (h : transition K X e' (pushSum K X m U μ w) = pushSum K X m U' μ' w') :
    transition K ((suspension E).obj X) e w = w' :=
  (pushSum K X m U' μ').injective ((pushSum_transition m μ μ' e e' w).trans h)

/-- **The suspension isomorphisms and sums of representations.** -/
theorem degreeSuspend_prod (U V : ComplexRep G) (h : a + (repMarking V).rep.degree = b)
    (h' : b + (repMarking U).rep.degree = c) (h'' : a + (repMarking (U.prod V)).rep.degree = d)
    (e : (pairOf c).degree = (pairOf d).degree) (z : Classes K X (pairOf a)) :
    transition K _ e (classesMap (pairOf c) (suspensionProd U V X)
        (degreeSuspend (repMarking U) K _ h'
          (degreeSuspend (repMarking V) K X h z))) =
      degreeSuspend (repMarking (U.prod V)) K X h'' z := by
  let ν := SumIso.toSum (pairOf d).2 (repMarking (U.prod V)).rep
  let μ₁ := SumIso.toSum (pairOf c).2 (repMarking U).rep
  let μ₂ := SumIso.toSum (SumIso.sum (pairOf c).2 (repMarking U).rep) (repMarking V).rep
  let κ : SumIso (repMarking U).rep (repMarking V).rep (repMarking (U.prod V)).rep :=
    ⟨.refl ℂ _, fun _ _ ↦ rfl, rfl⟩
  obtain ⟨χ, hχ⟩ := SumIso.exists_middle μ₁ κ μ₂
  have hd : d = c := by
    rw [← h'', ← h', ← h, add_assoc, add_comm (repMarking V).rep.degree, κ.degree_add]
  have hN := degree_pushSum (b := c) (repMarking (U.prod V)) (h''.trans hd) χ
  refine transition_eq_of_pushSum (repMarking (U.prod V)) χ ν e
    (hN.symm.trans (degree_pushSum _ h'' ν)) ?_
  refine Eq.trans (congrArg _ ?_) ((transition_trans hN _ z).trans
    (pushSum_degreeSuspend _ h'' ν z).symm)
  refine Eq.trans ?_ (pushSum_pushSum_degreeSuspend (repMarking V) (repMarking U) h h' μ₁ μ₂ hN z)
  refine (StableClasses.map_map _ _ _ _ _).trans
    (Eq.trans ?_ (StableClasses.map_map _ _ _ _ _).symm)
  refine congrArg (fun k ↦ StableClasses.map (.id G Smash.base) k _) (Smash.map_ext fun v y ↦ ?_)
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

/-- **The two suspension isomorphisms** for `V` and for `ℝ` **commute** up to the exchange of the
two spheres. -/
theorem degreeSuspend_twist (V : ComplexRep G) (h : a + (lineMarking G).rep.degree = b)
    (h' : b + (repMarking V).rep.degree = c) {b' : repRing ℂ G × ℤ}
    (k : a + (repMarking V).rep.degree = b') (k' : b' + (lineMarking G).rep.degree = d)
    (e : (pairOf d).degree = (pairOf c).degree) (z : Classes K X (pairOf a)) :
    transition K _ e (classesMap (pairOf d) (suspensionTwist V X)
        (degreeSuspend (lineMarking G) K _ k'
            (degreeSuspend (repMarking V) K X k z))) =
      degreeSuspend (repMarking V) K _ h' (degreeSuspend (lineMarking G) K X h z) := by
  let μ₁ := SumIso.toSum (pairOf c).2 (repMarking V).rep
  let μ₂ := SumIso.toSum (SumIso.sum (pairOf c).2 (repMarking V).rep) (lineMarking G).rep
  let ν₁ := SumIso.toSum (pairOf d).2 (lineMarking G).rep
  let ν₂ := SumIso.toSum (SumIso.sum (pairOf d).2 (lineMarking G).rep) (repMarking V).rep
  let κ := SumIso.toSum (pairOf d).2 (repMarking V).rep
  obtain ⟨χ, hχ⟩ := SumIso.exists_swap rfl ν₁ ν₂ κ
  have hd : b + (repMarking V).rep.degree = d := by rw [← k', ← k, ← h, add_right_comm]
  have hN : (pairOf a).degree = degree ((pairOf d).1, SumIso.sum (SumIso.sum (pairOf d).2
      (lineMarking G).rep) (repMarking V).rep) := by
    have h1 := degree_pushSum (repMarking V) hd κ
    have h2 := degree_pushSum (lineMarking G) h (SumIso.toSum (pairOf b).2 (lineMarking G).rep)
    refine h2.trans ?_
    change (pairOf b).1.degree - GradedRep.degree _ = (pairOf d).1.degree - GradedRep.degree _
    rw [← χ.degree_add, ← SumIso.degree_add (SumIso.toSum (pairOf b).2 (lineMarking G).rep),
      ← sub_sub, ← sub_sub]
    exact congrArg (· - _) h1
  have hN' : (pairOf a).degree = degree ((pairOf c).1, SumIso.sum (SumIso.sum (pairOf c).2
      (repMarking V).rep) (lineMarking G).rep) := by
    have h1 := degree_pushSum (repMarking V) h' μ₁
    have h2 := degree_pushSum (lineMarking G) h (SumIso.toSum (pairOf b).2 (lineMarking G).rep)
    refine h2.trans ?_
    change (pairOf b).1.degree - GradedRep.degree _ = (pairOf c).1.degree - GradedRep.degree _
    rw [← μ₂.degree_add, ← SumIso.degree_add (SumIso.toSum (pairOf b).2 (lineMarking G).rep),
      ← sub_sub, ← sub_sub]
    exact congrArg (· - _) h1
  refine transition_eq_of_pushSum (repMarking V) κ μ₁ e
    ((degree_pushSum _ hd κ).symm.trans (degree_pushSum _ h' μ₁)) ?_
  refine transition_eq_of_pushSum (lineMarking G) χ μ₂ _ (hN.symm.trans hN') ?_
  refine Eq.trans (congrArg _ ?_) ((transition_trans hN _ z).trans
    (pushSum_pushSum_degreeSuspend (lineMarking G) (repMarking V) h h' μ₁ μ₂ hN' z).symm)
  refine Eq.trans ?_ (pushSum_pushSum_degreeSuspend (repMarking V) (lineMarking G) k k' ν₁ ν₂ hN z)
  refine (congrArg _ (StableClasses.map_map _ _ _ _ _)).trans
    ((StableClasses.map_map _ _ _ _ _).trans (Eq.trans ?_ (StableClasses.map_map _ _ _ _ _).symm))
  refine congrArg (fun k ↦ StableClasses.map (.id G Smash.base) k _) (Smash.map_ext fun v y ↦ ?_)
  induction y using smash₂_induction with
  | h t w x =>
    refine (congrArg (fun y ↦ (sphereSumMap X.smul_pt ((lineMarking G).lin χ)
      ((lineMarking G).lin_smul χ)).1 ((sphereSumMap (suspBase (TrivialRep G 1) X.smul_pt)
        ((repMarking V).lin κ) ((repMarking V).lin_smul κ)).1 (Smash.mk v y)))
          (twistMap_mk X.smul_pt t w x)).trans ?_
    refine (congrArg (sphereSumMap X.smul_pt ((lineMarking G).lin χ)
      ((lineMarking G).lin_smul χ)).1 (sphereSumHomeomorph_mk (suspBase (TrivialRep G 1)
        X.smul_pt) ((repMarking V).lin κ) v w (Smash.mk t x))).trans ?_
    refine (sphereSumHomeomorph_mk X.smul_pt _ _ t x).trans ?_
    refine Eq.trans ?_ (congrArg (sphereSumMap X.smul_pt ((repMarking V).lin ν₂)
      ((repMarking V).lin_smul ν₂)).1 (sphereSumHomeomorph_mk (suspBase V X.smul_pt)
        ((lineMarking G).lin ν₁) v t (Smash.mk w x))).symm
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
        | coe t => exact congrArg OnePoint.some (hχ v (0, t) (w, 0))

/-- **The suspension isomorphisms and isomorphisms of representations.** -/
theorem degreeSuspend_congr {U V : ComplexRep G} (i : U ≃ₗ[ℂ] V)
    (hi : ∀ (g : G) u, i (g • u) = g • i u) (h : a + (repMarking U).rep.degree = b)
    (h' : a + (repMarking V).rep.degree = c) (e : (pairOf b).degree = (pairOf c).degree)
    (z : Classes K X (pairOf a)) :
    transition K _ e (classesMap (pairOf b) (suspensionCongr i hi X)
        (degreeSuspend (repMarking U) K X h z)) =
      degreeSuspend (repMarking V) K X h' z := by
  let μ := SumIso.toSum (pairOf b).2 (repMarking V).rep
  let μ' := SumIso.toSum (pairOf c).2 (repMarking V).rep
  let χ : SumIso (pairOf b).2 (repMarking U).rep _ := μ.precompRight i hi
  have hd : a + (repMarking V).rep.degree = b := by
    rw [← h, degree_repMarking, degree_repMarking, ComplexRep.repClass_congr i hi]
  have hN := degree_pushSum (repMarking V) hd μ
  refine transition_eq_of_pushSum (repMarking V) μ μ' e
    (hN.symm.trans (degree_pushSum _ h' μ')) ?_
  refine Eq.trans (congrArg _ ?_) ((transition_trans hN _ z).trans
    (pushSum_degreeSuspend _ h' μ' z).symm)
  refine Eq.trans ?_ (pushSum_degreeSuspend (repMarking U) h χ z)
  refine (StableClasses.map_map _ _ _ _ _).trans ?_
  refine congrArg (fun k ↦ StableClasses.map (.id G Smash.base) k _) (Smash.map_ext fun v y ↦ ?_)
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

/-! ### The theory -/

variable (C : ObjectProperty (PointedGSpace.{u} G)) (K : PointedGSpace.{u} G)

/-- The functor `ω_aᴳ(K; -)`. -/
def degreeFunctor (a : repRing ℂ G × ℤ) : C.FullSubcategory ⥤ AddCommGrpCat.{max u v} where
  obj X := .of (Classes K X.obj (pairOf a))
  map f := AddCommGrpCat.ofHom (classesMap (pairOf a) f.hom)
  map_id X := AddCommGrpCat.hom_ext (AddMonoidHom.ext (classesMap_id K (pairOf a) X.obj))
  map_comp f g :=
    AddCommGrpCat.hom_ext (AddMonoidHom.ext (classesMap_comp K (pairOf a) f.hom g.hom))

variable {C K}

theorem degreeFunctor_map_apply (a : repRing ℂ G × ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (z : Classes K X.obj (pairOf a)) : (degreeFunctor C K a).map f z =
      StableClasses.map (.id G Smash.base)
        (repSmashMap X.obj.smul_pt Y.obj.smul_pt (pairOf a).2.Space (map f.hom)) z := rfl

/-- The identification of the groups in equal degrees. -/
theorem eqToHom_degreeFunctor_apply {a b : repRing ℂ G × ℤ} (e : a = b) (X : C.FullSubcategory)
    (h : (pairOf a).degree = (pairOf b).degree) (z : Classes K X.obj (pairOf a)) :
    (eqToHom (congrArg (degreeFunctor C K) e)).app X z = transition K X.obj h z := by
  subst e
  exact (transition_refl h z).symm

omit [Finite G] in
theorem degree_add_repMarking (a : repRing ℂ G × ℤ) (V : ComplexRep G) :
    a + (repMarking V).rep.degree = a + AddMonoidHom.inl (repRing ℂ G) ℤ V.repClass :=
  congrArg (a + ·) (degree_repMarking V)

theorem degree_add_lineMarking (a : repRing ℂ G × ℤ) :
    a + (lineMarking G).rep.degree = a + AddMonoidHom.inr (repRing ℂ G) ℤ 1 :=
  congrArg (a + ·) degree_lineMarking

theorem isIso_ofHom_degreeSuspend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : Marking (G := G) E)
    {a b : repRing ℂ G × ℤ} (h : a + m.rep.degree = b) (X : PointedGSpace.{u} G) :
    IsIso (AddCommGrpCat.ofHom (degreeSuspend m K X h).toAddMonoidHom) :=
  isIso_ofHom_addEquiv _

theorem degree_pairOf_eq {a b : repRing ℂ G × ℤ} (h : a = b) :
    (pairOf a).degree = (pairOf b).degree := by rw [h]

/-- The suspension isomorphism as a morphism of groups. -/
def suspendHom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DistribMulAction G E] (m : Marking (G := G) E) {a b : repRing ℂ G × ℤ}
    (h : a + m.rep.degree = b) (X : C.FullSubcategory) (hX : C ((suspension E).obj X.obj)) :
    (degreeFunctor C K a).obj X ⟶ (degreeFunctor C K b).obj ⟨_, hX⟩ :=
  AddCommGrpCat.ofHom (degreeSuspend m K X.obj h).toAddMonoidHom

theorem suspendHom_naturality {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : Marking (G := G) E)
    {a b : repRing ℂ G × ℤ} (h : a + m.rep.degree = b) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX)
    (hY) : (degreeFunctor C K a).map f ≫ suspendHom m h Y hY =
      suspendHom m h X hX ≫ (degreeFunctor C K b).map
        (ObjectProperty.homMk ((suspension E).map f.hom)) :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ degreeSuspend_naturality m h f.hom z)

theorem suspendHom_prod (U V : ComplexRep G) {a b c d : repRing ℂ G × ℤ}
    (h : a + (repMarking V).rep.degree = b) (h' : b + (repMarking U).rep.degree = c)
    (h'' : a + (repMarking (U.prod V)).rep.degree = d) (e : c = d) (X : C.FullSubcategory) (hV)
    (hU) (hUV) :
    suspendHom (K := K) (repMarking V) h X hV ≫ suspendHom (repMarking U) h' ⟨_, hV⟩ hU ≫
        (degreeFunctor C K c).map (ObjectProperty.homMk (suspensionProd U V X.obj) :
          (⟨_, hU⟩ : C.FullSubcategory) ⟶ ⟨_, hUV⟩) ≫
        (eqToHom (congrArg (degreeFunctor C K) e)).app _ =
      suspendHom (repMarking (U.prod V)) h'' X hUV :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    have h1 := eqToHom_degreeFunctor_apply (C := C) (K := K) e ⟨_, hUV⟩ (degree_pairOf_eq e)
      (classesMap (pairOf c) (suspensionProd U V X.obj)
        (degreeSuspend (repMarking U) K _ h' (degreeSuspend (repMarking V) K X.obj h z)))
    exact h1.trans (degreeSuspend_prod U V h h' h'' (degree_pairOf_eq e) z))

theorem suspendHom_twist (V : ComplexRep G) {a b b' c d : repRing ℂ G × ℤ}
    (h : a + (lineMarking G).rep.degree = b) (h' : b + (repMarking V).rep.degree = c)
    (k : a + (repMarking V).rep.degree = b') (k' : b' + (lineMarking G).rep.degree = d)
    (e : d = c) (X : C.FullSubcategory) (h1) (hV1) (hV) (h1V) :
    suspendHom (K := K) (lineMarking G) h X h1 ≫ suspendHom (repMarking V) h' ⟨_, h1⟩ hV1 =
      suspendHom (repMarking V) k X hV ≫ suspendHom (lineMarking G) k' ⟨_, hV⟩ h1V ≫
        (degreeFunctor C K d).map (ObjectProperty.homMk (suspensionTwist V X.obj)) ≫
        (eqToHom (congrArg (degreeFunctor C K) e)).app _ :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    have h2 := eqToHom_degreeFunctor_apply (C := C) (K := K) e ⟨_, hV1⟩ (degree_pairOf_eq e)
      (classesMap (pairOf d) (suspensionTwist V X.obj)
        (degreeSuspend (lineMarking G) K _ k' (degreeSuspend (repMarking V) K X.obj k z)))
    exact (h2.trans (degreeSuspend_twist V h h' k k' (degree_pairOf_eq e) z)).symm)

theorem suspendHom_congr {U V : ComplexRep G} (i : U ≃ₗ[ℂ] V)
    (hi : ∀ (g : G) u, i (g • u) = g • i u) {a b c : repRing ℂ G × ℤ}
    (h : a + (repMarking U).rep.degree = b) (h' : a + (repMarking V).rep.degree = c) (e : b = c)
    (X : C.FullSubcategory) (hU) (hV) :
    suspendHom (K := K) (repMarking U) h X hU ≫ (degreeFunctor C K b).map
        (ObjectProperty.homMk (suspensionCongr i hi X.obj) :
          (⟨_, hU⟩ : C.FullSubcategory) ⟶ ⟨_, hV⟩) ≫
        (eqToHom (congrArg (degreeFunctor C K) e)).app _ =
      suspendHom (repMarking V) h' X hV :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    have h1 := eqToHom_degreeFunctor_apply (C := C) (K := K) e ⟨_, hV⟩ (degree_pairOf_eq e)
      (classesMap (pairOf b) (suspensionCongr i hi X.obj)
        (degreeSuspend (repMarking U) K X.obj h z))
    exact h1.trans (degreeSuspend_congr i hi h h' (degree_pairOf_eq e) z))

theorem degreeFunctor_exact (a : repRing ℂ G × ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (hf : C (cone f.hom)) : Function.Exact ((degreeFunctor C K a).map f)
      ((degreeFunctor C K a).map (ObjectProperty.homMk (coneIncl f.hom) : Y ⟶ ⟨_, hf⟩)) :=
  StableClasses.exact_right_smash (map f.hom) (pairOf a).2.Space

variable (C K)

/-- **Stable equivariant homotopy as a stable homology theory** graded over `R(G) × ℤ`: the groups
`ω_aᴳ(K; X)`. The homomorphisms `R(G) → R(G) × ℤ` and `ℤ → R(G) × ℤ` are the inclusions. -/
def stableHomotopyTheory : StableHomologyTheory.{u, v, max u v} C (repRing ℂ G × ℤ) where
  h := degreeFunctor C K
  ρ := AddMonoidHom.inl _ _
  ι := AddMonoidHom.inr _ _
  σRep V a := suspendHom (repMarking V) (degree_add_repMarking a V)
  σRep_naturality V a _ _ := suspendHom_naturality (repMarking V) (degree_add_repMarking a V)
  σ a := suspendHom (lineMarking G) (degree_add_lineMarking a)
  σ_naturality a _ _ := suspendHom_naturality (lineMarking G) (degree_add_lineMarking a)
  homotopy_invariance a {X Y} f g h := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    StableClasses.map_congr (.refl _) (repSmashMap_homotopic h) z)
  isIso_σ a X _ := isIso_ofHom_degreeSuspend _ _ _
  exact a _ _ := degreeFunctor_exact a
  isIso_σRep V a X _ := isIso_ofHom_degreeSuspend _ _ _
  σRep_prod U V a := suspendHom_prod U V (degree_add_repMarking a V) (degree_add_repMarking _ U)
    (degree_add_repMarking a (U.prod V)) (by rw [ComplexRep.repClass_prod, map_add, add_right_comm,
      add_assoc])
  σRep_twist V a := suspendHom_twist V (degree_add_lineMarking a) (degree_add_repMarking _ V)
    (degree_add_repMarking a V) (degree_add_lineMarking _) (add_right_comm _ _ _)
  σRep_congr {U V} i hi a := suspendHom_congr i hi (degree_add_repMarking a U)
    (degree_add_repMarking a V) (by rw [ComplexRep.repClass_congr i hi])

variable {C}

/-- **The groups of the theory**: `h_a(X) ≅ ω₀ᴳ(S^U ∧ K; S^V ∧ X)` for each pair `(U, V)` of
representations with `a = U - V`. -/
def stableHomotopyTheoryEquiv {a : repRing ℂ G × ℤ} (P : DegreePair G) (h : P.degree = a)
    (X : C.FullSubcategory) : ((stableHomotopyTheory C K).h a).obj X ≃+ Classes K X.obj P :=
  transition K X.obj ((degree_pairOf a).trans h.symm)

end TopComb
