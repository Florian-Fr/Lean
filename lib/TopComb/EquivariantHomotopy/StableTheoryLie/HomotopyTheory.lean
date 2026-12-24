module

public import TopComb.EquivariantHomotopy.StableTheories.StableHomotopyTheory
public import TopComb.EquivariantHomotopy.StableTheoryLie.VirtualDegrees
public import TopComb.EquivariantHomotopy.StableTheoryLie.Theories
public import TopComb.EquivariantHomotopy.AdmissibleStable.ConeSequences

/-!
# Stable equivariant homotopy over a class of representations as a homology theory

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group, and `K` a pointed `G`-space. The groups
`ω_aᴳ(K; X)`, for `a ∈ R × ℤ` with the Grothendieck group `R` of `𝒜`, form a stable equivariant
homology theory in `X` (`TopComb.stableHomotopyTheoryOver`) in the sense of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, (6.8), p. 144–145. For `K = S⁰` this is stable
equivariant homotopy.

For `a = U - V`, with representations `U = U₀ ⊕ ℝᵐ` and `V = V₀ ⊕ ℝⁿ`, `U₀, V₀ ∈ 𝒜`, the group is
`ω₀ᴳ(S^U ∧ K; S^V ∧ X)`. The definition uses a chosen pair `(U, V)` for each `a`; the group for any
other pair is canonically isomorphic (`TopComb.stableHomotopyTheoryOverEquiv`), and this isomorphism
is natural in `X` (`TopComb.stableHomotopyTheoryOverEquiv_map`). The auxiliary maps are in the
namespace `TopComb.StableOver`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti CategoryTheory

universe u v

namespace TopComb

open PointedGSpace DegreePairOver
open AdmissibleReps (prod_mem)

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G}

namespace StableOver

/-- A pair of representations of degree `a`. -/
@[irreducible]
def pairOf (a : 𝒜.RepGroup × ℤ) : DegreePairOver 𝒜 := (exists_degree_eq a).choose

theorem degree_pairOf (a : 𝒜.RepGroup × ℤ) : (pairOf a).degree = a := by
  rw [pairOf]
  exact (exists_degree_eq a).choose_spec

/-! ### The suspension isomorphisms -/

section Suspend

variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DistribMulAction G E] (m : MarkingOver 𝒜 E)
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [DistribMulAction G E']
  (m' : MarkingOver 𝒜 E')
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [DistribMulAction G E'']
  (m'' : MarkingOver 𝒜 E'') (K X : PointedGSpace.{u} G) {a b c : 𝒜.RepGroup × ℤ}

omit [FiniteDimensional ℝ E] in
theorem degree_pushSum (h : a + m.gr.degree = b) {N : GradedRepOver 𝒜}
    (μ : SumIsoOver (pairOf b).2 m.gr N) :
    (pairOf a).degree = DegreePairOver.degree ((pairOf b).1, N) := by
  change _ = (pairOf b).1.degree - N.degree
  have h1 : (pairOf b).1.degree - (pairOf b).2.degree = b := degree_pairOf b
  rw [degree_pairOf, ← GradedRepOver.degree_add μ, ← sub_sub, h1, ← h, add_sub_cancel_right]

/-- **The suspension isomorphism** `ω_aᴳ(K; X) ≅ ω_{a+E}ᴳ(K; S^E ∧ X)`. -/
def degreeSuspend (h : a + m.gr.degree = b) :
    Classes K X (pairOf a) ≃+ Classes K ((suspension E).obj X) (pairOf b) :=
  (transition K X (degree_pushSum m h (GradedRepOver.toSum _ _))).trans
    (pushSum K X m (pairOf b).1 (GradedRepOver.toSum _ _)).symm

variable {K X}

/-- The characterization of the suspension isomorphism. -/
theorem pushSum_degreeSuspend (h : a + m.gr.degree = b) {N : GradedRepOver 𝒜}
    (μ : SumIsoOver (pairOf b).2 m.gr N) (z : Classes K X (pairOf a)) :
    pushSum K X m (pairOf b).1 μ (degreeSuspend m K X h z) =
      transition K X (degree_pushSum m h μ) z := by
  have h1 := pushSum_transition (K := K) (X := X) m (GradedRepOver.toSum (pairOf b).2 m.gr) μ rfl
    ((degree_pushSum m h (GradedRepOver.toSum _ _)).symm.trans (degree_pushSum m h μ))
    (degreeSuspend m K X h z)
  refine (congrArg (pushSum K X m (pairOf b).1 μ) (transition_refl _ _).symm).trans
    (h1.trans ?_)
  refine (congrArg (transition K X _) (AddEquiv.apply_symm_apply (pushSum K X m (pairOf b).1
    (GradedRepOver.toSum (pairOf b).2 m.gr)) _)).trans (transition_trans _ _ _)

/-- The characterization of the composite of two suspension isomorphisms. -/
theorem pushSum_pushSum_degreeSuspend (h : a + m.gr.degree = b) (h' : b + m'.gr.degree = c)
    {B N : GradedRepOver 𝒜} (μ : SumIsoOver (pairOf c).2 m'.gr B) (μ' : SumIsoOver B m.gr N)
    (hN : (pairOf a).degree = DegreePairOver.degree ((pairOf c).1, N)) (z : Classes K X
        (pairOf a)) :
    pushSum K X m (pairOf c).1 μ' (pushSum K _ m' (pairOf c).1 μ
      (degreeSuspend m' K _ h' (degreeSuspend m K X h z))) = transition K X hN z := by
  let ν := GradedRepOver.toSum (pairOf b).2 m.gr
  have h1 := pushSum_transition (K := K) (X := X) m (U := (pairOf b).1) (V := (pairOf b).2) ν μ'
    (degree_pushSum m' h' μ) ((degree_pushSum m h ν).symm.trans hN) (degreeSuspend m K X h z)
  exact (congrArg (pushSum K X m (pairOf c).1 μ') (pushSum_degreeSuspend m' h' μ _)).trans
    (h1.trans ((congrArg (transition K X _) (pushSum_degreeSuspend m h ν z)).trans
      (transition_trans _ _ _)))

/-- The suspension isomorphisms are natural. -/
theorem degreeSuspend_naturality (h : a + m.gr.degree = b) {X' : PointedGSpace.{u} G} (f : X ⟶ X')
    (z : Classes K X (pairOf a)) :
    degreeSuspend m K X' h (StableClassesOver.mapHom (.id G Smash.base)
      (repSmashMap X.smul_pt X'.smul_pt (pairOf a).2.Space (map f)) z) =
        StableClassesOver.mapHom (.id G Smash.base) (repSmashMap (suspBase E X.smul_pt)
          (suspBase E X'.smul_pt) (pairOf b).2.Space (map ((suspension E).map f)))
            (degreeSuspend m K X h z) := by
  let ν := GradedRepOver.toSum (pairOf b).2 m.gr
  refine (pushSum K X' m (pairOf b).1 ν).injective
    ((pushSum_degreeSuspend m h ν _).trans ?_)
  have h1 := transition_map (degree_pushSum m h ν) (𝟙 K) f z
  have h2 : ∀ W : GradedRepOver 𝒜, repSmashMap K.smul_pt K.smul_pt W.Space (map (𝟙 K)) =
      .id G Smash.base := fun W ↦ repSmashMap_id
  rw [h2, h2] at h1
  refine h1.trans ((congrArg _ (pushSum_degreeSuspend m h ν z).symm).trans ?_)
  refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans
    (Eq.trans ?_ (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm)
  exact congrArg (fun k ↦ StableClassesOver.mapHom _ k _)
    (sphereSumMap_naturality (m.lin ν) (m.lin_smul ν) (map f))

/-- The composite of two of the isomorphisms `V ⊕ E ≅ N`. -/
theorem pushSum_pushSum {U V B N : GradedRepOver 𝒜} (μ : SumIsoOver V m'.gr B)
    (μ' : SumIsoOver B m.gr N)
    (z : Classes K ((suspension E').obj ((suspension E).obj X)) (U, V)) :
    pushSum K X m U μ' (pushSum K _ m' U μ z) = StableClassesOver.mapHom (.id G Smash.base)
      ((sphereSumMap X.smul_pt (m.lin μ') (m.lin_smul μ')).comp
        (sphereSumMap (suspBase E X.smul_pt) (m'.lin μ) (m'.lin_smul μ))) z :=
  StableClassesOver.mapHom_mapHom _ _ _ _ _

end Suspend

/-! ### Markings -/

/-- The marking of a complex representation. -/
def repMarking {V : ComplexRep G} (hV : V ∈ 𝒜) : MarkingOver 𝒜 V.carrier where
  mem := hV
  toMarking := TopComb.repMarking V

variable (𝒜) in
/-- The marking of the trivial representation `ℝ`. -/
def lineMarking : MarkingOver 𝒜 (TrivialRep G 1) where
  toMarking := TopComb.lineMarking G
  mem := AdmissibleReps.zero_mem

theorem degree_repMarking {V : ComplexRep G} (hV : V ∈ 𝒜) :
    (repMarking hV).gr.degree =
      AddMonoidHom.inl 𝒜.RepGroup ℤ (AdmissibleReps.classOf hV) :=
  Prod.ext rfl Nat.cast_zero

theorem degree_lineMarking :
    (lineMarking 𝒜).gr.degree = AddMonoidHom.inr 𝒜.RepGroup ℤ 1 :=
  Prod.ext (AdmissibleReps.classOf_zero _) Nat.cast_one

/-! ### Induced homomorphisms -/

section ClassesMap

variable (K : PointedGSpace.{u} G)

variable {K} in
/-- The homomorphism `f_* : ω₀ᴳ(S^U ∧ K; S^V ∧ X) → ω₀ᴳ(S^U ∧ K; S^V ∧ Y)`. -/
def classesMap (P : DegreePairOver 𝒜) {X Y : PointedGSpace.{u} G} (f : X ⟶ Y) :
    Classes K X P →+ Classes K Y P :=
  StableClassesOver.mapHom (.id G Smash.base) (repSmashMap X.smul_pt Y.smul_pt P.2.Space (map f))

theorem classesMap_id (P : DegreePairOver 𝒜) (X : PointedGSpace.{u} G) (z : Classes K X P) :
    classesMap P (𝟙 X) z = z :=
  (congrArg (fun k ↦ StableClassesOver.mapHom (.id G Smash.base) k z)
    (repSmashMap_id (hx₀ := X.smul_pt) (V := P.2.Space))).trans
        (DFunLike.congr_fun StableClassesOver.mapHom_id z)

theorem classesMap_comp (P : DegreePairOver 𝒜) {X Y Z : PointedGSpace.{u} G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : Classes K X P) : classesMap P (f ≫ g) z = classesMap P g (classesMap P f z) := by
  have h1 : repSmashMap X.smul_pt Z.smul_pt P.2.Space (map (f ≫ g)) =
      (repSmashMap Y.smul_pt Z.smul_pt P.2.Space (map g)).comp
        (repSmashMap X.smul_pt Y.smul_pt P.2.Space (map f)) :=
    repSmashMap_comp (hx₀ := X.smul_pt) (hx₀' := Y.smul_pt) (hx₀'' := Z.smul_pt) (map g) (map f)
  have h2 := StableClassesOver.mapHom_mapHom (hx₀' := suspBase P.1.Space K.smul_pt)
    (hx₀'' := suspBase P.1.Space K.smul_pt) (hy₀' := suspBase P.2.Space Y.smul_pt)
    (hy₀'' := suspBase P.2.Space Z.smul_pt) (.id G Smash.base)
    (repSmashMap X.smul_pt Y.smul_pt P.2.Space (map f)) (.id G Smash.base)
    (repSmashMap Y.smul_pt Z.smul_pt P.2.Space (map g)) z
  rw [← h1] at h2
  exact h2.symm

end ClassesMap

/-! ### Relations between the suspension isomorphisms -/

section Relations

variable {K X : PointedGSpace.{u} G} {a b c d : 𝒜.RepGroup × ℤ}

theorem transition_eq_of_pushSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : MarkingOver 𝒜 E)
    {U U' V V' N N' : GradedRepOver 𝒜} (μ : SumIsoOver V m.gr N)
    (μ' : SumIsoOver V' m.gr N') (e : degree (U, V) = degree (U', V'))
    (e' : degree (U, N) = degree (U', N')) {w : Classes K ((suspension E).obj X) (U, V)}
    {w' : Classes K ((suspension E).obj X) (U', V')}
    (h : transition K X e' (pushSum K X m U μ w) = pushSum K X m U' μ' w') :
    transition K ((suspension E).obj X) e w = w' :=
  (pushSum K X m U' μ').injective ((pushSum_transition m μ μ' e e' w).trans h)

/-- **The suspension isomorphisms and sums of representations.** -/
theorem degreeSuspend_prod {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (h : a +
    (repMarking hV).gr.degree = b)
    (h' : b + (repMarking hU).gr.degree = c) (h'' : a + (repMarking (prod_mem hU hV)).gr.degree = d)
    (e : (pairOf c).degree = (pairOf d).degree) (z : Classes K X (pairOf a)) :
    transition K _ e (classesMap (pairOf c) (suspensionProd U V X)
        (degreeSuspend (repMarking hU) K _ h'
          (degreeSuspend (repMarking hV) K X h z))) =
      degreeSuspend (repMarking (prod_mem hU hV)) K X h'' z := by
  let ν := GradedRepOver.toSum (pairOf d).2 (repMarking (prod_mem hU hV)).gr
  let μ₁ := GradedRepOver.toSum (pairOf c).2 (repMarking hU).gr
  let μ₂ := GradedRepOver.toSum (GradedRepOver.sum (pairOf c).2 (repMarking hU).gr)
      (repMarking hV).gr
  let κ : SumIsoOver (repMarking hU).gr (repMarking hV).gr (repMarking (prod_mem hU hV)).gr :=
    ⟨.refl ℂ _, fun _ _ ↦ rfl, rfl⟩
  obtain ⟨χ, hχ⟩ := SumIso.exists_middle μ₁ κ μ₂
  have hd : d = c := by
    rw [← h'', ← h', ← h, add_assoc, add_comm (repMarking hV).gr.degree, GradedRepOver.degree_add κ]
  have hN := degree_pushSum (b := c) (repMarking (prod_mem hU hV)) (h''.trans hd) χ
  refine transition_eq_of_pushSum (repMarking (prod_mem hU hV)) χ ν e
    (hN.symm.trans (degree_pushSum _ h'' ν)) ?_
  refine Eq.trans (congrArg _ ?_) ((transition_trans hN _ z).trans
    (pushSum_degreeSuspend _ h'' ν z).symm)
  refine Eq.trans ?_ (pushSum_pushSum_degreeSuspend (repMarking hV) (repMarking hU) h h' μ₁ μ₂ hN z)
  refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans
    (Eq.trans ?_ (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm)
  refine congrArg (fun k ↦ StableClassesOver.mapHom (.id G Smash.base) k _)
      (Smash.map_ext fun v y ↦ ?_)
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

/-- **The two suspension isomorphisms** for `V` and for `ℝ` **commute** up to the exchange of the
two spheres. -/
theorem degreeSuspend_twist {V : ComplexRep G} (hV : V ∈ 𝒜) (h : a + (lineMarking 𝒜).gr.degree = b)
    (h' : b + (repMarking hV).gr.degree = c) {b' : 𝒜.RepGroup × ℤ}
    (k : a + (repMarking hV).gr.degree = b') (k' : b' + (lineMarking 𝒜).gr.degree = d)
    (e : (pairOf d).degree = (pairOf c).degree) (z : Classes K X (pairOf a)) :
    transition K _ e (classesMap (pairOf d) (suspensionTwist V X)
        (degreeSuspend (lineMarking 𝒜) K _ k'
            (degreeSuspend (repMarking hV) K X k z))) =
      degreeSuspend (repMarking hV) K _ h' (degreeSuspend (lineMarking 𝒜) K X h z) := by
  let μ₁ := GradedRepOver.toSum (pairOf c).2 (repMarking hV).gr
  let μ₂ := GradedRepOver.toSum (GradedRepOver.sum (pairOf c).2 (repMarking hV).gr)
      (lineMarking 𝒜).gr
  let ν₁ := GradedRepOver.toSum (pairOf d).2 (lineMarking 𝒜).gr
  let ν₂ := GradedRepOver.toSum (GradedRepOver.sum (pairOf d).2 (lineMarking 𝒜).gr)
      (repMarking hV).gr
  let κ := GradedRepOver.toSum (pairOf d).2 (repMarking hV).gr
  obtain ⟨χ, hχ⟩ := SumIso.exists_swap rfl ν₁ ν₂ κ
  have hd : b + (repMarking hV).gr.degree = d := by rw [← k', ← k, ← h, add_right_comm]
  have hN : (pairOf a).degree = degree ((pairOf d).1, GradedRepOver.sum (GradedRepOver.sum
      (pairOf d).2
      (lineMarking 𝒜).gr) (repMarking hV).gr) := by
    have h1 := degree_pushSum (repMarking hV) hd κ
    have h2 := degree_pushSum (lineMarking 𝒜) h (GradedRepOver.toSum (pairOf b).2
        (lineMarking 𝒜).gr)
    refine h2.trans ?_
    change (pairOf b).1.degree - GradedRepOver.degree _ = (pairOf d).1.degree -
        GradedRepOver.degree _
    rw [← GradedRepOver.degree_add χ, ← GradedRepOver.degree_add (GradedRepOver.toSum (pairOf b).2
        (lineMarking 𝒜).gr),
      ← sub_sub, ← sub_sub]
    exact congrArg (· - _) h1
  have hN' : (pairOf a).degree = degree ((pairOf c).1, GradedRepOver.sum (GradedRepOver.sum
      (pairOf c).2
      (repMarking hV).gr) (lineMarking 𝒜).gr) := by
    have h1 := degree_pushSum (repMarking hV) h' μ₁
    have h2 := degree_pushSum (lineMarking 𝒜) h (GradedRepOver.toSum (pairOf b).2
        (lineMarking 𝒜).gr)
    refine h2.trans ?_
    change (pairOf b).1.degree - GradedRepOver.degree _ = (pairOf c).1.degree -
        GradedRepOver.degree _
    rw [← GradedRepOver.degree_add μ₂, ← GradedRepOver.degree_add (GradedRepOver.toSum
        (pairOf b).2 (lineMarking 𝒜).gr),
      ← sub_sub, ← sub_sub]
    exact congrArg (· - _) h1
  refine transition_eq_of_pushSum (repMarking hV) κ μ₁ e
    ((degree_pushSum _ hd κ).symm.trans (degree_pushSum _ h' μ₁)) ?_
  refine transition_eq_of_pushSum (lineMarking 𝒜) χ μ₂ _ (hN.symm.trans hN') ?_
  refine Eq.trans (congrArg _ ?_) ((transition_trans hN _ z).trans
    (pushSum_pushSum_degreeSuspend (lineMarking 𝒜) (repMarking hV) h h' μ₁ μ₂ hN' z).symm)
  refine Eq.trans ?_ (pushSum_pushSum_degreeSuspend (repMarking hV) (lineMarking 𝒜) k k' ν₁ ν₂ hN z)
  refine (congrArg _ (StableClassesOver.mapHom_mapHom _ _ _ _ _)).trans
    ((StableClassesOver.mapHom_mapHom _ _ _ _ _).trans (Eq.trans ?_
        (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm))
  refine congrArg (fun k ↦ StableClassesOver.mapHom (.id G Smash.base) k _)
      (Smash.map_ext fun v y ↦ ?_)
  induction y using smash₂_induction with
  | h t w x =>
    refine (congrArg (fun y ↦ (sphereSumMap X.smul_pt ((lineMarking 𝒜).lin χ)
      ((lineMarking 𝒜).lin_smul χ)).1 ((sphereSumMap (suspBase (TrivialRep G 1) X.smul_pt)
        ((repMarking hV).lin κ) ((repMarking hV).lin_smul κ)).1 (Smash.mk v y)))
          (twistMap_mk X.smul_pt t w x)).trans ?_
    refine (congrArg (sphereSumMap X.smul_pt ((lineMarking 𝒜).lin χ)
      ((lineMarking 𝒜).lin_smul χ)).1 (sphereSumHomeomorph_mk (suspBase (TrivialRep G 1)
        X.smul_pt) ((repMarking hV).lin κ) v w (Smash.mk t x))).trans ?_
    refine (sphereSumHomeomorph_mk X.smul_pt _ _ t x).trans ?_
    refine Eq.trans ?_ (congrArg (sphereSumMap X.smul_pt ((repMarking hV).lin ν₂)
      ((repMarking hV).lin_smul ν₂)).1 (sphereSumHomeomorph_mk (suspBase V X.smul_pt)
        ((lineMarking 𝒜).lin ν₁) v t (Smash.mk w x))).symm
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
theorem degreeSuspend_congr {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (i : U ≃ₗ[ℂ] V)
    (hi : ∀ (g : G) u, i (g • u) = g • i u) (h : a + (repMarking hU).gr.degree = b)
    (h' : a + (repMarking hV).gr.degree = c) (e : (pairOf b).degree = (pairOf c).degree)
    (z : Classes K X (pairOf a)) :
    transition K _ e (classesMap (pairOf b) (suspensionCongr i hi X)
        (degreeSuspend (repMarking hU) K X h z)) =
      degreeSuspend (repMarking hV) K X h' z := by
  let μ := GradedRepOver.toSum (pairOf b).2 (repMarking hV).gr
  let μ' := GradedRepOver.toSum (pairOf c).2 (repMarking hV).gr
  let χ : SumIsoOver (pairOf b).2 (repMarking hU).gr _ := μ.precompRight i hi
  have hd : a + (repMarking hV).gr.degree = b := by
    rw [← h, degree_repMarking, degree_repMarking, AdmissibleReps.classOf_congr ⟨i, hi⟩ hU hV]
  have hN := degree_pushSum (repMarking hV) hd μ
  refine transition_eq_of_pushSum (repMarking hV) μ μ' e
    (hN.symm.trans (degree_pushSum _ h' μ')) ?_
  refine Eq.trans (congrArg _ ?_) ((transition_trans hN _ z).trans
    (pushSum_degreeSuspend _ h' μ' z).symm)
  refine Eq.trans ?_ (pushSum_degreeSuspend (repMarking hU) h χ z)
  refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans ?_
  refine congrArg (fun k ↦ StableClassesOver.mapHom (.id G Smash.base) k _)
      (Smash.map_ext fun v y ↦ ?_)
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

/-! ### The theory -/

variable (C : ObjectProperty (PointedGSpace.{u} G)) (K : PointedGSpace.{u} G)

/-- The functor `ω_aᴳ(K; -)`. -/
def degreeFunctor (a : 𝒜.RepGroup × ℤ) : C.FullSubcategory ⥤ AddCommGrpCat.{max u v} where
  obj X := .of (Classes K X.obj (pairOf a))
  map f := AddCommGrpCat.ofHom (classesMap (pairOf a) f.hom)
  map_id X := AddCommGrpCat.hom_ext (AddMonoidHom.ext (classesMap_id K (pairOf a) X.obj))
  map_comp f g :=
    AddCommGrpCat.hom_ext (AddMonoidHom.ext (classesMap_comp K (pairOf a) f.hom g.hom))

variable {C K}

theorem degreeFunctor_map_apply (a : 𝒜.RepGroup × ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (z : Classes K X.obj (pairOf a)) : (degreeFunctor C K a).map f z =
      StableClassesOver.mapHom (.id G Smash.base)
        (repSmashMap X.obj.smul_pt Y.obj.smul_pt (pairOf a).2.Space (map f.hom)) z := rfl

/-- The identification of the groups in equal degrees. -/
theorem eqToHom_degreeFunctor_apply {a b : 𝒜.RepGroup × ℤ} (e : a = b) (X : C.FullSubcategory)
    (h : (pairOf a).degree = (pairOf b).degree) (z : Classes K X.obj (pairOf a)) :
    (eqToHom (congrArg (degreeFunctor C K) e)).app X z = transition K X.obj h z := by
  subst e
  exact (transition_refl h z).symm

theorem degree_add_repMarking (a : 𝒜.RepGroup × ℤ) {V : ComplexRep G} (hV : V ∈ 𝒜) :
    a + (repMarking hV).gr.degree =
      a + AddMonoidHom.inl 𝒜.RepGroup ℤ (AdmissibleReps.classOf hV) :=
  congrArg (a + ·) (degree_repMarking hV)

theorem degree_add_lineMarking (a : 𝒜.RepGroup × ℤ) :
    a + (lineMarking 𝒜).gr.degree = a + AddMonoidHom.inr 𝒜.RepGroup ℤ 1 :=
  congrArg (a + ·) degree_lineMarking

theorem isIso_ofHom_degreeSuspend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : MarkingOver 𝒜 E)
    {a b : 𝒜.RepGroup × ℤ} (h : a + m.gr.degree = b) (X : PointedGSpace.{u} G) :
    IsIso (AddCommGrpCat.ofHom (degreeSuspend m K X h).toAddMonoidHom) :=
  isIso_ofHom_addEquiv _

theorem degree_pairOf_eq {a b : 𝒜.RepGroup × ℤ} (h : a = b) :
    (pairOf a).degree = (pairOf b).degree := by rw [h]

/-- The suspension isomorphism as a morphism of groups. -/
def suspendHom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DistribMulAction G E] (m : MarkingOver 𝒜 E) {a b : 𝒜.RepGroup × ℤ}
    (h : a + m.gr.degree = b) (X : C.FullSubcategory) (hX : C ((suspension E).obj X.obj)) :
    (degreeFunctor C K a).obj X ⟶ (degreeFunctor C K b).obj ⟨_, hX⟩ :=
  AddCommGrpCat.ofHom (degreeSuspend m K X.obj h).toAddMonoidHom

theorem suspendHom_naturality {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : MarkingOver 𝒜 E)
    {a b : 𝒜.RepGroup × ℤ} (h : a + m.gr.degree = b) {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX)
    (hY) : (degreeFunctor C K a).map f ≫ suspendHom m h Y hY =
      suspendHom m h X hX ≫ (degreeFunctor C K b).map
        (ObjectProperty.homMk ((suspension E).map f.hom)) :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ degreeSuspend_naturality m h f.hom z)

theorem suspendHom_prod {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) {a b c d : 𝒜.RepGroup × ℤ}
    (h : a + (repMarking hV).gr.degree = b) (h' : b + (repMarking hU).gr.degree = c)
    (h'' : a + (repMarking (prod_mem hU hV)).gr.degree = d) (e : c = d)
        (X : C.FullSubcategory)
    (k1) (k2) (k3) :
    suspendHom (K := K) (repMarking hV) h X k1 ≫ suspendHom (repMarking hU) h' ⟨_, k1⟩ k2 ≫
        (degreeFunctor C K c).map (ObjectProperty.homMk (suspensionProd U V X.obj) :
          (⟨_, k2⟩ : C.FullSubcategory) ⟶ ⟨_, k3⟩) ≫
        (eqToHom (congrArg (degreeFunctor C K) e)).app _ =
      suspendHom (repMarking (prod_mem hU hV)) h'' X k3 :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    have h1 := eqToHom_degreeFunctor_apply (C := C) (K := K) e ⟨_, k3⟩ (degree_pairOf_eq e)
      (classesMap (pairOf c) (suspensionProd U V X.obj)
        (degreeSuspend (repMarking hU) K _ h' (degreeSuspend (repMarking hV) K X.obj h z)))
    exact h1.trans (degreeSuspend_prod hU hV h h' h'' (degree_pairOf_eq e) z))

theorem suspendHom_twist {V : ComplexRep G} (hV : V ∈ 𝒜) {a b b' c d : 𝒜.RepGroup × ℤ}
    (h : a + (lineMarking 𝒜).gr.degree = b) (h' : b + (repMarking hV).gr.degree = c)
    (k : a + (repMarking hV).gr.degree = b') (k' : b' + (lineMarking 𝒜).gr.degree = d)
    (e : d = c) (X : C.FullSubcategory) (k1) (k2) (k3) (k4) :
    suspendHom (K := K) (lineMarking 𝒜) h X k1 ≫ suspendHom (repMarking hV) h' ⟨_, k1⟩ k2 =
      suspendHom (repMarking hV) k X k3 ≫ suspendHom (lineMarking 𝒜) k' ⟨_, k3⟩ k4 ≫
        (degreeFunctor C K d).map (ObjectProperty.homMk (suspensionTwist V X.obj)) ≫
        (eqToHom (congrArg (degreeFunctor C K) e)).app _ :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    have h2 := eqToHom_degreeFunctor_apply (C := C) (K := K) e ⟨_, k2⟩ (degree_pairOf_eq e)
      (classesMap (pairOf d) (suspensionTwist V X.obj)
        (degreeSuspend (lineMarking 𝒜) K _ k' (degreeSuspend (repMarking hV) K X.obj k z)))
    exact (h2.trans (degreeSuspend_twist hV h h' k k' (degree_pairOf_eq e) z)).symm)

theorem suspendHom_congr {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (i : U ≃ₗ[ℂ] V)
    (hi : ∀ (g : G) u, i (g • u) = g • i u) {a b c : 𝒜.RepGroup × ℤ}
    (h : a + (repMarking hU).gr.degree = b) (h' : a + (repMarking hV).gr.degree = c) (e : b = c)
    (X : C.FullSubcategory) (k1) (k2) :
    suspendHom (K := K) (repMarking hU) h X k1 ≫ (degreeFunctor C K b).map
        (ObjectProperty.homMk (suspensionCongr i hi X.obj) :
          (⟨_, k1⟩ : C.FullSubcategory) ⟶ ⟨_, k2⟩) ≫
        (eqToHom (congrArg (degreeFunctor C K) e)).app _ =
      suspendHom (repMarking hV) h' X k2 :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    have h1 := eqToHom_degreeFunctor_apply (C := C) (K := K) e ⟨_, k2⟩ (degree_pairOf_eq e)
      (classesMap (pairOf b) (suspensionCongr i hi X.obj)
        (degreeSuspend (repMarking hU) K X.obj h z))
    exact h1.trans (degreeSuspend_congr hU hV i hi h h' (degree_pairOf_eq e) z))

theorem degreeFunctor_exact (a : 𝒜.RepGroup × ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (hf : C (cone f.hom)) : Function.Exact ((degreeFunctor C K a).map f)
      ((degreeFunctor C K a).map (ObjectProperty.homMk (coneIncl f.hom) : Y ⟶ ⟨_, hf⟩)) :=
  StableClassesOver.exact_right_smash (map f.hom) (pairOf a).2.Space

theorem degreeFunctor_map_eq_of_homotopic (a : 𝒜.RepGroup × ℤ) {X Y : C.FullSubcategory}
    (f g : X ⟶ Y) (h : Homotopic f.hom g.hom) :
    (degreeFunctor C K a).map f = (degreeFunctor C K a).map g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    DFunLike.congr_fun (StableClassesOver.mapHom_congr (.refl _) (repSmashMap_homotopic h)) z)

theorem isIso_suspendHom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : MarkingOver 𝒜 E)
    {a b : 𝒜.RepGroup × ℤ} (h : a + m.gr.degree = b) (X : C.FullSubcategory) (hX) :
    IsIso (suspendHom (K := K) m h X hX) := isIso_ofHom_degreeSuspend _ _ _

variable (𝒜 C K)

/-- **Stable equivariant homotopy as a stable homology theory** over a class `𝒜` of
representations, graded over `R(G) × ℤ`: the groups `ω_aᴳ(K; X)`. The homomorphisms
`R(G) → R(G) × ℤ` and `ℤ → R(G) × ℤ` are the inclusions. -/
def _root_.TopComb.stableHomotopyTheoryOver :
    StableHomologyTheoryOver.{u, v, max u v} 𝒜 C (𝒜.RepGroup × ℤ) :=
  .ofTransport (degreeFunctor C K) (.inl _ _) (.inr _ _)
    (t := fun X _ _ e ↦ transition K X.obj (degree_pairOf_eq e))
    (t_refl := fun _ _ ↦ transition_refl _)
    (sRep := fun _ hV _ _ e ↦ suspendHom (repMarking hV) ((degree_add_repMarking _ hV).trans e))
    (s := fun e ↦ suspendHom (lineMarking 𝒜) ((degree_add_lineMarking _).trans e))
    (sRep_naturality := fun _ _ _ _ _ ↦ suspendHom_naturality _ _)
    (s_naturality := fun _ ↦ suspendHom_naturality _ _)
    (homotopy_invariance := degreeFunctor_map_eq_of_homotopic)
    (isIso_s := fun _ ↦ isIso_suspendHom _ _)
    (exact := degreeFunctor_exact)
    (isIso_sRep := fun _ _ _ _ _ ↦ isIso_suspendHom _ _)
    (sRep_prod := fun _ _ hU hV _ _ _ _ _ _ _ e _ _ _ _ z ↦
      degreeSuspend_prod hU hV _ _ _ (degree_pairOf_eq e) z)
    (sRep_twist := fun _ hV _ _ _ _ _ _ _ _ _ e _ _ _ _ _ z ↦
      (degreeSuspend_twist hV _ _ _ _ (degree_pairOf_eq e) z).symm)
    (sRep_congr := fun i hi hU hV _ _ _ _ _ e _ _ _ z ↦
      degreeSuspend_congr hU hV i hi _ _ (degree_pairOf_eq e) z)

variable {𝒜 C}

/-- **The groups of the theory**: `h_a(X) ≅ ω₀ᴳ(S^U ∧ K; S^V ∧ X)` for each pair `(U, V)` of
representations of the class with `a = U - V`. -/
def _root_.TopComb.stableHomotopyTheoryOverEquiv {a : 𝒜.RepGroup × ℤ} (P : DegreePairOver 𝒜)
    (h : P.degree = a)
    (X : C.FullSubcategory) : ((stableHomotopyTheoryOver 𝒜 C K).h a).obj X ≃+ Classes K X.obj P :=
  transition K X.obj ((degree_pairOf a).trans h.symm)

/-- The isomorphisms `h_a(X) ≅ ω₀ᴳ(S^U ∧ K; S^V ∧ X)` are natural in `X`. -/
theorem _root_.TopComb.stableHomotopyTheoryOverEquiv_map {a : 𝒜.RepGroup × ℤ} (P : DegreePairOver 𝒜)
    (h : P.degree = a) {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (z : ((stableHomotopyTheoryOver 𝒜 C K).h a).obj X) :
    stableHomotopyTheoryOverEquiv K P h Y (((stableHomotopyTheoryOver 𝒜 C K).h a).map f z) =
      classesMap P f.hom (stableHomotopyTheoryOverEquiv K P h X z) := by
  have h1 := transition_map ((degree_pairOf a).trans h.symm) (𝟙 K) f.hom z
  have h2 : ∀ W : GradedRepOver 𝒜, repSmashMap K.smul_pt K.smul_pt W.Space (map (𝟙 K)) =
      .id G Smash.base := fun W ↦ repSmashMap_id
  rw [h2, h2] at h1
  exact h1

end StableOver

end TopComb
