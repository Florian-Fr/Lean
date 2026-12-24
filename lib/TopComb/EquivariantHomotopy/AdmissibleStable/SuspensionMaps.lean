module

public import TopComb.EquivariantHomotopy.AdmissibleStable.StableGroups

/-!
# Suspension isomorphisms of the stable groups over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, and let `A` be a real representation
of finite dimension. The suspension map `σ_A : ω₀ᴳ(X; Y) → ω₀ᴳ(S^A ∧ X; S^A ∧ Y)` of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 143, is a homomorphism
(`TopComb.StableClassesOver.suspendHom`). It is an isomorphism if `A` is a complex representation in
`𝒜` (`TopComb.StableClassesOver.bijective_suspendHom_of_complex`), or if `A ⊕ A` is as a real
representation isomorphic to a complex representation in `𝒜`
(`TopComb.StableClassesOver.suspendEquiv`).

This last condition is `TopComb.AdmissibleReps.MemReal 𝒜 A`. It holds for each trivial
representation (`TopComb.AdmissibleReps.memReal_of_trivial`), and, if `𝒜` is the class of the
continuous representations of a topological group, for each continuous real representation
(`TopComb.AdmissibleReps.memReal_continuous`). Proposition (6.4) of the book is therefore valid for
all real representations of a compact Lie group
(`TopComb.StableClassesOver.suspendEquivContinuous`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

universe v

namespace TopComb

open ComplexRep AdmissibleReps StableSystem AdditiveSystem

variable {G : Type v} [Group G] {𝒜 ℬ : AdmissibleReps G}

/-! ### Real representations -/

namespace AdmissibleReps

/-- The representation with trivial action on `ℂⁿ`. -/
def trivialPower (G : Type v) [Group G] : ℕ → ComplexRep G
  | 0 => .zero G
  | n + 1 => (line G).prod (trivialPower G n)

theorem trivialPower_mem (n : ℕ) : trivialPower G n ∈ 𝒜 := by
  induction n with
  | zero => exact zero_mem
  | succ n ih => exact prod_mem line_mem ih

theorem trivialPower_smul (n : ℕ) (g : G) (v : trivialPower G n) : g • v = v := by
  induction n with
  | zero => exact Subsingleton.elim (α := ComplexRep.zero G) _ _
  | succ n ih => exact Prod.ext rfl (ih v.2)

theorem finrank_trivialPower (n : ℕ) : finrank ℂ (trivialPower G n) = n := by
  induction n with
  | zero => exact finrank_zero_of_subsingleton (M := ComplexRep.zero G)
  | succ n ih =>
    refine (finrank_prod (R := ℂ) (M := line G) (M' := trivialPower G n)).trans ?_
    rw [ih, add_comm]
    exact congrArg (n + ·) (finrank_self ℂ)

/-- Each representation with trivial action belongs to the class. -/
theorem mem_of_trivial {V : ComplexRep G} (hV : ∀ (g : G) (v : V), g • v = v) : V ∈ 𝒜 := by
  let e : V ≃ₗ[ℂ] trivialPower G (finrank ℂ V) :=
    LinearEquiv.ofFinrankEq _ _ (finrank_trivialPower _).symm
  exact of_injective e.toLinearMap e.injective
    (fun g v ↦ (congrArg e (hV g v)).trans (trivialPower_smul _ g _).symm) (trivialPower_mem _)

variable (𝒜) in
/-- The condition on a real representation `A` that `A ⊕ A` is, as a real representation,
isomorphic to a complex representation of the class `𝒜`. -/
def MemReal (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [DistribMulAction G A] : Prop :=
  ∃ (B : ComplexRep G) (_ : B ∈ 𝒜) (k : (A × A) ≃ₗ[ℝ] B), ∀ (g : G) p, k (g • p) = g • k p

theorem memReal_of_mem {V : ComplexRep G} (hV : V ∈ 𝒜) : MemReal 𝒜 V :=
  ⟨V.prod V, prod_mem hV hV, .refl ℝ _, fun _ _ ↦ rfl⟩

theorem MemReal.mono (h : 𝒜 ≤ ℬ) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [DistribMulAction G A] : MemReal 𝒜 A → MemReal ℬ A := fun ⟨B, hB, k, hk⟩ ↦ ⟨B, h hB, k, hk⟩

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A]

/-- **Trivial real representations** satisfy the condition for each class. -/
theorem memReal_of_trivial (hA : ∀ (g : G) (a : A), g • a = a) : MemReal 𝒜 A := by
  have : SMulCommClass G ℝ A := ⟨fun g r a ↦ by rw [hA, hA]⟩
  obtain ⟨M, k, hk⟩ := exists_complexModule_prod_self G A
  refine ⟨⟨M.Space⟩, mem_of_trivial fun g v ↦ ?_, k, hk⟩
  obtain ⟨p, rfl⟩ := k.surjective v
  exact (hk g p).symm.trans (congrArg k (Prod.ext (hA g p.1) (hA g p.2)))

theorem memReal_trivialRep (n : ℕ) : MemReal 𝒜 (TrivialRep G n) :=
  memReal_of_trivial fun _ _ ↦ rfl

theorem memReal_top [SMulCommClass G ℝ A] : MemReal (⊤ : AdmissibleReps G) A := by
  obtain ⟨M, k, hk⟩ := exists_complexModule_prod_self G A
  exact ⟨⟨M.Space⟩, mem_top _, k, hk⟩

/-- **Continuous real representations** satisfy the condition for the class of the continuous
complex representations. -/
theorem memReal_continuous [TopologicalSpace G] [ContinuousSMul G A] [SMulCommClass G ℝ A] :
    MemReal (continuous G) A := by
  obtain ⟨M, k, hk⟩ := exists_complexModule_prod_self G A
  refine ⟨⟨M.Space⟩, mem_continuous_iff.2 ⟨?_⟩, k, hk⟩
  have h : (fun p : G × M.Space ↦ p.1 • p.2) = fun p ↦ k (p.1 • k.symm p.2) := funext fun p ↦ by
    rw [hk, k.apply_symm_apply]
  rw [h]
  exact (k.toLinearMap.continuous_of_finiteDimensional).comp (continuous_fst.smul
    ((k.symm.toLinearMap.continuous_of_finiteDimensional).comp continuous_snd))

end AdmissibleReps

/-! ### The suspension maps -/

variable {X X' Y Y' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace X'] [MulAction G X'] {x₀' : X'} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hx₀' : ∀ g : G, g • x₀' = x₀'}
  {hy₀ : ∀ g : G, g • y₀ = y₀} {hy₀' : ∀ g : G, g • y₀' = y₀'} {V : ComplexRep G}

section Real

variable (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A]

theorem suspendRep_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V]
    (c d : RepClasses hx₀ hy₀ (TrivialLine G × V)) :
    suspendRep A (c + d) = suspendRep A c + suspendRep A d := by
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
    exact congrArg PointedEquivariantHomotopyClasses.mk
      (suspendMap_pinchAdd A (complexPinch G V) f g)

variable (hx₀ hy₀) in
/-- The morphism of systems given by the suspension maps
`[S^V ∧ X, S^V ∧ Y]⁰_G → [S^V ∧ S^A ∧ X, S^V ∧ S^A ∧ Y]⁰_G`. -/
def suspendSystemHom : AdditiveSystem.Hom (stableMapSystem hx₀ hy₀)
    (stableMapSystem (suspBase A hx₀) (suspBase A hy₀)) where
  app V c := suspendRep (V := V) A c
  app_map e c := suspendRep_stabClasses e.real e.map_smul c
  app_add _ c d := suspendRep_add A c d

theorem suspendRep_repClassesMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (c : RepClasses hx₀ hy₀ V) :
    suspendRep A (repClassesMap V α β c : RepClasses hx₀' hy₀' V) =
      repClassesMap V (repSmashMap hx₀' hx₀ A α) (repSmashMap hy₀ hy₀' A β) (suspendRep A c) := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
      fun y ↦ ?_))
    obtain ⟨a, z, rfl⟩ := exists_insertPoint_eq hx₀' y
    exact (suspendMap_insertPoint _ a z).trans ((repSmashMap_insertPoint β a _).symm.trans
      (congrArg (repSmashMap (suspBase A hy₀) (suspBase A hy₀') V
        (repSmashMap hy₀ hy₀' A β)).1 ((suspendMap_insertPoint f a _).symm.trans
          (congrArg (suspendMap A f).1 (repSmashMap_insertPoint α a z).symm))))

namespace StableClassesOver

/-- **The suspension homomorphism** `σ_A : ω₀ᴳ(X; Y) → ω₀ᴳ(S^A ∧ X; S^A ∧ Y)` of a real
representation `A` (T. tom Dieck, *Transformation Groups*, p. 143). -/
def suspendHom : StableClassesOver 𝒜 hx₀ hy₀ →+
    StableClassesOver 𝒜 (suspBase A hx₀) (suspBase A hy₀) :=
  (suspendSystemHom hx₀ hy₀ A).lim 𝒜

@[simp]
theorem suspendHom_stableClassOver (hV : V ∈ 𝒜) (c : RepClasses hx₀ hy₀ V) :
    suspendHom A (stableClassOver hV c) =
      (stableClassOver hV (suspendRep A c) :
        StableClassesOver 𝒜 (suspBase A hx₀) (suspBase A hy₀)) :=
  AdditiveSystem.Hom.lim_clsOver (suspendSystemHom hx₀ hy₀ A) hV c

/-- **Naturality of the suspension homomorphisms**:
`σ_A ω(α; β) = ω(S^A ∧ α; S^A ∧ β) σ_A`. -/
theorem suspendHom_mapHom (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (z : StableClassesOver 𝒜 hx₀ hy₀) :
    suspendHom A (mapHom α β z : StableClassesOver 𝒜 hx₀' hy₀') =
      mapHom (repSmashMap hx₀' hx₀ A α) (repSmashMap hy₀ hy₀' A β) (suspendHom A z) := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [mapHom_stableClassOver, suspendHom_stableClassOver, suspendHom_stableClassOver,
    mapHom_stableClassOver, suspendRep_repClassesMap]

theorem inclusion_suspendHom (h : 𝒜 ≤ ℬ) (z : StableClassesOver 𝒜 hx₀ hy₀) :
    inclusion h (suspendHom A z) = suspendHom A (inclusion h z) :=
  inclusion_lim (suspendSystemHom hx₀ hy₀ A) h z

theorem toStableClasses_suspendHom (z : StableClassesOver 𝒜 hx₀ hy₀) :
    toStableClasses 𝒜 _ _ (suspendHom A z) =
      StableClasses.suspend A (toStableClasses 𝒜 hx₀ hy₀ z) := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [suspendHom_stableClassOver, toStableClasses_stableClassOver, toStableClasses_stableClassOver,
    StableClasses.suspend_stableClass]

end StableClassesOver

end Real

namespace StableClassesOver

/-- **Proposition (6.4) for complex representations** of T. tom Dieck, *Transformation Groups*,
p. 143: for a representation `A` of the class the suspension homomorphism is bijective. -/
theorem bijective_suspendHom_of_complex {A : ComplexRep G} (hA : A ∈ 𝒜) :
    Function.Bijective (suspendHom A :
      StableClassesOver 𝒜 hx₀ hy₀ →+ StableClassesOver 𝒜 (suspBase A hx₀) (suspBase A hy₀)) := by
  -- The inverse considers an element of `[S^V ∧ S^A ∧ X, S^V ∧ S^A ∧ Y]⁰_G` as an element of
  -- `[S^{V ⊕ A} ∧ X, S^{V ⊕ A} ∧ Y]⁰_G`.
  let F : ∀ V, V ∈ 𝒜 → RepClasses (suspBase A hx₀) (suspBase A hy₀) V →
      StableClassesOver 𝒜 hx₀ hy₀ := fun V hV c ↦
    stableClassOver (V := V.prod A) (prod_mem hV hA) (assocClasses c)
  let D : StableClassesOver 𝒜 (suspBase A hx₀) (suspBase A hy₀) → StableClassesOver 𝒜 hx₀ hy₀ :=
    liftOver (T := (stableMapSystem (suspBase A hx₀) (suspBase A hy₀)).toStableSystem) F
      fun {U V W} hV hW e c ↦ by
        let e' : (U.prod (V.prod A)).Iso (W.prod A) :=
          ⟨sumIso A e.toEquiv, sumIso_smul e.map_smul⟩
        exact (congrArg _ (assocClasses_stabClasses e.real e.map_smul c)).trans
          (stableClassOver_stab (prod_mem hW hA) e' _)
  have hD : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (c : RepClasses (suspBase A hx₀) (suspBase A hy₀) V),
      D (stableClassOver hV c) = stableClassOver (V := V.prod A) (prod_mem hV hA)
        (assocClasses c) := fun V hV c ↦
    liftOver_clsOver (T := (stableMapSystem (suspBase A hx₀) (suspBase A hy₀)).toStableSystem)
      F _ hV c
  refine Function.bijective_iff_has_inverse.2 ⟨D, fun z ↦ ?_, fun z ↦ ?_⟩
  · induction z using stableClassOver_induction with | _ V hV c
    rw [suspendHom_stableClassOver, hD, assocClasses_suspendRep]
    exact stableClassOver_stab (prod_mem hV hA) (.swap A V) c
  · induction z using stableClassOver_induction with | _ V hV c
    let c' : RepClasses hx₀ hy₀ (V.prod A) := assocClasses c
    refine ((congrArg (suspendHom A) (hD V hV c)).trans
      (suspendHom_stableClassOver A (prod_mem hV hA) c')).trans ?_
    rw [← stableClassOver_stab (prod_mem hV hA) (.swap A V) c]
    refine congrArg _ (assocClasses.injective ?_)
    rw [assocClasses_suspendRep]
    refine Eq.trans ?_ (assocClasses_stabClasses _ _ c).symm
    exact stabClasses_eq_of_complex (swapIso (V × A) A ℂ)
      (sumIso A (swapIso V A ℂ)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (assocClasses c)

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A]

theorem bijective_suspendHom_suspendHom (hA : MemReal 𝒜 A) :
    Function.Bijective fun z : StableClassesOver 𝒜 hx₀ hy₀ ↦ suspendHom A (suspendHom A z) := by
  obtain ⟨B, hB, k, hk⟩ := hA
  let M : StableClassesOver 𝒜 (suspBase A (suspBase A hx₀)) (suspBase A (suspBase A hy₀)) ≃+
      StableClassesOver 𝒜 (suspBase B hx₀) (suspBase B hy₀) :=
    homeoEquiv (sphereSumInv hx₀ k hk) (sphereSumMap hy₀ k hk) (sphereSumMap hx₀ k hk)
      (sphereSumInv hy₀ k hk) (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _)
      (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _)
  have h : (M ∘ fun z : StableClassesOver 𝒜 hx₀ hy₀ ↦ suspendHom A (suspendHom A z)) =
      suspendHom B := by
    funext z
    induction z using stableClassOver_induction with | _ V hV c
    refine (congrArg (fun z ↦ M (suspendHom A z)) (suspendHom_stableClassOver A hV c)).trans ?_
    refine (congrArg M (suspendHom_stableClassOver A hV _)).trans ?_
    exact (mapHom_stableClassOver _ _ hV _).trans ((congrArg _
      (suspendRep_suspendRep k hk c)).trans (suspendHom_stableClassOver B hV c).symm)
  refine (Function.Bijective.of_comp_iff' M.bijective _).1 ?_
  rw [h]
  exact bijective_suspendHom_of_complex hB

theorem injective_suspendHom (hA : MemReal 𝒜 A) : Function.Injective (suspendHom A :
    StableClassesOver 𝒜 hx₀ hy₀ →+ StableClassesOver 𝒜 (suspBase A hx₀) (suspBase A hy₀)) :=
  fun _ _ h ↦ (bijective_suspendHom_suspendHom hA).1 (congrArg (suspendHom A) h)

/-- **Proposition (6.4)** of T. tom Dieck, *Transformation Groups*, p. 143: the suspension
homomorphism `σ_A` is bijective for each real representation `A` for which `A ⊕ A` belongs to the
class `𝒜`. -/
theorem bijective_suspendHom (hA : MemReal 𝒜 A) : Function.Bijective (suspendHom A :
    StableClassesOver 𝒜 hx₀ hy₀ →+ StableClassesOver 𝒜 (suspBase A hx₀) (suspBase A hy₀)) := by
  refine ⟨injective_suspendHom hA, fun z ↦ ?_⟩
  obtain ⟨w, hw⟩ := (bijective_suspendHom_suspendHom hA).2 (suspendHom A z)
  exact ⟨w, injective_suspendHom hA hw⟩

/-- **The suspension isomorphism** `σ_A : ω₀ᴳ(X; Y) ≅ ω₀ᴳ(S^A ∧ X; S^A ∧ Y)` of a real
representation `A` for which `A ⊕ A` belongs to the class `𝒜` (T. tom Dieck, *Transformation
Groups*, Proposition (6.4), p. 143). -/
def suspendEquiv (hA : MemReal 𝒜 A) :
    StableClassesOver 𝒜 hx₀ hy₀ ≃+ StableClassesOver 𝒜 (suspBase A hx₀) (suspBase A hy₀) :=
  AddEquiv.ofBijective (suspendHom A) (bijective_suspendHom hA)

@[simp]
theorem suspendEquiv_apply (hA : MemReal 𝒜 A) (z : StableClassesOver 𝒜 hx₀ hy₀) :
    suspendEquiv hA z = suspendHom A z := rfl

variable (A) in
/-- **The suspension isomorphism for continuous representations**: for each continuous real
representation `A` of a topological group, for example of a compact Lie group, `σ_A` is an
isomorphism of the groups over the continuous representations. -/
def suspendEquivContinuous [TopologicalSpace G] [ContinuousSMul G A] [SMulCommClass G ℝ A] :
    StableClassesOver (continuous G) hx₀ hy₀ ≃+
      StableClassesOver (continuous G) (suspBase A hx₀) (suspBase A hy₀) :=
  suspendEquiv memReal_continuous

end StableClassesOver

end TopComb
