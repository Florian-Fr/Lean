module

public import TopComb.EquivariantHomotopy.StableTheory.Restriction

/-!
# Inflation of stable equivariant maps

Let `φ : K → W` be a homomorphism of groups. Each `W`-space `Q` is a `K`-space under
`k • q = φ(k) • q`; we write `TopComb.Inflated φ Q` for this `K`-space. A pointed `W`-map
`S^V ∧ X → S^V ∧ Y` is also a `K`-map, and this defines a natural homomorphism
`ω₀ᵂ(X; Y) → ω₀ᴷ(X; Y)` (`TopComb.StableClasses.inflHom`).

The case of interest is the projection `NH → WH = NH/H` of the normalizer of a subgroup `H`, see
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 153, where `W`-spaces are considered as
`N`-spaces.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

/-- The `W`-space `Q`, considered as a `K`-space by means of the homomorphism `φ : K → W`. -/
def Inflated {K W : Type*} [Group K] [Group W] (_ : K →* W) (Q : Type*) : Type _ := Q

variable {K W : Type*} [Group K] [Group W] (φ : K →* W)

/-! ### Inflated spaces -/

namespace Inflated

variable (Q : Type*)

instance [TopologicalSpace Q] : TopologicalSpace (Inflated φ Q) :=
  inferInstanceAs (TopologicalSpace Q)

instance [TopologicalSpace Q] [T2Space Q] : T2Space (Inflated φ Q) :=
  inferInstanceAs (T2Space Q)

instance [MulAction W Q] : MulAction K (Inflated φ Q) :=
  (MulAction.compHom Q φ : MulAction K Q)

instance [TopologicalSpace Q] [MulAction W Q] [ContinuousConstSMul W Q] :
    ContinuousConstSMul K (Inflated φ Q) :=
  ⟨fun k ↦ continuous_const_smul (T := Q) (φ k)⟩

instance [NormedAddCommGroup Q] : NormedAddCommGroup (Inflated φ Q) :=
  inferInstanceAs (NormedAddCommGroup Q)

instance [NormedAddCommGroup Q] [NormedSpace ℂ Q] : NormedSpace ℂ (Inflated φ Q) :=
  inferInstanceAs (NormedSpace ℂ Q)

instance [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q] :
    FiniteDimensional ℂ (Inflated φ Q) :=
  inferInstanceAs (FiniteDimensional ℂ Q)

instance [NormedAddCommGroup Q] [DistribMulAction W Q] : DistribMulAction K (Inflated φ Q) where
  toMulAction := inferInstance
  smul_zero k := smul_zero (A := Q) (φ k)
  smul_add k := smul_add (A := Q) (φ k)

instance [NormedAddCommGroup Q] [NormedSpace ℂ Q] [DistribMulAction W Q] [SMulCommClass W ℂ Q] :
    SMulCommClass K ℂ (Inflated φ Q) :=
  ⟨fun k z (q : Q) ↦ smul_comm (φ k) z q⟩

variable {Q}

/-- The point `q` of the `W`-space `Q`, as a point of the `K`-space. -/
def of (q : Q) : Inflated φ Q := q

variable {φ}

theorem smul_of [MulAction W Q] (k : K) (q : Q) : k • of φ q = of φ (φ k • q) := rfl

theorem fix [MulAction W Q] {q₀ : Q} (h : ∀ w : W, w • q₀ = q₀) (k : K) :
    k • of φ q₀ = of φ q₀ := h (φ k)

end Inflated

/-! ### Maps between smash products for different groups -/

section SmashFun

variable {G K S S' X X' : Type*} [Group G] [Group K] [TopologicalSpace S] [MulAction G S]
  [TopologicalSpace S'] [MulAction K S'] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace X'] [MulAction K X'] {s₀ : S} {s₀' : S'} {x₀ : X} {x₀' : X'}
  {hs₀ : ∀ g : G, g • s₀ = s₀} {hs₀' : ∀ g : K, g • s₀' = s₀'}
  (hx₀ : ∀ g : G, g • x₀ = x₀) (hx₀' : ∀ g : K, g • x₀' = x₀')

/-- The continuous map `a ∧ b : S ∧ X → S' ∧ X'` of pointed maps `a` and `b`. The smash products
are formed for spaces with actions of possibly different groups. -/
def smashFun (a : C(S, S')) (b : C(X, X')) (ha : a s₀ = s₀') (hb : b x₀ = x₀') :
    C(Smash hs₀ hx₀, Smash hs₀' hx₀') :=
  AdjunctionSpace.desc ⟨fun p : S × X ↦ Smash.mk (a p.1) (b p.2), Collapse.continuous_mk.comp
      ((a.continuous.comp continuous_fst).prodMk (b.continuous.comp continuous_snd))⟩
    (ContinuousMap.const _ Smash.base) fun p ↦ Collapse.mk_of_mem
      (p.2.imp (fun h ↦ (congrArg a h).trans ha) fun h ↦ (congrArg b h).trans hb)

theorem smashFun_mk (a : C(S, S')) (b : C(X, X')) (ha : a s₀ = s₀') (hb : b x₀ = x₀') (s : S)
    (x : X) : smashFun (hs₀ := hs₀) (hs₀' := hs₀') hx₀ hx₀' a b ha hb (Smash.mk s x) =
      Smash.mk (a s) (b x) := rfl

theorem smashFun_base (a : C(S, S')) (b : C(X, X')) (ha : a s₀ = s₀') (hb : b x₀ = x₀') :
    smashFun (hs₀ := hs₀) (hs₀' := hs₀') hx₀ hx₀' a b ha hb Smash.base = Smash.base := rfl

end SmashFun

/-! ### Inflation of maps and homotopies -/

section Maps

variable {X Y : Type*} [TopologicalSpace X] [MulAction W X] {x₀ : X} [TopologicalSpace Y]
  [MulAction W Y] {y₀ : Y}

/-- A pointed `W`-map, considered as a pointed `K`-map. -/
def PointedEquivariantMap.infl (f : PointedEquivariantMap W X Y x₀ y₀) :
    PointedEquivariantMap K (Inflated φ X) (Inflated φ Y) (Inflated.of φ x₀) (Inflated.of φ y₀) :=
  ⟨⟨f.1.toContinuousMap, fun k (x : X) ↦ f.1.map_smul (φ k) x⟩, f.2⟩

theorem PointedEquivariantMap.infl_apply (f : PointedEquivariantMap W X Y x₀ y₀) (x : X) :
    (f.infl φ).1 (Inflated.of φ x) = Inflated.of φ (f.1 x) := rfl

theorem PointedEquivariantHomotopic.infl {f f' : PointedEquivariantMap W X Y x₀ y₀}
    (h : PointedEquivariantHomotopic f f') :
    PointedEquivariantHomotopic (f.infl φ) (f'.infl φ) := by
  obtain ⟨L, hL⟩ := h
  exact ⟨{
    toFun := L
    continuous_toFun := L.continuous
    map_zero_left := L.apply_zero
    map_one_left := L.apply_one
    prop' := fun t k (x : X) ↦ L.map_smul t (φ k) x }, hL⟩

end Maps

/-! ### Inflation of suspensions -/

section Rep

variable {X Y : Type*} [TopologicalSpace X] [MulAction W X] {x₀ : X}
  (hx₀ : ∀ w : W, w • x₀ = x₀) [TopologicalSpace Y] [MulAction W Y] {y₀ : Y}
  (hy₀ : ∀ w : W, w • y₀ = y₀)
  (V : Type*) [NormedAddCommGroup V] [DistribMulAction W V]

/-- The identification of the inflation of `S^V ∧ X` with `S^V ∧ X`, formed for the inflated
spaces. -/
def toInfl : PointedEquivariantMap K (Inflated φ (RepSuspension W V hx₀))
    (RepSuspension K (Inflated φ V) (Inflated.fix (φ := φ) hx₀)) (Inflated.of φ Smash.base)
    Smash.base :=
  ⟨⟨smashFun (G := W) (K := K) hx₀ (Inflated.fix (φ := φ) hx₀) (ContinuousMap.id (OnePoint V))
      (ContinuousMap.id X) rfl rfl,
    fun h (z : RepSuspension W V hx₀) ↦ by
      induction z using RepSuspension.induction with
      | hbase => rfl
      | hmk v x => rfl⟩, rfl⟩

/-- The inverse identification. -/
def ofInfl : PointedEquivariantMap K (RepSuspension K (Inflated φ V) (Inflated.fix (φ := φ) hx₀))
    (Inflated φ (RepSuspension W V hx₀)) Smash.base (Inflated.of φ Smash.base) :=
  ⟨⟨smashFun (G := K) (K := W) (Inflated.fix (φ := φ) hx₀) hx₀ (ContinuousMap.id (OnePoint V))
      (ContinuousMap.id X) rfl rfl,
    fun h z ↦ by
      induction z using RepSuspension.induction (V := Inflated φ V) with
      | hbase => rfl
      | hmk v x => rfl⟩, rfl⟩

variable {V}

theorem toInfl_mk (v : OnePoint (Inflated φ V)) (x : X) :
    (toInfl φ hx₀ V).1 (Inflated.of φ
      (Smash.mk (hx₀ := onePoint_smul_infty (G := W) (X := V)) v x)) =
        Smash.mk v (Inflated.of φ x) := rfl

theorem toInfl_ofInfl (z) : (toInfl φ hx₀ V).1 ((ofInfl φ hx₀ V).1 z) = z := by
  induction z using Smash.mk_induction with
  | h v x => rfl

theorem ofInfl_toInfl (z : RepSuspension W V hx₀) :
    (ofInfl φ hx₀ V).1 ((toInfl φ hx₀ V).1 (Inflated.of φ z)) = Inflated.of φ z := by
  induction z using Smash.mk_induction with
  | h v x => rfl

variable {hx₀ hy₀}

/-- The `K`-map `S^V ∧ X → S^V ∧ Y` of a `W`-map. -/
def inflMap (f : PointedEquivariantMap W (RepSuspension W V hx₀) (RepSuspension W V hy₀)
    Smash.base Smash.base) :
    PointedEquivariantMap K (RepSuspension K (Inflated φ V) (Inflated.fix (φ := φ) hx₀))
      (RepSuspension K (Inflated φ V) (Inflated.fix (φ := φ) hy₀)) Smash.base Smash.base :=
  (toInfl φ hy₀ V).comp ((f.infl φ).comp (ofInfl φ hx₀ V))

theorem inflMap_toInfl (f : PointedEquivariantMap W (RepSuspension W V hx₀)
    (RepSuspension W V hy₀) Smash.base Smash.base) (z : RepSuspension W V hx₀) :
    (inflMap φ f).1 ((toInfl φ hx₀ V).1 (Inflated.of φ z)) =
      (toInfl φ hy₀ V).1 (Inflated.of φ (f.1 z)) :=
  congrArg (fun z : Inflated φ (RepSuspension W V hx₀) ↦ (toInfl φ hy₀ V).1 ((f.infl φ).1 z))
    (ofInfl_toInfl φ hx₀ z)

theorem inflMap_mk (f : PointedEquivariantMap W (RepSuspension W V hx₀) (RepSuspension W V hy₀)
    Smash.base Smash.base) (v : OnePoint V) (x : X) :
    (inflMap φ f).1 (Smash.mk (Inflated.of φ v : OnePoint (Inflated φ V)) (Inflated.of φ x)) =
      (toInfl φ hy₀ V).1 (Inflated.of φ (f.1 (Smash.mk v x))) := rfl

/-- **Inflation** on homotopy classes, `[S^V ∧ X, S^V ∧ Y]⁰_W → [S^V ∧ X, S^V ∧ Y]⁰_K`. -/
def inflRep : RepClasses hx₀ hy₀ V → RepClasses (Inflated.fix (φ := φ) hx₀)
    (Inflated.fix (φ := φ) hy₀) (Inflated φ V) :=
  Quotient.map (inflMap φ) fun _ _ h ↦ (PointedEquivariantHomotopic.refl _).comp
    ((h.infl φ).comp (PointedEquivariantHomotopic.refl _))

theorem inflRep_mk (f : PointedEquivariantMap W (RepSuspension W V hx₀) (RepSuspension W V hy₀)
    Smash.base Smash.base) : inflRep φ (.mk f) = .mk (inflMap φ f) := rfl

end Rep

section Stab

variable {X Y : Type*} [TopologicalSpace X] [MulAction W X] {x₀ : X}
  {hx₀ : ∀ w : W, w • x₀ = x₀} [TopologicalSpace Y] [MulAction W Y] {y₀ : Y}
  {hy₀ : ∀ w : W, w • y₀ = y₀}
  {U V L : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup L]
  [NormedSpace ℂ L] [DistribMulAction W U] [DistribMulAction W V] [DistribMulAction W L]

/-- A linear isomorphism `U ⊕ V ≅ L`, between the inflated representations. -/
def inflIso (e : (U × V) ≃ₗ[ℂ] L) : (Inflated φ U × Inflated φ V) ≃ₗ[ℂ] Inflated φ L := e

theorem toInfl_translate (e : (U × V) ≃ₗ[ℂ] L) (u : U) (z : RepSuspension W V hx₀) :
    (toInfl φ hx₀ L).1 (Inflated.of φ (translate hx₀ (e.restrictScalars ℝ) u z)) =
      translate (Inflated.fix (φ := φ) hx₀) ((inflIso φ e).restrictScalars ℝ) (u : Inflated φ U)
        ((toInfl φ hx₀ V).1 (Inflated.of φ z)) := by
  induction z using RepSuspension.induction with
  | hbase =>
    rw [translate_base, (toInfl φ hx₀ L).2, (toInfl φ hx₀ V).2]
    exact (translate_base (Inflated.fix (φ := φ) hx₀) _ _).symm
  | hmk v x =>
    rw [translate_mk]
    exact (translate_mk (Inflated.fix (φ := φ) hx₀) ((inflIso φ e).restrictScalars ℝ)
      (u : Inflated φ U) (v : Inflated φ V) (Inflated.of φ x)).symm

/-- Inflation is compatible with the stabilization maps. -/
theorem inflRep_stab {e : (U × V) ≃ₗ[ℂ] L} (he : ∀ (w : W) p, e (w • p) = w • e p)
    (c : RepClasses hx₀ hy₀ V) : inflRep φ (stab e he c) = stab (G := K)
      (hx₀ := Inflated.fix (φ := φ) hx₀) (hy₀ := Inflated.fix (φ := φ) hy₀) (inflIso φ e)
      (fun k p ↦ he (φ k) p) (inflRep φ c) := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (eq_stabMap_of_translate
      (Inflated.fix (φ := φ) hx₀) (Inflated.fix (φ := φ) hy₀) _ _ _ fun u z ↦ ?_)
    obtain ⟨z, rfl⟩ : ∃ z' : RepSuspension W V hx₀, (toInfl φ hx₀ V).1 (Inflated.of φ z') = z :=
      ⟨_, toInfl_ofInfl φ hx₀ z⟩
    refine (congrArg (inflMap φ _).1 (toInfl_translate φ e u z).symm).trans ?_
    refine (inflMap_toInfl φ _ _).trans ?_
    refine (congrArg (fun z ↦ (toInfl φ hy₀ L).1 (Inflated.of φ z))
      (stabMap_translate hx₀ hy₀ (e.restrictScalars ℝ) he f u z)).trans ?_
    refine (toInfl_translate φ e u _).trans ?_
    exact congrArg (translate (Inflated.fix (φ := φ) hy₀) _ _) (inflMap_toInfl φ f z).symm

end Stab

/-! ### Inflation of stable maps -/

namespace StableClasses

variable {X Y : Type*} [TopologicalSpace X] [MulAction W X] {x₀ : X}
  {hx₀ : ∀ w : W, w • x₀ = x₀} [TopologicalSpace Y] [MulAction W Y] {y₀ : Y}
  {hy₀ : ∀ w : W, w • y₀ = y₀}

/-- **The inflation map** `ω₀ᵂ(X; Y) → ω₀ᴷ(X; Y)`. -/
def infl : StableClasses hx₀ hy₀ → StableClasses (Inflated.fix (φ := φ) hx₀)
    (Inflated.fix (φ := φ) hy₀) :=
  StableClasses.lift (fun M c ↦ stableClass (V := Inflated φ M.Space) (inflRep φ c))
    fun _ _ _ _ he c ↦ (congrArg stableClass (inflRep_stab φ he c)).trans (stableClass_stab _ _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction W V] [SMulCommClass W ℂ V]

theorem infl_stableClass (c : RepClasses hx₀ hy₀ V) :
    infl φ (stableClass c : StableClasses hx₀ hy₀) = stableClass (inflRep φ c) := by
  obtain ⟨M, e, he⟩ := exists_complexModule W V
  let ψ : (PUnit.{1} × V) ≃ₗ[ℂ] M.Space := LinearEquiv.uniqueProd.trans e
  have hψ : ∀ (g : W) p, ψ (g • p) = g • ψ p := fun g p ↦ he g p.2
  rw [← stableClass_stab hψ c]
  refine (StableClasses.lift_stableClass _ _ _ _).trans ?_
  exact (congrArg stableClass (inflRep_stab φ hψ c)).trans (stableClass_stab _ _)

/-- The inflation of the pinch of a sphere. -/
def _root_.TopComb.Pinch.infl {S : Type*} [TopologicalSpace S] [MulAction W S] {s₀ : S}
    (P : Pinch W s₀) : Pinch K (Inflated.of φ s₀) where
  left := P.left.infl φ
  right := P.right.infl φ
  disj := P.disj

/-- **Inflation is additive.** -/
theorem infl_add (z w : StableClasses hx₀ hy₀) : infl φ (z + w) = infl φ z + infl φ w := by
  obtain ⟨M, c, d, rfl, rfl⟩ := exists_common₂ z w
  rw [← stableClass_toLine c, ← stableClass_toLine d, ← stableClass_add, infl_stableClass,
    infl_stableClass, infl_stableClass]
  generalize toLine c = c
  generalize toLine d = d
  let ψ : (PUnit.{1} × Inflated φ (TrivialLine W × M.Space)) ≃ₗ[ℂ]
      (TrivialLine K × Inflated φ M.Space) :=
    { (LinearEquiv.uniqueProd : (PUnit.{1} × (TrivialLine W × M.Space)) ≃ₗ[ℂ] _) with }
  have hψ : ∀ (k : K) p, ψ (k • p) = k • ψ p := fun _ _ ↦ rfl
  have hr : ∀ (r : OnePoint (TrivialRep W 1)) (p : TrivialLine W × M.Space),
      (r.elim ∞ fun r ↦ ((((⟨r 0, Complex.im p.1⟩ : ℂ), p.2) : TrivialLine K × Inflated φ M.Space) :
        OnePoint (TrivialLine K × Inflated φ M.Space))) =
      sphereAdd (ψ.restrictScalars ℝ) ((PUnit.unit : OnePoint PUnit.{1}),
        (r.elim ∞ fun r ↦ ((((⟨r 0, Complex.im p.1⟩ : ℂ), p.2) : TrivialLine W × M.Space) :
          OnePoint (TrivialLine W × M.Space)) :
            OnePoint (Inflated φ (TrivialLine W × M.Space)))) := fun r p ↦ by
    cases r <;> rfl
  rw [← stableClass_stab hψ (inflRep φ (c + d)), ← stableClass_stab hψ (inflRep φ c),
    ← stableClass_stab hψ (inflRep φ d), ← stableClass_add]
  refine congrArg stableClass (Eq.trans (congrArg (stab ψ hψ) ?_)
    (stabClasses_pinchAddClasses (ψ.restrictScalars ℝ) hψ ((complexPinch W M.Space).infl φ)
      (complexPinch K (Inflated φ M.Space)) (fun _ p ↦ ?_) (fun _ p ↦ ?_) (inflRep φ c)
      (inflRep φ d)))
  · induction c using Quotient.inductionOn with
    | h f =>
    induction d using Quotient.inductionOn with
    | h g =>
      refine congrArg PointedEquivariantHomotopyClasses.mk
        (Smash.map_ext fun (v : OnePoint (TrivialLine W × M.Space)) (x : X) ↦ ?_)
      refine (inflMap_mk φ _ v x).trans ?_
      rcases (complexPinch W M.Space).disj v with h | h
      · refine (congrArg _ (pinchAdd_of_left (complexPinch W M.Space) _ _ f g h x)).trans ?_
        exact (pinchAdd_of_left ((complexPinch W M.Space).infl φ) OnePoint.isClosed_infty
          Smash.smul_base (inflMap φ f) (inflMap φ g) h x).symm
      · refine (congrArg _ (pinchAdd_of_right (complexPinch W M.Space) _ _ f g h x)).trans ?_
        exact (pinchAdd_of_right ((complexPinch W M.Space).infl φ) OnePoint.isClosed_infty
          Smash.smul_base (inflMap φ f) (inflMap φ g) h x).symm
  · refine (complexPinch_left_coe K (Inflated φ M.Space) p.1 p.2).trans (Eq.trans ?_
      (congrArg (fun v ↦ sphereAdd (ψ.restrictScalars ℝ) ((PUnit.unit : OnePoint PUnit.{1}), v))
        (complexPinch_left_coe W M.Space p.1 p.2)).symm)
    exact hr _ p
  · refine (complexPinch_right_coe K (Inflated φ M.Space) p.1 p.2).trans (Eq.trans ?_
      (congrArg (fun v ↦ sphereAdd (ψ.restrictScalars ℝ) ((PUnit.unit : OnePoint PUnit.{1}), v))
        (complexPinch_right_coe W M.Space p.1 p.2)).symm)
    exact hr _ p

/-- **The inflation homomorphism** `ω₀ᵂ(X; Y) → ω₀ᴷ(X; Y)` of a homomorphism `φ : K → W`. -/
def inflHom : StableClasses hx₀ hy₀ →+ StableClasses (Inflated.fix (φ := φ) hx₀)
    (Inflated.fix (φ := φ) hy₀) :=
  AddMonoidHom.mk' (infl φ) (infl_add φ)

variable {X' Y' : Type*} [TopologicalSpace X'] [MulAction W X'] {x₀' : X'}
  {hx₀' : ∀ w : W, w • x₀' = x₀'} [TopologicalSpace Y'] [MulAction W Y'] {y₀' : Y'}
  {hy₀' : ∀ w : W, w • y₀' = y₀'}

/-- Inflation is natural in both variables. -/
theorem infl_map (α : PointedEquivariantMap W X' X x₀' x₀) (β : PointedEquivariantMap W Y Y' y₀ y₀')
    (z : StableClasses hx₀ hy₀) :
    infl φ (StableClasses.map α β z : StableClasses hx₀' hy₀') =
      StableClasses.map (α.infl φ) (β.infl φ) (infl φ z) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [map_stableClass, infl_stableClass, infl_stableClass]
  refine Eq.trans (congrArg stableClass ?_)
    (map_stableClass_of (V := Inflated φ M.Space) _ _ _).symm
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun v x ↦ ?_)
    have h : ∀ z : RepSuspension W M.Space hy₀, (toInfl φ hy₀' M.Space).1
        (Inflated.of φ ((repSmashMap hy₀ hy₀' M.Space β).1 z)) =
        (repSmashMap (Inflated.fix (φ := φ) hy₀) (Inflated.fix (φ := φ) hy₀') (Inflated φ M.Space)
          (β.infl φ)).1 ((toInfl φ hy₀ M.Space).1 (Inflated.of φ z)) := fun z ↦ by
      induction z using Smash.mk_induction with
      | h v y => rfl
    exact h _

end StableClasses

end TopComb
