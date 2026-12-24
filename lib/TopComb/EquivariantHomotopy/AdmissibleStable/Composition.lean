module

public import TopComb.EquivariantHomotopy.AdmissibleStable.BilinearLimits
public import TopComb.EquivariantHomotopy.AdmissibleStable.SuspensionMaps
public import TopComb.Mackey.StableOrbits.StableComposition

/-!
# Composition of stable equivariant maps over a class of representations

Let `𝒜` be a class of complex representations of a group `G`. The composition of maps
`S^V ∧ X → S^V ∧ Y → S^V ∧ Z` induces a biadditive composition

`ω₀ᴳ(Y; Z) × ω₀ᴳ(X; Y) → ω₀ᴳ(X; Z)`

of the stable groups over `𝒜` (`TopComb.StableClassesOver.compHom`, written `z ⊚ₛ w`). It is
associative and has the units `TopComb.StableClassesOver.one`. The homomorphism of a pair of pointed
`G`-maps is the composition with their stable classes
(`TopComb.StableClassesOver.mapHom_eq_comp`), and the suspension homomorphisms, the
homomorphisms for `𝒜 ≤ ℬ` are compatible with the composition. Over all representations it is the
composition `TopComb.StableClasses.compose` (`TopComb.StableClassesOver.toStableClasses_comp`),
whose constructions for a fixed representation are used here.

For `X = Y = Z` the group `ω₀ᴳ(X; X)` is a ring (`TopComb.StableClassesOver.instRing`).
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

universe v

namespace TopComb

open ComplexRep AdmissibleReps StableSystem AdditiveSystem

variable {G : Type v} [Group G]

/-! ### Composition on representatives -/

section Rep

variable {X Y Z T : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
  [TopologicalSpace T] [MulAction G T] {t₀ : T}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hy₀ : ∀ g : G, g • y₀ = y₀} {hz₀ : ∀ g : G, g • z₀ = z₀}
  {ht₀ : ∀ g : G, g • t₀ = t₀}

theorem composeRep_assoc {V : Type*} [NormedAddCommGroup V] [DistribMulAction G V]
    (e : RepClasses hz₀ ht₀ V) (d : RepClasses hy₀ hz₀ V) (c : RepClasses hx₀ hy₀ V) :
    composeRep (composeRep e d) c = composeRep e (composeRep d c) := by
  induction c using Quotient.inductionOn
  induction d using Quotient.inductionOn
  induction e using Quotient.inductionOn
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V]

/-- Composition is additive in the first map. -/
theorem composeRep_add (d : RepClasses hy₀ hz₀ (TrivialLine G × V))
    (c c' : RepClasses hx₀ hy₀ (TrivialLine G × V)) :
    composeRep d (c + c') = composeRep d c + composeRep d c' := by
  induction d using Quotient.inductionOn with
  | h k =>
  induction c using Quotient.inductionOn with
  | h f =>
  induction c' using Quotient.inductionOn with
  | h f' =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun s x ↦ ?_)
    rcases (complexPinch G V).disj s with h | h
    · exact (congrArg k.1 (pinchAdd_of_left _ _ _ f f' h x)).trans
        (pinchAdd_of_left (complexPinch G V) OnePoint.isClosed_infty Smash.smul_base (k.comp f)
          (k.comp f') h x).symm
    · exact (congrArg k.1 (pinchAdd_of_right _ _ _ f f' h x)).trans
        (pinchAdd_of_right (complexPinch G V) OnePoint.isClosed_infty Smash.smul_base (k.comp f)
          (k.comp f') h x).symm

/-- Composition is additive in the second map if the first map is a suspension in the direction
of `ℂ`. -/
theorem add_composeRep_toLine (d d' : RepClasses hy₀ hz₀ (TrivialLine G × V))
    (c : RepClasses hx₀ hy₀ V) :
    composeRep (d + d') (toLine c) = composeRep d (toLine c) + composeRep d' (toLine c) := by
  induction d using Quotient.inductionOn with
  | h F =>
  induction d' using Quotient.inductionOn with
  | h F' =>
  induction c using Quotient.inductionOn with
  | h K => exact congrArg PointedEquivariantHomotopyClasses.mk (pinchAdd_comp_stabMap F F' K)

end Rep

/-! ### Composition of stable maps -/

variable {X Y Z T X' Y' Z' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
  [TopologicalSpace T] [MulAction G T] {t₀ : T}
  [TopologicalSpace X'] [MulAction G X'] {x₀' : X'} [TopologicalSpace Y'] [MulAction G Y']
  {y₀' : Y'}
  {𝒜 ℬ : AdmissibleReps G} {V : ComplexRep G}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hy₀ : ∀ g : G, g • y₀ = y₀} {hz₀ : ∀ g : G, g • z₀ = z₀}
  {ht₀ : ∀ g : G, g • t₀ = t₀} {hx₀' : ∀ g : G, g • x₀' = x₀'} {hy₀' : ∀ g : G, g • y₀' = y₀'}

variable (hx₀ hy₀ hz₀) in
/-- The pairing of systems given by the composition of maps. -/
def compPairing : Pairing (stableMapSystem hy₀ hz₀) (stableMapSystem hx₀ hy₀)
    (stableMapSystem hx₀ hz₀) where
  app _ d c := composeRep d c
  app_map e d c := (stab_composeRep e.toEquiv e.map_smul d c).symm
  app_add_left _ d d' c := add_composeRep_toLine d d' c
  app_add_right _ d c c' := composeRep_add (toLine d) c c'

namespace StableClassesOver

/-- **The composition of stable maps** `ω₀ᴳ(Y; Z) × ω₀ᴳ(X; Y) → ω₀ᴳ(X; Z)`, a biadditive map. -/
def compHom : StableClassesOver 𝒜 hy₀ hz₀ →+ StableClassesOver 𝒜 hx₀ hy₀ →+
    StableClassesOver 𝒜 hx₀ hz₀ := (compPairing hx₀ hy₀ hz₀).lim 𝒜

/-- The composition of stable maps. -/
scoped notation3:80 z:81 " ⊚ₛ " w:80 => StableClassesOver.compHom z w

/-- For maps `S^V ∧ X → S^V ∧ Y → S^V ∧ Z` the composite of the stable classes is represented by the
composite of the maps. -/
theorem comp_stableClassOver (hV : V ∈ 𝒜) (d : RepClasses hy₀ hz₀ V) (c : RepClasses hx₀ hy₀ V) :
    (stableClassOver hV d ⊚ₛ stableClassOver hV c : StableClassesOver 𝒜 hx₀ hz₀) =
      stableClassOver hV (composeRep d c) := (compPairing hx₀ hy₀ hz₀).lim_clsOver hV d c

theorem exists_common_rep (z : StableClassesOver 𝒜 hy₀ hz₀) (w : StableClassesOver 𝒜 hx₀ hy₀) :
    ∃ (V : ComplexRep G) (hV : V ∈ 𝒜) (d : RepClasses hy₀ hz₀ V) (c : RepClasses hx₀ hy₀ V),
      stableClassOver hV d = z ∧ stableClassOver hV c = w :=
  Pairing.exists_common_pair (T := stableMapSystem hy₀ hz₀) (T' := stableMapSystem hx₀ hy₀) z w

theorem exists_common_rep₃ (y : StableClassesOver 𝒜 hz₀ ht₀) (z : StableClassesOver 𝒜 hy₀ hz₀)
    (w : StableClassesOver 𝒜 hx₀ hy₀) :
    ∃ (V : ComplexRep G) (hV : V ∈ 𝒜) (e : RepClasses hz₀ ht₀ V) (d : RepClasses hy₀ hz₀ V)
      (c : RepClasses hx₀ hy₀ V),
      stableClassOver hV e = y ∧ stableClassOver hV d = z ∧ stableClassOver hV c = w := by
  obtain ⟨V, hV, d, c, rfl, rfl⟩ := exists_common_rep z w
  induction y using stableClassOver_induction with | _ V' hV' e
  have hW : V'.prod V ∈ 𝒜 := prod_mem hV' hV
  let i : (V'.prod V).Iso (V'.prod V) := .refl _
  let j : (V.prod V').Iso (V'.prod V) := .swap _ _
  exact ⟨V'.prod V, hW, stab j.toEquiv j.map_smul e, stab i.toEquiv i.map_smul d,
    stab i.toEquiv i.map_smul c, stableClassOver_stab hW j e, stableClassOver_stab hW i d,
    stableClassOver_stab hW i c⟩

/-- **The composition of stable maps is associative.** -/
theorem comp_assoc (y : StableClassesOver 𝒜 hz₀ ht₀) (z : StableClassesOver 𝒜 hy₀ hz₀)
    (w : StableClassesOver 𝒜 hx₀ hy₀) : (y ⊚ₛ z) ⊚ₛ w = y ⊚ₛ z ⊚ₛ w := by
  obtain ⟨V, hV, e, d, c, rfl, rfl, rfl⟩ := exists_common_rep₃ y z w
  rw [comp_stableClassOver, comp_stableClassOver, comp_stableClassOver, comp_stableClassOver,
    composeRep_assoc]

variable (𝒜 hx₀ hy₀) in
/-- **The stable class of a pointed `G`-map** `f : X → Y`. -/
def ofMap (f : PointedEquivariantMap G X Y x₀ y₀) : StableClassesOver 𝒜 hx₀ hy₀ :=
  stableClassOver line_mem (.mk (repSmashMap hx₀ hy₀ (line G) f))

theorem stab_iso_mk_repSmashMap {U V W : ComplexRep G} (e : (U.prod V).Iso W)
    (f : PointedEquivariantMap G X Y x₀ y₀) :
    stab e.toEquiv e.map_smul (.mk (repSmashMap hx₀ hy₀ V f) : RepClasses hx₀ hy₀ V) =
      .mk (repSmashMap hx₀ hy₀ W f) :=
  StableClasses.stab_mk_repSmashMap hx₀ hy₀ e.toEquiv e.map_smul f

/-- The stable class of `f` is represented by `id ∧ f : S^V ∧ X → S^V ∧ Y` for each `V ∈ 𝒜`. -/
theorem stableClassOver_mk_repSmashMap (hV : V ∈ 𝒜) (f : PointedEquivariantMap G X Y x₀ y₀) :
    stableClassOver hV (.mk (repSmashMap hx₀ hy₀ V f)) = ofMap 𝒜 hx₀ hy₀ f := by
  have hW : (line G).prod V ∈ 𝒜 := line_prod_mem hV
  rw [← stableClassOver_stab hW (.refl _), stab_iso_mk_repSmashMap, ofMap,
    ← stableClassOver_stab hW (.swap _ _), stab_iso_mk_repSmashMap]

theorem toStableClasses_ofMap (f : PointedEquivariantMap G X Y x₀ y₀) :
    toStableClasses 𝒜 hx₀ hy₀ (ofMap 𝒜 hx₀ hy₀ f) = StableClasses.classOfMap hx₀ hy₀ f :=
  toStableClasses_stableClassOver _ _

theorem ofMap_congr {f f' : PointedEquivariantMap G X Y x₀ y₀}
    (h : PointedEquivariantHomotopic f f') : ofMap 𝒜 hx₀ hy₀ f = ofMap 𝒜 hx₀ hy₀ f' :=
  congrArg (stableClassOver line_mem) (Quotient.sound (repSmashMap_homotopic h))

theorem ofMap_comp (g : PointedEquivariantMap G Y Z y₀ z₀)
    (f : PointedEquivariantMap G X Y x₀ y₀) :
    ofMap 𝒜 hx₀ hz₀ (g.comp f) = ofMap 𝒜 hy₀ hz₀ g ⊚ₛ ofMap 𝒜 hx₀ hy₀ f := by
  refine Eq.trans ?_ (comp_stableClassOver line_mem _ _).symm
  rw [ofMap, repSmashMap_comp (hx₀' := hy₀)]
  rfl

variable (𝒜 hx₀) in
/-- **The stable class of the identity.** -/
def one : StableClassesOver 𝒜 hx₀ hx₀ := ofMap 𝒜 hx₀ hx₀ (.id G x₀)

theorem one_comp (z : StableClassesOver 𝒜 hx₀ hy₀) : one 𝒜 hy₀ ⊚ₛ z = z := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [one, ← stableClassOver_mk_repSmashMap hV, comp_stableClassOver, repSmashMap_id]
  refine congrArg _ ?_
  induction c using Quotient.inductionOn
  rfl

theorem comp_one (z : StableClassesOver 𝒜 hx₀ hy₀) : z ⊚ₛ one 𝒜 hx₀ = z := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [one, ← stableClassOver_mk_repSmashMap hV, comp_stableClassOver, repSmashMap_id]
  refine congrArg _ ?_
  induction c using Quotient.inductionOn
  rfl

/-- **The homomorphism of two pointed `G`-maps** `α : X' → X` and `β : Y → Y'` is the composition
with their stable classes. -/
theorem mapHom_eq_comp (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (z : StableClassesOver 𝒜 hx₀ hy₀) :
    (mapHom α β z : StableClassesOver 𝒜 hx₀' hy₀') =
      ofMap 𝒜 hy₀ hy₀' β ⊚ₛ z ⊚ₛ ofMap 𝒜 hx₀' hx₀ α := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [← stableClassOver_mk_repSmashMap hV, ← stableClassOver_mk_repSmashMap hV,
    comp_stableClassOver, comp_stableClassOver, mapHom_stableClassOver]
  refine congrArg _ ?_
  induction c using Quotient.inductionOn
  rfl

theorem inclusion_comp (h : 𝒜 ≤ ℬ) (z : StableClassesOver 𝒜 hy₀ hz₀)
    (w : StableClassesOver 𝒜 hx₀ hy₀) :
    inclusion h (z ⊚ₛ w) = inclusion h z ⊚ₛ inclusion h w := by
  obtain ⟨V, hV, d, c, rfl, rfl⟩ := exists_common_rep z w
  rw [comp_stableClassOver, inclusion_stableClassOver, inclusion_stableClassOver,
    inclusion_stableClassOver, comp_stableClassOver]

theorem inclusion_ofMap (h : 𝒜 ≤ ℬ) (f : PointedEquivariantMap G X Y x₀ y₀) :
    inclusion h (ofMap 𝒜 hx₀ hy₀ f) = ofMap ℬ hx₀ hy₀ f := inclusion_stableClassOver h _ _

/-- **The comparison with the composition over all representations**
(`TopComb.StableClasses.compose`). -/
theorem toStableClasses_comp (z : StableClassesOver 𝒜 hy₀ hz₀) (w : StableClassesOver 𝒜 hx₀ hy₀) :
    toStableClasses 𝒜 hx₀ hz₀ (z ⊚ₛ w) =
      (toStableClasses 𝒜 hy₀ hz₀ z).compose (toStableClasses 𝒜 hx₀ hy₀ w) := by
  obtain ⟨V, hV, d, c, rfl, rfl⟩ := exists_common_rep z w
  rw [comp_stableClassOver, toStableClasses_stableClassOver, toStableClasses_stableClassOver,
    toStableClasses_stableClassOver, StableClasses.compose_stableClass]

section Suspension

variable (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A]

/-- **The suspension homomorphisms are compatible with the composition.** -/
theorem suspendHom_comp (z : StableClassesOver 𝒜 hy₀ hz₀) (w : StableClassesOver 𝒜 hx₀ hy₀) :
    suspendHom A (z ⊚ₛ w) = suspendHom A z ⊚ₛ suspendHom A w := by
  obtain ⟨V, hV, d, c, rfl, rfl⟩ := exists_common_rep z w
  rw [comp_stableClassOver, suspendHom_stableClassOver, suspendHom_stableClassOver,
    suspendHom_stableClassOver, comp_stableClassOver]
  refine congrArg _ ?_
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
      fun y ↦ ?_))
    obtain ⟨a, z, rfl⟩ := exists_insertPoint_eq hx₀ y
    exact (suspendMap_insertPoint (g.comp f) a z).trans ((suspendMap_insertPoint g a _).symm.trans
      (congrArg (suspendMap A g).1 (suspendMap_insertPoint f a z).symm))

/-- The suspension of the stable class of `f` is the stable class of `id ∧ f`. -/
theorem suspendHom_ofMap (f : PointedEquivariantMap G X Y x₀ y₀) :
    suspendHom A (ofMap 𝒜 hx₀ hy₀ f) = ofMap 𝒜 _ _ (repSmashMap hx₀ hy₀ A f) := by
  refine (suspendHom_stableClassOver A _ _).trans (congrArg _ ?_)
  refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
    fun y ↦ ?_))
  obtain ⟨a, z, rfl⟩ := exists_insertPoint_eq hx₀ y
  exact (suspendMap_insertPoint _ a z).trans (repSmashMap_insertPoint f a z).symm

end Suspension

/-! ### The ring of stable self-maps -/

instance : Mul (StableClassesOver 𝒜 hx₀ hx₀) := ⟨fun z w ↦ z ⊚ₛ w⟩

instance : One (StableClassesOver 𝒜 hx₀ hx₀) := ⟨one 𝒜 hx₀⟩

theorem mul_def (z w : StableClassesOver 𝒜 hx₀ hx₀) : z * w = z ⊚ₛ w := rfl

theorem one_def : (1 : StableClassesOver 𝒜 hx₀ hx₀) = ofMap 𝒜 hx₀ hx₀ (.id G x₀) := rfl

/-- **The ring `ω₀ᴳ(X; X)`** of stable self-maps with the composition as product. -/
instance instRing : Ring (StableClassesOver 𝒜 hx₀ hx₀) where
  __ := (inferInstance : AddCommGroup (StableClassesOver 𝒜 hx₀ hx₀))
  mul_assoc := comp_assoc
  one_mul := one_comp
  mul_one := comp_one
  left_distrib z := map_add (compHom z)
  right_distrib z w y := DFunLike.congr_fun (map_add compHom z w) y
  zero_mul z := DFunLike.congr_fun (map_zero compHom) z
  mul_zero z := map_zero (compHom z)

end StableClassesOver

end TopComb
