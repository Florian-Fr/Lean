module

public import TopComb.EquivariantHomotopy.IndexedSpectra.StableSystem
public import TopComb.EquivariantHomotopy.StableLocalization.RepresentationClasses
public import TopComb.EquivariantHomotopy.StableSplitting.Inflation

/-!
# Classes of representations for stable equivariant homotopy theory

Let `G` be a group. `TopComb.AdmissibleReps G` is the type of the classes `𝒜` of finite dimensional
complex representations of `G` which are closed under isomorphisms, direct sums and
subrepresentations and which contain the trivial line `ℂ`. Stable homotopy groups can be formed over
such a class; see T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 140 and Remark (i) on
p. 143.

* `⊤` is the class of all representations.
* `TopComb.AdmissibleReps.continuous G` is the class of the continuous representations of a
  topological group `G`. For a compact Lie group these are the complex `G`-modules of the book. For
  a discrete group each representation is continuous
  (`TopComb.AdmissibleReps.continuous_eq_top`).
* `TopComb.ComplexRep.res φ V` is the representation of `H` on `V` for a homomorphism `φ : H →* G`,
  and `𝒜.comap φ` is the class of the representations `V` of `G` with `res φ V ∈ 𝒜`. If `φ` is
  continuous, then `res φ V` is continuous for each continuous `V`
  (`TopComb.AdmissibleReps.continuous_le_comap`).
-/

@[expose] public section

noncomputable section

universe v v' v''

namespace TopComb

open ComplexRep

variable {G : Type v} [Group G]

theorem ComplexRep.Iso.isIsomorphic {U V : ComplexRep G} (e : U.Iso V) : U.IsIsomorphic V :=
  ⟨e.toEquiv, e.map_smul⟩

variable (G) in
/-- **A class of complex representations** of `G` which is closed under isomorphisms, direct sums
and subrepresentations and contains the trivial representation `ℂ`. Since it is closed under
isomorphisms, it is given by a set of isomorphism classes. -/
structure AdmissibleReps extends AddSubmonoid (ComplexRepClass G) where
  of_injective' : ∀ {U V : ComplexRep G} (f : U →ₗ[ℂ] V), Function.Injective f →
    (∀ (g : G) u, f (g • u) = g • f u) → ComplexRepClass.mk V ∈ carrier →
      ComplexRepClass.mk U ∈ carrier
  line_mem' : ComplexRepClass.mk (line G) ∈ carrier

namespace AdmissibleReps

instance : Membership (ComplexRep G) (AdmissibleReps G) :=
  ⟨fun 𝒜 V ↦ ComplexRepClass.mk V ∈ 𝒜.toAddSubmonoid⟩

variable {𝒜 ℬ : AdmissibleReps G} {U V W : ComplexRep G}

theorem mem_iff_mk_mem : V ∈ 𝒜 ↔ ComplexRepClass.mk V ∈ 𝒜.toAddSubmonoid := Iff.rfl

@[ext]
theorem ext (h : ∀ V : ComplexRep G, V ∈ 𝒜 ↔ V ∈ ℬ) : 𝒜 = ℬ := by
  have h1 : 𝒜.toAddSubmonoid = ℬ.toAddSubmonoid := AddSubmonoid.ext fun n ↦ by
    induction n using ComplexRepClass.induction with | _ V
    exact h V
  cases 𝒜
  cases ℬ
  congr

/-- A subrepresentation of a representation of the class belongs to the class. -/
theorem of_injective (f : U →ₗ[ℂ] V) (hf : Function.Injective f)
    (hfG : ∀ (g : G) u, f (g • u) = g • f u) (hV : V ∈ 𝒜) : U ∈ 𝒜 :=
  𝒜.of_injective' f hf hfG hV

theorem mem_of_iso (e : U.Iso V) (hU : U ∈ 𝒜) : V ∈ 𝒜 :=
  of_injective e.symm.toEquiv.toLinearMap e.symm.toEquiv.injective e.symm.map_smul hU

theorem prod_mem (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) : U.prod V ∈ 𝒜 :=
  𝒜.toAddSubmonoid.add_mem hU hV

theorem line_mem : line G ∈ 𝒜 := 𝒜.line_mem'

theorem zero_mem : ComplexRep.zero G ∈ 𝒜 := 𝒜.toAddSubmonoid.zero_mem

theorem left_mem (e : (U.prod V).Iso W) (hW : W ∈ 𝒜) : U ∈ 𝒜 :=
  of_injective (e.toEquiv.toLinearMap ∘ₗ LinearMap.inl ℂ U V)
    (e.toEquiv.injective.comp LinearMap.inl_injective) (fun g u ↦
      (congrArg e.toEquiv (Prod.ext rfl (smul_zero g).symm :
        ((g • u, 0) : U × V) = g • ((u, 0) : U × V))).trans (e.map_smul g _)) hW

theorem right_mem (e : (U.prod V).Iso W) (hW : W ∈ 𝒜) : V ∈ 𝒜 :=
  left_mem ((Iso.swap V U).trans e) hW

theorem prod_mem_iff : U.prod V ∈ 𝒜 ↔ U ∈ 𝒜 ∧ V ∈ 𝒜 :=
  ⟨fun h ↦ ⟨left_mem (.refl _) h, right_mem (.refl _) h⟩, fun h ↦ prod_mem h.1 h.2⟩

theorem line_prod_mem (hV : V ∈ 𝒜) : (line G).prod V ∈ 𝒜 := prod_mem line_mem hV

instance : PartialOrder (AdmissibleReps G) where
  le 𝒜 ℬ := ∀ ⦃V : ComplexRep G⦄, V ∈ 𝒜 → V ∈ ℬ
  le_refl _ _ h := h
  le_trans _ _ _ h h' _ hV := h' (h hV)
  le_antisymm _ _ h h' := ext fun _ ↦ ⟨fun hV ↦ h hV, fun hV ↦ h' hV⟩

theorem le_def : 𝒜 ≤ ℬ ↔ ∀ V : ComplexRep G, V ∈ 𝒜 → V ∈ ℬ := Iff.rfl

/-- **The class of all representations.** -/
instance : OrderTop (AdmissibleReps G) where
  top :=
    { toAddSubmonoid := ⊤
      of_injective' := fun _ _ _ _ ↦ trivial
      line_mem' := trivial }
  le_top _ _ _ := trivial

theorem mem_top (V : ComplexRep G) : V ∈ (⊤ : AdmissibleReps G) := trivial

/-! ### Continuous representations -/

section Continuous

variable [TopologicalSpace G]

theorem continuousSMul_of_injective [ContinuousSMul G V] (f : U →ₗ[ℂ] V)
    (hf : Function.Injective f) (hfG : ∀ (g : G) u, f (g • u) = g • f u) : ContinuousSMul G U := by
  have hf' : Topology.IsClosedEmbedding f :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hf)
  refine ⟨hf'.isInducing.continuous_iff.2 ?_⟩
  have h : (f ∘ fun p : G × U ↦ p.1 • p.2) = fun p ↦ p.1 • f p.2 := funext fun p ↦ hfG p.1 p.2
  rw [h]
  exact continuous_fst.smul (hf'.continuous.comp continuous_snd)

variable (G) in
/-- **The class of the continuous representations** of a topological group. -/
def continuous : AdmissibleReps G where
  carrier := {n | ∃ V : ComplexRep G, ComplexRepClass.mk V = n ∧ ContinuousSMul G V}
  zero_mem' := ⟨.zero G, rfl, ⟨continuous_of_const fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  add_mem' := by
    rintro _ _ ⟨U, rfl, hU⟩ ⟨V, rfl, hV⟩
    exact ⟨U.prod V, rfl, inferInstanceAs (ContinuousSMul G (U × V))⟩
  of_injective' := by
    rintro U V f hf hfG ⟨W, hW, hW'⟩
    obtain ⟨e, he⟩ := (ComplexRepClass.mk_eq_mk_iff.1 hW).symm
    exact ⟨U, rfl, continuousSMul_of_injective (e.toLinearMap ∘ₗ f) (e.injective.comp hf)
      fun g u ↦ (congrArg e (hfG g u)).trans (he g _)⟩
  line_mem' := ⟨line G, rfl, ⟨continuous_snd⟩⟩

theorem mem_continuous_iff : V ∈ continuous G ↔ ContinuousSMul G V := by
  refine ⟨?_, fun h ↦ ⟨V, rfl, h⟩⟩
  rintro ⟨W, hW, hW'⟩
  obtain ⟨e, he⟩ := (ComplexRepClass.mk_eq_mk_iff.1 hW).symm
  exact continuousSMul_of_injective e.toLinearMap e.injective he

/-- **Each representation of a discrete group is continuous**, in particular each representation of
a finite discrete group. -/
theorem continuous_eq_top [DiscreteTopology G] : continuous G = ⊤ :=
  ext fun V ↦ ⟨fun _ ↦ trivial, fun _ ↦ mem_continuous_iff.2 ⟨continuous_prod_of_discrete_left.2
    fun g ↦ (LinearMap.continuous_of_finiteDimensional
      (Representation.ofDistribMulAction ℂ G V g) :)⟩⟩

end Continuous

end AdmissibleReps

/-! ### Change of groups -/

section Res

variable {H : Type v'} [Group H] {K : Type v''} [Group K]

/-- **The representation `φ^*V`** of `H` on `V` for a homomorphism `φ : H → G`. -/
def ComplexRep.res (φ : H →* G) (V : ComplexRep G) : ComplexRep H := ⟨Inflated φ V⟩

theorem ComplexRep.res_smul (φ : H →* G) (V : ComplexRep G) (h : H) (v : V) :
    (h • Inflated.of φ v : V.res φ) = Inflated.of φ (φ h • v) := rfl

/-- The isomorphism `φ^*U ≅ φ^*V` of an isomorphism `U ≅ V`. -/
def ComplexRep.Iso.res (φ : H →* G) {U V : ComplexRep G} (e : U.Iso V) : (U.res φ).Iso (V.res φ) :=
  ⟨e.toEquiv, fun h u ↦ e.map_smul (φ h) u⟩

/-- The isomorphism `φ^*U ⊕ φ^*V ≅ φ^*W` of an isomorphism `U ⊕ V ≅ W`. -/
def ComplexRep.Iso.resSum (φ : H →* G) {U V W : ComplexRep G} (e : (U.prod V).Iso W) :
    ((U.res φ).prod (V.res φ)).Iso (W.res φ) :=
  ⟨e.toEquiv, fun h u ↦ e.map_smul (φ h) u⟩

namespace AdmissibleReps

/-- **The inverse image of a class**: the representations `V` of `G` for which `φ^*V` belongs to a
class of representations of `H`. -/
def comap (φ : H →* G) (ℬ : AdmissibleReps H) : AdmissibleReps G where
  carrier := {n | ∃ V : ComplexRep G, ComplexRepClass.mk V = n ∧ V.res φ ∈ ℬ}
  zero_mem' := ⟨.zero G, rfl, zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨U, rfl, hU⟩ ⟨V, rfl, hV⟩
    exact ⟨U.prod V, rfl, mem_of_iso (Iso.resSum φ (.refl _)) (prod_mem hU hV)⟩
  of_injective' := by
    rintro U V f hf hfG ⟨W, hW, hW'⟩
    obtain ⟨e, he⟩ := (ComplexRepClass.mk_eq_mk_iff.1 hW).symm
    exact ⟨U, rfl, of_injective (U := U.res φ) (V := W.res φ) (e.toLinearMap ∘ₗ f)
      (e.injective.comp hf) (fun h u ↦ (congrArg e (hfG (φ h) u)).trans (he (φ h) _)) hW'⟩
  line_mem' := ⟨line G, rfl, line_mem⟩

variable {ℬ : AdmissibleReps H}

theorem mem_comap {φ : H →* G} {V : ComplexRep G} : V ∈ ℬ.comap φ ↔ V.res φ ∈ ℬ := by
  refine ⟨?_, fun h ↦ ⟨V, rfl, h⟩⟩
  rintro ⟨W, hW, hW'⟩
  obtain ⟨e, he⟩ := ComplexRepClass.mk_eq_mk_iff.1 hW
  exact mem_of_iso (Iso.res φ ⟨e, he⟩) hW'

theorem comap_top (φ : H →* G) : (⊤ : AdmissibleReps H).comap φ = ⊤ :=
  ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ mem_comap.2 trivial⟩

/-- **A continuous homomorphism `φ : H → G` maps continuous representations of `G` to continuous
representations of `H`.** -/
theorem continuous_le_comap [TopologicalSpace G] [TopologicalSpace H] (φ : H →* G)
    (hφ : Continuous φ) : continuous G ≤ (continuous H).comap φ := by
  intro V hV
  have := mem_continuous_iff.1 hV
  refine mem_comap.2 (mem_continuous_iff.2 ⟨?_⟩)
  have h : Continuous fun p : H × V ↦ φ p.1 • p.2 :=
    (hφ.comp continuous_fst).smul continuous_snd
  exact h

end AdmissibleReps

end Res

end TopComb
