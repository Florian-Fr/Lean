module

public import TopComb.AdditiveInvariant.GSpaces
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinRepresentation
public import TopComb.EquivariantHomotopy.HomotopyRep.OrientationBehaviour
public import TopComb.EquivariantHomotopy.LinearDimensions

/-!
# The monoid of G-homotopy types under the join

The G-homotopy types of G-spaces form a commutative monoid under the join, with the empty space
as neutral element. The homotopy representations of tom Dieck, *Transformation Groups*, II §10,
in each version of the definition, give submonoids (p. 170).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

universe u

namespace TopComb.HomotopyRep

instance {G X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    ContinuousSMul G (PairJoin X Y) where
  continuous_smul := by
    have hc {P : G × PairJoin X Y → Prop} : Continuous fun p : {p // P p} => p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hg {P : G × PairJoin X Y → Prop} : Continuous fun p : {p // P p} => p.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hw : Continuous fun p : G × PairJoin X Y => p.2.wt := by fun_prop
    exact PairJoin.continuous_of hw (hg.smul (PairJoin.fst_comp hc fun p => p.2))
      (hg.smul (PairJoin.snd_comp hc fun p => p.2))

/-! ### The monoid -/

section Monoid

variable (G : Type u) [Group G] [TopologicalSpace G]

instance gHomotopySetoid : Setoid (GSpaceCat G) where
  r X Y := GHomotopyEquivalent G X Y
  iseqv := ⟨fun X => .refl G X, .symm, .trans⟩

/-- The G-homotopy types of G-spaces. -/
def GHType : Type (u + 1) := Quotient (gHomotopySetoid G)

variable {G}

namespace GHType

/-- The G-homotopy type of a G-space. -/
def mk (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] : GHType G :=
  Quotient.mk (gHomotopySetoid G) ⟨X⟩

theorem mk_eq_mk {X Y : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    mk (G := G) X = mk Y ↔ GHomotopyEquivalent G X Y := Quotient.eq

theorem exists_mk (a : GHType G) : ∃ X : GSpaceCat G, mk (G := G) X = a :=
  Quotient.exists_rep a

instance emptyAction : MulAction G PEmpty.{u + 1} where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : ContinuousSMul G PEmpty.{u + 1} := ⟨continuous_snd⟩

instance : Zero (GHType G) := ⟨mk PEmpty⟩

instance : Add (GHType G) := ⟨Quotient.map₂ (fun X Y => ⟨PairJoin X Y⟩)
  fun _ _ h _ _ h' => PairJoin.gHomotopyEquivalent h h'⟩

theorem mk_add_mk (X Y : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    mk (G := G) X + mk Y = mk (PairJoin X Y) := rfl

theorem mk_of_isEmpty (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [IsEmpty X] : mk (G := G) X = 0 :=
  mk_eq_mk.mpr (.of_homeomorph (Homeomorph.empty) fun _ x => isEmptyElim x)

/-- **The composition law `[X] + [Y] = [X * Y]`** (p. 170). -/
instance : AddCommMonoid (GHType G) where
  add_assoc a b c := by
    obtain ⟨X, rfl⟩ := exists_mk a
    obtain ⟨Y, rfl⟩ := exists_mk b
    obtain ⟨Z, rfl⟩ := exists_mk c
    exact mk_eq_mk.mpr (PairJoin.assoc_gHomotopyEquivalent G X Y Z)
  add_comm a b := by
    obtain ⟨X, rfl⟩ := exists_mk a
    obtain ⟨Y, rfl⟩ := exists_mk b
    exact mk_eq_mk.mpr (PairJoin.comm_gHomotopyEquivalent G X Y)
  add_zero a := by
    obtain ⟨X, rfl⟩ := exists_mk a
    exact mk_eq_mk.mpr (.of_homeomorph (PairJoin.emptyRight _ _) fun _ _ => rfl)
  zero_add a := by
    obtain ⟨X, rfl⟩ := exists_mk a
    exact mk_eq_mk.mpr ((PairJoin.comm_gHomotopyEquivalent G _ X).trans
      (.of_homeomorph (PairJoin.emptyRight _ _) fun _ _ => rfl))
  nsmul := nsmulRec

end GHType

open GHType

/-! ### Types with fixed sets homotopy spheres -/

variable (G) in
/-- The G-homotopy types of spaces for which the fixed sets of all closed subgroups are homotopy
spheres (condition (iii) of II(10.1)). -/
def sphereTypes : AddSubmonoid (GHType G) where
  carrier := {a | ∃ (X : GSpaceCat G) (d : Subgroup G → ℕ), mk (G := G) X = a ∧ HasDimensions X d}
  zero_mem' := ⟨⟨PEmpty⟩, 0, rfl, fun _ _ => ⟨by
    have := HomotopySphere.empty_model
    exact Homeomorph.empty.toHomotopyEquiv⟩⟩
  add_mem' := by
    rintro _ _ ⟨X, d, rfl, hX⟩ ⟨Y, d', rfl, hY⟩
    exact ⟨⟨PairJoin X Y⟩, d + d', rfl, hX.join hY⟩

/-! ### Linear types -/

/-- The unit sphere of a continuous orthogonal representation satisfies condition (iii). -/
theorem exists_hasDimensions_repSphere {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) :
    ∃ d : Subgroup G → ℕ, HasDimensions (RepSphere ρ) d := by
  let _ : MulAction G V :=
    { smul := fun g v => ρ g v
      one_smul := fun v => by change ρ 1 v = v; rw [map_one]; rfl
      mul_smul := fun g g' v => by change ρ (g * g') v = ρ g (ρ g' v); rw [map_mul]; rfl }
  have h : IsLinearIsometricAction G V :=
    ⟨fun g r v => (ρ g).map_smul r v, fun g v => (ρ g).norm_map v⟩
  have ha (g : G) (u v : V) : g • (u + v) = g • u + g • v := (ρ g).map_add u v
  exact ⟨LinearSphere.dim h ha, fun H _ => (LinearSphere.spheres h ha H).1⟩

variable (G) in
/-- The G-homotopy types of unit spheres of continuous orthogonal representations: the category
`𝔏` of II(10.7). -/
def linearTypes : AddSubmonoid (GHType G) where
  carrier := {a | ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (ρ : G →* (V ≃ₗᵢ[ℝ] V))
    (_ : Fact (Continuous fun p : G × V => ρ p.1 p.2)), mk (G := G) (RepSphere ρ) = a}
  zero_mem' := by
    have hc : Fact (Continuous fun p : G × EuclideanSpace ℝ PEmpty.{u + 1} =>
        (1 : G →* (EuclideanSpace ℝ PEmpty.{u + 1} ≃ₗᵢ[ℝ] _)) p.1 p.2) := ⟨by
      have : Subsingleton (EuclideanSpace ℝ PEmpty.{u + 1}) := inferInstance
      exact continuous_const.congr fun _ => Subsingleton.elim (0 : EuclideanSpace ℝ PEmpty) _⟩
    refine ⟨EuclideanSpace ℝ PEmpty.{u + 1}, inferInstance, inferInstance, inferInstance, 1,
      hc, ?_⟩
    have : IsEmpty (RepSphere (1 : G →* (EuclideanSpace ℝ PEmpty.{u + 1} ≃ₗᵢ[ℝ] _))) :=
      ⟨fun x => by
        have := mem_sphere_zero_iff_norm.mp x.2
        rw [Subsingleton.elim x.1 0, norm_zero] at this
        exact zero_ne_one this⟩
    exact mk_of_isEmpty _
  add_mem' := by
    rintro _ _ ⟨V, _, _, _, ρ, hρ, rfl⟩ ⟨W, _, _, _, τ, hτ, rfl⟩
    have hc : Fact (Continuous fun p : G × WithLp 2 (V × W) => RepSphere.sum ρ τ p.1 p.2) := by
      refine ⟨(WithLp.prod_continuous_toLp 2 V W).comp
        ((hρ.out.comp (continuous_fst.prodMk ?_)).prodMk
          (hτ.out.comp (continuous_fst.prodMk ?_)))⟩
      · exact continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 V W).comp continuous_snd)
      · exact continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 V W).comp continuous_snd)
    exact ⟨WithLp 2 (V × W), inferInstance, inferInstance, inferInstance, RepSphere.sum ρ τ, hc,
      (mk_eq_mk.mpr (.of_homeomorph (RepSphere.joinHomeomorph ρ τ)
        (RepSphere.joinHomeomorph_smul ρ τ))).symm⟩

theorem linearTypes_le : linearTypes G ≤ sphereTypes G := by
  rintro _ ⟨V, _, _, _, ρ, hρ, rfl⟩
  obtain ⟨d, hd⟩ := exists_hasDimensions_repSphere ρ
  exact ⟨⟨RepSphere ρ⟩, d, rfl, hd⟩

end Monoid

/-! ### Homotopy representations of a finite group -/

section Finite

variable (G : Type u) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

open GHType

/-- The submonoid of the types of the G-spaces with a property `P` of spaces with a dimension
function, for `P` satisfied by the empty space and closed under joins up to G-homotopy type. -/
def typesOf (P : GSpaceCat G → (Subgroup G → ℕ) → Prop)
    (h₀ : P ⟨PEmpty⟩ 0) (hP : ∀ X Y d d', P X d → P Y d' →
      ∃ Z : GSpaceCat G, GHomotopyEquivalent G Z (PairJoin X Y) ∧ P Z (d + d')) :
    AddSubmonoid (GHType G) where
  carrier := {a | ∃ (X : GSpaceCat G) (d : Subgroup G → ℕ), mk (G := G) X = a ∧ P X d}
  zero_mem' := ⟨⟨PEmpty⟩, 0, rfl, h₀⟩
  add_mem' := by
    rintro _ _ ⟨X, d, rfl, hX⟩ ⟨Y, d', rfl, hY⟩
    obtain ⟨Z, hZ, hP⟩ := hP X Y d d' hX hY
    exact ⟨Z, d + d', mk_eq_mk.mpr hZ, hP⟩

omit [Finite G] [DiscreteTopology G] in
/-- The empty space is a finite homotopy representation. -/
theorem ordinary_empty : Ordinary (G := G) PEmpty.{u + 1} 0 ∧ FiniteComplex G PEmpty.{u + 1} := by
  have he (n : ℕ) : IsGCellAttachment G (univ : Set PEmpty.{u + 1}) univ n :=
    ⟨GCellAttachment.empty (G := G) (univ : Set PEmpty) (fun _ _ _ => trivial) n⟩
  let K : GCWComplex.{u, u} G (univ : Set PEmpty.{u + 1}) :=
    { skeletonLT := fun _ => univ
      skeletonLT_zero := Subsingleton.elim _ _
      isGCellAttachment := he
      isClosed_base := isClosed_empty
      iUnion_skeletonLT := Subsingleton.elim _ _
      isClosed_of_inter := fun S _ _ => by
        rw [Subsingleton.elim S ∅]
        exact isClosed_empty }
  have hs : HasDimensions (G := G) PEmpty.{u + 1} 0 := fun _ _ => ⟨by
    have := HomotopySphere.empty_model
    exact Homeomorph.empty.toHomotopyEquiv⟩
  have hK : IsEmpty (Σ n, K.cell n) := ⟨fun c => ((K.cells c.1).openCell_nonempty c.2).some.elim⟩
  exact ⟨⟨⟨⟨inferInstance, ⟨K, 0, rfl⟩, toFinite _, hs⟩, fun _ _ => (inferInstance : IsEmpty _)⟩,
    fun x => x.elim, fun x => x.elim⟩, K, inferInstance⟩

/-- The types of generalized homotopy representations: `𝔥̃^∞` of II(10.7). -/
def generalizedTypes : AddSubmonoid (GHType G) :=
  typesOf G (fun X d => Generalized X d) (ordinary_empty G).1.toGeneralized
    fun X Y d d' hX hY => by
      obtain ⟨Z, _, _, hZ, h, -⟩ := hX.exists_join hY
      have := h.continuous
      exact ⟨⟨Z⟩, hZ, h⟩

/-- The types of finite generalized homotopy representations: `𝔥̃` of II(10.7). -/
def finiteGeneralizedTypes : AddSubmonoid (GHType G) :=
  typesOf G (fun X d => Generalized X d ∧ FiniteComplex G X)
    ⟨(ordinary_empty G).1.toGeneralized, (ordinary_empty G).2⟩ fun X Y d d' hX hY => by
      obtain ⟨Z, _, _, hZ, h, -, -, hf⟩ := hX.1.exists_join hY.1
      have := h.continuous
      exact ⟨⟨Z⟩, hZ, h, hf hX.2 hY.2⟩

/-- The types of homotopy representations: `𝔥^∞` of II(10.7). -/
def homotopyTypes : AddSubmonoid (GHType G) :=
  typesOf G (fun X d => Ordinary X d) (ordinary_empty G).1 fun X Y d d' hX hY => by
      obtain ⟨Z, _, _, hZ, h, -, ho, -⟩ := hX.toGeneralized.exists_join hY.toGeneralized
      have := h.continuous
      exact ⟨⟨Z⟩, hZ, ho hX hY⟩

/-- The types of finite homotopy representations: `𝔥` of II(10.7). -/
def finiteHomotopyTypes : AddSubmonoid (GHType G) :=
  typesOf G (fun X d => Ordinary X d ∧ FiniteComplex G X) (ordinary_empty G)
    fun X Y d d' hX hY => by
      obtain ⟨Z, _, _, hZ, h, -, ho, hf⟩ := hX.1.toGeneralized.exists_join hY.1.toGeneralized
      have := h.continuous
      exact ⟨⟨Z⟩, hZ, ho hX.1 hY.1, hf hX.2 hY.2⟩

theorem finiteHomotopyTypes_le : finiteHomotopyTypes G ≤ homotopyTypes G :=
  fun _ ⟨X, d, h, hX⟩ => ⟨X, d, h, hX.1⟩

theorem finiteHomotopyTypes_le_finiteGeneralizedTypes :
    finiteHomotopyTypes G ≤ finiteGeneralizedTypes G :=
  fun _ ⟨X, d, h, hX⟩ => ⟨X, d, h, hX.1.toGeneralized, hX.2⟩

theorem finiteGeneralizedTypes_le : finiteGeneralizedTypes G ≤ generalizedTypes G :=
  fun _ ⟨X, d, h, hX⟩ => ⟨X, d, h, hX.1⟩

theorem homotopyTypes_le : homotopyTypes G ≤ generalizedTypes G :=
  fun _ ⟨X, d, h, hX⟩ => ⟨X, d, h, hX.toGeneralized⟩

theorem generalizedTypes_le : generalizedTypes G ≤ sphereTypes G :=
  fun _ ⟨X, d, h, hX⟩ => ⟨X, d, h, hX.spheres⟩

end Finite

end TopComb.HomotopyRep
