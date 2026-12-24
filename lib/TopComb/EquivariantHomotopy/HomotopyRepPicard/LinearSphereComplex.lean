module

public import TopComb.EquivariantHomotopy.HomotopyRep.HomotopyTypes
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.SphereArrangement
public import TopComb.EquivariantHomotopy.SphereIsotropy

/-!
# Unit spheres of representations of finite groups are homotopy representations

The unit sphere of an orthogonal representation of a finite group is a finite `G`-complex, and it
satisfies the six conditions in the definition of a homotopy representation (T. tom Dieck,
*Transformation Groups*, II(10.2), p. 168). Hence the category of unit spheres is contained in the
category of finite homotopy representations (II(10.8), p. 170).

* `TopComb.HomotopyRep.RepSphere.exists_cwComplex`: a finite complex with a cellular action;
* `TopComb.HomotopyRep.ordinary_repSphere`, `TopComb.HomotopyRep.finiteComplex_repSphere`;
* `TopComb.HomotopyRep.linearTypes_le_finiteHomotopyTypes`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module MulAction
open scoped Pointwise InnerProductSpace

universe u

namespace TopComb

/-- A finite system of cells which is cellular for an action gives a complex with a cellular action
and with finitely many cells on the space itself. -/
theorem CellSystem.exists_cwComplex {T : Type u} [TopologicalSpace T] [T2Space T]
    (S : CellSystem T) [Finite S.Cell] {G : Type u} [Group G] [MulAction G T]
    (hS : S.IsCellular G) :
    ∃ _ : CWComplex (univ : Set T), IsCellularAction G (univ : Set T) ∧
      Finite (Σ n, RelCWComplex.cell (univ : Set T) n) := by
  have key (t t' : TopologicalSpace T) (htt : t = t') (h2 : @T2Space T t) (h2' : @T2Space T t')
      (h : ∃ _ : @CWComplex T t univ, @IsCellularAction G T _ t _ univ _ ∧
        Finite (Σ n, @RelCWComplex.cell T t univ ∅ _ n)) :
      ∃ _ : @CWComplex T t' univ, @IsCellularAction G T _ t' _ univ _ ∧
        Finite (Σ n, @RelCWComplex.cell T t' univ ∅ _ n) := by
    subst htt
    exact h
  refine key S.instTopologicalSpaceWeak _ ?_ (inferInstanceAs (T2Space S.Weak)) inferInstance
    ⟨S.cwComplex, hS.isCellularAction, ?_⟩
  · have h1 : @Continuous T S.Weak _ _ fun t => t := S.continuous_of_finite continuous_id
      fun t => ⟨univ, Filter.univ_mem, univ, finite_univ, fun y _ => by
        obtain ⟨c, x, hx⟩ := S.cover y
        exact ⟨c, trivial, x, hx⟩⟩
    exact le_antisymm (continuous_id_iff_le.mp S.forget.continuous) (continuous_id_iff_le.mp h1)
  · let _ := S.cwComplex
    exact Finite.of_injective (β := S.Cell) (fun c => c.2.1) (by
      rintro ⟨k, a, rfl⟩ ⟨l, b, rfl⟩ hab
      obtain rfl : a = b := hab
      rfl)

namespace RepSphere

variable {G V : Type u} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* (V ≃ₗᵢ[ℝ] V))

instance : ContinuousConstSMul G (RepSphere ρ) :=
  ⟨fun g => ((ρ g).continuous.comp continuous_subtype_val).subtype_mk _⟩

instance : T2Space (RepSphere ρ) := inferInstanceAs (T2Space (sphere (0 : V) 1))

instance [FiniteDimensional ℝ V] : CompactSpace (RepSphere ρ) :=
  inferInstanceAs (CompactSpace (sphere (0 : V) 1))

/-- The vectors fixed by a subgroup. -/
def fixedSpace (H : Subgroup G) : Submodule ℝ V where
  carrier := {v | ∀ g ∈ H, ρ g v = v}
  add_mem' h h' g hg := by rw [map_add, h g hg, h' g hg]
  zero_mem' g _ := map_zero _
  smul_mem' c v h g hg := by rw [map_smul, h g hg]

/-- The dimension function of an orthogonal representation. -/
def dim (H : Subgroup G) : ℕ := finrank ℝ (fixedSpace ρ H)

theorem mem_fixedPoints_iff {H : Subgroup G} {x : RepSphere ρ} :
    x ∈ fixedPoints H (RepSphere ρ) ↔ x.1 ∈ fixedSpace ρ H :=
  ⟨fun h g hg => congrArg Subtype.val (h ⟨g, hg⟩), fun h g => Subtype.ext (h g.1 g.2)⟩

variable [FiniteDimensional ℝ V] [Finite G]

/-- **The cells of the unit sphere of a representation of a finite group.** -/
theorem exists_cwComplex :
    ∃ _ : CWComplex (univ : Set (RepSphere ρ)), IsCellularAction G (univ : Set (RepSphere ρ)) ∧
      Finite (Σ n, RelCWComplex.cell (univ : Set (RepSphere ρ)) n) := by
  let b := stdOrthonormalBasis ℝ V
  let Ψ := G × Option (Fin (finrank ℝ V))
  let _ : MulAction G Ψ :=
    { smul := fun g q => (g * q.1, q.2)
      one_smul := fun q => Prod.ext (one_mul q.1) rfl
      mul_smul := fun g g' q => Prod.ext (mul_assoc g g' q.1) rfl }
  let φ : Ψ → V →ₗ[ℝ] ℝ
    | (_, none) => 0
    | (g, some i) => (innerSL ℝ (ρ g (b i))).toLinearMap
  have hφ : SphereArrangement.Separating φ := fun v hv => by
    refine b.repr.injective (PiLp.ext fun i => ?_)
    have h := hv (1, some i) (1, none)
    change ⟪ρ 1 (b i), v⟫_ℝ = 0 at h
    rw [map_one] at h
    rw [map_zero, b.repr_apply_apply]
    exact h
  have hG (g : G) (a) (v : V) : φ (g • a) (ρ g v) = φ a v := by
    rcases a with ⟨g', - | i⟩
    · rfl
    · change ⟪ρ (g * g') (b i), ρ g v⟫_ℝ = ⟪ρ g' (b i), v⟫_ℝ
      rw [map_mul]
      exact (ρ g).inner_map_map _ _
  have h := SphereArrangement.isCellular ρ hφ hG
  have : Finite (SphereArrangement.cellSystem hφ).Cell :=
    inferInstanceAs (Finite (SphereArrangement.Cell φ))
  let S : CellSystem (RepSphere ρ) := SphereArrangement.cellSystem hφ
  have : Finite S.Cell := this
  exact S.exists_cwComplex h

end RepSphere

namespace HomotopyRep

variable {G V : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (ρ : G →* (V ≃ₗᵢ[ℝ] V))

omit [Finite G] in
/-- An orthogonal representation of a discrete group is continuous. -/
instance fact_continuous_of_discrete :
    Fact (Continuous fun p : G × V => ρ p.1 p.2) :=
  ⟨continuous_prod_of_discrete_left.mpr fun g => (ρ g).continuous⟩

/-- The unit sphere of a representation of a finite group is a finite complex. -/
theorem finiteComplex_repSphere : FiniteComplex G (RepSphere ρ) := by
  obtain ⟨_, h, _⟩ := RepSphere.exists_cwComplex ρ
  exact finiteComplex_of_isCellularAction h

/-- **Example II(10.2) for finite groups.** The unit sphere of an orthogonal representation is a
homotopy representation. -/
theorem ordinary_repSphere : Ordinary (RepSphere ρ) (RepSphere.dim ρ) := by
  let _ : MulAction G V :=
    { smul := fun g v => ρ g v
      one_smul := fun v => by change ρ 1 v = v; rw [map_one]; rfl
      mul_smul := fun g g' v => by change ρ (g * g') v = ρ g (ρ g' v); rw [map_mul]; rfl }
  have h : IsLinearIsometricAction G V :=
    ⟨fun g r v => (ρ g).map_smul r v, fun g v => (ρ g).norm_map v⟩
  have ha (g : G) (u v : V) : g • (u + v) = g • u + g • v := (ρ g).map_add u v
  have hd : RepSphere.dim ρ = LinearSphere.dim h ha := by
    funext H
    change finrank ℝ (RepSphere.fixedSpace ρ H) = finrank ℝ (fixedSubspace h ha H)
    refine congrArg (fun S : Submodule ℝ V => finrank ℝ S) (Submodule.ext fun v => ?_)
    exact Iff.rfl
  rw [hd]
  obtain ⟨_, hC, _⟩ := RepSphere.exists_cwComplex ρ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ c : Σ n, RelCWComplex.cell (univ : Set (RepSphere ρ)) n, c.1 < n := by
    obtain ⟨n, hn⟩ := (finite_range fun c :
      Σ n, RelCWComplex.cell (univ : Set (RepSphere ρ)) n => c.1).bddAbove
    exact ⟨n + 1, fun c => Nat.lt_succ_of_le (hn ⟨c, rfl⟩)⟩
  refine ⟨⟨⟨inferInstance, ⟨hC.toGCWComplex, n, eq_univ_of_forall fun x => ?_⟩, toFinite _,
    fun H _ => (LinearSphere.spheres h ha H).1⟩, fun H _ => (LinearSphere.spheres h ha H).2⟩,
    fun x K _ hK => LinearSphere.strict h ha x hK,
    fun x y => LinearSphere.intersection h ha (toFinite _) x y⟩
  have hx : x ∈ (univ : Set (RepSphere ρ)) := trivial
  rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set (RepSphere ρ)))] at hx
  obtain ⟨k, j, hxj⟩ := mem_iUnion₂.mp hx
  exact RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.succ_le_succ (hn ⟨k, j⟩).le)
    (RelCWComplex.openCell_subset_skeletonLT k j hxj)

variable (G) in
/-- **The arrow from unit spheres in II(10.8) for finite groups**: unit spheres of representations
are finite homotopy representations. -/
theorem linearTypes_le_finiteHomotopyTypes : linearTypes G ≤ finiteHomotopyTypes G := by
  rintro _ ⟨V, _, _, _, ρ, _, rfl⟩
  exact ⟨⟨RepSphere ρ⟩, RepSphere.dim ρ, rfl, ordinary_repSphere ρ, finiteComplex_repSphere ρ⟩

end HomotopyRep

end TopComb
