module

public import TopComb.CompactLie.Stabilizer
public import TopComb.EquivariantHomotopy.HomotopyRep.PairJoin
public import TopComb.TransformationGroups.OrthogonalOrbitTypes

/-!
# Orbit types of joins and products

If two G-spaces have finitely many orbit types, `G` a compact Lie group, then so do their join
and their product (tom Dieck, *Transformation Groups*, II(10.28), Exercise 1, p. 176). The
isotropy groups of the join are those of the factors and their intersections, and up to conjugacy
the intersections `H ∩ gKg⁻¹` of conjugates of two closed subgroups are isotropy groups of one
linear action.
-/

@[expose] public section

open Set Topology MulAction

namespace TopComb

variable {G : Type*} [Group G]

namespace PairJoin

variable {X Y : Type*} [MulAction G X] [MulAction G Y]

/-- The orbit types of a join are finite in number if this holds for the factors and for the
intersections of conjugates of their isotropy groups. -/
theorem finite_orbitTypes (hX : (range (orbitTypeOf G : X → OrbitType G)).Finite)
    (hY : (range (orbitTypeOf G : Y → OrbitType G)).Finite)
    (h : ∀ (x : X) (y : Y), (range fun g : G =>
      OrbitType.mk (stabilizer G x ⊓ stabilizer G (g • y))).Finite) :
    (range (orbitTypeOf G : PairJoin X Y → OrbitType G)).Finite := by
  have := hX.to_subtype
  have := hY.to_subtype
  choose x hx using fun τ : range (orbitTypeOf G : X → OrbitType G) => τ.2
  choose y hy using fun τ : range (orbitTypeOf G : Y → OrbitType G) => τ.2
  refine ((hX.union hY).union (finite_iUnion fun a => finite_iUnion fun b =>
    h (x a) (y b))).subset ?_
  rintro _ ⟨p, rfl⟩
  by_cases h₁ : 0 < p.wt <;> by_cases h₂ : p.wt < 1
  · right
    refine mem_iUnion.mpr ⟨⟨_, p.fst h₁, rfl⟩, mem_iUnion.mpr ⟨⟨_, p.snd h₂, rfl⟩, ?_⟩⟩
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.mp (hx ⟨_, p.fst h₁, rfl⟩)
    obtain ⟨b, hb⟩ := orbitType_mk_eq_mk_iff.mp (hy ⟨_, p.snd h₂, rfl⟩)
    refine ⟨a⁻¹ * b, orbitType_mk_eq_mk_iff.mpr ⟨a, ?_⟩⟩
    rw [stabilizer_inner p h₁ h₂, ← ha, ← hb,
      Subgroup.map_inf _ _ _ (MulEquiv.injective (MulAut.conj a)),
      ← stabilizer_smul_eq_stabilizer_map_conj, ← stabilizer_smul_eq_stabilizer_map_conj,
      ← stabilizer_smul_eq_stabilizer_map_conj, smul_smul, mul_inv_cancel_left]
  · left; left
    exact ⟨p.fst h₁, by rw [orbitTypeOf, orbitTypeOf, stabilizer_one p h₁ h₂]⟩
  · left; right
    exact ⟨p.snd h₂, by rw [orbitTypeOf, orbitTypeOf, stabilizer_zero p h₁ h₂]⟩
  · exact (h₁ (lt_of_lt_of_le zero_lt_one (not_lt.mp h₂))).elim

/-- For a finite group every join has finitely many orbit types. -/
theorem finite_orbitTypes_of_finite [Finite G] :
    (range (orbitTypeOf G : PairJoin X Y → OrbitType G)).Finite :=
  toFinite _

end PairJoin

section Lie

variable [TopologicalSpace G] [CompactSpace G]

/-- For closed subgroups `H` and `K` of a compact Lie group there are finitely many conjugacy
classes of subgroups `gHg⁻¹ ∩ kKk⁻¹`. -/
theorem finite_orbitTypes_inf (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H K : Subgroup G} (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) :
    (range fun g : G => OrbitType.mk (H ⊓ K.map (MulAut.conj g).toMonoidHom)).Finite := by
  have := hG.isTopologicalGroup
  have := hG.1
  obtain ⟨m, ρ, v, hρ, hv⟩ := exists_orthogonalHom_stabilizer_eq hG H hH
  obtain ⟨n, τ, w, hτ, hw⟩ := exists_orthogonalHom_stabilizer_eq hG K hK
  let _ := orthogonalMulAction ρ
  let _ := orthogonalMulAction τ
  have := continuousSMul_orthogonalMulAction ρ hρ
  have := continuousSMul_orthogonalMulAction τ hτ
  let F := WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
  have : ContinuousSMul G F := ⟨(WithLp.prod_continuous_toLp 2 _ _).comp
    ((continuous_fst.smul ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_snd).fst).prodMk
      (continuous_fst.smul ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_snd).snd))⟩
  have hl := isLinearIsometricAction_orthogonalMulAction ρ
  have hl' := isLinearIsometricAction_orthogonalMulAction τ
  have hF : IsLinearIsometricAction G F :=
    { smul_real_smul := fun g r z => by
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
        · exact hl.smul_real_smul g r _
        · exact hl'.smul_real_smul g r _
      norm_smul_eq := fun g z => by
        have h : ‖g • z‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
          exact congrArg₂ (· ^ 2 + · ^ 2) (hl.norm_smul_eq g _) (hl'.norm_smul_eq g _)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h }
  have hadd : ∀ (g : G) (a b : F), g • (a + b) = g • a + g • b := fun g a b => by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · exact orthogonalMulAction_smul_add ρ g _ _
    · exact orthogonalMulAction_smul_add τ g _ _
  refine (finite_range_orbitTypeOf_of_isLinearIsometricAction hG hF hadd).subset ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨WithLp.toLp 2 (v, g • w), ?_⟩
  have h₁ : stabilizer G v = H := SetLike.coe_injective hv
  have h₂ : stabilizer G w = K := SetLike.coe_injective hw
  change _ = OrbitType.mk _
  rw [← h₁, ← h₂, ← stabilizer_smul_eq_stabilizer_map_conj, orbitTypeOf]
  congr 1
  ext k
  exact (WithLp.ofLp_injective 2).eq_iff.symm.trans Prod.ext_iff

/-- For a compact Lie group `G`, the join of two G-spaces with closed
isotropy groups and finitely many orbit types has finitely many orbit types. -/
theorem PairJoin.finite_orbitTypes_of_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X Y : Type*} [MulAction G X] [MulAction G Y]
    (hcX : ∀ x : X, IsClosed (stabilizer G x : Set G))
    (hcY : ∀ y : Y, IsClosed (stabilizer G y : Set G))
    (hX : (range (orbitTypeOf G : X → OrbitType G)).Finite)
    (hY : (range (orbitTypeOf G : Y → OrbitType G)).Finite) :
    (range (orbitTypeOf G : PairJoin X Y → OrbitType G)).Finite :=
  finite_orbitTypes hX hY fun x y => by
    simpa only [stabilizer_smul_eq_stabilizer_map_conj] using
      finite_orbitTypes_inf hG (hcX x) (hcY y)

/-- **Exercise II(10.28).1:** for a compact Lie group `G`, the product of two G-spaces with
closed isotropy groups and finitely many orbit types has finitely many orbit types. -/
theorem finite_orbitTypes_prod_of_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X Y : Type*} [MulAction G X] [MulAction G Y]
    (hcX : ∀ x : X, IsClosed (stabilizer G x : Set G))
    (hcY : ∀ y : Y, IsClosed (stabilizer G y : Set G))
    (hX : (range (orbitTypeOf G : X → OrbitType G)).Finite)
    (hY : (range (orbitTypeOf G : Y → OrbitType G)).Finite) :
    (range (orbitTypeOf G : X × Y → OrbitType G)).Finite := by
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  refine (PairJoin.finite_orbitTypes_of_lie hG hcX hcY hX hY).subset ?_
  rintro _ ⟨p, rfl⟩
  refine ⟨PairJoin.mk' p.1 p.2 t, ?_⟩
  rw [orbitTypeOf, orbitTypeOf, PairJoin.stabilizer_inner _ (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)]
  congr 1
  ext g
  exact (Prod.ext_iff (x := g • p) (y := p)).symm

end Lie

end TopComb
