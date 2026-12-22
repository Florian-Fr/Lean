module

public import KushkuleyBalanov.Chapter3.Comparison
import TopComb.TransformationGroups.FiniteManifold
import TopComb.TransformationGroups.TrivialFixed

/-!
# Chapter 3. Orbit types with equal fixed-space dimensions

The orbit types in `O_*(M,Y,B)` of Kushkuley and Balanov (p. 45) are the
stabilizer types of M above the type of B for which the fixed spaces have
equal dimensions. Translation identifies the fixed spaces of conjugate
representatives. For finite groups this gives a canonical finite index set
for the comparison modulus of Corollary 3.12 and for its bottom-row
congruence written as a weighted sum, a case of Theorem 3.1.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb

namespace KushkuleyBalanov

variable {G : Type*} [Group G]

/-- Fixed-space dimension depends only on the conjugacy class of a subgroup. -/
theorem coveringDim_fixed_of_orbitType_eq (X : Type*) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {H K : Subgroup G} (h : OrbitType.mk H = OrbitType.mk K) :
    coveringDim (fixedSubMulAction H X) = coveringDim (fixedSubMulAction K X) := by
  obtain ⟨g, rfl⟩ := orbitType_mk_eq_mk_iff.mp h
  apply Homeomorph.coveringDim_congr
  refine (Homeomorph.smul g).subtype ?_
  intro x
  constructor
  · rintro hx _ ⟨a, ha, rfl⟩
    change (g * a * g⁻¹) • g • x = g • x
    rw [mul_smul, inv_smul_smul, mul_smul, hx a ha]
  · intro hx a ha
    have he := hx _ ⟨a, ha, rfl⟩
    change (g * a * g⁻¹) • g • x = g • x at he
    rw [mul_smul, inv_smul_smul, mul_smul] at he
    exact MulAction.injective g he

section Types

variable (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- `O_*(X,Y,B)` (p. 45). Only orbit types occurring in the source are included. -/
def equalDimensionTypes (B : Subgroup G) : Set (OrbitType G) :=
  {T | OrbitType.mk B ≤ T ∧ T ∈ range (orbitTypeOf G : X → OrbitType G) ∧
    coveringDim (fixedSubMulAction T.out X) = coveringDim (fixedSubMulAction T.out Y)}

/-- `O_*(X,Y,A,B)` restricts the types above B to those below A. -/
def equalDimensionTypesBetween (A B : Subgroup G) : Set (OrbitType G) :=
  equalDimensionTypes X Y B ∩ Iic (OrbitType.mk A)

/-- The lower endpoint enters only through its conjugacy class. -/
theorem equalDimensionTypes_congr {B B' : Subgroup G} (h : OrbitType.mk B = OrbitType.mk B') :
    equalDimensionTypes X Y B = equalDimensionTypes X Y B' := by
  unfold equalDimensionTypes
  rw [h]

/-- Narrowing the interval removes types. -/
theorem equalDimensionTypesBetween_mono {A A' B B' : Subgroup G}
    (ha : OrbitType.mk A ≤ OrbitType.mk A') (hb : OrbitType.mk B' ≤ OrbitType.mk B) :
    equalDimensionTypesBetween X Y A B ⊆ equalDimensionTypesBetween X Y A' B' :=
  fun _ h => ⟨⟨hb.trans h.1.1, h.1.2⟩, le_trans h.2 ha⟩

/-- Membership can be tested using any representative H. If H occurs up to conjugacy,
then H itself is the stabilizer of a point in the same orbit. -/
theorem mem_equalDimensionTypes_iff [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    {H B : Subgroup G} :
    OrbitType.mk H ∈ equalDimensionTypes X Y B ↔ OrbitType.mk B ≤ OrbitType.mk H ∧
      (∃ x : X, stabilizer G x = H) ∧
      coveringDim (fixedSubMulAction H X) = coveringDim (fixedSubMulAction H Y) := by
  unfold equalDimensionTypes
  rw [mem_ofPred_eq, coveringDim_fixed_of_orbitType_eq X (OrbitType.mk_out (OrbitType.mk H)),
    coveringDim_fixed_of_orbitType_eq Y (OrbitType.mk_out (OrbitType.mk H))]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp hx
    exact ⟨g • x, (stabilizer_smul_eq_stabilizer_map_conj g x).trans hg⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩

/-- Finiteness follows from finiteness of the set of source orbit types. -/
theorem equalDimensionTypes_finite_of_finite_range
    (h : (range (orbitTypeOf G : X → OrbitType G)).Finite) (B : Subgroup G) :
    (equalDimensionTypes X Y B).Finite :=
  h.subset fun _ ht => ht.2.1

variable [Finite G]

/-- For a finite group the set of equal-dimension types is finite. -/
theorem equalDimensionTypes_finite (B : Subgroup G) :
    (equalDimensionTypes X Y B).Finite :=
  equalDimensionTypes_finite_of_finite_range X Y (toFinite _) B

/-- Finite indexing set for sums over `O_*(X,Y,B)`. -/
def equalDimensionTypesFinset (B : Subgroup G) : Finset (OrbitType G) :=
  (equalDimensionTypes_finite X Y B).toFinset

@[simp]
theorem mem_equalDimensionTypesFinset {B : Subgroup G} {L : OrbitType G} :
    L ∈ equalDimensionTypesFinset X Y B ↔ L ∈ equalDimensionTypes X Y B :=
  Finite.mem_toFinset _

variable [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-- At the trivial lower endpoint the only test for a stabilizer is equality
of the fixed-space dimensions. -/
theorem orbitTypeOf_mem_equalDimensionTypesFinset (x : X) :
    orbitTypeOf G x ∈ equalDimensionTypesFinset X Y (⊥ : Subgroup G) ↔
      coveringDim (fixedSubMulAction (stabilizer G x) X) =
      coveringDim (fixedSubMulAction (stabilizer G x) Y) := by
  rw [mem_equalDimensionTypesFinset, orbitTypeOf, mem_equalDimensionTypes_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨orbitType_mk_mono bot_le, ⟨x, rfl⟩, h⟩⟩

/-- The gcd of the indices of types with equal fixed-space dimensions. -/
def equalDimensionModulus (G : Type*) [Group G] [Finite G] [MulAction G X] [MulAction G Y] : ℕ :=
  (equalDimensionTypesFinset X Y (⊥ : Subgroup G)).gcd orbitSize

/-- Divisibility by the comparison modulus can be checked pointwise. -/
theorem dvd_equalDimensionModulus_iff {d : ℕ} :
    d ∣ equalDimensionModulus X Y G ↔ ∀ x : X, let L := stabilizer G x
      coveringDim (fixedSubMulAction L X) = coveringDim (fixedSubMulAction L Y) → d ∣ L.index := by
  rw [equalDimensionModulus, Finset.dvd_gcd_iff]
  refine ⟨fun h x hx => ?_, fun h L hL => ?_⟩
  · rw [← orbitSize_mk]
    exact h _ ((orbitTypeOf_mem_equalDimensionTypesFinset X Y x).mpr hx)
  · obtain ⟨x, rfl⟩ := ((mem_equalDimensionTypesFinset X Y).mp hL).2.1
    rw [orbitTypeOf, orbitSize_mk]
    exact h x ((orbitTypeOf_mem_equalDimensionTypesFinset X Y x).mp hL)

end Types

/-- The order of the chosen representative of an orbit type is independent of choice. -/
theorem card_orbitType_out_mk (H : Subgroup G) :
    Nat.card (OrbitType.mk H).out = Nat.card H := by
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk H))
  exact (Subgroup.card_map_of_injective (K := (OrbitType.mk H).out)
    (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective).symm.trans
    (congrArg (fun L : Subgroup G => Nat.card L) hg)

variable [Finite G] {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (hE : finrank ℝ E = m + 1)

include hE

/-- For an effective finite action on a connected manifold, the trivial
stabilizer occurs by Newman's theorem. It belongs to the comparison set
when the target is a sphere of the same dimension. -/
theorem bot_mem_equalDimensionTypesFinset [FaithfulSMul G M] :
    OrbitType.mk ⊥ ∈ equalDimensionTypesFinset M (sphere (0 : V) 1) (⊥ : Subgroup G) := by
  rw [mem_equalDimensionTypesFinset, mem_equalDimensionTypes_iff]
  obtain ⟨x, hx⟩ := (dense_stabilizer_eq_actionKernel (G := G) (E := E) (M := M)).nonempty
  refine ⟨le_rfl, ⟨x, ?_⟩, ?_⟩
  · change stabilizer G x = actionKernel G M at hx
    rw [hx]
    refine bot_unique fun g hg => Subgroup.mem_bot.mpr ?_
    exact FaithfulSMul.eq_of_smul_eq_smul (α := M) fun y =>
      (mem_actionKernel_iff.mp hg y).trans (one_smul G y).symm
  · have : SecondCountableTopology M :=
      (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
        (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).2
    have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
    rw [(fixedSubMulActionBotHomeomorph G M).coveringDim_congr,
      (fixedSubMulActionBotHomeomorph G (sphere (0 : V) 1)).coveringDim_congr,
      coveringDim_eq_of_chartedSpace (E := E), hE,
      coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin (m + 1))),
      finrank_euclideanSpace_fin]

variable (ρ : G →* (V ≃L[ℝ] V))
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), (g • x).val = ρ g x)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  (o : HomologicalOrientation M E (m + 1))
  (φ ψ : C(M, sphere (0 : V) 1))
  (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
  (hbound : ∀ x : M, let L := stabilizer G x
    coveringDim (fixedSubMulAction L M) ≤ coveringDim (fixedSubMulAction L (sphere (0 : V) 1)))

include hρ hφ hψ hbound

/-- **Corollary 3.12** (p. 71), congruence for finite groups under the fixed-space
dimension inequalities, modulo the gcd over all occurring equal-dimension types. -/
theorem corollary_3_12_of_coveringDim :
    o.degree oS hE φ ≡ o.degree oS hE ψ
      [ZMOD (equalDimensionModulus M (sphere (0 : V) 1) G : ℤ)] :=
  degree_modEq_of_coveringDim ρ hρ oS o hE φ ψ hφ hψ hbound _
    ((dvd_equalDimensionModulus_iff M (sphere (0 : V) 1)).mp dvd_rfl)

/-- **Corollary 3.2(a)** (p. 48) when the full group is absent from `O_*`. -/
theorem corollary_3_2_a_of_notMem_equalDimensionTypes {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (ht : OrbitType.mk ⊤ ∉ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G)) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (p : ℤ)] := by
  refine corollary_3_2_a_of_coveringDim ρ hρ oS o hE φ ψ hφ hψ hbound hG ?_
  rcases (fixedPoints G M).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  have he : stabilizer G x = ⊤ := top_unique fun g _ => hx g
  have hle := hbound x
  rw [he] at hle
  refine Or.inr (lt_of_le_of_ne hle fun heq => ht ?_)
  exact (mem_equalDimensionTypes_iff _ _).mpr
    ⟨orbitType_mk_mono bot_le, ⟨x, he⟩, heq⟩

/-- The unweighted sum over precisely the equal-dimension types also holds
for noneffective actions. -/
theorem exists_degree_difference_sum_equal_types :
    ∃ b : OrbitType G → ℤ, o.degree oS hE φ - o.degree oS hE ψ =
      ∑ L ∈ equalDimensionTypesFinset M (sphere (0 : V) 1) (⊥ : Subgroup G),
        b L * (orbitSize L : ℤ) := by
  obtain ⟨k, hk, hl, he⟩ := exists_rank_bounds_of_fixed_dimensions ρ hρ hE φ hφ hbound
  exact exists_degree_difference_sum_of_equal_dimensions ρ hρ oS o hE k hk hl φ ψ hφ hψ _
    (fun x hx => (orbitTypeOf_mem_equalDimensionTypesFinset _ _ x).mpr (he x hx))

/-- The bottom-row congruence of Corollary 3.12 summed over `O_*` under the
fixed-space dimension inequalities, rewritten by Bézout's identity with weights
coprime to the stabilizer orders. The weights are parameters, not the book's α
of p. 46. A case of Theorem 3.1 (p. 48). -/
theorem theorem_3_1_bottom_equal_types [FaithfulSMul G M] (α : OrbitType G → ℤ)
    (hα : α (OrbitType.mk ⊥) = 1)
    (hcop : ∀ L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G),
      IsCoprime (α L) (Nat.card L.out : ℤ)) :
    ∃ b : OrbitType G → ℤ, o.degree oS hE φ - o.degree oS hE ψ =
      ∑ L ∈ equalDimensionTypesFinset M (sphere (0 : V) 1) (⊥ : Subgroup G),
        α L * b L * (orbitSize L : ℤ) := by
  refine theorem_3_1_bottom_of_coveringDim ρ hρ oS o hE φ ψ hφ hψ _ α hbound
    (bot_mem_equalDimensionTypesFinset hE) hα
    (fun x hx => (orbitTypeOf_mem_equalDimensionTypesFinset _ _ x).mpr hx) ?_
  intro x
  dsimp only
  intro hx
  have h := hcop (orbitTypeOf G x) ((mem_equalDimensionTypesFinset _ _).mp
    ((orbitTypeOf_mem_equalDimensionTypesFinset _ _ x).mpr hx))
  rwa [orbitTypeOf, card_orbitType_out_mk] at h

end KushkuleyBalanov
