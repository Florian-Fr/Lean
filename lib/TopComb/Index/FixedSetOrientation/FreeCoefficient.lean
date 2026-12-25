module

public import TopComb.Index.OrbitDegreeCompact.ModelRestriction
public import TopComb.Index.OrbitDegreeCorollaries.DivisibleOrbits
public import TopComb.Index.PrimeDegree.SubgroupAction

/-!
# Coefficients of normal models for actions which are free outside the fixed vectors

Let `K` be a subgroup of a group `G` acting on `M`, and let `K` act freely on a chart and on the
representation `V` outside the fixed vectors. The coefficient of a normal model for `K` in the
degree on `M` is prime to the order of `K`. For `K = G` this is
`TopComb.OrbitDegree.FixedRow.isCoprime_coeff_of_semifree`.

* `TopComb.OrbitDegree.LinearTube.subgroupRestriction`: a chart for `K` and the same chart for the
  action of the group `K`;
* `TopComb.OrbitDegree.FixedRow.isCoprime_coeff_of_free`: the statement on the coefficients.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopComb.OrbitDegreeCompact

namespace TopComb.OrbitDegree

variable {G : Type*} [Group G] {M T V : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K : Subgroup G} {a : M}

/-- **A chart for `K` as a chart for the action of the group `K`**, with the comparison. -/
def LinearTube.subgroupRestriction (τ : LinearTube M T K a) (ρ : G →* (V ≃ₗᵢ[ℝ] V)) :
    ChartRestriction τ ρ (τ.subgroupChart (L := (⊤ : Subgroup K)) fun g _ => g.2)
      (ρ.comp K.subtype) where
  j := id
  i := .id
  l := .id
  j_e _ := rfl
  exists_mem γ _ := ⟨γ, γ.2, fun _ => rfl, fun _ => rfl⟩
  mem_fix _ := ⟨fun h k _ => h ⟨k, Subgroup.mem_top k⟩ (Subgroup.mem_top _),
    fun h k _ => h k (Subgroup.mem_top _)⟩
  exists_fix t _ := ⟨t, rfl⟩
  mem_fixedVec _ := ⟨fun h g hg => h ⟨g, hg⟩ (Subgroup.mem_top _), fun h g _ => h g g.2⟩
  exists_fixedVec v _ := ⟨v, rfl⟩

/-- All vectors are fixed by the trivial subgroup. -/
theorem LinearTube.mem_fixAt_bot (τ : LinearTube M T K a) (t : T) : t ∈ τ.fixAt ⊥ 1 := by
  intro k hk
  have h₁ : (1 : G) * k * 1⁻¹ = 1 := Subgroup.mem_bot.mp hk
  rw [inv_one, mul_one, one_mul] at h₁
  rw [show k = 1 from Subtype.ext h₁, map_one]
  rfl

variable [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] [FiniteDimensional ℝ T]
  [FiniteDimensional ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

/-- **Actions which are free outside the fixed vectors.** Let `K` be a finite subgroup of `G`, let
`τ` be a linear chart for `K`, and let `K` act freely on the chart and on `V` outside the fixed
vectors. The coefficient of a normal model in this chart in the degree on `M` is prime to the order
of `K`. -/
theorem FixedRow.isCoprime_coeff_of_free [Finite K] {τ : LinearTube M T K a}
    (r : FixedRow ρ M ⊥) (D : NormalModel τ ρ) (hT : ∀ t ∉ τ.fix, ∀ k, τ.rep k t = t → k = 1)
    (hV : ∀ v ∉ fixedVec ρ K, ∀ g ∈ K, ρ g v = v → g = 1)
    (hg : ∀ h ∈ (⊥ : Subgroup G), (1 : G)⁻¹ * h * 1 ∈ K) :
    IsCoprime (r.coeff D hg) (Nat.card K : ℤ) := by
  let C := τ.subgroupRestriction ρ
  have hb : (⊥ : Subgroup K).map K.subtype = ⊥ := Subgroup.map_bot _
  have hc (t : T) : ∃ w, C.l w = D.c (C.i t) := ⟨_, rfl⟩
  have hγ : ∀ x ∈ (⊥ : Subgroup K), (1 : K)⁻¹ * x * 1 ∈ (⊤ : Subgroup K) :=
    fun _ _ => Subgroup.mem_top _
  have h₁ : (r.toSubgroup hb).coeff (C.model D hc) hγ = r.coeff D hg :=
    C.coeff_model D hc r (fixedHomeomorph M hb) _ (fun _ => rfl) (fun _ => rfl) hg hγ
      (fun t => ⟨fun _ => τ.mem_fixAt_bot t, fun _ => LinearTube.mem_fixAt_bot _ t⟩)
      fun t _ => ⟨t, rfl⟩
  rw [← h₁]
  refine (r.toSubgroup hb).isCoprime_coeff_of_semifree (C.model D hc) (fun t ht k hk => ?_)
    (fun v hv k hk => Subtype.ext (hV v (fun h => hv ((C.mem_fixedVec v).mpr h)) k k.2 hk)) hγ
  exact Subtype.ext (hT t (fun h => ht ((C.mem_fix t).mpr h)) k hk)

end TopComb.OrbitDegree
