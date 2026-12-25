module

public import TopComb.TransformationGroups.NonprincipalTube.CutoffField

/-!
# Retractions to fixed point sets

Let the group `G` act by linear isometries on the Euclidean space `V`, let `R` be a smooth
equivariant retraction of an open set `W` to a compact set `N`, and let `H` be a subgroup of `G`.
The composition of `R` with the orthogonal projection of `V` to the space `V^H` of the vectors fixed
by `H` is a smooth retraction of an open set to `N ∩ V^H`, equivariant under the normalizer of `H`
(`invariantRetraction_fixedBase`).
-/

@[expose] public section

noncomputable section

open Set Topology
open TopComb.NonprincipalTube (InvariantRetraction fixedBase isClosed_fixedBase)
open scoped ContDiff InnerProductSpace

namespace TopComb.CompactFixedTube

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (ρ : G →* (V ≃L[ℝ] V)) (H : Subgroup G)

/-- The restriction of a representation to the normalizer of `H`. -/
def normalizerRep : Subgroup.normalizer (H : Set G) →* (V ≃L[ℝ] V) :=
  ρ.comp (Subgroup.normalizer (H : Set G)).subtype

/-- The space of the vectors fixed by `H`. -/
def fixedVectors : Submodule ℝ V where
  carrier := {v | ∀ k ∈ H, ρ k v = v}
  add_mem' := fun ha hb k hk => by rw [map_add, ha k hk, hb k hk]
  zero_mem' := fun k _ => map_zero _
  smul_mem' := fun c v hv k hk => by rw [map_smul, hv k hk]

/-- The orthogonal projection to the space of the vectors fixed by `H`. -/
def fixedProjection : V →L[ℝ] V := (fixedVectors ρ H).starProjection

variable {ρ H}

omit [FiniteDimensional ℝ V] in
theorem map_mem_fixedVectors {n : G} (hn : n ∈ Subgroup.normalizer (H : Set G)) {v : V}
    (hv : v ∈ fixedVectors ρ H) : ρ n v ∈ fixedVectors ρ H := by
  intro k hk
  have h1 : n⁻¹ * k * n ∈ H := by
    refine (Subgroup.mem_normalizer_iff.mp hn (n⁻¹ * k * n)).mpr ?_
    rwa [show n * (n⁻¹ * k * n) * n⁻¹ = k by group]
  have h2 : ρ k (ρ n v) = ρ n (ρ (n⁻¹ * k * n) v) := by
    change (ρ k * ρ n) v = (ρ n * ρ (n⁻¹ * k * n)) v
    rw [← map_mul, ← map_mul, show n * (n⁻¹ * k * n) = k * n by group]
  rw [h2, hv _ h1]

theorem fixedProjection_mem (v : V) : fixedProjection ρ H v ∈ fixedVectors ρ H :=
  Submodule.starProjection_apply_mem _ v

theorem fixedProjection_eq_self {v : V} (hv : v ∈ fixedVectors ρ H) :
    fixedProjection ρ H v = v :=
  Submodule.starProjection_eq_self_iff.mpr hv

/-- The projection to the vectors fixed by `H` is equivariant under the normalizer of `H`. -/
theorem fixedProjection_map (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) {n : G}
    (hn : n ∈ Subgroup.normalizer (H : Set G)) (v : V) :
    fixedProjection ρ H (ρ n v) = ρ n (fixedProjection ρ H v) := by
  let L : V ≃ₗᵢ[ℝ] V := ⟨(ρ n).toLinearEquiv, hρ n⟩
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (map_mem_fixedVectors hn (fixedProjection_mem v)) ?_
  rw [Submodule.mem_orthogonal]
  intro w hw
  have h1 : ρ n (ρ n⁻¹ w) = w := by
    change (ρ n * ρ n⁻¹) w = w
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have h2 := map_mem_fixedVectors ((Subgroup.normalizer (H : Set G)).inv_mem hn) hw
  rw [← map_sub, ← h1]
  exact (L.inner_map_map _ _).trans
    ((Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal v) _ h2)

variable {N W : Set V} {R : V → V}

/-- **Retractions to fixed point sets.** The composition of an equivariant retraction with the
projection to the vectors fixed by `H` is a retraction to the points of `N` fixed by `H`,
equivariant under the normalizer of `H`. -/
theorem invariantRetraction_fixedBase (h : InvariantRetraction ρ N W R) :
    InvariantRetraction (normalizerRep ρ H) (fixedBase ρ H N) (fixedProjection ρ H ⁻¹' W)
      (R ∘ fixedProjection ρ H) where
  norm_map n v := h.norm_map n v
  isCompact := h.isCompact.of_isClosed_subset (isClosed_fixedBase h.isCompact.isClosed)
    fun _ hz => hz.1
  isOpen := h.isOpen.preimage (fixedProjection ρ H).continuous
  subset z hz := by
    rw [mem_preimage, fixedProjection_eq_self hz.2]
    exact h.subset hz.1
  smooth := h.smooth.comp (fixedProjection ρ H).contDiff.contDiffOn fun _ hz => hz
  mapsTo z hz := ⟨h.mapsTo hz, fun k hk => by
    rw [Function.comp_apply, ← h.equivariant k _ hz, fixedProjection_mem z k hk]⟩
  fixed z hz := by rw [Function.comp_apply, fixedProjection_eq_self hz.2, h.fixed z hz.1]
  smul_mem n z hz := by
    change fixedProjection ρ H (ρ n z) ∈ W
    rw [fixedProjection_map h.norm_map n.2]
    exact h.smul_mem n _ hz
  equivariant n z hz := by
    change R (fixedProjection ρ H (ρ n z)) = ρ n _
    rw [fixedProjection_map h.norm_map n.2]
    exact h.equivariant n _ hz

end TopComb.CompactFixedTube
