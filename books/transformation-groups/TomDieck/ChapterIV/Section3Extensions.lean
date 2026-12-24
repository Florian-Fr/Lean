module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.SubgroupSpace.FiniteLimits

/-!
# Chapter IV, Section 3: finite extensions of tori

T. tom Dieck, *Transformation Groups*, IV §3, Proposition (3.6) (p. 250) with Exercise (3.8) 2,
which asks for the details of its proof. The exact sequence `1 → T → P → F → 1` is given by an
injective continuous homomorphism `i : T → P` of a torus `T` into a compact Lie group `P` and a
surjective homomorphism `π : P → F` onto a finite group with kernel `i(T)`. A torus is a compact
connected commutative topological group; since `i` embeds `T` in the Lie group `P` as a closed
subgroup, `T` is then a Lie group isomorphic to `(S¹)^d`. Limits are taken in the space `S(P)` of
closed subgroups, `TopComb.SubgroupSpace P`.
-/

@[expose] public section

open Set Topology Filter Manifold TopComb

open scoped ContDiff

namespace TomDieck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MP : Type*} [TopologicalSpace MP] (I : ModelWithCorners ℝ E MP)
  {P : Type*} [TopologicalSpace P] [ChartedSpace MP P] [Group P] [LieGroup I ∞ P]
  [IsTopologicalGroup P] [CompactSpace P]
  {T : Type*} [CommGroup T] [TopologicalSpace T] [CompactSpace T] [ConnectedSpace T]
  {F : Type*} [Group F] [Finite F]
  {i : T →* P} (hi : Continuous i) (hinj : Function.Injective i)
  {π : P →* F} (hπ : Function.Surjective π) (hex : π.ker = i.range)

omit [ChartedSpace MP P] [IsTopologicalGroup P] [CompactSpace P] in
include hi in
/-- The image of a compact connected commutative group under a continuous homomorphism is a
torus. -/
theorem isTorus_range_IV_3_6 : TauCeti.Lie.IsTorus i.range where
  isCompact := by
    rw [MonoidHom.coe_range]
    exact isCompact_range hi
  isConnected := by
    rw [MonoidHom.coe_range]
    exact isConnected_range hi
  isMulCommutative := ⟨⟨by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    exact Subtype.ext (by
      change i a * i b = i b * i a
      rw [← map_mul, mul_comm, map_mul])⟩⟩

include I hi hinj hπ hex

/-- **Proposition IV(3.6)** (p. 250), the finite subgroups `P(m)`: for every positive multiple `m`
of the order of `F` there is a finite subgroup `P(m)` of `P` such that `P(m) ∩ T` is the subgroup
of the elements of `T` whose orders divide `m` and such that `P(m)` projects onto `F`. -/
theorem proposition_IV_3_6_subgroups {m : ℕ} (hm : 0 < m) (hF : Nat.card F ∣ m) :
    ∃ Q : Subgroup P, Finite Q ∧ (∀ t : T, i t ∈ Q ↔ t ^ m = 1) ∧ ∀ f : F, ∃ p ∈ Q, π p = f := by
  have hP := isFiniteDimRealLieGroup_of_lieGroup I P
  have : i.range.Normal := hex ▸ inferInstance
  have hind : i.range.index = Nat.card F := by
    rw [← hex, Subgroup.index_ker, MonoidHom.range_eq_top.2 hπ]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have : i.range.FiniteIndex := ⟨by rw [hind]; exact Nat.card_pos.ne'⟩
  obtain ⟨H, hH, -⟩ := exists_finite_tendsto_top hP i.range (isTorus_range_IV_3_6 hi)
  obtain ⟨k, rfl⟩ := hF
  obtain ⟨h1, h2, h3⟩ := hH k (Nat.pos_of_mul_pos_left hm)
  refine ⟨(H k).toSubgroup, h1, fun t => ?_, fun f => ?_⟩
  · rw [SubgroupSpace.mem_toSubgroup, h2 _ ⟨t, rfl⟩, hind, ← map_pow, map_eq_one_iff i hinj]
  · obtain ⟨p, rfl⟩ := hπ f
    obtain ⟨t, ht, htp⟩ := h3 p
    refine ⟨t * p, htp, ?_⟩
    rw [map_mul, show π t = 1 from (hex ▸ ht : t ∈ π.ker), one_mul]

omit [Finite F] hπ in
/-- **Proposition IV(3.6)** (p. 250), the convergence: closed subgroups `P_n` of `P` that contain
the elements of `T` whose orders divide `m_n` and project onto `F` converge to `P` if
`m_n → ∞`. -/
theorem proposition_IV_3_6_tendsto {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {H : ℕ → SubgroupSpace P} (hT : ∀ n, ∀ t : T, t ^ m n = 1 → i t ∈ H n)
    (hF : ∀ n, ∀ f : F, ∃ p ∈ H n, π p = f) : Tendsto H atTop (𝓝 ⊤) := by
  refine tendsto_top_of_torsion_mem (isFiniteDimRealLieGroup_of_lieGroup I P)
    (isTorus_range_IV_3_6 hi) hm ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    rintro _ ⟨t, rfl⟩ ht
    exact hT n t (hinj (by rw [map_pow, ht, map_one]))
  · refine Eventually.of_forall fun n p => ?_
    obtain ⟨q, hq, hqp⟩ := hF n (π p)
    have h : q * p⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hqp, mul_inv_cancel]
    exact ⟨q * p⁻¹, hex ▸ h, by rwa [inv_mul_cancel_right]⟩

/-- **Proposition IV(3.6)** (p. 250). Let `1 → T → P → F → 1` be an exact sequence of compact Lie
groups, `T` a torus and `F` finite. Then `P` is the limit in `S(P)` of a sequence of finite
subgroups. -/
theorem proposition_IV_3_6 :
    ∃ H : ℕ → SubgroupSpace P, (∀ n, Finite (H n).toSubgroup) ∧ Tendsto H atTop (𝓝 ⊤) := by
  have := (isFiniteDimRealLieGroup_of_lieGroup I P).t2Space
  have hc : 0 < Nat.card F := Nat.card_pos
  choose Q hQ hQT hQF using fun n : ℕ => proposition_IV_3_6_subgroups I hi hinj hπ hex
    (Nat.mul_pos hc n.succ_pos) (Nat.dvd_mul_right _ _)
  refine ⟨fun n => SubgroupSpace.mk (Q n) (show (Q n : Set P).Finite from hQ n).isClosed, hQ, ?_⟩
  refine proposition_IV_3_6_tendsto I hi hinj hex (m := fun n => Nat.card F * n.succ) ?_
    (fun n t ht => (hQT n t).2 ht) hQF
  exact (tendsto_add_atTop_nat 1).const_mul_atTop' hc

end TomDieck
