module

public import TopComb.TransformationGroups.ToralFixedSets
import Mathlib.Topology.Separation.Connected

/-!
# Fixed sets and orbit sizes along dense chains

An increasing family of subgroups with dense union eventually detects all
global fixed points when there are only finitely many stabilizers. For a
connected group and a chain of finite p-groups, every prescribed power of p
eventually divides the sizes of all orbits outside the global fixed set.
-/

@[expose] public section

open Set Filter MulAction

namespace TopComb

/-- A compact locally smooth space of a compact commutative Lie group has
only finitely many stabilizers. -/
theorem finite_range_stabilizer_of_locallySmooth {T X : Type*} [CommGroup T]
    [TopologicalSpace T] [CompactSpace T] [TopologicalSpace X] [CompactSpace X] [T1Space X]
    [MulAction T X] [ContinuousSMul T X] (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)
    (hX : IsLocallySmooth T X) : (range (stabilizer T : X → Subgroup T)).Finite := by
  rw [← image_univ]
  refine Set.Finite.of_finite_image (f := OrbitType.mk) ?_ fun H K L N h =>
    Subgroup.eq_of_isConjugate (OrbitType.mk_eq_mk_iff.mp h)
  rw [image_image]
  exact hX.finite_image_orbitTypeOf hT isCompact_univ

section Chain

variable {ι G X : Type*} [Preorder ι] [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [T1Space X] [MulAction G X] [ContinuousSMul G X]
  {P : ι → Subgroup G} (hm : Monotone P) (hd : Dense (⋃ i, (P i : Set G)))

include hm hd

/-- For an action with finitely many stabilizers, fixed sets stabilize along
any increasing family of subgroups whose union is dense. -/
theorem eventually_fixedPoints_eq_of_dense_iUnion
    (hf : (range (stabilizer G : X → Subgroup G)).Finite) :
    ∀ᶠ i in atTop, fixedPoints (P i) X = fixedPoints G X := by
  have he : ∀ L ∈ stabilizer G '' (fixedPoints G X)ᶜ, ∀ᶠ i in atTop, ¬ P i ≤ L := by
    rintro _ ⟨x, hx, rfl⟩
    have h : ¬ (⋃ i, (P i : Set G)) ⊆ stabilizer G x := by
      intro hs
      exact hx (fun g => mem_stabilizer_iff.mp
        (closure_minimal hs (Cech.isClosed_stabilizer x) (hd g)))
    obtain ⟨g, hg, hg'⟩ := not_subset.mp h
    obtain ⟨i, hi⟩ := mem_iUnion.mp hg
    filter_upwards [eventually_ge_atTop i] with j hj
    exact fun hle => hg' (hle (hm hj hi))
  filter_upwards [(eventually_all_finite (hf.subset (image_subset_range _ _))).2 he] with i hi
  refine Subset.antisymm (fun x hx => ?_) (fun x hx g => hx g)
  by_contra h
  exact hi _ ⟨x, h, rfl⟩ (mem_fixedPoints_subgroup_iff.mp hx)

variable [PreconnectedSpace G] [∀ i, Finite (P i)]

/-- A nonconstant orbit of a connected group sees arbitrarily many distinct
points in the finite subgroups of a dense chain. -/
theorem eventually_le_index_stabilizer_of_dense_iUnion {x : X}
    (hx : x ∉ fixedPoints G X) (b : ℕ) :
    ∀ᶠ i in atTop, b ≤ (stabilizer (P i) x).index := by
  let f (g : G) := g • x
  have hc : Continuous f := continuous_id.smul continuous_const
  have hi : (f '' ⋃ i, (P i : Set G)).Infinite := by
    intro h
    have hr : (range f).Finite := by
      have hs := image_closure_subset_closure_image (s := ⋃ i, (P i : Set G)) hc
      rw [hd.closure_eq, image_univ, h.isClosed.closure_eq] at hs
      exact h.subset hs
    rw [mem_fixedPoints] at hx
    obtain ⟨g, hg⟩ := not_forall.mp hx
    exact (isPreconnected_range hc).infinite_of_nontrivial
      ⟨f g, mem_range_self _, x, ⟨1, one_smul G x⟩, hg⟩ hr
  obtain ⟨B, hs, hb, rfl⟩ := hi.exists_subset_ncard_eq b
  have he : ∀ y ∈ B, ∀ᶠ i in atTop, y ∈ orbit (P i) x := by
    intro y hy
    obtain ⟨g, hg, rfl⟩ := hs hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hg
    filter_upwards [eventually_ge_atTop i] with j hj
    exact mem_orbit x (⟨g, hm hj hi⟩ : P j)
  filter_upwards [(eventually_all_finite hb).2 he] with i hi
  rw [Subgroup.index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer (P i) x)]
  exact ncard_le_ncard (fun y hy => hi y hy) (finite_range fun g : P i => g • x)

/-- The orbit-size bound is uniform on any set of nonfixed points with
finitely many stabilizers. For p-groups this gives divisibility by p^r. -/
theorem eventually_pow_dvd_index_stabilizer_of_dense_iUnion {p : ℕ} [Fact p.Prime]
    (hp : ∀ i, IsPGroup p (P i)) {A : Set X} (hf : (stabilizer G '' A).Finite)
    (ha : ∀ x ∈ A, x ∉ fixedPoints G X) (r : ℕ) :
    ∀ᶠ i in atTop, ∀ x ∈ A, p ^ r ∣ (stabilizer (P i) x).index := by
  have he : ∀ L ∈ stabilizer G '' A, ∀ᶠ i in atTop, p ^ r ≤ (L.subgroupOf (P i)).index := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [stabilizer_subgroupOf] using
      eventually_le_index_stabilizer_of_dense_iUnion hm hd (ha x hx) (p ^ r)
  filter_upwards [(eventually_all_finite hf).2 he] with i hi x hx
  have h := hi _ ⟨x, hx, rfl⟩
  obtain ⟨k, hk⟩ := (hp i).index (stabilizer (P i) x)
  rw [stabilizer_subgroupOf, hk] at h
  rw [hk]
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (Fact.out (p := p.Prime)).one_lt).mp h)

end Chain

/-- The p-power torsion subgroups of a torus give a dense increasing chain
of finite p-groups, including the rank-zero case. -/
theorem exists_dense_pGroup_chain_torus (k : ℕ) {p : ℕ} (hp : p.Prime) :
    ∃ P : ℕ → Subgroup (Fin k → Circle), Monotone P ∧
      Dense (⋃ i, (P i : Set (Fin k → Circle))) ∧ (∀ i, Finite (P i)) ∧
      ∀ i, IsPGroup p (P i) := by
  let P (i : ℕ) := torsionByIn (⊤ : Subgroup (Fin k → Circle)) (p ^ i)
  refine ⟨P, fun i j h => torsionByIn_mono _ (pow_dvd_pow _ h), ?_, ?_,
    fun i => isPGroup_torsionByIn _ i⟩
  · refine (Cech.dense_torus_orderOf_eq_prime_pow k hp).mono ?_
    rintro g ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i, Subgroup.mem_top _, hi ▸ pow_orderOf_eq_one g⟩
  · intro i
    exact ((finite_setOf_pow_eq_one_pi_circle (d := k) (pow_pos hp.pos i)).subset
      (show (P i : Set (Fin k → Circle)) ⊆ _ from fun _ hg => hg.2)).to_subtype

end TopComb
