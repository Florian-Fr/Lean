module

public import BeyondPrimePowers.Birch.Corollary12
import TopComb.Por.Generic
import TopComb.Por.Occurs

/-!
# Birch's theorem on 3N points in the plane

Apply the winding-number corollary to a straight-line drawing in general position.
A bounded complementary component of a triangle lies in its convex hull, by extending
a ray through any point outside the hull. The common convex hull condition is closed,
so a density argument gives the partition even for coincident or collinear points.
-/

@[expose] public section

namespace BeyondPrimePowers

open Finset TopComb

noncomputable section

local notation "Plane" => Fin 2 → ℝ

/-- A point outside a nonempty convex set escapes to infinity along the continuation of
the segment from any point in the set. -/
private theorem bounded_component_mem_hull {C K : Set Plane} (hC : C ⊆ K)
    (hK : Convex ℝ K) (hne : K.Nonempty) {y : Plane}
    (hb : Bornology.IsBounded (connectedComponentIn Cᶜ y)) : y ∈ K := by
  by_contra hy
  obtain ⟨a, ha⟩ := hne
  let f : ℝ → Plane := AffineMap.lineMap a y
  have hf : Continuous f := by
    simp only [f]
    fun_prop
  have hray : f '' Set.Ici 1 ⊆ Cᶜ := by
    rintro _ ⟨t, ht, rfl⟩ h
    have h₁ : 1 ≤ t := ht
    have ht₀ : 0 < t := zero_lt_one.trans_le h₁
    have hh := hK.lineMap_mem ha (hC h)
      (show t⁻¹ ∈ Set.Icc 0 1 from ⟨inv_nonneg.mpr ht₀.le, inv_le_one_of_one_le₀ h₁⟩)
    rw [show f t = AffineMap.lineMap a y t from rfl, AffineMap.lineMap_lineMap_right,
      inv_mul_cancel₀ ht₀.ne', AffineMap.lineMap_apply_one] at hh
    exact hy hh
  have hy' : y ∈ f '' Set.Ici 1 := ⟨1, le_rfl, AffineMap.lineMap_apply_one a y⟩
  have hsub := (isPreconnected_Ici.image f hf.continuousOn).subset_connectedComponentIn hy' hray
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball a).mp hb
  have hd : 0 < ‖y - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hy (e ▸ ha)))
  let t := max 1 (R / ‖y - a‖)
  have ht : 1 ≤ t := le_max_left _ _
  have hlt := Metric.mem_ball.mp (hR (hsub ⟨t, ht, rfl⟩))
  rw [dist_eq_norm, show f t = AffineMap.lineMap a y t from rfl,
    AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans_le ht)] at hlt
  exact (not_lt_of_ge ((div_le_iff₀ hd).mp (le_max_right _ _))) hlt

variable {m n : ℕ}

/-- The three homogeneous coordinates of a convex combination on a face are obtained
by multiplying its three weights by the matrix of lifted points. -/
private theorem lift_on_face (p : Fin (m + 1) → Plane) {T : Finset (Fin (m + 1))}
    (e : Fin 3 ≃ ↥T) {x : Fin (m + 1) → ℝ} (hx : x ∈ face T) (j : Fin 3) :
    Matrix.vecMul (fun i => x (e i)) (prefMat (lift p) (fun i => (e i).val)) j =
      ∑ k, x k * lift p k j := by
  change ∑ i, x (e i) * lift p (e i) j = _
  rw [e.sum_comp (fun k : T => x k * lift p k j)]
  change ∑ k ∈ T.attach, x k * lift p k j = _
  rw [sum_attach T (fun k => x k * lift p k j)]
  refine sum_subset (subset_univ T) fun k _ hk => ?_
  have hz : x k = 0 := by_contra fun h => hk (hx.2 (mem_supp.mpr h))
  rw [hz, zero_mul]

/-- Uniqueness of barycentric coordinates on each triangle of a generic drawing. -/
private theorem injOn_triangle (p : Fin (m + 1) → Plane) (hp : GP 3 (lift p))
    (T : Finset (Fin (m + 1))) (hT : T.card = 3) :
    Set.InjOn (fun x => ∑ k, x k • p k) (threeCycle T) := by
  intro x hx y hy hxy
  let e : Fin 3 ≃ ↥T := (equivFinOfCardEq hT).symm
  let s (i : Fin 3) := (e i).val
  have hu : IsUnit (prefMat (lift p) s) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (hp s fun _ _ h => e.injective (Subtype.ext h)))
  have hw : (fun i => x (e i)) = (fun i => y (e i)) := by
    apply Matrix.vecMul_injective_iff_isUnit.mpr hu
    funext j
    dsimp only [s]
    rw [lift_on_face p e hx.1, lift_on_face p e hy.1]
    cases j using Fin.cases with
    | zero => simp [lift_zero, hx.1.1.2, hy.1.1.2]
    | succ j =>
      change (∑ k, x k • p k) = ∑ k, y k • p k at hxy
      have h := congrFun hxy j
      rw [Finset.sum_apply, Finset.sum_apply] at h
      simpa only [Fin.val_succ, lift_succ, Pi.smul_apply, smul_eq_mul] using h
  funext k
  by_cases hk : k ∈ T
  · obtain ⟨i, hi⟩ := e.surjective ⟨k, hk⟩
    simpa only [hi] using congrFun hw i
  have hx₀ : x k = 0 := by_contra fun h => hk (hx.1.2 (mem_supp.mpr h))
  have hy₀ : y k = 0 := by_contra fun h => hk (hy.1.2 (mem_supp.mpr h))
  exact hx₀.trans hy₀.symm

private def TriplePartition (σ : Fin n → Finset (Fin m)) : Prop :=
  (∀ i, (σ i).card = 3) ∧ (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ univ.biUnion σ = univ

private def HasTriples (n : ℕ) (p : Fin m → Plane) : Prop :=
  ∃ σ : Fin n → Finset (Fin m), TriplePartition σ ∧
    ∃ y, ∀ i, y ∈ convexHull ℝ (p '' (σ i : Set _))

/-- In general position the affine map on the skeleton embeds each triangle boundary.
The packing from the winding-number corollary covers all indices by cardinality. -/
private theorem triples_of_affine_general_position (hn : 2 ≤ n) (hm : 3 * n - 1 + 1 = m)
    (p : Fin m → Plane) (hp : GP 3 (lift p)) : HasTriples n p := by
  subst m
  let f (x : Fin (3 * n - 1 + 1) → ℝ) := ∑ k, x k • p k
  have hf : Continuous f := continuous_finsetSum _ fun k _ =>
    (continuous_apply k).smul continuous_const
  obtain ⟨σ, hσ, hd, y, _, hb⟩ := corollary_1_2_strict hn f hf.continuousOn (injOn_triangle p hp)
  refine ⟨σ, ⟨hσ, hd, ?_⟩, y, ?_⟩
  · have hpair : (↑(univ : Finset (Fin n)) : Set _).PairwiseDisjoint σ := fun i _ j _ h => hd i j h
    apply eq_univ_of_card
    rw [card_biUnion hpair, sum_congr rfl (fun i _ => hσ i), sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, Fintype.card_fin, Nat.mul_comm n]
    omega
  intro i
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < (σ i).card by rw [hσ]; decide)
  apply bounded_component_mem_hull _ (convex_convexHull ℝ (p '' (σ i : Set _)))
    ⟨p k, subset_convexHull ℝ _ ⟨k, hk, rfl⟩⟩ (hb i)
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_convexHull_image_iff p _ _).mpr ⟨x, hx.1.1.1, ?_, hx.1.1.2, rfl⟩
  exact fun j hj => by_contra fun h => hj (hx.1.2 (mem_supp.mpr h))

/-- For a fixed partition, express its triples as color classes and apply closedness of
the common convex hull condition. There are only finitely many such partitions. -/
private theorem isClosed_hasTriples (m n : ℕ) :
    IsClosed {p : Fin m → Plane | HasTriples n p} := by
  classical
  let W (σ : {σ : Fin n → Finset (Fin m) // TriplePartition σ}) :=
    {p : Fin m → Plane | ∃ y, ∀ i, y ∈ convexHull ℝ (p '' (σ.val i : Set _))}
  have he : {p : Fin m → Plane | HasTriples n p} = ⋃ σ, W σ := by
    ext p
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨σ, hσ, hy⟩ => ⟨⟨σ, hσ⟩, hy⟩, fun ⟨σ, hy⟩ => ⟨σ.val, σ.prop, hy⟩⟩
  rw [he]
  apply isClosed_iUnion_of_finite
  rintro ⟨σ, _, hd, hu⟩
  have hs (k : Fin m) : ∃ i, k ∈ σ i := by
    have hk : k ∈ univ.biUnion σ := hu.symm ▸ mem_univ _
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hk
    exact ⟨i, hi⟩
  choose c hc using hs
  have hclass (i : Fin n) : {k | c k = i} = (σ i : Set _) := by
    ext k
    exact ⟨fun heq => (show c k = i from heq) ▸ hc k,
      fun hk => by_contra fun h => disjoint_left.mp (hd _ _ h) (hc k) hk⟩
  have h := isClosed_occursAt c 2
  simp only [hclass] at h
  exact h

/-- B. J. Birch, *On 3N points in a plane* (1959). Partition any `3 * n` labeled points
in the plane into `n` triples whose closed triangles have a common point. The labels may
represent coincident points. -/
theorem planar_triples {n : ℕ} (hn : 0 < n) (p : Fin (3 * n) → Fin 2 → ℝ) :
    ∃ σ : Fin n → Finset (Fin (3 * n)), (∀ i, (σ i).card = 3) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ univ.biUnion σ = univ ∧
      ∃ y, ∀ i, y ∈ convexHull ℝ (p '' (σ i : Set _)) := by
  by_cases h : n = 1
  · subst n
    refine ⟨fun _ => univ, by simp, fun i j hij => (hij (Subsingleton.elim i j)).elim,
      by simp, p 0, fun _ => subset_convexHull ℝ _ ⟨0, mem_univ _, rfl⟩⟩
  have hd : Dense {z : Fin (3 * n) → Plane | HasTriples n z} := by
    refine (dense_generic (3 * n) 2).mono ?_
    intro z hz
    exact triples_of_affine_general_position (by omega) (by omega) z (hz 3 le_rfl)
  have hp : HasTriples n p := by
    have hc := hd p
    rwa [(isClosed_hasTriples _ _).closure_eq] at hc
  obtain ⟨σ, ⟨hσ, hd, hu⟩, hy⟩ := hp
  exact ⟨σ, hσ, hd, hu, hy⟩

end

end BeyondPrimePowers
