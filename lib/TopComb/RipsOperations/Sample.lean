module

public import TopComb.RipsOperations.Marginal

/-!
# Continuous finite samples in a strict Rips complex

A finite cover by balls supplies a partition of unity. At any scale, the
sample uses only vertices arbitrarily close to the point. This
construction uses the weak simplicial topology.
-/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric
open TopComb.OperationStability TopComb.Persistence
open scoped Classical

namespace TopComb.RipsOperations

variable (X : Type) [MetricSpace X] (r : ℝ)

/-- Vertices present at the given scale. -/
abbrev Vert := ↥(vertexSet (strictRips X r))

/-- Rips complex with unused vertices removed. -/
abbrev K := onVertices (strictRips X r)

/-- Realization with the weak topology. -/
abbrev VR := (K X r).Realization

variable {X r}

theorem support_nonempty (z : VR X r) : z.val.support.Nonempty :=
  (K X r).isRelLowerSet_faces (support_mem _ z) |>.1

theorem support_close (z : VR X r) {i j : Vert X r}
    (hi : i ∈ z.val.support) (hj : j ∈ z.val.support) : dist i.val j.val < r :=
  (mem_onVertices.mp (support_mem (K X r) z)).2 _
    (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj)

theorem point_mem {v : Vert X r →₀ ℝ} (hn : ∀ i, 0 ≤ v i)
    (ht : v.sum (fun _ a => a) = 1)
    (hd : ∀ i ∈ v.support, ∀ j ∈ v.support, dist i.val j.val < r) :
    v ∈ (K X r).standardGeometricComplex.space := by
  have hs : v.support.Nonempty := by
    by_contra! h
    simp [Finsupp.support_eq_empty.mp h] at ht
  refine mem_realization_iff.mpr ⟨v.support, mem_onVertices.mpr ⟨hs.image _, ?_⟩, ?_⟩
  · intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    exact hd i hi j hj
  · let : DecidableEq (Vert X r) := Classical.decEq _
    rw [Finset.coe_image, mem_standardSimplex_iff]
    exact ⟨hn, ht, le_rfl⟩

variable (X)

/-- A continuous sample of a compact space into a finite subcomplex
supported in a prescribed neighborhood of each point. -/
theorem sample [CompactSpace X] (hr : 0 < r) {ε : ℝ} (he : 0 < ε) (her : ε + ε ≤ r) :
    ∃ f : C(X, VR X r), ∀ x, ∀ i ∈ (f x).val.support, dist x i.val < ε := by
  obtain ⟨s, hs⟩ := (isCompact_univ (X := X)).elim_finite_subcover
    (fun i : Vert X r => ball i.val ε) (fun _ => isOpen_ball) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨⟨x, Finset.singleton_nonempty _, by simp [hr]⟩,
        mem_ball_self he⟩)
  let w (x : X) (i : Vert X r) := max (ε - dist x i.val) 0
  let d (x : X) := ∑ i ∈ s, w x i
  have hd (x : X) : 0 < d x := by
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Finset.sum_pos' (fun _ _ => le_max_right _ _) ⟨i, hi,
      (sub_pos.mpr (mem_ball.mp hx)).trans_le (le_max_left _ _)⟩
  let v (x : X) : Vert X r →₀ ℝ := Finsupp.onFinset s
    (fun i => if i ∈ s then w x i / d x else 0)
    (fun i h => by by_contra hi; simp [hi] at h)
  have hv (x : X) : (v x).support ⊆ s := Finsupp.support_onFinset_subset
  have hp (x : X) (i) (hi : i ∈ (v x).support) : dist x i.val < ε := by
    have h := Finsupp.mem_support_iff.mp hi
    by_contra! hn
    simp [v, w, max_eq_right (sub_nonpos.mpr hn)] at h
  have hmem (x : X) : v x ∈ (K X r).standardGeometricComplex.space := by
    apply point_mem
    · intro i
      simp only [v, Finsupp.onFinset_apply]
      split
      · exact div_nonneg (le_max_right _ _) (hd x).le
      · exact le_rfl
    · rw [Finsupp.sum_of_support_subset _ (hv x) _ (by simp)]
      refine (Finset.sum_congr rfl (g := fun i => w x i / d x)
        (fun i hi => ite_eq_left hi)).trans ?_
      rw [← Finset.sum_div]
      exact div_self (hd x).ne'
    · intro i hi j hj
      exact (dist_triangle_left _ _ x).trans_lt
        ((add_lt_add (hp x i hi) (hp x j hj)).trans_le her)
  refine ⟨⟨fun x => ⟨v x, hmem x⟩, ?_⟩, hp⟩
  refine Box.continuous_of_finite_support _ s hv (fun i => ?_)
  have hw (i) : Continuous (fun x => w x i) := by unfold w; fun_prop
  have hc : Continuous d := continuous_finsetSum _ (fun i _ => hw i)
  by_cases hi : i ∈ s
  · simp only [v, Finsupp.onFinset_apply, hi, ↓reduceIte]
    exact (hw i).div hc (fun x => (hd x).ne')
  · simp only [v, Finsupp.onFinset_apply, hi, ↓reduceIte]
    exact continuous_const

variable {X} {s t : ℝ}

/-- Scale transition as a continuous map. -/
abbrev inc (X : Type) [MetricSpace X] (h : s ≤ t) : C(VR X s, VR X t) :=
  ((openRips X).map (homOfLE h)).hom

theorem mem_inc (h : s ≤ t) (z : VR X s) {j : Vert X t}
    (hj : j ∈ (inc X h z).val.support) :
    ∃ i ∈ z.val.support, i.val = j.val := by
  let f := onVerticesMap id ((short_id (X := X)).faces h)
  change j ∈ (f.realizationMap z).val.support at hj
  have hz : 0 ≤ z.val := fun i => Realization.nonneg (K X s) z i
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    Finsupp.support_mapDomain_of_nonneg hz] at hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact ⟨i, hi, rfl⟩

end TopComb.RipsOperations
