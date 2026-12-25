module

public import TopComb.FairDivision.WeakKKM
public import TopComb.FairDivision.FineTriangulation

/-!
# Cake cutting, chore division and rental harmony after Simmons and Su

F. E. Su, *Rental harmony: Sperner's lemma in fair division* (1999). There are `d + 1` people and
`d + 1` pieces, or rooms; a division of `[0, 1]`, or of the rent, is a point of the simplex.

* `envy_free_cake`: closed preferences of hungry people have an envy-free division.
* `exists_owner_triangulation`, `exists_facet_envyFree`, `envy_free_cake_approx`: Simmons'
  approximation procedure. The vertices of an arbitrarily fine triangulation have owners such that
  the `d + 1` vertices of each facet belong to different people. If every person names a preferred
  piece at the vertices they own, then in some facet the `d + 1` people name different pieces. Hence
  preferences that need not be closed have divisions within `ε` of each other, one for each person,
  at which the people prefer different pieces.
* `envy_free_chores`: the division of chores, where an empty piece is preferred to a nonempty one.
* `rental_harmony_of_not_most_expensive`: rental harmony if nobody chooses the most expensive room
  while there is a free room. This contains the theorem for miserly tenants, who only choose free
  rooms if there are any (`rental_harmony_of_miserly`).
* `rental_harmony_approx`: the approximate version for preferences that need not be closed.

For the rental theorems the simplex is mapped to the price vectors by `rentPrices`. A room whose
barycentric coordinate is `0` becomes a most expensive room, and there is a free room at every
boundary point. So the rooms acceptable to a tenant form a KKM cover.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Finset Geometry.SimplicialComplex
open scoped Topology BigOperators

namespace TopComb.FairDivision

variable {d : ℕ}

/-! ### Cake cutting -/

/-- The colorful KKM theorem for sets that need not be closed: `D i j` are sets such that for every
`i` each point `x` of the simplex lies in some `D i j` with `0 < x j`. Then for some permutation `τ`
the closures of the sets `D i (τ i)` within the simplex have a common point. -/
theorem colorful_kkm_closure (D : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hD : ∀ i, ∀ x ∈ simplex (Fin (d + 1)), ∃ j, x ∈ D i j ∧ 0 < x j) :
    ∃ x ∈ simplex (Fin (d + 1)), ∃ τ : Equiv.Perm (Fin (d + 1)),
      ∀ i, x ∈ closure (simplex (Fin (d + 1)) ∩ D i (τ i)) :=
  colorful_kkm (fun i j => closure (simplex (Fin (d + 1)) ∩ D i j)) fun i =>
    (isKKMCover_iff _).2 ⟨fun _ => isClosed_closure, fun x hx => by
      obtain ⟨j, hj, hp⟩ := hD i x hx
      exact ⟨j, subset_closure ⟨hx, hj⟩, hp⟩⟩

/-- **Envy-free cake cutting** (Stromquist, Woodall; Simmons' proof in F. E. Su, *Rental harmony*
(1999)). Person `i` prefers the piece `j` of the division with the lengths `x` if `x ∈ D i j`. These
sets are closed, and the people are hungry: each person prefers some piece of positive length at
every division. Then `[0, 1]` can be cut into `d + 1` intervals, with the endpoints `u`, such that
the people prefer different pieces. -/
theorem envy_free_cake (D : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hclosed : ∀ i j, IsClosed (D i j))
    (hungry : ∀ i, ∀ x ∈ simplex (Fin (d + 1)), ∃ j, x ∈ D i j ∧ 0 < x j) :
    ∃ u : Fin (d + 2) → ℝ, u 0 = 0 ∧ u (Fin.last (d + 1)) = 1 ∧ Monotone u ∧
      ∃ τ : Equiv.Perm (Fin (d + 1)), ∀ i,
        (fun j : Fin (d + 1) => u j.succ - u j.castSucc) ∈ D i (τ i) := by
  obtain ⟨x, hx, τ, hτ⟩ := colorful_kkm D fun i => (isKKMCover_iff _).2 ⟨hclosed i, hungry i⟩
  obtain ⟨hz, hone, hmono, hlen⟩ := cakeCuts_spec hx
  exact ⟨cakeCuts x, hz, hone, hmono, τ, by rwa [funext hlen]⟩

/-- **Approximate envy-free cake cutting** (F. E. Su, *Rental harmony* (1999)). For hungry people
whose preferences need not be closed and for `ε > 0`, there are divisions `y i`, one for each person
`i`, at mutual distance less than `ε`, and a permutation `τ` such that `i` prefers the piece `τ i`
at `y i`. -/
theorem envy_free_cake_approx (D : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hungry : ∀ i, ∀ x ∈ simplex (Fin (d + 1)), ∃ j, x ∈ D i j ∧ 0 < x j) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : Fin (d + 1) → Fin (d + 1) → ℝ) (τ : Equiv.Perm (Fin (d + 1))),
      (∀ i, y i ∈ simplex (Fin (d + 1))) ∧ (∀ i k, dist (y i) (y k) < ε) ∧
        ∀ i, y i ∈ D i (τ i) := by
  obtain ⟨x, -, τ, hτ⟩ := colorful_kkm_closure D hungry
  choose y hy hxy using fun i => Metric.mem_closure_iff.1 (hτ i) (ε / 2) (half_pos hε)
  refine ⟨y, τ, fun i => (hy i).1, fun i k => ?_, fun i => (hy i).2⟩
  calc dist (y i) (y k) ≤ dist (y i) x + dist x (y k) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact hxy i) (hxy k)
    _ = ε := add_halves ε

/-- **Simmons' procedure.** Let `T` be a finite triangulation of the simplex of divisions and let
`o` be an assignment of the vertices to the `d + 1` people for which the vertices of each face have
different owners. If the people are hungry, then some facet `s` of `T` has `d + 1` vertices, and the
owners of these vertices prefer different pieces there. -/
theorem exists_facet_envyFree {T : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ)}
    (hfin : T.faces.Finite) (hspace : T.space = simplex (Fin (d + 1)))
    (o : (Fin (d + 1) → ℝ) → Fin (d + 1)) (ho : ∀ s ∈ T.faces, InjOn o s)
    (D : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hungry : ∀ i, ∀ x ∈ simplex (Fin (d + 1)), ∃ j, x ∈ D i j ∧ 0 < x j) :
    ∃ s ∈ T.facets, s.card = d + 1 ∧ ∃ (v : Fin (d + 1) → Fin (d + 1) → ℝ)
      (τ : Equiv.Perm (Fin (d + 1))), ∀ i, v i ∈ s ∧ o (v i) = i ∧ v i ∈ D i (τ i) := by
  classical
  have hℓ (x : Fin (d + 1) → ℝ) : ∃ j, x ∈ simplex (Fin (d + 1)) → x ∈ D (o x) j ∧ 0 < x j := by
    by_cases hx : x ∈ simplex (Fin (d + 1))
    · obtain ⟨j, hj⟩ := hungry (o x) x hx
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose ℓ hℓ using hℓ
  have hmem {s} (hs : s ∈ T.faces) {v} (hv : v ∈ s) : v ∈ simplex (Fin (d + 1)) :=
    hspace ▸ T.subset_space hs hv
  obtain ⟨s, hs, hcard, himage⟩ := sperner hfin hspace ℓ fun v hv => (hℓ v (hmem hv (by simp))).2
  have hsT : s ∈ T.faces := T.facets_subset hs
  have hℓinj : InjOn ℓ s := by
    rw [← Finset.card_image_iff, himage, hcard, Finset.card_univ, Fintype.card_fin]
  have hoimage : s.image o = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, Finset.card_image_of_injOn (ho s hsT), hcard,
      Fintype.card_fin]
  have hv (i : Fin (d + 1)) : ∃ v ∈ s, o v = i :=
    Finset.mem_image.1 (hoimage ▸ Finset.mem_univ i)
  choose v hvs hov using hv
  have hinj : Function.Injective fun i => ℓ (v i) := fun i k h => by
    rw [← hov i, ← hov k, hℓinj (hvs i) (hvs k) h]
  refine ⟨s, hs, hcard, v, Equiv.ofBijective _ hinj.bijective_of_finite, fun i =>
    ⟨hvs i, hov i, ?_⟩⟩
  have := (hℓ (v i) (hmem hsT (hvs i))).1
  rwa [hov i] at this

/-- **Triangulations with owners.** For `ε > 0` the simplex has a finite triangulation with faces of
diameter at most `ε` and an assignment of the vertices to `d + 1` people such that the vertices of
each face have different owners. In a barycentric subdivision the owner of the centroid of a face
with `k + 1` vertices is the person `k`. -/
theorem exists_owner_triangulation (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ), T.faces.Finite ∧
      T.space = simplex (Fin (d + 1)) ∧ (∀ s ∈ T.faces, ∀ u ∈ s, ∀ v ∈ s, dist u v ≤ ε) ∧
      ∃ o : (Fin (d + 1) → ℝ) → Fin (d + 1), ∀ s ∈ T.faces, InjOn o s := by
  classical
  obtain ⟨K, hfin, hspace, hmesh⟩ := exists_fine_triangulation d hε
  have : Finite K.faces := hfin.to_subtype
  let P (s : K.faces) : Set (Fin (d + 1) → ℝ) := convexHull ℝ (s : Set (Fin (d + 1) → ℝ))
  let c (s : K.faces) : Fin (d + 1) → ℝ := s.1.centroid ℝ id
  have hc (s) : c s ∈ intrinsicInterior ℝ (P s) := by
    have : Nonempty s.1 := (K.nonempty_of_mem_faces s.2).coe_sort
    unfold c P
    rw [← Finset.centroid_univ, ← Finset.setOfPred_mem, ← Subtype.range_coe_subtype]
    exact (K.indep s.2).centroid_mem_intrinsicInterior_convexHull
  have hfr (s) : intrinsicFrontier ℝ (P s) ⊆ ⋃ (t) (_ : t ≠ s ∧ P t ⊆ P s), P t := by
    intro x hx
    obtain ⟨t, ht, h⟩ := mem_iUnion₂.1 (intrinsicFrontier_convexHull_subset_iUnion s.2 hx)
    obtain ⟨⟨hne, hsub⟩, hxt⟩ := mem_iUnion.1 h
    exact mem_iUnion₂.2 ⟨⟨t, ht⟩, ⟨fun h => hne (congrArg Subtype.val h), hsub⟩, hxt⟩
  obtain ⟨L, hLs, hLP, hLf, -⟩ := exists_subdivision P
    (fun s => s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (fun _ => convex_convexHull ℝ _)
    c hc (locallyFinite_of_finite _) (pairwise_disjoint_intrinsicInterior K) hfr
  -- a centroid in a face is the centroid of a smaller face
  have hsub {s t : K.faces} (h : c s ∈ P t) : s.1 ⊆ t.1 := by
    obtain ⟨u, hu, hut, hcu⟩ := exists_mem_faces_subset_mem_intrinsicInterior t.2 h
    rwa [eq_of_mem_intrinsicInterior s.2 hu (hc s) hcu]
  have hcinj {s t : K.faces} (h : c s = c t) : s = t :=
    Subtype.ext ((hsub (h ▸ intrinsicInterior_subset (hc t))).antisymm
      (hsub (h ▸ intrinsicInterior_subset (hc s))))
  let o (x : Fin (d + 1) → ℝ) : Fin (d + 1) :=
    if h : ∃ s, c s = x then Fin.ofNat (d + 1) (h.choose.1.card - 1) else 0
  have ho (s : K.faces) : (o (c s)).val + 1 = s.1.card := by
    have h : ∃ t, c t = c s := ⟨s, rfl⟩
    have hpos := (K.nonempty_of_mem_faces s.2).card_pos
    have hle := card_face_le hspace s.2
    simp only [o, dite_eq_left h, hcinj h.choose_spec, Fin.ofNat, Nat.mod_eq_of_lt
      (show s.1.card - 1 < d + 1 by omega)]
    omega
  refine ⟨L, ?_, ?_, ?_, o, ?_⟩
  · refine (Set.finite_iUnion fun s : K.faces => (hLP s).2).subset (fun t ht => ?_)
    obtain ⟨s, -, hts⟩ := hLf t ht
    exact mem_iUnion.2 ⟨s, mem_restrict_faces.mpr ⟨ht, hts⟩⟩
  · rw [hLs, ← hspace]
    ext x
    rw [mem_space_iff, mem_iUnion]
    exact ⟨fun ⟨s, hx⟩ => ⟨s.1, s.2, hx⟩, fun ⟨s, hs, hx⟩ => ⟨⟨s, hs⟩, hx⟩⟩
  · intro t ht u hu v hv
    obtain ⟨s, -, hts⟩ := hLf t ht
    obtain ⟨u', hu', v', hv', h⟩ := convexHull_exists_dist_ge2 (hts hu) (hts hv)
    exact h.trans (hmesh s.1 s.2 u' hu' v' hv')
  · have main : ∀ k : ℕ, ∀ t ∈ L.faces, t.card = k → InjOn o t := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro t ht hk
        obtain ⟨s, hcs, hts⟩ := hLf t ht
        have hlt {v} (hv : v ∈ t) (hne : v ≠ c s) : o v < o (c s) := by
          obtain ⟨r, hr, -⟩ := hLf {v} (L.down_closed ht (Finset.singleton_subset_iff.2 hv)
            (Finset.singleton_nonempty v))
          obtain rfl := Finset.mem_singleton.1 hr
          have hrs : r.1 ⊂ s.1 := (hsub (hts hv)).ssubset_of_ne fun h =>
            hne (congrArg c (Subtype.ext h))
          have h1 := Finset.card_lt_card hrs
          rw [Fin.lt_def]
          have h2 := ho r
          have h3 := ho s
          omega
        intro u hu v hv huv
        by_cases hue : u = c s
        · by_contra hne
          have := hlt hv (fun h => hne (hue.trans h.symm))
          rw [← huv, hue] at this
          exact lt_irrefl _ this
        by_cases hve : v = c s
        · have := hlt hu hue
          rw [huv, hve] at this
          exact absurd this (lt_irrefl _)
        have hu' : u ∈ t.erase (c s) := Finset.mem_erase.mpr ⟨hue, hu⟩
        exact ih _ (hk ▸ Finset.card_erase_lt_of_mem hcs) _
          (L.down_closed ht (Finset.erase_subset _ _) ⟨u, hu'⟩) rfl hu'
          (Finset.mem_coe.2 (Finset.mem_erase.mpr ⟨hve, hv⟩)) huv
    exact fun t ht => main _ t ht rfl

/-! ### Rental harmony -/

/-- The price vector of a point `x` of the simplex: up to normalization, the price of the room `j`
is `1 - ∑ l, min (x l) (x j)`, increased for all rooms by the smallest coordinate of `x`. -/
def rentPrices (x : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : ℝ :=
  (1 - ∑ l, min (x l) (x j) + Finset.univ.inf' Finset.univ_nonempty x) /
    ∑ k, (1 - ∑ l, min (x l) (x k) + Finset.univ.inf' Finset.univ_nonempty x)

private theorem rentPrices_aux {x : Fin (d + 1) → ℝ} (hx : x ∈ simplex (Fin (d + 1))) :
    (∀ j, 0 ≤ 1 - ∑ l, min (x l) (x j)) ∧ 0 ≤ Finset.univ.inf' Finset.univ_nonempty x ∧
      0 < ∑ k, (1 - ∑ l, min (x l) (x k) + Finset.univ.inf' Finset.univ_nonempty x) := by
  have h0 (j) : 0 ≤ 1 - ∑ l, min (x l) (x j) := by
    rw [sub_nonneg, ← hx.2]
    exact Finset.sum_le_sum fun l _ => min_le_left _ _
  have h1 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty x :=
    (Finset.le_inf'_iff _ _).2 fun j _ => hx.1 j
  refine ⟨h0, h1, ?_⟩
  rcases h1.eq_or_lt with h | h
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    rw [← h] at hj ⊢
    refine Finset.sum_pos' (fun k _ => by simpa using h0 k) ⟨j, Finset.mem_univ _, ?_⟩
    simp [← hj, min_eq_right (hx.1 _)]
  · exact Finset.sum_pos (fun k _ => add_pos_of_nonneg_of_pos (h0 k) h) Finset.univ_nonempty

theorem rentPrices_mem {x : Fin (d + 1) → ℝ} (hx : x ∈ simplex (Fin (d + 1))) :
    rentPrices x ∈ simplex (Fin (d + 1)) := by
  obtain ⟨h0, h1, h2⟩ := rentPrices_aux hx
  refine ⟨fun j => div_nonneg (add_nonneg (h0 j) h1) h2.le, ?_⟩
  simp only [rentPrices]
  rw [← Finset.sum_div, div_self h2.ne']

theorem continuousOn_rentPrices :
    ContinuousOn (rentPrices (d := d)) (simplex (Fin (d + 1))) := by
  have hinf : Continuous fun x : Fin (d + 1) → ℝ => Finset.univ.inf' Finset.univ_nonempty x :=
    Continuous.finset_inf'_apply _ fun i _ => continuous_apply i
  refine continuousOn_pi.2 fun j => ContinuousOn.div ?_ ?_ fun x hx => (rentPrices_aux hx).2.2.ne'
  · exact Continuous.continuousOn (by fun_prop)
  · exact Continuous.continuousOn (by fun_prop)

/-- If the coordinate of the room `j` is `0`, then some room is free and `j` is a most expensive
room. -/
theorem rentPrices_of_eq_zero {x : Fin (d + 1) → ℝ} (hx : x ∈ simplex (Fin (d + 1)))
    {j : Fin (d + 1)} (hj : x j = 0) :
    (∃ k, rentPrices x k = 0) ∧ ∀ k, rentPrices x k ≤ rentPrices x j := by
  obtain ⟨h0, h1, h2⟩ := rentPrices_aux hx
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = 0 :=
    le_antisymm (hj ▸ Finset.inf'_le x (Finset.mem_univ j)) h1
  constructor
  · obtain ⟨k, hk⟩ := Finite.exists_max x
    refine ⟨k, ?_⟩
    simp [rentPrices, hinf, min_eq_left (hk _), hx.2]
  · intro k
    refine div_le_div_of_nonneg_right ?_ h2.le
    have : 0 ≤ ∑ l, min (x l) (x k) := Finset.sum_nonneg fun l _ => le_min (hx.1 l) (hx.1 k)
    simpa [hj, min_eq_right (hx.1 _)] using this

private theorem exists_pos_of_demand {A : Fin (d + 1) → Set (Fin (d + 1) → ℝ)}
    (hgood : ∀ p ∈ simplex (Fin (d + 1)), ∃ j, p ∈ A j)
    (hfree : ∀ p ∈ simplex (Fin (d + 1)), (∃ k, p k = 0) → ∀ j, p ∈ A j → ∃ k, p j < p k)
    {x : Fin (d + 1) → ℝ} (hx : x ∈ simplex (Fin (d + 1))) : ∃ j, rentPrices x ∈ A j ∧ 0 < x j := by
  obtain ⟨j, hj⟩ := hgood _ (rentPrices_mem hx)
  refine ⟨j, hj, lt_of_le_of_ne (hx.1 j) fun h => ?_⟩
  obtain ⟨hz, hmax⟩ := rentPrices_of_eq_zero hx h.symm
  obtain ⟨k, hk⟩ := hfree _ (rentPrices_mem hx) hz j hj
  exact absurd hk (not_lt.2 (hmax k))

/-- **Rental harmony** (F. E. Su, *Rental harmony: Sperner's lemma in fair division* (1999)), under
the condition (2′) of the last section of the paper. Tenant `i` accepts the room `j` at the prices
`p ∈ A i j`, where `p ≥ 0` and `∑ j, p j = 1`. Suppose that every tenant accepts some room at all
prices, that nobody chooses a most expensive room if there is a free room, and that the sets `A i j`
are closed. Then there are prices at which the tenants accept different rooms. -/
theorem rental_harmony_of_not_most_expensive
    (A : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ)) (hclosed : ∀ i j, IsClosed (A i j))
    (hgood : ∀ i, ∀ p ∈ simplex (Fin (d + 1)), ∃ j, p ∈ A i j)
    (hfree : ∀ i, ∀ p ∈ simplex (Fin (d + 1)), (∃ k, p k = 0) → ∀ j, p ∈ A i j → ∃ k, p j < p k) :
    ∃ p ∈ simplex (Fin (d + 1)), ∃ τ : Equiv.Perm (Fin (d + 1)), ∀ i, p ∈ A i (τ i) := by
  obtain ⟨x, hx, τ, hτ⟩ := colorful_kkm
    (fun i j => simplex (Fin (d + 1)) ∩ rentPrices ⁻¹' A i j) fun i => (isKKMCover_iff _).2
      ⟨fun j => continuousOn_rentPrices.preimage_isClosed_of_isClosed (closed_simplex _)
          (hclosed i j),
        fun x hx => by
          obtain ⟨j, hj, hp⟩ := exists_pos_of_demand (hgood i) (hfree i) hx
          exact ⟨j, ⟨hx, hj⟩, hp⟩⟩
  exact ⟨rentPrices x, rentPrices_mem hx, τ, fun i => (hτ i).2⟩

/-- **Approximate rental harmony** (F. E. Su, *Rental harmony* (1999)). For preferences as in
`rental_harmony_of_not_most_expensive` that need not be closed and for `ε > 0`, there are price
vectors `p i`, one for each tenant `i`, at mutual distance less than `ε`, and a permutation `τ` such
that `i` accepts the room `τ i` at the prices `p i`. -/
theorem rental_harmony_approx (A : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hgood : ∀ i, ∀ p ∈ simplex (Fin (d + 1)), ∃ j, p ∈ A i j)
    (hfree : ∀ i, ∀ p ∈ simplex (Fin (d + 1)), (∃ k, p k = 0) → ∀ j, p ∈ A i j → ∃ k, p j < p k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : Fin (d + 1) → Fin (d + 1) → ℝ) (τ : Equiv.Perm (Fin (d + 1))),
      (∀ i, p i ∈ simplex (Fin (d + 1))) ∧ (∀ i k, dist (p i) (p k) < ε) ∧
        ∀ i, p i ∈ A i (τ i) := by
  obtain ⟨x, hx, τ, hτ⟩ := colorful_kkm_closure (fun i j => rentPrices ⁻¹' A i j) fun i x hx =>
    exists_pos_of_demand (hgood i) (hfree i) hx
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousOn_iff.1 continuousOn_rentPrices x hx (ε / 2) (half_pos hε)
  choose y hy hxy using fun i => Metric.mem_closure_iff.1 (hτ i) δ hδ
  have hd (i) : dist (rentPrices (y i)) (rentPrices x) < ε / 2 :=
    hcont _ (hy i).1 (by rw [dist_comm]; exact hxy i)
  refine ⟨fun i => rentPrices (y i), τ, fun i => rentPrices_mem (hy i).1, fun i k => ?_,
    fun i => (hy i).2⟩
  calc _ ≤ dist (rentPrices (y i)) (rentPrices x) + dist (rentPrices x) (rentPrices (y k)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hd i) (by rw [dist_comm]; exact hd k)
    _ = ε := add_halves ε

/-- **Rental harmony** (F. E. Su, *Rental harmony: Sperner's lemma in fair division* (1999)).
Suppose that every tenant accepts some room at all prices, that a tenant accepts only free rooms if
there is a free room, and that the preferences are closed. Then there are prices at which the
tenants accept different rooms. -/
theorem rental_harmony_of_miserly
    (A : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ)) (hclosed : ∀ i j, IsClosed (A i j))
    (hgood : ∀ i, ∀ p ∈ simplex (Fin (d + 1)), ∃ j, p ∈ A i j)
    (hmiserly : ∀ i, ∀ p ∈ simplex (Fin (d + 1)), (∃ k, p k = 0) → ∀ j, p ∈ A i j → p j = 0) :
    ∃ p ∈ simplex (Fin (d + 1)), ∃ τ : Equiv.Perm (Fin (d + 1)), ∀ i, p ∈ A i (τ i) := by
  refine rental_harmony_of_not_most_expensive A hclosed hgood fun i p hp hz j hj => ?_
  obtain ⟨k, hk⟩ := exists_pos_coordinate hp
  exact ⟨k, by rwa [hmiserly i p hp hz j hj]⟩

/-- **Envy-free chore division** (F. E. Su, *Rental harmony* (1999)). Person `i` prefers to do the
piece `j` of the division of the chores with the lengths `x` if `x ∈ A i j`. These sets are closed,
everybody prefers some piece at every division, and if there is an empty piece, then everybody
prefers only empty pieces. Then `[0, 1]` can be cut into `d + 1` intervals, with the endpoints `u`,
such that the people prefer different pieces. -/
theorem envy_free_chores (A : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hclosed : ∀ i j, IsClosed (A i j)) (hall : ∀ i, ∀ x ∈ simplex (Fin (d + 1)), ∃ j, x ∈ A i j)
    (hempty : ∀ i, ∀ x ∈ simplex (Fin (d + 1)), (∃ k, x k = 0) → ∀ j, x ∈ A i j → x j = 0) :
    ∃ u : Fin (d + 2) → ℝ, u 0 = 0 ∧ u (Fin.last (d + 1)) = 1 ∧ Monotone u ∧
      ∃ τ : Equiv.Perm (Fin (d + 1)), ∀ i,
        (fun j : Fin (d + 1) => u j.succ - u j.castSucc) ∈ A i (τ i) := by
  obtain ⟨x, hx, τ, hτ⟩ := rental_harmony_of_miserly A hclosed hall hempty
  obtain ⟨hz, hone, hmono, hlen⟩ := cakeCuts_spec hx
  exact ⟨cakeCuts x, hz, hone, hmono, τ, by rwa [funext hlen]⟩

end TopComb.FairDivision
