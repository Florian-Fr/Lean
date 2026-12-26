module

public import TopComb.Billiards.Trajectories
public import TopComb.LengthSpaces.ModelSpaces
public import TopComb.LengthSpaces.Reshetnyak
public import TopComb.LengthSpaces.UpperBounds

/-!
# The development of billiard trajectories

Let `C 0, …, C (N - 1)` be closed convex sets in a complete CAT(κ) space `M`. Take `N + 1` copies of
`M` and glue the copies with the numbers `k` and `k + 1` along `C k`, for all `k < N`. The result is
a complete CAT(κ) space by the theorem of Reshetnyak (`exists_isDevelopment`). The predicate
`IsDevelopment C N j` says that a space is this glued space, where `j k` is the inclusion of the
copy with the number `k`: the distance of points in two copies is the infimum of the lengths of the
chains that go through the sets `C k` in between.

A billiard trajectory in a Euclidean space that is reflected at the walls `C 0, …, C (N - 1)` has a
*development* in the glued space for these walls: the part between two collisions is put into the
next copy of the space at every collision. The development is a shortest path
(`IsItinerary.exists_development`).

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), pp. 345–346.
The proof there uses that the development is locally a shortest path; here the lengths are compared
in the Euclidean space.
-/

@[expose] public section

open Real Set Finset Metric TauCeti TopComb.LengthSpaces

namespace TopComb.Billiards

universe u

/-! ### Convex sets under isometric embeddings -/

/-- An isometric embedding of a CAT(κ) space into a CAT(κ) space takes sets that are convex below
`π / √κ` to such sets. -/
theorem isConvexBelow_image_of_isometry {M X : Type*} [MetricSpace M] [MetricSpace X] {κ : ℝ}
    [IsCATSpace κ M] [IsCATSpace κ X] {f : M → X} (hf : Isometry f) {C : Set M}
    (hC : IsConvexBelow κ C) : IsConvexBelow κ (f '' C) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hd m hm
  have hd' := hd
  rw [hf.dist_eq] at hd'
  obtain ⟨γ, hγ⟩ := (IsCATSpace.isCATOn (κ := κ) univ).exists_isGeodesicSegment (mem_univ p)
    (mem_univ q) hd'
  rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with h0 | h0
  · rw [hf.dist_eq, ← h0] at hm
    have : dist (f p) m = 0 :=
      le_antisymm (by linarith [dist_nonneg (x := m) (y := f q)]) dist_nonneg
    exact ⟨p, hp, dist_eq_zero.1 this⟩
  · set t := dist (f p) m / dist p q with ht
    have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one h0).2 ?_⟩
      rw [hf.dist_eq] at hm
      linarith [dist_nonneg (x := m) (y := f q)]
    have h1 : dist p (γ t) = dist (f p) m := by
      rw [hγ.dist_source_apply ht1, ht, div_mul_cancel₀ _ h0.ne']
    refine ⟨γ t, hC p hp q hq hd' _ (hγ.dist_add_dist ht1), ?_⟩
    refine dist_eq_zero.1 ((IsCATSpace.isCATOn (κ := κ) univ).dist_eq_zero_of_between
      (mem_univ (f p)) (mem_univ (f q)) (mem_univ _) hd hm ?_ (by rw [hf.dist_eq, h1]))
    rw [hf.dist_eq, hf.dist_eq, hf.dist_eq]
    exact hγ.dist_add_dist ht1

/-- Convex sets of a Euclidean space are geodesically convex. -/
theorem isGeodConvex_of_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) : IsGeodConvex C := fun _ hx _ hy _ hm ↦
  hC.segment_subset hx hy (mem_segment_iff_wbtw.2 (dist_add_dist_eq_iff.1 hm))

/-! ### The glued space -/

/-- The space `X` with the maps `j 0, …, j N` from `M` is the space that is obtained from `N + 1`
copies of `M` by gluing the copies with the numbers `k` and `k + 1` along `C k`, for all `k < N`. -/
structure IsDevelopment {M X : Type*} [MetricSpace M] [MetricSpace X] (C : ℕ → Set M) (N : ℕ)
    (j : ℕ → M → X) : Prop where
  /-- The copies of `M` are embedded isometrically. -/
  isometry : ∀ k ≤ N, Isometry (j k)
  /-- Consecutive copies are glued along the sets `C k`. -/
  glue : ∀ k < N, ∀ z ∈ C k, j k z = j (k + 1) z
  /-- The copies cover the space. -/
  exists_eq : ∀ x, ∃ k ≤ N, ∃ z, j k z = x
  /-- The distance of points in different copies is the infimum of the lengths of the chains through
  the sets in between. -/
  exists_chain : ∀ k l, k ≤ l → l ≤ N → ∀ x y, ∀ ε > 0, ∃ v : ℕ → M, v k = x ∧ v (l + 1) = y ∧
    (∀ i, k ≤ i → i < l → v (i + 1) ∈ C i) ∧
    ∑ i ∈ Ico k (l + 1), dist (v i) (v (i + 1)) < dist (j k x) (j l y) + ε

namespace IsDevelopment

variable {M X : Type*} [MetricSpace M] [MetricSpace X] {C : ℕ → Set M} {N : ℕ} {j : ℕ → M → X}

/-- The distance in the glued space is at most the length of a chain. -/
theorem dist_le_sum (h : IsDevelopment C N j) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ N) {v : ℕ → M}
    (hv : ∀ i, k ≤ i → i < l → v (i + 1) ∈ C i) :
    dist (j k (v k)) (j l (v (l + 1))) ≤ ∑ i ∈ Ico k (l + 1), dist (v i) (v (i + 1)) := by
  induction l, hkl using Nat.le_induction with
  | base => simp [(h.isometry k hl).dist_eq]
  | succ l hkl ih =>
    rw [sum_Ico_succ_top (by omega), ← (h.isometry (l + 1) hl).dist_eq]
    refine (dist_triangle _ (j (l + 1) (v (l + 1))) _).trans (add_le_add_left ?_ _)
    rw [← h.glue l hl _ (hv l hkl l.lt_succ_self)]
    exact ih (by omega) fun i h1 h2 ↦ hv i h1 (by omega)

/-- **The distance in the glued space** is the infimum of the lengths of the chains. -/
theorem isGLB_dist (h : IsDevelopment C N j) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ N) (x y : M) :
    IsGLB {s : ℝ | ∃ v : ℕ → M, v k = x ∧ v (l + 1) = y ∧ (∀ i, k ≤ i → i < l → v (i + 1) ∈ C i) ∧
      s = ∑ i ∈ Ico k (l + 1), dist (v i) (v (i + 1))} (dist (j k x) (j l y)) := by
  constructor
  · rintro _ ⟨v, rfl, rfl, hv, rfl⟩
    exact h.dist_le_sum hkl hl hv
  · intro s hs
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨v, h1, h2, h3, h4⟩ := h.exists_chain k l hkl hl x y ε hε
    exact (hs ⟨v, h1, h2, h3, rfl⟩).trans h4.le

end IsDevelopment

theorem exists_chain_self {M X : Type*} [MetricSpace M] [MetricSpace X] {j : ℕ → M → X} {k : ℕ}
    {C : ℕ → Set M} (hj : Isometry (j k)) (x y : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℕ → M, v k = x ∧ v (k + 1) = y ∧ (∀ i, k ≤ i → i < k → v (i + 1) ∈ C i) ∧
      ∑ i ∈ Ico k (k + 1), dist (v i) (v (i + 1)) < dist (j k x) (j k y) + ε :=
  ⟨fun i ↦ if i ≤ k then x else y, by simp, by simp, fun i h1 h2 ↦ absurd h1 (by omega), by
    simp [hj.dist_eq, hε]⟩

/-- **The main construction** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
p. 345): copies of a complete CAT(κ) space `M` that are glued in a row along nonempty closed subsets
`C 0, …, C (N - 1)`, convex below `π / √κ`, form a complete CAT(κ) space. -/
theorem exists_isDevelopment {κ : ℝ} {M : Type u} [MetricSpace M] [CompleteSpace M]
    [IsCATSpace κ M] {C : ℕ → Set M} {N : ℕ} (hcl : ∀ k < N, IsClosed (C k))
    (hne : ∀ k < N, (C k).Nonempty) (hC : ∀ k < N, IsConvexBelow κ (C k)) :
    ∃ (X : Type u) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : IsCATSpace κ X) (j : ℕ → M → X),
      IsDevelopment C N j := by
  induction N with
  | zero =>
    refine ⟨M, inferInstance, inferInstance, inferInstance, fun _ ↦ id, fun _ _ ↦ isometry_id,
      by simp, fun x ↦ ⟨0, le_rfl, x, rfl⟩, fun k l hkl hl x y ε hε ↦ ?_⟩
    obtain rfl := Nat.le_zero.1 hl
    obtain rfl := Nat.le_zero.1 hkl
    exact exists_chain_self (j := fun _ ↦ id) isometry_id x y hε
  | succ N ih =>
    obtain ⟨X, iX, cX, catX, j, hj⟩ := ih (fun k hk ↦ hcl k (by omega))
      (fun k hk ↦ hne k (by omega)) fun k hk ↦ hC k (by omega)
    have hN : N < N + 1 := N.lt_succ_self
    have : Nonempty (C N) := (hne N hN).to_subtype
    have : CompleteSpace (C N) := (hcl N hN).completeSpace_coe
    have hΦ : Isometry fun z : C N ↦ j N z := (hj.isometry N le_rfl).comp isometry_subtype_coe
    have hΨ : Isometry fun z : C N ↦ (z : M) := isometry_subtype_coe
    have iL := toGlueL_isometry hΦ hΨ
    have iR := toGlueR_isometry hΦ hΨ
    have rΦ : range (fun z : C N ↦ j N z) = j N '' C N := by
      rw [image_eq_range]
    have catY : IsCATSpace κ (GlueSpace hΦ hΨ) := isCATSpace_glueSpace hΦ hΨ
      (rΦ ▸ isConvexBelow_image_of_isometry (hj.isometry N le_rfl) (hC N hN))
      (by rw [Subtype.range_coe]; exact hC N hN)
    have cY : CompleteSpace (GlueSpace hΦ hΨ) := by
      refine completeSpace_of_isComplete_univ ?_
      rw [← range_toGlueL_union_range_toGlueR hΦ hΨ]
      exact iL.isUniformInducing.isComplete_range.union iR.isUniformInducing.isComplete_range
    have hjle {k : ℕ} (hk : k ≤ N) :
        (if k ≤ N then toGlueL hΦ hΨ ∘ j k else toGlueR hΦ hΨ) = toGlueL hΦ hΨ ∘ j k :=
      ite_eq_left hk
    have hjsucc : (if N + 1 ≤ N then toGlueL hΦ hΨ ∘ j (N + 1) else toGlueR hΦ hΨ) =
        toGlueR hΦ hΨ := ite_eq_right (by omega)
    refine ⟨GlueSpace hΦ hΨ, inferInstance, cY, catY,
      fun k ↦ if k ≤ N then toGlueL hΦ hΨ ∘ j k else toGlueR hΦ hΨ, fun k hk ↦ ?_,
      fun k hk z hz ↦ ?_, fun x ↦ ?_, fun k l hkl hl x y ε hε ↦ ?_⟩
    · rcases hk.eq_or_lt with rfl | hk
      · rw [hjsucc]
        exact iR
      · rw [hjle (by omega)]
        exact iL.comp (hj.isometry k (by omega))
    · rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with rfl | hk
      · rw [hjsucc, hjle le_rfl]
        exact toGlueL_eq_toGlueR hΦ hΨ ⟨z, hz⟩
      · rw [hjle hk.le, hjle hk]
        exact congrArg _ (hj.glue k hk z hz)
    · rcases (range_toGlueL_union_range_toGlueR hΦ hΨ).symm.subset (mem_univ x) with
        ⟨x, rfl⟩ | ⟨z, rfl⟩
      · obtain ⟨k, hk, z, rfl⟩ := hj.exists_eq x
        exact ⟨k, by omega, z, congrFun (hjle hk) z⟩
      · exact ⟨N + 1, le_rfl, z, congrFun hjsucc z⟩
    · rcases hl.eq_or_lt with rfl | hl
      · rcases hkl.eq_or_lt with rfl | hkl
        · exact exists_chain_self (j := fun k ↦ if k ≤ N then toGlueL hΦ hΨ ∘ j k else
            toGlueR hΦ hΨ) (by rw [hjsucc]; exact iR) x y hε
        have hkN : k ≤ N := by omega
        rw [hjle hkN, hjsucc]
        obtain ⟨p, hp⟩ := exists_dist_add_dist_lt_dist_toGlue hΦ hΨ (j k x) y (half_pos hε)
        obtain ⟨v, h1, h2, h3, h4⟩ := hj.exists_chain k N hkN le_rfl x p (ε / 2) (half_pos hε)
        refine ⟨fun i ↦ if i ≤ N + 1 then v i else y, ?_, by simp, fun i hi1 hi2 ↦ ?_, ?_⟩
        · rw [← h1]
          exact ite_eq_left (by omega)
        · dsimp only
          rw [ite_eq_left (by omega)]
          rcases (Nat.lt_succ_iff.1 hi2).eq_or_lt with rfl | hi
          · rw [h2]
            exact p.2
          · exact h3 i hi1 hi
        · rw [sum_Ico_succ_top (by omega)]
          dsimp only
          rw [ite_eq_left le_rfl, ite_eq_right (by omega), h2, dist_comm (p : M) y]
          have h5 : ∑ i ∈ Ico k (N + 1), dist (if i ≤ N + 1 then v i else y)
              (if i + 1 ≤ N + 1 then v (i + 1) else y) =
              ∑ i ∈ Ico k (N + 1), dist (v i) (v (i + 1)) :=
            sum_congr rfl fun i hi ↦ by
              have := (Finset.mem_Ico.1 hi).2
              rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          rw [h5]
          simp only [Function.comp_apply]
          linarith
      · have hlN : l ≤ N := by omega
        rw [hjle hlN, hjle (hkl.trans hlN)]
        simp only [Function.comp_apply, iL.dist_eq]
        exact hj.exists_chain k l hkl hlN x y ε hε

/-! ### The development of a trajectory -/

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} {B : ι → Set E}
  {γ : ℝ → E} {a b : ℝ} {N : ℕ} {T : ℕ → ℝ} {C : ℕ → Set E} {u : ℕ → E}

/-- **The development of a billiard trajectory is a shortest path** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, p. 345). Let `X` be the glued space for the walls `C k`
that the trajectory `γ` hits, with the inclusions `j k`. The curve `δ` in `X` that is equal to
`j k ∘ γ` between the collisions with the numbers `k` and `k + 1` is an isometric embedding of
`[a, b]`. -/
theorem IsItinerary.exists_development (h : IsItinerary B γ a b N T C u) {X : Type*} [MetricSpace X]
    {j : ℕ → E → X} (hj : IsDevelopment C N j) :
    ∃ δ : ℝ → X, (∀ k ≤ N, ∀ s ∈ Set.Icc (T k) (T (k + 1)), δ s = j k (γ s)) ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, dist (δ s) (δ t) = |s - t| := by
  classical
  set δ : ℝ → X := fun s ↦ j (sInf {k | s ≤ T (k + 1)}) (γ s) with hδ
  have hδ1 : ∀ k ≤ N, ∀ s ∈ Set.Icc (T k) (T (k + 1)), δ s = j k (γ s) := by
    intro k hk s hs
    have hle : sInf {k | s ≤ T (k + 1)} ≤ k := Nat.sInf_le hs.2
    have hmem : s ≤ T (sInf {k | s ≤ T (k + 1)} + 1) := Nat.sInf_mem (s := {k | s ≤ T (k + 1)})
      ⟨k, hs.2⟩
    simp only [hδ]
    generalize sInf {k | s ≤ T (k + 1)} = i at hle hmem
    rcases hle.eq_or_lt with rfl | hik
    · rfl
    have h1 : T (i + 1) ≤ T k := h.strictMonoOn.monotoneOn (mem_Iic.2 (by omega))
      (mem_Iic.2 (by omega)) hik
    have h2 : i + 1 = k := h.strictMonoOn.injOn (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega))
      (le_antisymm h1 (hs.1.trans hmem))
    have h3 : s = T (i + 1) := le_antisymm hmem (h1.trans hs.1)
    rw [← h2, h3]
    exact hj.glue i (by omega) _ (h.reflectsAt i (by omega)).mem
  refine ⟨δ, hδ1, ?_⟩
  -- the development is not longer than the trajectory
  have hlip (n : ℕ) (hn : n ≤ N) : ∀ s ∈ Set.Icc (T 0) (T (n + 1)), ∀ t ∈ Set.Icc (T 0) (T (n + 1)),
      s ≤ t → dist (δ s) (δ t) ≤ t - s := by
    have piece (k : ℕ) (hk : k ≤ N) (s t : ℝ) (hs : s ∈ Set.Icc (T k) (T (k + 1)))
        (ht : t ∈ Set.Icc (T k) (T (k + 1))) (hst : s ≤ t) : dist (δ s) (δ t) ≤ t - s := by
      rw [hδ1 k hk s hs, hδ1 k hk t ht, (hj.isometry k hk).dist_eq, h.dist_eq hk hs ht,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    induction n with
    | zero => exact fun s hs t ht hst ↦ piece 0 hn s t hs ht hst
    | succ n ih =>
      intro s hs t ht hst
      have hlt := (h.lt_succ (n + 1) hn).le
      rcases le_total t (T (n + 1)) with h1 | h1
      · exact ih (by omega) s ⟨hs.1, hst.trans h1⟩ t ⟨ht.1, h1⟩ hst
      rcases le_total (T (n + 1)) s with h2 | h2
      · exact piece (n + 1) hn s t ⟨h2, hs.2⟩ ⟨h1, ht.2⟩ hst
      · have h3 := ih (by omega) s ⟨hs.1, h2⟩ _ ⟨hs.1.trans h2, le_rfl⟩ h2
        have h4 := piece (n + 1) hn _ t ⟨le_rfl, hlt⟩ ⟨h1, ht.2⟩ h1
        linarith [dist_triangle (δ s) (δ (T (n + 1))) (δ t)]
  have hlip' := hlip N le_rfl
  rw [h.zero_eq, h.last_eq] at hlip'
  -- the distance of its endpoints is at least the length of the trajectory
  have hab := h.lt.le
  have hend : b - a ≤ dist (δ a) (δ b) := by
    have ea : δ a = j 0 (γ a) := hδ1 0 N.zero_le a
      ⟨h.zero_eq.le, h.zero_eq ▸ (h.lt_succ 0 N.zero_le).le⟩
    have eb : δ b = j N (γ b) := hδ1 N le_rfl b
      ⟨h.last_eq ▸ (h.lt_succ N le_rfl).le, h.last_eq.ge⟩
    rw [ea, eb]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨v, h1, h2, h3, h4⟩ := hj.exists_chain 0 N N.zero_le le_rfl (γ a) (γ b) ε hε
    rw [← h.sum_dist, range_eq_Ico]
    refine le_trans ?_ h4.le
    rw [← range_eq_Ico]
    exact h.isReflectedLine.sum_dist_le (by rw [h1, h.zero_eq]) (by rw [h2, h.last_eq])
      fun k hk ↦ h3 k k.zero_le hk
  have key (s : ℝ) (hs : s ∈ Set.Icc a b) (t : ℝ) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
      dist (δ s) (δ t) = t - s := by
    refine le_antisymm (hlip' s hs t ht hst) ?_
    linarith [dist_triangle4 (δ a) (δ s) (δ t) (δ b), hlip' a ⟨le_rfl, hab⟩ s hs hs.1,
      hlip' t ht b ⟨hab, le_rfl⟩ ht.2]
  intro s hs t ht
  rcases le_total s t with hst | hst
  · rw [key s hs t ht hst, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  · rw [dist_comm, key t ht s hs hst, abs_of_nonneg (sub_nonneg.2 hst)]

/-- **Development of trajectories.** Let the walls `B i` be closed convex sets in a Hilbert space.
For every trajectory `γ` on `[a, b]` there are an itinerary with the sequence `C` of the walls that
it hits, a complete CAT(0) space `X` that is glued from copies of `E` along these walls, and a
shortest path `δ` in `X`, parametrized by arc length, that runs in the copy with the number `k`
along `γ` between the collisions with the numbers `k` and `k + 1`. -/
theorem IsTrajectoryOn.exists_development [CompleteSpace E] (hB : ∀ i, Convex ℝ (B i))
    (hcl : ∀ i, IsClosed (B i)) (h : IsTrajectoryOn B γ (Set.Icc a b)) (hab : a < b) :
    ∃ (N : ℕ) (T : ℕ → ℝ) (C : ℕ → Set E) (u : ℕ → E) (_ : IsItinerary B γ a b N T C u)
      (X : Type u) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : IsCATZeroSpace X) (j : ℕ → E → X)
      (_ : IsDevelopment C N j) (δ : ℝ → X),
      (∀ k ≤ N, ∀ s ∈ Set.Icc (T k) (T (k + 1)), δ s = j k (γ s)) ∧
        ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, dist (δ s) (δ t) = |s - t| := by
  obtain ⟨N, T, C, u, hT⟩ := h.exists_isItinerary hab
  have hC (k : ℕ) (hk : k < N) : IsClosed (C k) ∧ IsConvexBelow 0 (C k) := by
    obtain ⟨i, hi⟩ := hT.mem_range k hk
    exact hi ▸ ⟨hcl i, (isGeodConvex_of_convex (hB i)).isConvexBelow 0⟩
  obtain ⟨X, iX, cX, catX, j, hj⟩ := exists_isDevelopment (κ := 0) (C := C) (N := N)
    (fun k hk ↦ (hC k hk).1) (fun k hk ↦ ⟨_, (hT.reflectsAt k hk).mem⟩) fun k hk ↦ (hC k hk).2
  obtain ⟨δ, h1, h2⟩ := hT.exists_development hj
  exact ⟨N, T, C, u, hT, X, iX, cX, isCATSpace_zero_iff.1 catX, j, hj, δ, h1, h2⟩

end TopComb.Billiards
