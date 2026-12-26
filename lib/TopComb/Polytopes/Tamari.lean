module

public import TopComb.Polytopes.Associahedron
public import TopComb.Polytopes.Graph

/-!
# Adjacent vertices of simple polytopes given by tight sets, and the Tamari order

Let `P` be a polytope whose nonempty faces are described by a family `𝒩` of sets that is closed under
taking subsets (`TopComb.Polytopes.TightSystem`). The vertices are given by the members of `𝒩` with
`dim P` elements. Two vertices are joined by an edge if and only if their sets have `dim P - 1` common
elements (`TopComb.Polytopes.TightSystem.isFace_segment_iff`).

For the associahedron the sets are the triangulations of a convex polygon, and the edges are the
**flips**: a diagonal `(a, c)` is replaced by a diagonal `(b, d)` with `a < b < c < d`, or conversely
(`TopComb.Polytopes.graph_associahedron_adj_iff`). The flips from `(a, c)` to `(b, d)` generate the
**Tamari order**, a partial order on the type `TopComb.Polytopes.Triangulation` of the triangulations.

## References

* D. Tamari, *The algebra of bracketings and their enumeration*, 1962.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

namespace TightSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T : Type*} {P : Set E} {ℓ : T → E →ₗ[ℝ] ℝ} {g : T → ℝ} {𝒩 : Set (Finset T)}

/-- **The edges**: the segment between the vertices of `M` and `N` is a face if and only if `M ∩ N` has
`dim P - 1` elements. -/
theorem isFace_segment_iff [DecidableEq T] (h : TightSystem P ℓ g 𝒩)
    (hsub : ∀ N ∈ 𝒩, ∀ M ⊆ N, M ∈ 𝒩) {M N : Finset T} (hM : M ∈ 𝒩) (hN : N ∈ 𝒩) (hMN : M ≠ N)
    {v w : E} (hv : tightFace P ℓ g M = {v}) (hw : tightFace P ℓ g N = {w}) :
    IsFace P (segment ℝ v w) ↔ (M ∩ N).card + 1 = affineDim P := by
  have hMc := (h.exists_eq_singleton_iff hsub hM).1 ⟨v, hv⟩
  have hNc := (h.exists_eq_singleton_iff hsub hN).1 ⟨w, hw⟩
  have hvw : v ≠ w := fun h' => hMN (h.tightFace_injOn hM hN (by rw [hv, hw, h']))
  have hI : M ∩ N ∈ 𝒩 := hsub M hM _ Finset.inter_subset_left
  have hIc := h.affineDim_add_card hsub hI
  have hlt : (M ∩ N).card < affineDim P := by
    rw [← hMc]
    refine Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_ne fun h' => hMN ?_)
    exact Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h') (hNc.trans hMc.symm).le
  have hvI : v ∈ tightFace P ℓ g (M ∩ N) :=
    tightFace_anti Finset.inter_subset_left (hv ▸ mem_singleton v)
  have hwI : w ∈ tightFace P ℓ g (M ∩ N) :=
    tightFace_anti Finset.inter_subset_right (hw ▸ mem_singleton w)
  have hseg1 : affineDim (segment ℝ v w) = 1 := by
    rw [affineDim, ← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.2 hvw)]
  constructor
  · intro hF
    obtain ⟨K, hK, hKF⟩ := h.exists_tightFace_eq hF ⟨v, left_mem_segment ℝ v w⟩
    have hKM : K ⊆ M := (h.tightFace_subset_iff hM).1 (by
      rw [hv, hKF]
      exact singleton_subset_iff.2 (left_mem_segment ℝ v w))
    have hKN : K ⊆ N := (h.tightFace_subset_iff hN).1 (by
      rw [hw, hKF]
      exact singleton_subset_iff.2 (right_mem_segment ℝ v w))
    have h1 := h.affineDim_add_card hsub hK
    rw [hKF, hseg1] at h1
    have h2 := Finset.card_le_card (Finset.subset_inter hKM hKN)
    omega
  · intro hc
    have hdim : affineDim (tightFace P ℓ g (M ∩ N)) = 1 := by omega
    have hFf := h.isFace_tightFace hI
    have hFP := h.isPolytope.of_isFace hFf
    have hvF : v ∈ (tightFace P ℓ g (M ∩ N)).extremePoints ℝ :=
      (mem_extremePoints_face hFf).2
        ⟨(isFace_singleton_iff h.isPolytope).1 (hv ▸ h.isFace_tightFace hM), hvI⟩
    have hwF : w ∈ (tightFace P ℓ g (M ∩ N)).extremePoints ℝ :=
      (mem_extremePoints_face hFf).2
        ⟨(isFace_singleton_iff h.isPolytope).1 (hw ▸ h.isFace_tightFace hN), hwI⟩
    -- a neighbor `u` of `v` in this face; the edge is the whole face
    obtain ⟨u, hu⟩ : (neighbors (tightFace P ℓ g (M ∩ N)) v).Nonempty := by
      rw [← ncard_pos (finite_neighbors hFP v)]
      have := affineDim_le_card_neighbors hFP hvF
      omega
    have hedge : segment ℝ v u = tightFace P ℓ g (M ∩ N) := by
      by_contra hne
      have h2 := affineDim_lt_of_isFace_ne hFP.convex hu.2.2
        ⟨v, left_mem_segment ℝ v u⟩ hne
      have h3 : affineDim (segment ℝ v u) ≠ 0 := fun h0 => hu.2.1
        ((affineDim_eq_zero_iff_subsingleton.1 h0) (right_mem_segment ℝ v u)
          (left_mem_segment ℝ v u))
      omega
    have hwu : w = u := by
      have h1 := hwF
      rw [← hedge, ← convexHull_pair] at h1
      rcases extremePoints_convexHull_subset h1 with h2 | h2
      · exact absurd h2.symm hvw
      · exact h2
    rw [hwu, hedge]
    exact hFf

end TightSystem

/-! ### Triangulations and flips -/

/-- The **triangulations** of the convex `(m + 2)`-gon: the sets of `m - 1` pairwise noncrossing
diagonals. -/
def Triangulation (m : ℕ) : Type :=
  {N : Finset (Diagonal (m + 2)) // IsDissection N ∧ N.card = m - 1}

variable {m : ℕ}

/-- `N` is obtained from `M` by the **flip** of a diagonal `(a, c)` to a diagonal `(b, d)` with
`a < b < c < d`. -/
def IsUpFlip (M N : Triangulation m) : Prop :=
  ∃ p ∈ M.1, ∃ q ∈ N.1, Crosses p.1 q.1 ∧ M.1.erase p = N.1.erase q

/-- A dissection has at most `m - 1` diagonals. -/
theorem IsDissection.card_le (hm : 1 ≤ m) {N : Finset (Diagonal (m + 2))} (hN : IsDissection N) :
    N.card ≤ m - 1 := by
  classical
  have hroot : (0, m + 1) ∉ N.map (Function.Embedding.subtype _) := by
    intro h
    obtain ⟨p, -, hp⟩ := Finset.mem_map.1 h
    exact p.2.2.2 hp
  have h : IsChordSet 0 (m + 1) (insert (0, m + 1) (N.map (Function.Embedding.subtype _))) := by
    constructor
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · simp only
        omega
      · obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hp
        have := q.2.2.1
        exact ⟨Nat.zero_le _, q.2.1, by simp only [Function.Embedding.subtype_apply]; omega⟩
    · intro p hp q hq hpq
      unfold Crosses at hpq
      rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hq with rfl | hq
      · simp only at hpq
        omega
      · obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hq
        have := q.2.2.1
        simp only [Function.Embedding.subtype_apply] at hpq
        omega
      · simp only at hpq
        omega
      · obtain ⟨p, hp', rfl⟩ := Finset.mem_map.1 hp
        obtain ⟨q, hq', rfl⟩ := Finset.mem_map.1 hq
        exact hN p hp' q hq' hpq
  have h1 := card_le_of_noncrossing h
  rw [Finset.card_insert_of_notMem hroot, Finset.card_map] at h1
  omega

/-- **Two triangulations with `m - 2` common diagonals differ by a flip.** -/
theorem card_inter_add_one_iff (hm : 1 ≤ m)
    {M N : Triangulation m} (hMN : M ≠ N) :
    (M.1 ∩ N.1).card + 1 = m - 1 ↔ IsUpFlip M N ∨ IsUpFlip N M := by
  have hMc := M.2.2
  have hNc := N.2.2
  have hlt : (M.1 ∩ N.1).card < M.1.card := by
    refine Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_ne fun h' => hMN ?_)
    exact Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h')
      (hNc.trans hMc.symm).le)
  have hback : ∀ {M N : Triangulation m}, IsUpFlip M N → m - 1 ≤ (M.1 ∩ N.1).card + 1 := by
    rintro M N ⟨p, hp, q, -, -, h⟩
    have h1 : M.1.erase p ⊆ M.1 ∩ N.1 :=
      Finset.subset_inter (Finset.erase_subset p _) (h.trans_subset (Finset.erase_subset q _))
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem hp, M.2.2] at h2
    omega
  constructor
  · intro hc
    have h1 : (M.1 \ N.1).card = 1 := by
      have := Finset.card_sdiff_add_card_inter M.1 N.1
      omega
    have h2 : (N.1 \ M.1).card = 1 := by
      have := Finset.card_sdiff_add_card_inter N.1 M.1
      rw [Finset.inter_comm] at this
      omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h2
    obtain ⟨hpM, hpN⟩ := Finset.mem_sdiff.1 (hp ▸ Finset.mem_singleton_self p)
    obtain ⟨hqN, hqM⟩ := Finset.mem_sdiff.1 (hq ▸ Finset.mem_singleton_self q)
    have hMp : M.1.erase p = M.1 ∩ N.1 := by
      rw [← Finset.sdiff_singleton_eq_erase, ← hp, Finset.sdiff_sdiff_self_left]
    have hNq : N.1.erase q = M.1 ∩ N.1 := by
      rw [← Finset.sdiff_singleton_eq_erase, ← hq, Finset.sdiff_sdiff_self_left, Finset.inter_comm]
    by_cases hpq : Crosses p.1 q.1
    · exact Or.inl ⟨p, hpM, q, hqN, hpq, hMp.trans hNq.symm⟩
    by_cases hqp : Crosses q.1 p.1
    · exact Or.inr ⟨q, hqN, p, hpM, hqp, hNq.trans hMp.symm⟩
    -- otherwise `N` and `p` form a larger dissection
    exfalso
    have hcase : ∀ r ∈ N.1, r = q ∨ r ∈ M.1 := fun r hr => by
      by_cases h : r = q
      · exact Or.inl h
      · have h3 : r ∈ N.1.erase q := Finset.mem_erase.2 ⟨h, hr⟩
        rw [hNq] at h3
        exact Or.inr (Finset.mem_inter.1 h3).1
    have hD : IsDissection (insert p N.1) := by
      intro r hr s hs hrs
      rcases Finset.mem_insert.1 hr with hr₁ | hr₁ <;>
        rcases Finset.mem_insert.1 hs with hs₁ | hs₁
      · rw [hr₁, hs₁] at hrs
        exact hrs.1.false
      · rw [hr₁] at hrs
        rcases hcase s hs₁ with hs₂ | hs₂
        · exact hpq (hs₂ ▸ hrs)
        · exact M.2.1 _ hpM _ hs₂ hrs
      · rw [hs₁] at hrs
        rcases hcase r hr₁ with hr₂ | hr₂
        · exact hqp (hr₂ ▸ hrs)
        · exact M.2.1 _ hr₂ _ hpM hrs
      · exact N.2.1 _ hr₁ _ hs₁ hrs
    have h3 := hD.card_le hm
    rw [Finset.card_insert_of_notMem hpN] at h3
    omega
  · rintro (h | h)
    · have := hback h
      omega
    · have := hback h
      rw [Finset.inter_comm] at this
      omega

/-! ### The Tamari order -/

/-- The sum of the ends of the diagonals. -/
def Triangulation.weight (N : Triangulation m) : ℕ := ∑ p ∈ N.1, (p.1.1 + p.1.2)

theorem IsUpFlip.weight_lt {M N : Triangulation m} (h : IsUpFlip M N) : M.weight < N.weight := by
  obtain ⟨p, hp, q, hq, hpq, h⟩ := h
  rw [Triangulation.weight, Triangulation.weight, ← Finset.add_sum_erase _ _ hp,
    ← Finset.add_sum_erase _ _ hq, h]
  have h1 := hpq.1
  have h2 := hpq.2.2
  omega

theorem weight_le_of_reflTransGen {M N : Triangulation m}
    (h : Relation.ReflTransGen IsUpFlip M N) : M = N ∨ M.weight < N.weight := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hf ih =>
    rcases ih with rfl | ih
    · exact Or.inr hf.weight_lt
    · exact Or.inr (ih.trans hf.weight_lt)

/-- **The Tamari order** on the triangulations of a convex polygon: `M ≤ N` if `N` is obtained from `M`
by flips of a diagonal `(a, c)` to a diagonal `(b, d)` with `a < b < c < d`. -/
instance : PartialOrder (Triangulation m) where
  le := Relation.ReflTransGen IsUpFlip
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ h h' := h.trans h'
  le_antisymm M N h h' := by
    rcases weight_le_of_reflTransGen h with h1 | h1
    · exact h1
    · rcases weight_le_of_reflTransGen h' with h2 | h2
      · exact h2.symm
      · exact absurd (h1.trans h2) (lt_irrefl _)

theorem Triangulation.le_iff {M N : Triangulation m} :
    M ≤ N ↔ Relation.ReflTransGen IsUpFlip M N := Iff.rfl

theorem IsUpFlip.lt {M N : Triangulation m} (h : IsUpFlip M N) : M < N :=
  lt_of_le_of_ne (Relation.ReflTransGen.single h) fun h' => (h' ▸ h.weight_lt).false

/-! ### The graph of the associahedron -/

/-- The face of the associahedron that belongs to the set `N` of diagonals. -/
noncomputable def dissectionFace (N : Finset (Diagonal (m + 2))) : Set (Fin m → ℝ) :=
  tightFace (associahedron m) (fun p : Diagonal (m + 2) => coordSum (chordInterval m p.1))
    (fun p => tubeBound (intervals m) (chordInterval m p.1)) N

theorem exists_dissectionFace_eq_singleton (hm : 1 ≤ m) (M : Triangulation m) :
    ∃ v, dissectionFace M.1 = {v} :=
  ((tightSystem_associahedron hm).exists_eq_singleton_iff (fun _ h _ hM => h.mono hM) M.2.1).2
    (M.2.2.trans (affineDim_associahedron hm).symm)

/-- **The vertices of the associahedron are the triangulations.** -/
noncomputable def triangulationEquiv (hm : 1 ≤ m) :
    Triangulation m ≃ (associahedron m).extremePoints ℝ :=
  have hspec := fun M : Triangulation m => (exists_dissectionFace_eq_singleton hm M).choose_spec
  Equiv.ofBijective
    (fun M => ⟨(exists_dissectionFace_eq_singleton hm M).choose,
      (isFace_singleton_iff (isPolytope_associahedron m)).1
        (hspec M ▸ (tightSystem_associahedron hm).isFace_tightFace M.2.1)⟩)
    ⟨fun M N h => Subtype.ext ((tightSystem_associahedron hm).tightFace_injOn M.2.1 N.2.1
      ((hspec M).trans ((congrArg (fun x => {x.1}) h).trans (hspec N).symm))), fun v => by
      obtain ⟨N, hN, hF⟩ := (tightSystem_associahedron hm).exists_tightFace_eq
        ((isFace_singleton_iff (isPolytope_associahedron m)).2 v.2) (singleton_nonempty v.1)
      have hc := ((tightSystem_associahedron hm).exists_eq_singleton_iff
        (fun _ h _ hM => h.mono hM) hN).1 ⟨_, hF⟩
      rw [affineDim_associahedron hm] at hc
      exact ⟨⟨N, hN, hc⟩, Subtype.ext (singleton_injective ((hspec ⟨N, hN, hc⟩).symm.trans hF))⟩⟩

theorem dissectionFace_triangulation (hm : 1 ≤ m) (M : Triangulation m) :
    dissectionFace M.1 = {(triangulationEquiv hm M : Fin m → ℝ)} :=
  (exists_dissectionFace_eq_singleton hm M).choose_spec

/-- **The edges of the associahedron are the flips**: the vertices of two triangulations are joined by
an edge if and only if one of the triangulations is obtained from the other by a flip. -/
theorem graph_associahedron_adj_iff (hm : 1 ≤ m) (M N : Triangulation m) :
    (graph (associahedron m)).Adj (triangulationEquiv hm M) (triangulationEquiv hm N) ↔
      IsUpFlip M N ∨ IsUpFlip N M := by
  rw [graph_adj, (triangulationEquiv hm).injective.ne_iff]
  constructor
  · rintro ⟨hne, hF⟩
    rw [(tightSystem_associahedron hm).isFace_segment_iff (fun _ h _ hM => h.mono hM) M.2.1 N.2.1
      (fun h => hne (Subtype.ext h)) (dissectionFace_triangulation hm M)
      (dissectionFace_triangulation hm N), affineDim_associahedron hm,
      card_inter_add_one_iff hm hne] at hF
    exact hF
  · intro h
    have hne : M ≠ N := h.elim (fun h => h.lt.ne) fun h => h.lt.ne'
    refine ⟨hne, ?_⟩
    rw [(tightSystem_associahedron hm).isFace_segment_iff (fun _ h _ hM => h.mono hM) M.2.1 N.2.1
      (fun h => hne (Subtype.ext h)) (dissectionFace_triangulation hm M)
      (dissectionFace_triangulation hm N), affineDim_associahedron hm,
      card_inter_add_one_iff hm hne]
    exact h

end TopComb.Polytopes
