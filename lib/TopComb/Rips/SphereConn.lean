module

public import TopComb.Rips.Basic
public import TopComb.Rips.Critical.ProjectivePacking
public import TopComb.Connectivity.CompactSubsets
public import TopComb.Connectivity.CliqueConn
public import TopComb.Nerve.Polyhedron
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

@[expose] public section

/-!
# Connectivity of Vietoris–Rips complexes of spheres near the diameter

* `TopComb.Rips.exists_margin`: if no `m` closed balls of radius `δ` cover `Sⁿ` (`n ≥ 1`), there is
  `ε > 0` such that every `m` points have a point at angle more than `δ + ε` from all of them and
  less than `π - ε` from all of them.
* `TopComb.Rips.exists_pos_not_cover`: for `n ≥ 1` and every `m`, no `m` closed balls of some
  radius `δ > 0` cover `Sⁿ`; with the two bounds of Adams–Bush–Virk this gives their Corollary 1.3
  (the connectivity of `VR(Sⁿ; r)` is unbounded as `r → π`).
* `TopComb.Rips.isConnBelow_vr_sphere`: **the lower bound of Adams–Bush–Virk** for the closed
  complex: if no `m` closed balls of radius `δ` cover `Sⁿ`, the Vietoris–Rips complex
  `VR(Sⁿ; π - δ)` of the whole sphere is `(⌊m/2⌋ - 1)`-connected. H. Adams, J. Bush, Ž. Virk,
  *The connectivity of Vietoris–Rips complexes of spheres*, arXiv:2407.15818, Theorem 1.1, proved
  for the open complex `VR_<(Sⁿ; π - δ)`. Every `m` vertices `S` of a finite set `W ⊇ -N` of
  vertices, `N` a fine net, have a common neighbour in `W`: the antipode of a net point near a
  point far from `S`. Meshulam's theorem (`TopComb.isConnBelow_cliqueCx_meshulam`) makes the full
  subcomplex on `W` highly connected, and every compact subset of the realization lies in such a
  full subcomplex.
-/

noncomputable section

open Set Topology TopologicalSpace AbstractSimplicialComplex
open scoped Topology.Homotopy unitInterval

namespace TopComb

namespace Rips

open Examples Real

variable {n : ℕ}

theorem continuous_θ_left (y : S n) : Continuous fun z : S n => θ z y :=
  (cont y).congr fun z => comm y z

/-- Points at angle `π` are antipodal. -/
theorem eq_neg_of_pi_le {x y : S n} (h : π ≤ θ x y) : x = -y := by
  have h0 : θ x (-y) = 0 := by
    have hπ : θ x y ≤ π := InnerProductGeometry.angle_le_pi x.val y.val
    rw [neg_right]
    linarith
  rw [angle_formula, Real.arccos_eq_zero] at h0
  have hle : inner ℝ x.val (-y).val ≤ 1 := by
    have := real_inner_le_norm x.val (-y).val
    rwa [unit, unit, one_mul] at this
  exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (unit x) (unit (-y))).1 (le_antisymm hle h0))

/-- In `Sⁿ`, `n ≥ 1`, a nonempty open set is not contained in a finite set. -/
theorem exists_mem_notMem (hn : 1 ≤ n) {U : Set (S n)} (hU : IsOpen U) (hne : U.Nonempty)
    (F : Finset (S n)) : ∃ z ∈ U, z ∉ F := by
  by_contra hc
  push Not at hc
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1)
  have : ConnectedSpace (S n) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 zero_le_one)
  have hfin : U.Finite := F.finite_toSet.subset hc
  have huniv : U = univ := (IsClopen.eq_univ ⟨hfin.isClosed, hU⟩ hne)
  have : Finite (S n) := Set.finite_univ_iff.mp (huniv ▸ hfin)
  obtain ⟨x⟩ := sphere_nonempty n
  have hsub := isPreconnected_univ (α := S n).subsingleton (mem_univ x) (mem_univ (-x))
  have hθ : θ x (-x) = π := by rw [neg_right, self, sub_zero]
  rw [← hsub, self] at hθ
  exact pi_pos.ne hθ

/-- If no `m` closed balls of radius `δ` cover `Sⁿ`, `n ≥ 1`, every `m` points have a point at
angle more than `δ` from each of them and antipodal to none of them. -/
theorem exists_far_not_antipodal (hn : 1 ≤ n) {m : ℕ} {δ : ℝ}
    (h : ∀ f : Fin m → S n, ∃ z, ∀ i, δ < θ z (f i)) (f : Fin m → S n) :
    ∃ z, ∀ i, δ < θ z (f i) ∧ θ z (f i) < π := by
  classical
  obtain ⟨z₀, hz₀⟩ := h f
  have hU : IsOpen (⋂ i, {z : S n | δ < θ z (f i)}) :=
    isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_θ_left _)
  obtain ⟨z, hz, hzF⟩ := exists_mem_notMem hn hU ⟨z₀, mem_iInter.2 hz₀⟩
    (Finset.univ.image fun i => -f i)
  refine ⟨z, fun i => ⟨mem_iInter.1 hz i, lt_of_not_ge fun hπ => hzF ?_⟩⟩
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, (eq_neg_of_pi_le hπ).symm⟩

/-- The configurations of `m` points with no point at angle more than `δ + 1/(j+1)` and less
than `π - 1/(j+1)` from all of them. -/
private def badSet (n m : ℕ) (δ : ℝ) (j : ℕ) : Set (Fin m → S n) :=
  ⋂ z : S n, ⋃ i : Fin m,
    ({f | θ z (f i) ≤ δ + 1 / ((j : ℝ) + 1)} ∪ {f | π - 1 / ((j : ℝ) + 1) ≤ θ z (f i)})

private theorem mem_badSet {m : ℕ} {δ : ℝ} {j : ℕ} {f : Fin m → S n} :
    f ∈ badSet n m δ j ↔ ∀ z, ∃ i, θ z (f i) ≤ δ + 1 / ((j : ℝ) + 1) ∨
      π - 1 / ((j : ℝ) + 1) ≤ θ z (f i) := by
  simp only [badSet, mem_iInter, mem_iUnion, mem_union, mem_ofPred_eq]

private theorem isClosed_badSet (m : ℕ) (δ : ℝ) (j : ℕ) : IsClosed (badSet n m δ j) :=
  isClosed_iInter fun z => isClosed_iUnion_of_finite fun i =>
    (isClosed_le ((cont z).comp (continuous_apply i)) continuous_const).union
      (isClosed_le continuous_const ((cont z).comp (continuous_apply i)))

private theorem one_div_succ_anti {j j' : ℕ} (h : j ≤ j') :
    1 / ((j' : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

private theorem antitone_badSet (m : ℕ) (δ : ℝ) : Antitone (badSet n m δ) := by
  intro j j' hjj' f hf
  rw [mem_badSet] at hf ⊢
  have hle := one_div_succ_anti hjj'
  intro z
  obtain ⟨i, hi | hi⟩ := hf z
  · exact ⟨i, Or.inl (by linarith)⟩
  · exact ⟨i, Or.inr (by linarith)⟩

/-- **A uniform margin.** If no `m` closed balls of radius `δ` cover `Sⁿ`, `n ≥ 1`, there is
`ε > 0` such that for all `m` points there is a point at angle more than `δ + ε` and less than
`π - ε` from each of them. -/
theorem exists_margin (hn : 1 ≤ n) {m : ℕ} {δ : ℝ}
    (h : ∀ f : Fin m → S n, ∃ z, ∀ i, δ < θ z (f i)) :
    ∃ ε > 0, ∀ f : Fin m → S n, ∃ z, ∀ i, δ + ε < θ z (f i) ∧ θ z (f i) < π - ε := by
  have hempty : (univ ∩ ⋂ j, badSet n m δ j) = ∅ := by
    rw [univ_inter, eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨z, hz⟩ := exists_far_not_antipodal hn h f
    have hJ : ∀ i, ∃ j : ℕ, 1 / ((j : ℝ) + 1) < min (θ z (f i) - δ) (π - θ z (f i)) := fun i =>
      exists_nat_one_div_lt (lt_min (by linarith [(hz i).1]) (by linarith [(hz i).2]))
    choose J hJ using hJ
    obtain ⟨i, hi⟩ := mem_badSet.1 (mem_iInter.1 hf (Finset.univ.sup J)) z
    have hle := one_div_succ_anti (Finset.le_sup (f := J) (Finset.mem_univ i))
    have := hJ i
    rcases hi with hi | hi
    · linarith [min_le_left (θ z (f i) - δ) (π - θ z (f i))]
    · linarith [min_le_right (θ z (f i) - δ) (π - θ z (f i))]
  obtain ⟨j, hj⟩ := isCompact_univ.elim_directed_family_closed (badSet n m δ)
    (isClosed_badSet m δ) (Set.disjoint_iff_inter_eq_empty.2 hempty)
    (antitone_badSet m δ).directed_ge
  refine ⟨1 / ((j : ℝ) + 1), by positivity, fun f => ?_⟩
  have hf : f ∉ badSet n m δ j := Set.disjoint_left.1 hj (mem_univ f)
  rw [mem_badSet] at hf
  push Not at hf
  exact hf

/-- **Small balls do not cover the sphere.** For `n ≥ 1` and every `m` there is `δ > 0` such that
no `m` closed balls of radius `δ` cover `Sⁿ`: `m + 1` points of `Sⁿ` at pairwise angles at least
`3δ` cannot share `m` balls of radius `δ`. -/
theorem exists_pos_not_cover (hn : 1 ≤ n) (m : ℕ) :
    ∃ δ > 0, ∀ f : Fin m → S n, ∃ z, ∀ i, δ < θ z (f i) := by
  classical
  have := infinite_projective hn
  obtain ⟨C, hC⟩ := Infinite.exists_subset_card_eq (RP n) (m + 1)
  obtain ⟨ε, hε, -, hP⟩ := exists_pos_packed C
  refine ⟨ε / 3, by positivity, fun f => ?_⟩
  by_contra hcon
  push Not at hcon
  choose g hg using fun c : C => hcon (rep c.1)
  have hinj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have h1 := hP a.1 a.2 b.1 b.2 fun h => hne (Subtype.ext h)
    have h2 : pdist a.1 b.1 ≤ θ (rep a.1) (rep b.1) := min_le_left _ _
    have h3 := triangle (rep a.1) (f (g a)) (rep b.1)
    have h4 := hg a
    have h5 := hg b
    rw [comm (f (g a))] at h3
    rw [hab] at h3 h4
    linarith
  have hcard := Fintype.card_le_of_injective g hinj
  simp [hC] at hcard

/-- The graph of the Vietoris–Rips complex of the sphere: distinct points at angle at most `r`. -/
def vrGraph (n : ℕ) (r : ℝ) : SimpleGraph (S n) where
  Adj x y := x ≠ y ∧ θ x y ≤ r
  symm := ⟨fun x y h => ⟨h.1.symm, (comm y x).le.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **The connectivity lower bound of Adams–Bush–Virk**, for the closed complex: if no `m` closed
balls of radius `δ` cover `Sⁿ` (`n ≥ 1`, `0 < δ ≤ π`), the Vietoris–Rips complex `VR(Sⁿ; π - δ)`
is `(⌊m/2⌋ - 1)`-connected. H. Adams, J. Bush, Ž. Virk, arXiv:2407.15818, Theorem 1.1 (for the
open complex). -/
theorem isConnBelow_vr_sphere (hn : 1 ≤ n) {m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π)
    (h : ∀ f : Fin m → S n, ∃ z, ∀ i, δ < θ z (f i)) :
    IsConnBelow (m / 2)
      (vr (whole n) (r := π - δ) (by linarith) (by linarith)).Realization := by
  classical
  set K := vr (whole n) (r := π - δ) (by linarith) (by linarith)
  obtain ⟨ε, hε, hz⟩ := exists_margin hn h
  obtain ⟨N, hN⟩ := finite_net n hε
  have : Nonempty (S n) := sphere_nonempty n
  have : Nonempty K.Realization := ⟨K.vertex (Classical.arbitrary _)⟩
  refine isConnBelow_of_isCompact_subset fun s hs => ?_
  obtain ⟨V, hV⟩ := K.exists_finset_support_subset_of_isCompact hs
  let W : Finset (S n) := V ∪ N.image fun x => -x
  have hle : CliqueConn.cliqueCx (vrGraph n (π - δ)) (W : Set (S n)) ≤
      K.toPreAbstractSimplicialComplex := by
    intro F hF
    refine ⟨hF.1, fun i hi j hj => ?_⟩
    change θ i j ≤ π - δ
    by_cases hij : i = j
    · rw [hij, self]
      linarith
    · exact (hF.2.2 hi hj hij).2
  refine ⟨poly K (CliqueConn.cliqueCx (vrGraph n (π - δ)) (W : Set (S n))), fun y hy => ?_, ?_⟩
  · obtain ⟨hne, hR⟩ : y.1.support.Nonempty ∧
        ∀ i ∈ y.1.support, ∀ j ∈ y.1.support, θ i j ≤ π - δ := K.support_mem y
    exact ⟨hne, fun v hv => Finset.mem_union_left _ (hV y hy hv),
      fun a ha b hb hab => ⟨hab, hR a ha b hb⟩⟩
  rw [← IsConnBelow.homeomorph_iff (Nerve.polyHomeomorph _ hle)]
  refine isConnBelow_cliqueCx_meshulam m W fun T _ hTc => ?_
  -- list `T` as `m` points
  let f : Fin m → S n := fun i =>
    if hi : i.1 < T.card then (T.equivFin.symm ⟨i.1, hi⟩ : S n) else Classical.arbitrary _
  have hf : ∀ t ∈ T, ∃ i, f i = t := fun t ht =>
    ⟨⟨T.equivFin ⟨t, ht⟩, lt_of_lt_of_le (T.equivFin ⟨t, ht⟩).2 hTc⟩, by
      simp [f, (T.equivFin ⟨t, ht⟩).2]⟩
  obtain ⟨z, hz⟩ := hz f
  obtain ⟨w, hwN, hwz⟩ := hN z
  refine ⟨-w, CliqueConn.mem_commonNbhd.2 ⟨Finset.mem_union_right _
    (Finset.mem_image.2 ⟨w, hwN, rfl⟩), fun t ht => ?_⟩⟩
  obtain ⟨i, rfl⟩ := hf t ht
  have h1 := triangle z w (f i)
  have h2 := triangle w z (f i)
  rw [comm z w] at h1
  obtain ⟨h3, h4⟩ := hz i
  refine ⟨fun he => ?_, ?_⟩
  · have h0 : θ (-w) (f i) = 0 := by rw [he, self]
    rw [neg_left] at h0
    linarith
  · rw [neg_left]
    linarith

end Rips

end TopComb
