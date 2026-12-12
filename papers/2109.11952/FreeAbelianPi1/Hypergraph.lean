module

public import PaperLib.Combinatorics.Configuration.SylvesterGallaiRank
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp

/-!
# A Sylvester–Gallai theorem for planar hypergraphs (Theorem 3.19)

A *planar hypergraph* on a finite set `F` of pairwise non-collinear nonzero vectors has edges
`e i ⊆ F`, `i : ι` (repetitions allowed), each consisting of three vectors spanning a plane, and is
sparse: for every `L ⊆ F` spanning a plane, at most `|L| − 1` edges lie in `L`
(`IsPlanarHypergraph`).

Theorem 3.19: for `λ > 0` and `F ≠ ∅` some `F' ⊆ F` contains all but fewer than `λ|F|` edges and
spans a subspace of dimension at most `13|F| / λ`. As in the paper, vertices of degree less than
`λ` are removed repeatedly (`exists_peel`); in what remains every vertex `u` of degree `deg u` has
at least `deg u` neighbours (`deg_le_card_nbrs`, by grouping the edges at `u` by the plane they
span), so the remaining vectors form a `δ`-linear Sylvester–Gallai configuration with
`δ = λ / |F|`. The dimension bound `13 / δ` for such configurations is the theorem of Dvir, Saraf
and Wigderson (vendored from PaperLib,
`PaperLib.Configuration.dvir_saraf_wigderson_linear_sg_finrank_le`); the paper uses the affine
bound `12 / δ` of its reference [11].

## Main results

* `FreeAbelianPi1.theorem_3_19`: Theorem 3.19, with the constant `13`.
* `FreeAbelianPi1.theorem_3_19_le`: the same with at most `λ|F|` edges outside `F'`, for every
  `F`.
-/

@[expose] public section

namespace FreeAbelianPi1

open Module Submodule

variable (K : Type*) [Field K] {E : Type*} [AddCommGroup E] [Module K E] {ι : Type*} [Fintype ι]
  [DecidableEq E]

/-- A planar hypergraph: Theorem 3.19's hypotheses on the points `F` and the edges `e i`. -/
structure IsPlanarHypergraph (F : Finset E) (e : ι → Finset E) : Prop where
  ne_zero : ∀ u ∈ F, u ≠ 0
  not_collinear : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∀ c : K, u ≠ c • v
  subset : ∀ i, e i ⊆ F
  card_eq : ∀ i, (e i).card = 3
  finrank_eq : ∀ i, finrank K (span K (e i : Set E)) = 2
  sparse : ∀ L ⊆ F, finrank K (span K (L : Set E)) = 2 →
    (Finset.univ.filter fun i => e i ⊆ L).card + 1 ≤ L.card

variable {K}

/-- The number of edges inside `G` that contain `u`. -/
def deg (e : ι → Finset E) (G : Finset E) (u : E) : ℕ :=
  (Finset.univ.filter fun i => u ∈ e i ∧ e i ⊆ G).card

/-- The neighbours of `u` in `G`: the other vertices of the edges inside `G` that contain `u`. -/
def nbrs (e : ι → Finset E) (G : Finset E) (u : E) : Finset E :=
  G.filter fun v => v ≠ u ∧ ∃ i, e i ⊆ G ∧ u ∈ e i ∧ v ∈ e i

omit [AddCommGroup E] in
/-- Removing vertices of degree less than `λ` one at a time. Each removed vertex takes fewer than
`λ` edges with it, so the bound is strict unless no vertex is removed. -/
theorem exists_peel [DecidableEq ι] (e : ι → Finset E) (lam : ℝ) (G : Finset E) :
    ∃ G' ⊆ G, (∀ u ∈ G', lam ≤ deg e G' u) ∧
      ((Finset.univ.filter fun i => e i ⊆ G ∧ ¬ e i ⊆ G').card : ℝ) ≤ lam * (G \ G').card ∧
      (G' = G ∨
        ((Finset.univ.filter fun i => e i ⊆ G ∧ ¬ e i ⊆ G').card : ℝ) < lam * (G \ G').card) := by
  induction G using Finset.strongInduction with
  | H G ih =>
    by_cases h : ∀ u ∈ G, lam ≤ deg e G u
    · refine ⟨G, subset_rfl, h, ?_, Or.inl rfl⟩
      simp
    simp only [not_forall, not_le] at h
    obtain ⟨u, hu, hdeg⟩ := h
    obtain ⟨G', hG', hdeg', hcount, -⟩ := ih (G.erase u) (Finset.erase_ssubset hu)
    suffices hlt : ((Finset.univ.filter fun i => e i ⊆ G ∧ ¬ e i ⊆ G').card : ℝ) <
        lam * (G \ G').card from
      ⟨G', hG'.trans (Finset.erase_subset u G), hdeg', hlt.le, Or.inr hlt⟩
    have hsub : (Finset.univ.filter fun i => e i ⊆ G ∧ ¬ e i ⊆ G') ⊆
        (Finset.univ.filter fun i => u ∈ e i ∧ e i ⊆ G) ∪
          (Finset.univ.filter fun i => e i ⊆ G.erase u ∧ ¬ e i ⊆ G') := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hui : u ∈ e i
      · exact Or.inl ⟨Finset.mem_univ _, hui, hi.1⟩
      · refine Or.inr ⟨Finset.mem_univ _, fun x hx => Finset.mem_erase.mpr ⟨?_, hi.1 hx⟩, hi.2⟩
        rintro rfl
        exact hui hx
    have huG' : u ∉ G' := fun h => by simpa using hG' h
    have hdiff : G \ G' = insert u (G.erase u \ G') := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hx'⟩
        by_cases hxu : x = u
        · exact Or.inl hxu
        · exact Or.inr ⟨⟨hxu, hx⟩, hx'⟩
      · rintro (rfl | ⟨⟨-, hx⟩, hx'⟩)
        · exact ⟨hu, huG'⟩
        · exact ⟨hx, hx'⟩
    have hcard : ((G \ G').card : ℝ) = (G.erase u \ G').card + 1 := by
      rw [hdiff, Finset.card_insert_of_notMem (by simp)]
      push_cast
      ring
    calc ((Finset.univ.filter fun i => e i ⊆ G ∧ ¬ e i ⊆ G').card : ℝ)
        ≤ ((Finset.univ.filter fun i => u ∈ e i ∧ e i ⊆ G) ∪
          (Finset.univ.filter fun i => e i ⊆ G.erase u ∧ ¬ e i ⊆ G')).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (deg e G u : ℝ) + (Finset.univ.filter fun i => e i ⊆ G.erase u ∧ ¬ e i ⊆ G').card := by
          exact_mod_cast Finset.card_union_le _ _
      _ < lam * (G \ G').card := by
          rw [hcard]
          linarith

variable {F : Finset E} {e : ι → Finset E}

theorem IsPlanarHypergraph.finrank_pair (hH : IsPlanarHypergraph K F e) {u v : E} (hu : u ∈ F)
    (hv : v ∈ F) (huv : u ≠ v) : finrank K (span K ({u, v} : Set E)) = 2 := by
  have hli : LinearIndepOn K id ({u, v} : Set E) :=
    (linearIndepOn_pair_iff id huv (hH.ne_zero u hu)).mpr fun c h =>
      hH.not_collinear v hv u hu (Ne.symm huv) c h.symm
  have := finrank_span_finset_eq_card (R := K) (s := {u, v}) (by simpa using hli)
  rw [Finset.card_pair huv, Finset.coe_pair] at this
  exact this

/-- The plane of an edge through two of its vertices. -/
theorem IsPlanarHypergraph.span_eq (hH : IsPlanarHypergraph K F e) (i : ι) {u v : E}
    (hu : u ∈ e i) (hv : v ∈ e i) (huv : u ≠ v) :
    span K ({u, v} : Set E) = span K (e i : Set E) := by
  have hle : span K ({u, v} : Set E) ≤ span K (e i : Set E) := by
    refine span_le.mpr ?_
    rintro x (rfl | rfl)
    · exact subset_span hu
    · exact subset_span hv
  have : FiniteDimensional K (span K (e i : Set E)) :=
    FiniteDimensional.span_finset K (e i)
  exact eq_of_le_of_finrank_eq hle (by
    rw [hH.finrank_pair (hH.subset i hu) (hH.subset i hv) huv, hH.finrank_eq i])

/-- In a planar hypergraph every vertex has at least as many neighbours as edges. -/
theorem IsPlanarHypergraph.deg_le_card_nbrs (hH : IsPlanarHypergraph K F e) {G : Finset E}
    (hG : G ⊆ F) (u : E) : deg e G u ≤ (nbrs e G u).card := by
  classical
  let A := Finset.univ.filter fun i => u ∈ e i ∧ e i ⊆ G
  let planes := A.image fun i => span K (e i : Set E)
  -- the vertices of the edges at `u` in the plane `P`, besides `u`
  let N : Submodule K E → Finset E := fun P => (nbrs e G u).filter (· ∈ P)
  have hA : deg e G u = ∑ P ∈ planes, (A.filter fun i => span K (e i : Set E) = P).card :=
    Finset.card_eq_sum_card_image _ _
  have hP : ∀ P ∈ planes, (A.filter fun i => span K (e i : Set E) = P).card ≤ (N P).card := by
    intro P hP
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hP
    have hi₀' := (Finset.mem_filter.mp hi₀).2
    let U := insert u (N (span K (e i₀ : Set E)))
    have huN : u ∉ N (span K (e i₀ : Set E)) := by simp [N, nbrs]
    have hsubU : ∀ i ∈ A.filter fun i => span K (e i : Set E) = span K (e i₀ : Set E),
        e i ⊆ U := by
      intro i hi x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hi
      by_cases hxu : x = u
      · exact hxu ▸ Finset.mem_insert_self u _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨hi.1.2 hx, hxu, i, hi.1.2, hi.1.1, hx⟩
        · rw [← hi.2]
          exact subset_span hx
    have hUF : U ⊆ F := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hG (hi₀'.2 hi₀'.1)
      · exact hG (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hUspan : span K (U : Set E) = span K (e i₀ : Set E) := by
      refine le_antisymm (span_le.mpr ?_) (span_mono (hsubU i₀ (Finset.mem_filter.mpr ⟨hi₀, rfl⟩)))
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact subset_span hi₀'.1
      · exact (Finset.mem_filter.mp hx).2
    have hsp := hH.sparse U hUF (by rw [hUspan, hH.finrank_eq i₀])
    rw [Finset.card_insert_of_notMem huN] at hsp
    calc (A.filter fun i => span K (e i : Set E) = span K (e i₀ : Set E)).card
        ≤ (Finset.univ.filter fun i => e i ⊆ U).card :=
          Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsubU i hi⟩
      _ ≤ (N (span K (e i₀ : Set E))).card := by omega
  have hdisj : (planes : Set (Submodule K E)).PairwiseDisjoint N := by
    intro P hP Q hQ hPQ
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvP hvQ
    simp only [N, nbrs, Finset.mem_filter] at hvP hvQ
    obtain ⟨⟨hvG, hvu, i, hiG, hui, hvi⟩, hvP⟩ := hvP
    have key : ∀ R ∈ planes, v ∈ R → R = span K ({u, v} : Set E) := by
      intro R hR hvR
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hR
      have hj' := (Finset.mem_filter.mp hj).2
      have : FiniteDimensional K (span K (e j : Set E)) := FiniteDimensional.span_finset K (e j)
      refine (eq_of_le_of_finrank_eq (span_le.mpr ?_) ?_).symm
      · rintro x (rfl | rfl)
        · exact subset_span hj'.1
        · exact hvR
      · rw [hH.finrank_pair (hH.subset j hj'.1) (hG hvG) (Ne.symm hvu), hH.finrank_eq j]
    exact hPQ ((key P hP hvP).trans (key Q hQ hvQ.2).symm)
  calc deg e G u = ∑ P ∈ planes, (A.filter fun i => span K (e i : Set E) = P).card := hA
    _ ≤ ∑ P ∈ planes, (N P).card := Finset.sum_le_sum hP
    _ = (planes.biUnion N).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (nbrs e G u).card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr fun P _ => Finset.filter_subset _ _)

variable [CharZero K]

/-- The dimension bound of Theorem 3.19 for a set `G ⊆ F` in which every vertex has degree at
least `λ`. -/
theorem IsPlanarHypergraph.finrank_le (hH : IsPlanarHypergraph K F e) {lam : ℝ} (hlam : 0 < lam)
    {G : Finset E} (hGF : G ⊆ F) (hdeg : ∀ u ∈ G, lam ≤ deg e G u) :
    (finrank K (span K (G : Set E)) : ℝ) ≤ 13 * F.card / lam := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · have h0 : finrank K (span K ((∅ : Finset E) : Set E)) = 0 := by simp
    rw [h0, Nat.cast_zero]
    positivity
  have hnbrs : ∀ u ∈ G, lam ≤ (nbrs e G u).card := fun u hu =>
    (hdeg u hu).trans (by exact_mod_cast hH.deg_le_card_nbrs hGF u)
  have hnbrs_le : ∀ u ∈ G, ((nbrs e G u).card : ℝ) ≤ G.card - 1 := by
    intro u hu
    have : nbrs e G u ⊆ G.erase u := fun v hv => by
      simp only [nbrs, Finset.mem_filter] at hv
      exact Finset.mem_erase.mpr ⟨hv.2.1, hv.1⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem hu] at this
    have h1 : 1 ≤ G.card := Finset.card_pos.mpr ⟨u, hu⟩
    rw [← Nat.cast_one, ← Nat.cast_sub h1]
    exact_mod_cast this
  have hGcard : (G.card : ℝ) ≤ F.card := by exact_mod_cast Finset.card_le_card hGF
  have hFpos : (0 : ℝ) < F.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨u₀, hGF hu₀⟩
  set δ := lam / F.card with hδ
  have hδ0 : 0 < δ := div_pos hlam hFpos
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one hFpos]
    linarith [hnbrs u₀ hu₀, hnbrs_le u₀ hu₀]
  have hSG : PaperLib.Configuration.IsDeltaLinearSGConfig K δ G := by
    refine PaperLib.Configuration.isDeltaLinearSGConfig_iff.mpr ⟨fun u hu => hH.ne_zero u (hGF hu),
      fun u hu v hv huv => hH.not_collinear u (hGF hu) v (hGF hv) huv, fun u hu => ?_⟩
    refine ⟨nbrs e G u, Finset.filter_subset _ _, by simp [nbrs], ?_, ?_⟩
    · calc δ * ((G.card : ℝ) - 1) ≤ δ * F.card :=
            mul_le_mul_of_nonneg_left (by linarith) hδ0.le
        _ = lam := by rw [hδ]; field_simp
        _ ≤ _ := hnbrs u hu
    · intro v hv
      simp only [nbrs, Finset.mem_filter] at hv
      obtain ⟨-, hvu, i, hiG, hui, hvi⟩ := hv
      have h3 := hH.card_eq i
      obtain ⟨w, hw, hwu, hwv⟩ : ∃ w ∈ e i, w ≠ u ∧ w ≠ v := by
        by_contra hcon
        simp only [not_exists, not_and, not_not] at hcon
        have : e i ⊆ {u, v} := fun w hw => by
          by_cases hwu : w = u
          · simp [hwu]
          · simp [hcon w hw hwu]
        have := (Finset.card_le_card this).trans (Finset.card_le_two (a := u) (b := v))
        omega
      refine ⟨w, hiG hw, hwu, hwv, ?_⟩
      rw [hH.span_eq i hui hvi (Ne.symm hvu)]
      exact subset_span hw
  have := PaperLib.Configuration.dvir_saraf_wigderson_linear_sg_finrank_le hδ0 hδ1 hSG
  calc (finrank K (span K (G : Set E)) : ℝ) ≤ 13 / δ := this
    _ = 13 * F.card / lam := by rw [hδ]; field_simp

/-- Theorem 3.19 with `|E| − |E'| ≤ λ|V|`, which also holds for `V = ∅`. For a planar hypergraph
on `F` and `λ > 0` there is `F' ⊆ F` such that at most `λ|F|` edges do not lie in `F'` and `F'`
spans a subspace of dimension at most `13|F| / λ`. -/
theorem theorem_3_19_le (hH : IsPlanarHypergraph K F e) {lam : ℝ} (hlam : 0 < lam) :
    ∃ F' ⊆ F, ((Finset.univ.filter fun i => ¬ e i ⊆ F').card : ℝ) ≤ lam * F.card ∧
      (finrank K (span K (F' : Set E)) : ℝ) ≤ 13 * F.card / lam := by
  classical
  obtain ⟨G, hGF, hdeg, hcount, -⟩ := exists_peel e lam F
  refine ⟨G, hGF, ?_, hH.finrank_le hlam hGF hdeg⟩
  have : (Finset.univ.filter fun i => ¬ e i ⊆ G) =
      Finset.univ.filter fun i => e i ⊆ F ∧ ¬ e i ⊆ G := by
    ext i; simp [hH.subset i]
  rw [this]
  refine hcount.trans (mul_le_mul_of_nonneg_left ?_ hlam.le)
  exact_mod_cast Finset.card_le_card Finset.sdiff_subset

/-- **Theorem 3.19 of arXiv:2109.11952**, with the constant `13`. For a planar hypergraph on a
nonempty set `F` and `λ > 0` there is `F' ⊆ F` such that fewer than `λ|F|` edges do not lie in
`F'` and `F'` spans a subspace of dimension at most `13|F| / λ`. -/
theorem theorem_3_19 (hH : IsPlanarHypergraph K F e) (hF : F.Nonempty) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ F' ⊆ F, ((Finset.univ.filter fun i => ¬ e i ⊆ F').card : ℝ) < lam * F.card ∧
      (finrank K (span K (F' : Set E)) : ℝ) ≤ 13 * F.card / lam := by
  classical
  obtain ⟨G, hGF, hdeg, -, hcount⟩ := exists_peel e lam F
  refine ⟨G, hGF, ?_, hH.finrank_le hlam hGF hdeg⟩
  have : (Finset.univ.filter fun i => ¬ e i ⊆ G) =
      Finset.univ.filter fun i => e i ⊆ F ∧ ¬ e i ⊆ G := by
    ext i; simp [hH.subset i]
  rw [this]
  rcases hcount with rfl | hlt
  · have h0 : (Finset.univ.filter fun i => e i ⊆ G ∧ ¬ e i ⊆ G) = ∅ := by
      ext i; simp
    rw [h0, Finset.card_empty, Nat.cast_zero]
    exact mul_pos hlam (by exact_mod_cast hF.card_pos)
  · refine hlt.trans_le (mul_le_mul_of_nonneg_left ?_ hlam.le)
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset

end FreeAbelianPi1
