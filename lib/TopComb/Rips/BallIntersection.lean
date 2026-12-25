module

public import TopComb.Connectivity.CompactSubsets
public import TopComb.Connectivity.CliqueConn
public import TopComb.Index.Conn
public import TopComb.Nerve.Polyhedron
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.Topology.MetricSpace.Correspondence
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-!
# Connectivity of Vietoris–Rips complexes from intersections of balls

The Vietoris–Rips complex `VR(X; r)` of a metric space `X` has as its simplices the finite
nonempty subsets of `X` of diameter less than `r` (`AbstractSimplicialComplex.vietorisRipsComplex`,
the open convention).

* `TopComb.isConnBelow_cliqueCx_of_closedNbhd`: if every set of at most `m` vertices of `A` lies in
  the closed neighbourhood of a vertex of `A`, the clique complex on `A` is
  `(⌊m/2⌋ - 1)`-connected. The set `A` may be infinite, and the vertex may be one of the `m`
  vertices. This is Theorem 4 of J. A. Barmak's appendix to M. Farber, *Large simplicial complexes:
  universality, randomness, and ampleness* (2023), for clique complexes.
* `TopComb.Rips.isConnBelow_vietorisRips_of_balls`: if any `m` open balls of radius `r` in `X` have
  a common point, `VR(X; r)` is `(⌊m/2⌋ - 1)`-connected; for `m = 2k + 2` this is
  Corollary 4.4 of H. Adams, J. Bush, Ž. Virk, *The connectivity of
  Vietoris–Rips complexes of spheres*, arXiv:2407.15818
  (`TopComb.Rips.connGE_vietorisRips_of_balls`).
* `TopComb.Rips.connGE_vietorisRips_of_measure`: the same conclusion if every open ball of radius
  `r` has measure greater than `(2k + 1) / (2k + 2)` times the measure of `X`
  (Corollary 4.5 there).
* `TopComb.Rips.connGE_vietorisRips_of_correspondenceEGHDist_lt`: **the rigidity theorem** of the
  same paper (Theorem 6.1): if any `2k + 2` open balls of radius `ρ` in `M` have a common point and
  `d_GH(X, M) < (r - ρ) / 2`, then `VR(X; r)` is `k`-connected.
-/

noncomputable section

open Set TopologicalSpace AbstractSimplicialComplex Metric MeasureTheory
open scoped ENNReal

namespace TopComb

open CliqueConn NerveConn

section Clique

variable {β : Type} {Γ : SimpleGraph β} [DecidableEq β]

/-- **Clique complexes with common closed neighbours.** If for every set `S` of at most `m` vertices
of `A` there is a vertex `z` of `A` such that each vertex of `S` is equal or adjacent to `z`, the
clique complex on `A` is `(⌊m/2⌋ - 1)`-connected. The set `A` may be infinite. -/
theorem isConnBelow_cliqueCx_of_closedNbhd (m : ℕ) (A : Set β)
    (h : ∀ S : Finset β, (S : Set β) ⊆ A → S.card ≤ m → ∃ z ∈ A, ∀ s ∈ S, s ∈ cnbhd Γ z) :
    IsConnBelow (m / 2) (Nerve.Poly (cliqueCx Γ A)) := by
  classical
  induction m using Nat.strong_induction_on generalizing A with
  | _ m ih =>
  obtain ⟨a, ha, -⟩ := h ∅ (by simp) (Nat.zero_le _)
  have hne : Nonempty (Nerve.Poly (cliqueCx Γ A)) := nonempty_poly_cliqueCx ha
  by_cases hm : m / 2 = 0
  · rw [hm, isConnBelow_zero]
    exact hne
  have hsymm {x y : β} (hxy : x ∈ cnbhd Γ y) : y ∈ cnbhd Γ x :=
    hxy.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm
  refine isConnBelow_of_isCompact_subset fun s hs => ?_
  -- the compact set `s` lies in the full subcomplex on a finite set `V` of vertices
  obtain ⟨V, hV⟩ := exists_finset_support_subset_of_isCompact
    (hs.image continuous_subtype_val)
  let W : Finset β := insert a (V.filter (· ∈ A))
  have hWA : (W : Set β) ⊆ A := by
    intro x hx
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
    · exact ha
    · exact (Finset.mem_filter.1 hx).2
  let U : PreAbstractSimplicialComplex β := ⨆ v ∈ W, cliqueCx Γ (A ∩ cnbhd Γ v)
  have hU : IsConnBelow (m / 2) (Nerve.Poly U) := by
    refine isConnBelow_poly_biSup_of_antiRel (anti := fun _ _ => False)
      ⟨fun _ _ h => h, fun _ h => h, fun _ _ _ h => h.elim⟩ _ (fun _ _ h => h.elim) (m / 2) W
      (Or.inl ⟨a, Finset.mem_insert_self _ _, fun _ _ h => h⟩) fun J hJW hJ hJc _ => ?_
    rw [biInf_cliqueCx hJ]
    by_cases h1 : J.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
      have hvA : v ∈ A := hWA (Finset.mem_coe.2 (hJW (Finset.mem_singleton_self v)))
      refine isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _)
        (isCone_cliqueCx (d := v) ?_ fun x hx hxv => ?_) _
      · simpa using ⟨hvA, Or.inl rfl⟩
      · have hx' : x ∈ A ∩ cnbhd Γ v := by simpa using hx
        exact hx'.2.resolve_left hxv
    have hpos := hJ.card_pos
    refine (ih (m - J.card) (by omega) _ fun S hS hSc => ?_).mono (by omega)
    obtain ⟨z, hz, hzS⟩ := h (S ∪ J) (by
      rw [Finset.coe_union]
      refine union_subset (hS.trans fun x hx => ?_) ((Finset.coe_subset.2 hJW).trans hWA)
      obtain ⟨v, hv⟩ := hJ
      exact (mem_iInter₂.1 hx v hv).1) ((Finset.card_union_le S J).trans (by omega))
    exact ⟨z, mem_iInter₂.2 fun v hv => ⟨hz, hsymm (hzS v (Finset.mem_union_right _ hv))⟩,
      fun s hs => hzS s (Finset.mem_union_left _ hs)⟩
  have hUA : U ≤ cliqueCx Γ A := iSup₂_le fun v _ σ hσ =>
    ⟨hσ.1, hσ.2.1.trans inter_subset_left, hσ.2.2⟩
  have hsub : poly ⊤ U ⊆ poly ⊤ (cliqueCx Γ A) := fun x hx => hUA hx
  refine ⟨Subtype.val ⁻¹' poly ⊤ U, fun y hy => ?_, ?_⟩
  · have hyA := y.2
    obtain ⟨hyne, hysub, hyc⟩ := hyA
    obtain ⟨v, hv⟩ := hyne
    have hvW : v ∈ W := Finset.mem_insert_of_mem (Finset.mem_filter.2
      ⟨hV _ (mem_image_of_mem _ hy) hv, hysub hv⟩)
    refine (mem_biSup_finset (X := fun v => cliqueCx Γ (A ∩ cnbhd Γ v))).2
      ⟨v, hvW, ⟨v, hv⟩, fun x hx => ⟨hysub hx, ?_⟩, hyc⟩
    by_cases hxv : x = v
    · exact Or.inl hxv
    · exact Or.inr (hyc hx hv hxv)
  · refine (IsConnBelow.homeomorph_iff ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr ?_)) _).2 hU
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 hsub

end Clique

namespace Rips

variable {X : Type} [PseudoMetricSpace X]

/-- **Vietoris–Rips complexes of spaces whose balls intersect.** If any `m` open balls of radius
`r` in the nonempty space `X` have a common point, then `VR(X; r)` is `(⌊m/2⌋ - 1)`-connected.
H. Adams, J. Bush, Ž. Virk, arXiv:2407.15818, Corollary 4.4, for `m = 2k + 2`. -/
theorem isConnBelow_vietorisRips_of_balls [Nonempty X] {r : ℝ} (hr : 0 < r) {m : ℕ}
    (h : ∀ f : Fin m → X, ∃ z, ∀ i, z ∈ ball (f i) r) :
    IsConnBelow (m / 2) (vietorisRipsComplex X r hr).Realization := by
  classical
  let Γ : SimpleGraph X :=
    { Adj x y := x ≠ y ∧ dist x y < r
      symm := ⟨fun x y h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hcx : (vietorisRipsComplex X r hr).toPreAbstractSimplicialComplex = cliqueCx Γ univ := by
    refine SetLike.ext fun σ => ?_
    refine ⟨fun hσ => ⟨hσ.1, subset_univ _, fun x hx y hy hxy => ⟨hxy, hσ.2 x hx y hy⟩⟩,
      fun hσ => ⟨hσ.1, fun x hx y hy => ?_⟩⟩
    by_cases hxy : x = y
    · rw [hxy, dist_self]
      exact hr
    · exact (hσ.2.2 hx hy hxy).2
  rw [IsConnBelow.homeomorph_iff (Nerve.realizationHomeomorph _), hcx]
  refine isConnBelow_cliqueCx_of_closedNbhd m univ fun S _ hS => ?_
  let f : Fin m → X := fun i =>
    if hi : i.1 < S.card then (S.equivFin.symm ⟨i.1, hi⟩ : X) else Classical.arbitrary _
  obtain ⟨z, hz⟩ := h f
  refine ⟨z, mem_univ _, fun s hs => ?_⟩
  have hfs : f ⟨S.equivFin ⟨s, hs⟩, lt_of_lt_of_le (S.equivFin ⟨s, hs⟩).2 hS⟩ = s := by
    simp [f, (S.equivFin ⟨s, hs⟩).2]
  have hzs := hz ⟨S.equivFin ⟨s, hs⟩, lt_of_lt_of_le (S.equivFin ⟨s, hs⟩).2 hS⟩
  rw [hfs, mem_ball, dist_comm] at hzs
  by_cases hsz : s = z
  · exact Or.inl hsz
  · exact Or.inr ⟨hsz, hzs⟩

/-- **Corollary 4.4** of arXiv:2407.15818: if any `2k + 2`
open balls of radius `r` in the nonempty space `X` have a common point, then
`conn VR(X; r) ≥ k`. -/
theorem connGE_vietorisRips_of_balls [Nonempty X] {r : ℝ} (hr : 0 < r) {k : ℕ}
    (h : ∀ f : Fin (2 * k + 2) → X, ∃ z, ∀ i, z ∈ ball (f i) r) :
    ConnGE (vietorisRipsComplex X r hr).Realization k := by
  have hc := isConnBelow_vietorisRips_of_balls hr h
  rw [show (2 * k + 2) / 2 = k + 1 by omega] at hc
  exact (connGE_sub_one_iff.mpr hc).mono (by push_cast; omega)

/-- **Large balls** (arXiv:2407.15818, Corollary 4.5): if every open ball of radius `r` in the
nonempty space `X` has measure greater than `(2k + 1) / (2k + 2)` times the measure of `X`, then
`conn VR(X; r) ≥ k`. -/
theorem connGE_vietorisRips_of_measure [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) {r : ℝ} (hr : 0 < r) {k : ℕ}
    (h : ∀ x, ((2 * k + 1 : ℕ) : ℝ≥0∞) / ((2 * k + 2 : ℕ) : ℝ≥0∞) * μ univ < μ (ball x r)) :
    ConnGE (vietorisRipsComplex X r hr).Realization k := by
  refine connGE_vietorisRips_of_balls hr fun f => ?_
  have hfin : μ univ ≠ ∞ := by
    intro htop
    have h1 := h (Classical.arbitrary X)
    rw [htop, ENNReal.mul_top (by
      rw [ne_eq, ENNReal.div_eq_zero_iff, not_or]
      exact ⟨Nat.cast_ne_zero.2 (Nat.succ_ne_zero _), ENNReal.natCast_ne_top _⟩)] at h1
    exact not_top_lt h1
  have : IsFiniteMeasure μ := ⟨hfin.lt_top⟩
  by_contra hcon
  push Not at hcon
  have hcov : (univ : Set X) ⊆ ⋃ i, (ball (f i) r)ᶜ := fun z _ => by
    obtain ⟨i, hi⟩ := hcon z
    exact mem_iUnion.2 ⟨i, hi⟩
  have hle : μ.real univ ≤ ∑ i, μ.real (ball (f i) r)ᶜ :=
    (measureReal_mono hcov).trans (measureReal_iUnion_fintype_le _)
  have hN : (0 : ℝ) < 2 * k + 2 := by positivity
  have hball (i) : μ.real (ball (f i) r)ᶜ < μ.real univ / (2 * k + 2) := by
    rw [measureReal_compl isOpen_ball.measurableSet]
    have h1 := (ENNReal.toReal_lt_toReal (h (f i)).ne_top (measure_ne_top _ _)).2 (h (f i))
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast] at h1
    change _ * μ.real univ < μ.real _ at h1
    push_cast at h1
    have h2 : (2 * k + 1 : ℝ) / (2 * k + 2) * μ.real univ =
        μ.real univ - μ.real univ / (2 * k + 2) := by
      field_simp
      ring
    linarith
  have hlt : ∑ i, μ.real (ball (f i) r)ᶜ < ∑ _i : Fin (2 * k + 2), μ.real univ / (2 * k + 2) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hball i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  push_cast at hlt
  rw [mul_div_cancel₀ _ hN.ne'] at hlt
  exact absurd hle (not_le.2 hlt)

variable {M : Type*} [PseudoMetricSpace M]

/-- **Rigidity**, for any number `m` of balls: if any `m` open balls of radius `ρ` in the nonempty
space `M` have a common point and the Gromov–Hausdorff distance of `X` and `M` is less than
`(r - ρ) / 2`, then `VR(X; r)` is `(⌊m/2⌋ - 1)`-connected. -/
theorem isConnBelow_vietorisRips_of_correspondenceEGHDist_lt [Nonempty M] {ρ r : ℝ} (hr : 0 < r)
    {m : ℕ} (h : ∀ f : Fin m → M, ∃ z, ∀ i, z ∈ ball (f i) ρ)
    (hd : correspondenceEGHDist X M < ENNReal.ofReal ((r - ρ) / 2)) :
    IsConnBelow (m / 2) (vietorisRipsComplex X r hr).Realization := by
  have hd' : (⨅ (R : Set (X × M)) (_ : IsCorrespondence R), edistortion R) <
      ENNReal.ofReal (r - ρ) := by
    rw [correspondenceEGHDist_def, ENNReal.div_lt_iff (by simp) (by simp),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul' zero_le_two,
      div_mul_cancel₀ _ (two_ne_zero' ℝ)] at hd
    exact hd
  obtain ⟨R, hR⟩ := iInf_lt_iff.1 hd'
  obtain ⟨hRc, hRd⟩ := iInf_lt_iff.1 hR
  have : Nonempty X := ⟨(hRc.exists_left (Classical.arbitrary M)).choose⟩
  refine isConnBelow_vietorisRips_of_balls hr fun f => ?_
  choose g hg using fun i => hRc.exists_right (f i)
  obtain ⟨z, hz⟩ := h g
  obtain ⟨x, hx⟩ := hRc.exists_left z
  refine ⟨x, fun i => ?_⟩
  have h1 := abs_dist_sub_le_distortion hRd.ne_top hx (hg i)
  have h2 : distortion R < r - ρ := by
    rw [← ofReal_distortion hRd.ne_top] at hRd
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (distortion_nonneg R)).1 hRd
  have h3 := (abs_le.1 h1).2
  have h4 := mem_ball.1 (hz i)
  rw [mem_ball]
  dsimp only at h3
  linarith

/-- **The rigidity theorem** (H. Adams, J. Bush, Ž. Virk, arXiv:2407.15818, Theorem 6.1): if any
`2k + 2` open balls of radius `ρ` in the nonempty space `M` have a common point and the
Gromov–Hausdorff distance of `X` and `M` is less than `(r - ρ) / 2`, then `VR(X; r)` is
`k`-connected. The Gromov–Hausdorff distance is the one defined by correspondences; it is at most
the infimum of the Hausdorff distances over isometric embeddings in a common space
(`TopComb.correspondenceEGHDist_le_hausdorffEDist_range`). -/
theorem connGE_vietorisRips_of_correspondenceEGHDist_lt [Nonempty M] {ρ r : ℝ} (hr : 0 < r) {k : ℕ}
    (h : ∀ f : Fin (2 * k + 2) → M, ∃ z, ∀ i, z ∈ ball (f i) ρ)
    (hd : correspondenceEGHDist X M < ENNReal.ofReal ((r - ρ) / 2)) :
    ConnGE (vietorisRipsComplex X r hr).Realization k := by
  have hc := isConnBelow_vietorisRips_of_correspondenceEGHDist_lt hr h hd
  rw [show (2 * k + 2) / 2 = k + 1 by omega] at hc
  exact (connGE_sub_one_iff.mpr hc).mono (by push_cast; omega)

end Rips

end TopComb
