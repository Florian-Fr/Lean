module

public import GHSpheres.KatzInclusion
public import GHSpheres.ScaleConventions
public import TopComb.Nerve.MappingCylinder
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

@[expose] public section

/-!
# The hemispherical subcomplex for Remark 5.7

For a scale at least `π/2`, the inclusion of the hemispherical part of the Rips
complex in the nerve of all open hemispheres is a homotopy equivalence. The
carrier of a face is spanned by the points in all hemispheres containing it.
The nearest point to zero of the convex hull of the face, projected radially
to the sphere, is an apex for the carrier in either complex.
-/

noncomputable section
namespace GHSpheres.Katz

open TopComb TopComb.Nerve TopComb.Rips AbstractSimplicialComplex
open scoped RealInnerProductSpace ContinuousMap

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "K₂" => AbstractSimplicialComplex (S 2)

/-- Open hemisphere with pole `v`. -/
def cap (v : S 2) : Set (S 2) := {y | 0 < ⟪y.val, v.val⟫}

theorem self_mem_cap (v : S 2) : v ∈ cap v := by
  change 0 < ⟪v.val, v.val⟫
  rw [real_inner_self_eq_norm_sq, Rips.unit]
  norm_num

theorem cap_nonempty (v : S 2) : (cap v).Nonempty := ⟨v, self_mem_cap v⟩

theorem cap_open (v : S 2) : IsOpen (cap v) :=
  isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)

theorem cap_all : ⋃ i, cap i = Set.univ :=
  Set.eq_univ_of_forall fun v => Set.mem_iUnion.mpr ⟨v, self_mem_cap v⟩

/-- The complex of sets lying in a common open hemisphere. -/
def hemi : K₂ := nerve cap cap_nonempty

theorem mem_hemi {s : Finset (S 2)} :
    s ∈ hemi ↔ s.Nonempty ∧ ∃ y : S 2, ∀ v ∈ s, 0 < ⟪y.val, v.val⟫ := by
  unfold hemi
  rw [mem_nerve_iff]
  exact and_congr_right fun _ => exists_congr fun _ => Set.mem_iInter₂

private theorem pos_hull {s : Finset (S 2)} {p : E}
    (hp : p ∈ convexHull ℝ (Subtype.val '' (s : Set (S 2))))
    (y : S 2) (hy : ∀ v ∈ s, 0 < ⟪y.val, v.val⟫) : 0 < ⟪y.val, p⟫ := by
  apply convexHull_min _ (convex_halfSpace_gt (innerₗ E y.val).isLinear 0) hp
  rintro _ ⟨v, hv, rfl⟩
  exact hy v hv

/-- The nearest point to the origin of the hull projects to a pole lying in
every open hemisphere that contains the original face. -/
theorem hemisphere_pole {s : Finset (S 2)} (hs : s.Nonempty)
    (h : (0 : E) ∉ convexHull ℝ (Subtype.val '' (s : Set (S 2)))) :
    ∃ x : S 2, (∀ v ∈ s, 0 < ⟪x.val, v.val⟫) ∧
      ∀ y : S 2, (∀ v ∈ s, 0 < ⟪y.val, v.val⟫) → 0 < ⟪y.val, x.val⟫ := by
  let T : Set E := Subtype.val '' (s : Set (S 2))
  have hne : T.Nonempty := hs.to_set.image _
  have hc : IsCompact (convexHull ℝ T) := (s.finite_toSet.image _).isCompact_convexHull ℝ
  obtain ⟨p, hp, he⟩ := exists_norm_eq_iInf_of_complete_convex
    (hne.mono (subset_convexHull ℝ T)) hc.isClosed.isComplete (convex_convexHull ℝ T) 0
  have hp0 : p ≠ 0 := by rintro rfl; exact h hp
  have hn := norm_pos_iff.mpr hp0
  have hk := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ T) hp).mp he
  refine ⟨⟨‖p‖⁻¹ • p, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hp0)⟩, ?_, ?_⟩
  · intro v hv
    have := hk v.val (subset_convexHull ℝ T ⟨v, hv, rfl⟩)
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at this
    simp only [real_inner_smul_left]
    exact mul_pos (inv_pos.mpr hn) (by nlinarith)
  · intro y hy
    simp only [real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hn) (pos_hull hp y hy)

/-- The complementary faces are precisely the finite supports spanning zero. -/
theorem notMem_hemi {s : Finset (S 2)} (hs : s.Nonempty) :
    s ∉ hemi ↔ (0 : E) ∈ convexHull ℝ (Subtype.val '' (s : Set (S 2))) := by
  constructor
  · intro hn
    by_contra h
    obtain ⟨x, hx, -⟩ := hemisphere_pole hs h
    exact hn (mem_hemi.mpr ⟨hs, x, hx⟩)
  · intro h hh
    obtain ⟨-, y, hy⟩ := mem_hemi.mp hh
    simpa using pos_hull h y hy

/-- The complex is closed under adjoining a vertex at acute angles to a face. -/
def AddsAcute (K : K₂) : Prop :=
  ∀ s ∈ K, ∀ x : S 2, (∀ v ∈ s, 0 < ⟪x.val, v.val⟫) → insert x s ∈ K

private def region (s : Finset (S 2)) : Set (S 2) :=
  {x | ∀ y : S 2, (∀ v ∈ s, 0 < ⟪y.val, v.val⟫) → 0 < ⟪y.val, x.val⟫}

private theorem region_mono {s t : Finset (S 2)} (hst : s ⊆ t) :
    region s ⊆ region t :=
  fun _ hx y hy => hx y (fun v hv => hy v (hst hv))

private theorem region_self (s : Finset (S 2)) : (s : Set (S 2)) ⊆ region s :=
  fun x hx _ hy => hy x hx

private theorem region_hemi {s t : Finset (S 2)} (hs : s ∈ hemi) (ht : t.Nonempty)
    (hts : (t : Set (S 2)) ⊆ region s) : t ∈ hemi := by
  obtain ⟨-, y, hy⟩ := mem_hemi.mp hs
  exact mem_hemi.mpr ⟨ht, y, fun v hv => hts hv y hy⟩

private def regionSub (K : K₂) (s : Finset (S 2)) :=
  fullSub K.toPreAbstractSimplicialComplex (region s)

private theorem regionSub_contractible (s : Finset (S 2)) (hs : s ∈ hemi)
    (K : K₂) (h : ∀ t ∈ K, ∀ x ∈ region s, (↑t : Set (S 2)) ⊆ region s →
      (∀ v ∈ t, 0 < ⟪x.val, v.val⟫) → insert x t ∈ K) :
    ContractibleSpace (Poly (regionSub K s)) := by
  have hne := (mem_hemi.mp hs).1
  obtain ⟨x, hx, hx'⟩ := hemisphere_pole hne (mt (notMem_hemi hne).mpr (not_not.mpr hs))
  have hr : x ∈ region s := hx'
  refine contractibleSpace_poly_top_of_isCone (v := x) ⟨⟨K.singleton_mem x, ?_⟩, ?_⟩
  · simpa using hr
  · intro t ht
    have htx (v) (hv : v ∈ t) : 0 < ⟪x.val, v.val⟫ := ht.2 hv x hx
    exact ⟨h t ht.1 x hr ht.2 htx, by simpa using Set.insert_subset hr ht.2⟩

/-- The inclusion of the hemispherical part into the nerve of all hemispheres
is a homotopy equivalence for any complex closed under acute extensions. -/
theorem hemi_inclusion {K : K₂} (h : AddsAcute K) :
    InclusionHomotopyEquiv (K ⊓ hemi).toPreAbstractSimplicialComplex
      hemi.toPreAbstractSimplicialComplex := by
  have hF (s : Finset (S 2)) (hs : s ∈ hemi) : ContractibleSpace (Poly (regionSub hemi s)) := by
    apply regionSub_contractible s hs
    intro t ht x hx hts _
    exact region_hemi hs (Finset.insert_nonempty _ _) (by simpa using Set.insert_subset hx hts)
  have hD (s : Finset (S 2)) (hs : s ∈ hemi) :
      ContractibleSpace (Poly (regionSub (K ⊓ hemi) s)) := by
    apply regionSub_contractible s hs
    intro t ht x hx hts ha
    exact ⟨h t ht.1 x ha,
      region_hemi hs (Finset.insert_nonempty _ _) (by simpa using Set.insert_subset hx hts)⟩
  obtain ⟨e, he⟩ := inclusion_of_carriers (show K ⊓ hemi ≤ hemi from inf_le_right)
    (regionSub (K ⊓ hemi)) (regionSub hemi)
    (fun _ _ => fullSub_le _ _) (fun _ _ => fullSub_le _ _)
    (fun _ _ _ ht => ⟨ht.1.2, ht.2⟩)
    (fun _ _ _ _ hst => fullSub_mono _ (region_mono hst))
    (fun _ _ _ _ hst => fullSub_mono _ (region_mono hst)) hD hF
    (fun s hs => ⟨hs, region_self s⟩) (fun s hs => ⟨hs, region_self s⟩)
  let i := (realizationHomeomorph (K ⊓ hemi)).symm
  refine ⟨(i.toHomotopyEquiv.trans e).trans (realizationHomeomorph hemi).toHomotopyEquiv, ?_⟩
  intro p
  change ((realizationHomeomorph hemi) (e.toFun (i p))).val = p.val
  rw [show e.toFun (i p) = realizationMap _ (i p) from congrFun he (i p)]
  apply Subtype.ext
  rw [realizationHomeomorph_val, realizationMap_val]
  have hval := realizationHomeomorph_val (K ⊓ hemi) (i p)
  rw [show realizationHomeomorph (K ⊓ hemi) (i p) = p from
    (realizationHomeomorph (K ⊓ hemi)).apply_symm_apply p] at hval
  exact hval.symm

private theorem addsAcute_flag (G : FlagComplex.Data (S 2)) (h : FlagComplex.Refl G)
    (ha : ∀ x y, 0 < ⟪x.val, y.val⟫ → G.R x y) :
    AddsAcute (FlagComplex.complex G h) := by
  intro s hs x hx
  refine ⟨Finset.insert_nonempty _ _, fun y hy z hz => ?_⟩
  rcases Finset.mem_insert.mp hy with rfl | hy' <;>
    rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact h _
  · exact ha _ _ (hx _ hz')
  · exact G.symm _ _ (ha _ _ (hx _ hy'))
  · exact hs.2 _ hy' _ hz'

variable {r : ℝ}

/-- At scale at least `π/2`, the Rips complex admits every acute extension. -/
theorem addsAcute_vr (hr : r < Real.pi) (h0 : 0 ≤ r) (h : Real.pi / 2 ≤ r) :
    AddsAcute (vr (whole 2) hr h0) := by
  apply addsAcute_flag _ (Rips.refl (whole 2) hr h0)
  intro x y hxy
  change θ x y ≤ r
  rw [angle_formula]
  exact (Real.arccos_le_pi_div_two.mpr hxy.le).trans h

/-- The same acute extensions are allowed for the strict Rips complex. -/
theorem addsAcute_strict (hr : r ≤ Real.pi) (h0 : 0 < r) (h : Real.pi / 2 ≤ r) :
    AddsAcute (FlagComplex.complex (strictGraph 2 hr) (strictGraph_refl 2 h0 hr)) := by
  apply addsAcute_flag _ (strictGraph_refl 2 h0 hr)
  intro x y hxy
  change θ x y < r
  rw [angle_formula]
  exact (Real.arccos_lt_pi_div_two.mpr hxy).trans_le h

end GHSpheres.Katz
