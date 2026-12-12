module

public import TopComb.Rips.Critical.CriticalScale
public import TopComb.Rips.Critical.GeoSphere
public import TopComb.Rips.Coindex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected

@[expose] public section

/-! # Projective packings and upper bounds on the critical scale -/

noncomputable section
namespace TopComb.Rips

open TopComb TopComb.Examples Set Real

/-- Projective angular distance strictly separates distinct lines. -/
theorem pdist_pos_of_ne {n : ℕ} {x y : RP n} (hne : x ≠ y) : 0 < Rips.pdist x y := by
  have separate (u v : Sphere n) (h : u ≠ v) : 0 < Rips.θ u v :=
    lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _)
      (fun h0 => h ((GeoSphere.theta_eq_zero_iff _ _).mp h0.symm))
  apply lt_min
  · apply separate
    intro h
    exact hne (by simpa [Rips.rep_proj] using congrArg (projection n) h)
  · apply separate
    intro h
    have he := congrArg (projection n) h
    rw [show projection n (-Rips.rep y) = projection n (Rips.rep y) from
      (projectiveDoubleCover n).deck _,Rips.rep_proj,Rips.rep_proj] at he
    exact hne he

/-- Positive-dimensional projective space contains arbitrarily many distinct points. -/
theorem infinite_projective {n : ℕ} (hn : 1≤n) : Infinite (RP n) := by
  classical
  obtain ⟨x⟩ := sphere_nonempty n
  let : Nontrivial (Sphere n) := ⟨⟨-x,x,(projectiveDoubleCover n).free x⟩⟩
  let : PathConnectedSpace (Sphere n) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]; norm_cast; omega)
      (0 : EuclideanSpace ℝ (Fin (n+1))) zero_le_one)
  let : Infinite (Sphere n) := PreconnectedSpace.infinite
  apply not_finite_iff_infinite.mp
  intro hfin
  have small := (Set.finite_range (Rips.rep (d := n))).union
    (Set.finite_range (fun y : RP n => -Rips.rep y))
  apply (Set.infinite_univ : (Set.univ : Set (Sphere n)).Infinite)
  apply small.subset
  intro p _
  rcases Rips.rep_of p with h | h
  · exact Or.inl ⟨projection n p,h⟩
  · exact Or.inr ⟨projection n p,by simp [h]⟩

/-- A finite subset of projective space is separated by some positive angular distance. -/
theorem exists_pos_packed {n : ℕ} (C : Finset (RP n)) :
    ∃ δ : ℝ, 0<δ ∧ δ≤π ∧ Rips.Packed δ C := by
  classical
  let pairs := (C ×ˢ C).filter fun p => p.1 ≠ p.2
  let values := insert π (pairs.image fun p => Rips.pdist p.1 p.2)
  have hne : values.Nonempty := Finset.insert_nonempty _ _
  refine ⟨values.min' hne,?_,Finset.min'_le _ _ (Finset.mem_insert_self _ _),?_⟩
  · have pos (t : ℝ) (ht : t ∈ values) : 0 < t := by
      rcases Finset.mem_insert.mp ht with rfl | hm
      · exact pi_pos
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
        exact pdist_pos_of_ne (Finset.mem_filter.mp hp).2
    exact pos _ (values.min'_mem hne)
  · intro x hx y hy hxy
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩,rfl⟩))

/-- A separated set of k+1 projective points gives an equivariant sphere of
dimension k in the Rips complex at radius π−δ. -/
theorem coindex_of_packed {n k : ℕ} {δ : ℝ} (hδ : 0<δ) (hπ : δ≤π)
    (C : Finset (RP n)) (hC : Rips.Packed δ C) (size : k+1 ≤ C.card) :
    CoindexGE (Rips.action (Rips.whole n) (show π-δ<π by linarith) (sub_nonneg.mpr hπ)) k := by
  have large : C.card ≤ Rips.packing n δ := le_csSup (Rips.packed_bdd n hδ) ⟨C,hC,rfl⟩
  have hc := Rips.packing_coindex n (show π-δ<π by linarith) (sub_nonneg.mpr hπ)
  apply coindexGE_of_le hc
  rw [show π-(π-δ)=δ by ring]
  omega

/-- The packing estimate of Remark 5.6 of arXiv:2301.00246 at a specified separation. -/
theorem cnk_le_of_packed {n k : ℕ} {δ : ℝ} (hδ : 0<δ) (hπ : δ≤π)
    (C : Finset (RP n)) (hC : Rips.Packed δ C) (size : k+1 ≤ C.card) : cnk n k ≤ π-δ :=
  cnk_le_of_coindex (sub_nonneg.mpr hπ) (by linarith) (coindex_of_packed hδ hπ C hC size)

/-- Remark 5.6 of arXiv:2301.00246. Every critical scale of a positive-dimensional sphere is
strictly below π. -/
theorem cnk_lt_pi {n k : ℕ} (hn : 1≤n) : cnk n k < π := by
  let := infinite_projective hn
  obtain ⟨C,card⟩ := Finset.exists_card_eq (α := RP n) (k+1)
  obtain ⟨δ,hδ,hπ,hC⟩ := exists_pos_packed C
  exact (cnk_le_of_packed hδ hπ C hC card.ge).trans_lt (by linarith)

end TopComb.Rips
