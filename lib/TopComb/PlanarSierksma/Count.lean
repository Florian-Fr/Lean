module

public import TopComb.PlanarSierksma.Singleton
public import TopComb.PlanarSierksma.Vertex
public import TopComb.PlanarSierksma.Birch

/-! # Four Tverberg partitions in general position

The cases in the proof of Theorem 2 of arXiv:2604.18485.
Without a deep input point at least four vertices are needed.
In the presence of a deep input point its two partitions can
be supplemented by those from two other vertices, unless the
region is a singleton and the three pairs give four partitions.
-/

@[expose] public section
noncomputable section
namespace TopComb.PlanarSierksma

open Finset Filter Topology

variable {ι : Type*} [Fintype ι] {p : ι → ℂ} {a b c d : ℂ}

private theorem off_line (hn : Fintype.card ι = 7) (hi : (interior (core p)).Nonempty)
    (h : a ≠ b) : ∃ c ∈ (core p).extremePoints ℝ, area a b c ≠ 0 := by
  by_contra! hno
  have hsub : core p ⊆ {z | area a b z = 0} := by
    have heq : Convex ℝ {z | area a b z = 0} := by
      convert (convex_side a b).inter (convex_side b a) using 1
      ext z
      simp [swap a b,le_antisymm_iff, and_comm]
    rw [← closure_convexHull_extremePoints (compact_core p hn) (convex_core _)]
    exact closure_minimal (convexHull_min (fun _ hm => hno _ hm) heq)
      (isClosed_eq (area_cont a b) continuous_const)
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := left_point h
  have hc : Continuous (fun t : ℝ => x + t • (y-x)) := by fun_prop
  have ht : Tendsto (fun t : ℝ => x + t • (y-x)) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  obtain ⟨t,hm,ht'⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hx)).and
    eventually_mem_nhdsWithin).exists
  have he : area a b (x + t • (y-x)) = 0 := hsub hm
  have he' : area a b x = 0 := hsub (interior_subset hx)
  rw [area_line,he',mul_zero,zero_add] at he
  exact (mul_pos (show 0 < t from ht') hy).ne' he

private theorem other_vertices (hn : Fintype.card ι = 7) (hi : (interior (core p)).Nonempty)
    (a : ℂ) : ∃ b ∈ (core p).extremePoints ℝ, ∃ c ∈ (core p).extremePoints ℝ,
      0 < area a b c := by
  obtain ⟨b,hb,he⟩ := off_line hn hi (show a ≠ a+1 by simp)
  have hab : a ≠ b := fun h => he (h ▸ area_self _ _)
  obtain ⟨c,hc,hc'⟩ := off_line hn hi hab
  rcases lt_or_gt_of_ne hc' with h|h
  · exact ⟨c,hc,b,hb,by rw [← rot,swap,rot]; exact neg_pos.mpr h⟩
  · exact ⟨b,hb,c,hc,h⟩

variable [DecidableEq ι]

private theorem distinct {P Q : Finpartition (univ : Finset ι)}
    (hp : P ∈ fiber p a) (hq : Q ∈ fiber p b) (h : a ≠ b) : P ≠ Q :=
  fun he => h (unique_point hp (he.symm ▸ hq))

private theorem count_four {P Q R S : Finpartition (univ : Finset ι)}
    (hP : P ∈ fiber p a) (hQ : Q ∈ fiber p b) (hR : R ∈ fiber p c) (hS : S ∈ fiber p d)
    (h : 0 < area a b c) (ha : P ≠ S) (hb : b ≠ d) (hc : c ≠ d) :
    4 ≤ (tverbergPartitions p 3).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  apply three_lt_card_iff.mpr
  simp only [Set.Finite.mem_toFinset]
  exact ⟨P,Q,R,S,included hP,included hQ,included hR,included hS,
    distinct hP hQ (fun he => by rw [he,area_eq] at h; exact lt_irrefl _ h),
    distinct hP hR (fun he => by rw [he,area_self] at h; exact lt_irrefl _ h),ha,
    distinct hQ hR (fun he => by rw [he,area_self'] at h; exact lt_irrefl _ h),
    distinct hQ hS hb,distinct hR hS hc⟩

/-- Theorem 2 of arXiv:2604.18485 for points in general position. -/
theorem four_general (hn : Fintype.card ι = 7) (hg : General p) :
    4 ≤ (tverbergPartitions p 3).ncard := by
  by_cases hi : (interior (core p)).Nonempty
  swap
  · obtain ⟨_,_,h⟩ := isolated hn hg hi
    exact h.trans (Set.ncard_le_ncard included)
  have part (z) (hz : z ∈ (core p).extremePoints ℝ) : (fiber p z).Nonempty := by
    by_cases hx : z ∈ Set.range p
    · obtain ⟨i,rfl⟩ := hx
      exact Set.nonempty_of_ncard_ne_zero (ne_of_gt
        ((by decide : 0 < 2).trans_le (birch hn hg hz.1)))
    exact vertex hg hi hz hx
  by_cases hX : ∃ i, p i ∈ core p
  · obtain ⟨i,hi'⟩ := hX
    obtain ⟨b,hb,c,hc,h⟩ := other_vertices hn hi (p i)
    obtain ⟨P,S,hP,hS,hPS⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp (birch hn hg hi')
    obtain ⟨Q,hQ⟩ := part b hb
    obtain ⟨R,hR⟩ := part c hc
    exact count_four hP hQ hR hS h hPS
      (fun he => by rw [he,area_eq] at h; exact lt_irrefl _ h)
      (fun he => by rw [he,area_self] at h; exact lt_irrefl _ h)
  obtain ⟨a,ha⟩ := (compact_core p hn).extremePoints_nonempty (nonempty_core _ hn)
  obtain ⟨b,hb,c,hc,h⟩ := other_vertices hn hi a
  have hd : ¬ (core p).extremePoints ℝ ⊆ ({a,b,c} : Set ℂ) := by
    intro hsub
    apply hX
    apply triangle_point hn ha.1 hb.1 hc.1 h
    rw [← closure_convexHull_extremePoints (compact_core p hn) (convex_core _)]
    exact closure_minimal (convexHull_mono hsub)
      ((Set.finite_singleton c |>.insert b |>.insert a).isClosed_convexHull ℝ)
  obtain ⟨d,hd',hd''⟩ := Set.not_subset.mp hd
  obtain ⟨P,hP⟩ := part a ha
  obtain ⟨Q,hQ⟩ := part b hb
  obtain ⟨R,hR⟩ := part c hc
  obtain ⟨S,hS⟩ := part d hd'
  exact count_four hP hQ hR hS h (distinct hP hS (fun he => hd'' (by simp [he])))
    (fun he => hd'' (by simp [he])) (fun he => hd'' (by simp [he]))

end TopComb.PlanarSierksma
