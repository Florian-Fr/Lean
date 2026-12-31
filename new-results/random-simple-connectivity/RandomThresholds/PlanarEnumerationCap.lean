import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarGluing
import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ManifoldSimplex
import Mathlib.Tactic

/-! Actual simplicial quadrangular cap and its four boundary edges.
The input disk is a combinatorial 2-ball, not a numerical disk certificate. -/

namespace RandomThresholds.PlanarEnumeration

open Finset
open PaperLib.PreAbstractSimplicialComplex
open PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- Two triangles closing a quadrangular disk along the missing diagonal vx. -/
def cap (v x z w : V) : PreAbstractSimplicialComplex V :=
  simplex {v,x,z} ⊔ simplex {v,x,w}

/-- The four-cycle boundary of the cap. -/
def quadBoundary (v x z w : V) : PreAbstractSimplicialComplex V :=
  simplex {v,z} ⊔ simplex {x,z} ⊔ simplex {v,w} ⊔ simplex {x,w}

structure Distinct4 (v x z w : V) : Prop where
  vx : v ≠ x
  vz : v ≠ z
  vw : v ≠ w
  xz : x ≠ z
  xw : x ≠ w
  zw : z ≠ w

theorem left_card {v x z w : V} (h : Distinct4 v x z w) :
    ({v,x,z} : Finset V).card = 3 := by simp [h.vx,h.vz,h.xz]

theorem right_card {v x z w : V} (h : Distinct4 v x z w) :
    ({v,x,w} : Finset V).card = 3 := by simp [h.vx,h.vw,h.xw]

theorem edge_card {v x z w : V} (h : Distinct4 v x z w) :
    ({v,x} : Finset V).card = 2 := by simp [h.vx]

theorem cap_inf {v x z w : V} (h : Distinct4 v x z w) :
    simplex ({v,x,z} : Finset V) ⊓ simplex {v,x,w} = simplex {v,x} := by
  rw [simplex_inf_simplex]
  congr 1
  ext u
  simp only [mem_inter, mem_insert, mem_singleton]
  constructor
  · have hn := h.zw
    rintro ⟨hv | hx | hz, hwv | hwx | hww⟩ <;> aesop
  · intro hu
    exact ⟨hu.elim Or.inl (fun hh => Or.inr (Or.inl hh)),
      hu.elim Or.inl (fun hh => Or.inr (Or.inl hh))⟩

theorem cap_ball {v x z w : V} (h : Distinct4 v x z w) :
    (cap v x z w).IsCombinatorialBall 2 := by
  have hL : (simplex ({v,x,z} : Finset V)).IsCombinatorialBall 2 :=
    isCombinatorialBall_simplex (left_card h)
  have hR : (simplex ({v,x,w} : Finset V)).IsCombinatorialBall 2 :=
    isCombinatorialBall_simplex (right_card h)
  have hI : (simplex ({v,x,z} : Finset V) ⊓ simplex {v,x,w}).IsCombinatorialBall 1 := by
    rw [cap_inf h]
    exact isCombinatorialBall_simplex (edge_card h)
  have hl : simplex ({v,x,z} : Finset V) ⊓ simplex {v,x,w} ≤
      (simplex {v,x,z}).pseudomanifoldBoundary 2 := by
    rw [cap_inf h, pseudomanifoldBoundary_simplex (by decide) (left_card h)]
    intro s hs
    obtain ⟨hne, hsub⟩ := mem_simplex.mp hs
    apply mem_simplexBoundary.mpr
    refine ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
    · intro u hu
      have hu' := hsub hu
      simp only [mem_insert, mem_singleton] at hu' ⊢
      exact hu'.elim Or.inl (fun he => Or.inr (Or.inl he))
    · intro he
      have hz : z ∈ s := he.symm ▸ (by simp)
      have hz' := hsub hz
      simp [h.vz.symm,h.xz.symm] at hz'
  have hr : simplex ({v,x,z} : Finset V) ⊓ simplex {v,x,w} ≤
      (simplex {v,x,w}).pseudomanifoldBoundary 2 := by
    rw [cap_inf h, pseudomanifoldBoundary_simplex (by decide) (right_card h)]
    intro s hs
    obtain ⟨hne, hsub⟩ := mem_simplex.mp hs
    apply mem_simplexBoundary.mpr
    refine ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
    · intro u hu
      have hu' := hsub hu
      simp only [mem_insert, mem_singleton] at hu' ⊢
      exact hu'.elim Or.inl (fun he => Or.inr (Or.inl he))
    · intro he
      have hw : w ∈ s := he.symm ▸ (by simp)
      have hw' := hsub hw
      simp [h.vw.symm,h.xw.symm] at hw'
  exact hL.sup_of_inf_isCombinatorialBall hR hI hl hr

theorem mem_quadBoundary_iff {v x z w : V} {s : Finset V} :
    s ∈ quadBoundary v x z w ↔ s.Nonempty ∧
    (s ⊆ {v,z} ∨ s ⊆ {x,z} ∨ s ⊆ {v,w} ∨ s ⊆ {x,w}) := by
  simp only [quadBoundary, mem_sup, mem_simplex]
  tauto

theorem mem_cap_iff {v x z w : V} {s : Finset V} :
    s ∈ cap v x z w ↔ s.Nonempty ∧ (s ⊆ {v,x,z} ∨ s ⊆ {v,x,w}) := by
  simp only [cap, mem_sup, mem_simplex]
  tauto

/-- Every edge not containing the diagonal in either incident triangle is on
the explicit four-cycle.  This extends to all nonempty faces of the cap. -/
theorem mem_quadBoundary_iff_cap {v x z w : V} (h : Distinct4 v x z w)
    {s : Finset V} :
    s ∈ quadBoundary v x z w ↔ s ∈ cap v x z w ∧ ¬ ({v,x} : Finset V) ⊆ s := by
  rw [mem_quadBoundary_iff, mem_cap_iff]
  constructor
  · rintro ⟨hne, hsub | hsub | hsub | hsub⟩
    all_goals
      refine ⟨⟨hne, ?_⟩, ?_⟩
      · first | left; intro u hu; have := hsub hu; simp only [mem_insert,mem_singleton] at *; tauto
              | right; intro u hu; have := hsub hu; simp only [mem_insert,mem_singleton] at *; tauto
      · intro hdiag
        have hv := hsub (hdiag (show v ∈ ({v,x} : Finset V) by simp))
        have hx := hsub (hdiag (show x ∈ ({v,x} : Finset V) by simp))
        simp [h.vx,h.vx.symm,h.vz,h.vw,h.xz,h.xw] at hv hx
  · rintro ⟨⟨hne, hsub | hsub⟩, hnd⟩
    all_goals
      refine ⟨hne, ?_⟩
      have hh : v ∉ s ∨ x ∉ s := by
        by_contra! hn
        exact hnd (by simpa [insert_subset, singleton_subset_iff] using (show ({v,x} : Finset V) ⊆ s from insert_subset hn.1 (singleton_subset_iff.mpr hn.2)))
      rcases hh with hv | hx
      all_goals
        first | left; intro u hu; have hs := hsub hu; simp only [mem_insert,mem_singleton] at hs ⊢;
                  rcases hs with rfl | rfl | rfl <;> simp_all
              | right; left; intro u hu; have hs := hsub hu; simp only [mem_insert,mem_singleton] at hs ⊢;
                  rcases hs with rfl | rfl | rfl <;> simp_all
              | right; right; left; intro u hu; have hs := hsub hu; simp only [mem_insert,mem_singleton] at hs ⊢;
                  rcases hs with rfl | rfl | rfl <;> simp_all
              | right; right; right; intro u hu; have hs := hsub hu; simp only [mem_insert,mem_singleton] at hs ⊢;
                  rcases hs with rfl | rfl | rfl <;> simp_all




theorem cap_mem_incident_iff {v x z w : V} (h : Distinct4 v x z w)
    {s r : Finset V} :
    s ∈ (cap v x z w).incidentFacets 2 r ↔
      r ⊆ s ∧ (s = {v,x,z} ∨ s = {v,x,w}) := by
  rw [mem_incidentFacets_iff, mem_cap_iff]
  constructor
  · rintro ⟨⟨_, hl | hr⟩, hrs, hc⟩
    · exact ⟨hrs, Or.inl (eq_of_subset_of_card_le hl (by rw [left_card h, hc]))⟩
    · exact ⟨hrs, Or.inr (eq_of_subset_of_card_le hr (by rw [right_card h, hc]))⟩
  · rintro ⟨hrs, rfl | rfl⟩
    · exact ⟨⟨by simp, Or.inl (Subset.rfl)⟩, hrs, left_card h⟩
    · exact ⟨⟨by simp, Or.inr (Subset.rfl)⟩, hrs, right_card h⟩

theorem cap_edge_boundary {v x z w : V} (h : Distinct4 v x z w)
    {r : Finset V} (hc : r.card = 2) :
    (cap v x z w).IsBoundaryRidge 2 r ↔ r ∈ quadBoundary v x z w := by
  rw [isBoundaryRidge_iff_existsUnique, isRidge_iff, mem_quadBoundary_iff_cap h]
  have hdiff : ({v,x,z} : Finset V) ≠ {v,x,w} := by
    intro he
    have hz : z ∈ ({v,x,w} : Finset V) := he ▸ (by simp)
    simp [h.vz.symm,h.xz.symm,h.zw] at hz
  have hboth : r ⊆ ({v,x,z} : Finset V) → r ⊆ {v,x,w} → ({v,x} : Finset V) ⊆ r := by
    intro hl hr
    have hm : r ∈ simplex ({v,x,z} : Finset V) ⊓ simplex {v,x,w} :=
      mem_inf.mpr ⟨mem_simplex.mpr ⟨card_pos.mp (by omega), hl⟩,
        mem_simplex.mpr ⟨card_pos.mp (by omega), hr⟩⟩
    rw [cap_inf h] at hm
    have heq := eq_of_subset_of_card_le (mem_simplex.mp hm).2 (by rw [edge_card h, hc])
    exact heq.ge
  constructor
  · rintro ⟨⟨hm, _⟩, s, hs, hu⟩
    refine ⟨hm, fun hdiag => ?_⟩
    have heq := eq_of_subset_of_card_le hdiag (by rw [edge_card h, hc])
    have hl : r ⊆ ({v,x,z} : Finset V) := by
      rw [← heq]
      exact Finset.insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
    have hr : r ⊆ ({v,x,w} : Finset V) := by
      rw [← heq]
      exact Finset.insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
    have h1 := hu {v,x,z} ((cap_mem_incident_iff h).mpr ⟨hl, Or.inl rfl⟩)
    have h2 := hu {v,x,w} ((cap_mem_incident_iff h).mpr ⟨hr, Or.inr rfl⟩)
    exact hdiff (h1.trans h2.symm)
  · rintro ⟨hm, hn⟩
    refine ⟨⟨hm, hc⟩, ?_⟩
    rcases (mem_cap_iff.mp hm).2 with hl | hr
    · refine ⟨{v,x,z}, (cap_mem_incident_iff h).mpr ⟨hl, Or.inl rfl⟩, ?_⟩
      intro s hs
      rcases (cap_mem_incident_iff h).mp hs with ⟨hsub, he | he⟩
      · exact he
      · exact False.elim (hn (hboth hl (he ▸ hsub)))
    · refine ⟨{v,x,w}, (cap_mem_incident_iff h).mpr ⟨hr, Or.inr rfl⟩, ?_⟩
      intro s hs
      rcases (cap_mem_incident_iff h).mp hs with ⟨hsub, he | he⟩
      · exact False.elim (hn (hboth (he ▸ hsub) hr))
      · exact he

theorem cap_boundary {v x z w : V} (h : Distinct4 v x z w) :
    (cap v x z w).pseudomanifoldBoundary 2 = quadBoundary v x z w := by
  apply SetLike.ext
  intro s
  rw [mem_pseudomanifoldBoundary_iff]
  constructor
  · rintro ⟨hne, r, hr, hsub⟩
    have hr' := (cap_edge_boundary h (isRidge_iff.mp hr.1).2).mp hr
    rw [mem_quadBoundary_iff] at hr' ⊢
    exact ⟨hne, hr'.2.elim (Or.inl ∘ hsub.trans) (fun hh => hh.elim
      (Or.inr ∘ Or.inl ∘ hsub.trans) (fun hh => hh.elim
        (Or.inr ∘ Or.inr ∘ Or.inl ∘ hsub.trans) (Or.inr ∘ Or.inr ∘ Or.inr ∘ hsub.trans)))⟩
  · intro hs
    rw [mem_quadBoundary_iff] at hs
    refine ⟨hs.1, ?_⟩
    rcases hs.2 with hl | hl | hl | hl
    · exact ⟨{v,z}, (cap_edge_boundary h (by simp [h.vz])).mpr
        (mem_quadBoundary_iff.mpr ⟨by simp, Or.inl Subset.rfl⟩), hl⟩
    · exact ⟨{x,z}, (cap_edge_boundary h (by simp [h.xz])).mpr
        (mem_quadBoundary_iff.mpr ⟨by simp, Or.inr (Or.inl Subset.rfl)⟩), hl⟩
    · exact ⟨{v,w}, (cap_edge_boundary h (by simp [h.vw])).mpr
        (mem_quadBoundary_iff.mpr ⟨by simp, Or.inr (Or.inr (Or.inl Subset.rfl))⟩), hl⟩
    · exact ⟨{x,w}, (cap_edge_boundary h (by simp [h.xw])).mpr
        (mem_quadBoundary_iff.mpr ⟨by simp, Or.inr (Or.inr (Or.inr Subset.rfl))⟩), hl⟩

/-- Glue the explicit two-triangle cap onto a combinatorial 2-ball whose
boundary is the specified four-cycle and whose opposite diagonal is absent. -/
theorem capped_sphere {v x z w : V} (h : Distinct4 v x z w)
    {D : PreAbstractSimplicialComplex V} (hD : D.IsCombinatorialBall 2)
    (hb : D.pseudomanifoldBoundary 2 = quadBoundary v x z w)
    (hn : ({v,x} : Finset V) ∉ D) :
    (D ⊔ simplex {v,x,z} ⊔ simplex {v,x,w}).IsCombinatorialSphere 2 := by
  have hinf : D ⊓ cap v x z w = quadBoundary v x z w := by
    apply SetLike.ext
    intro s
    rw [mem_inf, mem_quadBoundary_iff_cap h]
    constructor
    · rintro ⟨hs, hc⟩
      exact ⟨hc, fun hsub => hn (D.isRelLowerSet_faces hs |>.2 hsub (by simp))⟩
    · intro hs
      have hb' := (mem_quadBoundary_iff_cap h).mpr hs
      rw [← hb] at hb'
      exact ⟨pseudomanifoldBoundary_le D 2 hb', hs.1⟩
  rw [sup_assoc]
  exact IsCombinatorialSphere.of_sup_isCombinatorialBall (by decide) hD (cap_ball h)
    (hinf.trans hb.symm) (hinf.trans (cap_boundary h).symm)

#print axioms cap_ball
#print axioms cap_boundary
#print axioms capped_sphere

end RandomThresholds.PlanarEnumeration
