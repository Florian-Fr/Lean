module

public import TopComb.GraphDistortion.Core

/-!
# Exceptional non-cut points

In a finite graph the intrinsic leaf set consists of the isolated points
of the non-cut locus. In a tree the non-cut locus is finite. The exceptional
points of any finite atlas are controlled by an induction over attachments.
-/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

variable {X E : Type*} [MetricSpace X] {S T : Set X}

/-- The isolated non-cut points, equivalently the degree-one vertices in
a nondegenerate finite connected graph. -/
def leaves (X : Type*) [MetricSpace X] : Set X :=
  {x | x ∈ noncut X ∧ x ∉ closure (noncut X \ {x})}

private def endsIn (S : Set X) := {x | x ∈ S ∧ IsPreconnected (S \ {x})}

private theorem exterior_finite (h : Grown S T) : (endsIn T \ S).Finite := by
  classical
  induction h with
  | base =>
    exact finite_empty.subset fun _ hx => (hx.2 hx.1.1).elim
  | @attach T p L _ hc hl he ho ih =>
    let I := Icc (0:ℝ) L
    let R := p '' I
    have h0 : (0:ℝ) ∈ I := ⟨le_rfl,hl.le⟩
    have hL : L ∈ I := ⟨hl.le,le_rfl⟩
    have hR : IsClosed R := (isCompact_Icc.image_of_continuousOn
      (edge_continuous (fun s hs t ht => (he s hs t ht).le))).isClosed
    have hp := (ho _ h0).mpr rfl
    refine ((ih.insert (p 0)).insert (p L)).subset ?_
    rintro x ⟨⟨hx,hx'⟩,hs⟩
    by_cases h : x ∈ T
    · right
      by_cases hh : x = p 0
      · exact .inl hh
      right
      refine ⟨⟨h,?_⟩,hs⟩
      let q := fun y => if y ∈ T then y else p 0
      have eq (s) (hs : s ∈ I) : q (p s) = p 0 := by
        unfold q
        rw [ho _ hs]; split <;> simp_all only
      have hq : ContinuousOn q (T ∪ R) :=
        ContinuousOn.union_of_isClosed
          (continuous_id.continuousOn.congr fun _ hy => ite_eq_left hy)
          (continuous_const.continuousOn.congr (by rintro _ ⟨s,hs,rfl⟩; exact eq s hs)) hc hR
      have ee : q '' ((T ∪ R) \ {x}) = T \ {x} := by
        ext y
        constructor
        · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
          rcases hz with hz | ⟨s,hs,rfl⟩
          · simpa only [q,ite_eq_left hz] using (show z ∈ T \ {x} from ⟨hz,hz'⟩)
          rw [eq s hs]
          exact ⟨hp,Ne.symm hh⟩
        exact fun hy => ⟨y,⟨Or.inl hy.1,hy.2⟩,ite_eq_left hy.1⟩
      rw [← ee]
      exact hx'.image q (hq.mono sdiff_subset)
    obtain ⟨t,ht,rfl⟩ := hx.resolve_left h
    by_cases htL : t = L
    · exact .inl (congrArg p htL)
    exfalso
    let q := fun y => if y ∈ T then 0 else dist y (p 0)
    have eq (s) (hs : s ∈ I) : q (p s) = s := by
      unfold q
      rw [ho _ hs,he _ hs _ h0,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
      split <;> simp_all only
    have hq : ContinuousOn q (T ∪ R) := by
      refine ContinuousOn.union_of_isClosed
        (continuous_const.continuousOn.congr fun _ hy => ite_eq_left hy)
        ((continuous_id.dist (continuous_const (y := p 0))).continuousOn.congr ?_) hc hR
      rintro _ ⟨s,hs,rfl⟩
      rw [eq _ hs]
      exact (show dist (p s) (p 0) = s by
        rw [he _ hs _ h0,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]).symm
    have hm : t ∈ Icc (q (p 0)) (q (p L)) := by rw [eq _ h0,eq _ hL]; exact ht
    have hz : p 0 ∈ (T ∪ R) \ {p t} := ⟨.inl hp,ne_of_mem_of_not_mem hp h⟩
    have he' : p L ∈ (T ∪ R) \ {p t} := by
      refine ⟨.inr (mem_image_of_mem p hL),fun (e : p L = p t) => htL ?_⟩
      rw [← eq t ht,← eq L hL,e]
    obtain ⟨z,⟨hz',hn⟩,e⟩ := hx'.intermediate_value hz he' (hq.mono sdiff_subset) hm
    rcases hz' with hz'|⟨u,hu,rfl⟩
    · rw [show q z = 0 from ite_eq_left hz'] at e
      exact h (by rw [← e]; exact hp)
    rw [eq _ hu] at e
    exact hn (congrArg p e)

namespace Core

/-- Finite graph presentation. A projection to the attachment on the core
is constant along each pendant tree. Only the finiteness of the resulting
set of extra parameter values per edge is needed. -/
structure Graph (G : Core X E) : Prop where
  spans : G.Spans
  finite : ∀ i, ((G.w i).atPt '' G.baseᶜ).Finite

variable [Fintype E] {G : Core X E}

theorem Graph.exceptional (hg : G.Graph) : (noncut X \ G.regular).Finite := by
  have h : (noncut X \ G.base).Finite := by
    simpa [endsIn,noncut,sdiff_eq] using exterior_finite hg.spans
  let F := fun i => insert 0 (insert (G.w i).len ((G.w i).atPt '' G.baseᶜ))
  have hf : (⋃ i, G.run i '' F i).Finite :=
    finite_iUnion fun i => (((hg.finite i).insert _).insert _).image _
  refine (h.union hf).subset ?_
  rintro x ⟨hx,hn⟩
  by_cases hm : x ∈ G.base
  · right
    obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp (show x ∈ ⋃ i, G.run i '' Icc 0 (G.w i).len from hm)
    refine mem_iUnion.mpr ⟨i,t,?_,rfl⟩
    by_contra ho
    have ht' : t ∈ Ioo 0 (G.w i).len :=
      ⟨lt_of_le_of_ne ht.1 (fun h => ho (.inl h.symm)),
        lt_of_le_of_ne ht.2 (fun h => ho (.inr (.inl h)))⟩
    refine hn ⟨hx,i,t,ht',rfl,fun y hy => ?_⟩
    by_cases hb : y ∈ G.base
    · obtain ⟨j,u,hu,rfl⟩ := mem_iUnion.mp hb
      by_cases e : i = j
      · subst j
        rw [G.own i u hu] at hy
        split at hy
        · exact (ht'.1.ne hy).elim
        rw [hy]
      rw [G.other j i e _ hu] at hy
      exact (ht'.1.ne hy).elim
    exact (ho (.inr (.inr ⟨y,hb,hy⟩))).elim
  exact .inl ⟨hx,hm⟩

theorem Graph.ends (hg : G.Graph) : G.leaves ⊆ GraphDistortion.leaves X := by
  intro x hx
  refine ⟨hx.1,fun hc => ?_⟩
  have he : noncut X \ {x} ⊆ G.regular ∪ ((noncut X \ G.regular) \ {x}) := by
    rintro y ⟨hy,hn⟩
    by_cases h : y ∈ G.regular
    · exact .inl h
    exact .inr ⟨⟨hy,h⟩,hn⟩
  have hh := closure_mono he hc
  rw [closure_union,hg.exceptional.sdiff.isClosed.closure_eq] at hh
  exact (hh.resolve_left hx.2).2 rfl

end Core

end TopComb.GraphDistortion
