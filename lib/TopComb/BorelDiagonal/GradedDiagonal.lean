module

public import TopComb.BorelDiagonal.StandardLinks

/-!
# Graded periodic diagonal classes

A refinement of `TopComb.BorelDiagonal.diagonal_of_columns`: under column exactness the periodic
diagonal class can be chosen graded (`PartialLift T d d u`: the `i`-th cochain is homogeneous of
degree `d - i` on `T`) and with local trace `1` at every vertex of every facet
(`TopComb.BorelDiagonal.diagonal_of_columns_graded`). The same holds for a face family with mod-two
homology-sphere links (`TopComb.BorelDiagonal.diagonal_of_homologySphere_graded`).
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem diagonal_of_columns_graded (T : Set (Finset V)) (d : ℕ) (hd : 0<d)
    (hT : ClosedFaces T) (hb : FaceBound T d) (hpure : PureVertices T d)
    (hEven : EvenRidges T d) (hex : ColumnExact T d) :
    ∃ u, PartialLift T d d u ∧ DiagonalData T u d ∧
      ∀ τ∈T, τ.card=d+1 → ∀ v∈τ, splitEval (u 0) v (τ.erase v)=1 := by
  obtain ⟨u0,u1,h0,h0δ,h1,h1δ,htr⟩ := ordinary_diagonal T d hd hT hb hEven hex
  have he : ExactBelow T d := by
    intro q hq f hf hδ
    split
    · rename_i hq0
      -- Degree-zero cocycles are constant on each incident-vertex
      -- component; the relative condition forces the diagonal value zero
      -- because a facet has two distinct vertices.
      intro s hs t ht
      by_cases hd' : Disjoint s t
      · exact hf.1 _ hs _ ht hd'
      · by_cases hcard : s.card+t.card=q+2
        · have hne : (s∩t).Nonempty := by
            rw [← not_disjoint_iff_nonempty_inter]
            exact hd'
          obtain ⟨v,hv⟩ := hne
          have hv' := mem_inter.mp hv
          have hsc : s.card=1 := by
            have h1 := card_pos.mpr ⟨v,hv'.1⟩
            have h2 := card_pos.mpr ⟨v,hv'.2⟩
            omega
          have htc : t.card=1 := by omega
          have hs' : s={v} := (eq_of_subset_of_card_le (by simpa using hv'.1 : {v}⊆s)
            (by rw [hsc,card_singleton])).symm
          have ht' : t={v} := (eq_of_subset_of_card_le (by simpa using hv'.2 : {v}⊆t)
            (by rw [htc,card_singleton])).symm
          subst s
          subst t
          obtain ⟨τ,hτ,hvτ,hτc⟩ := hpure v hs
          have hpos : (τ.erase v).Nonempty := by
            apply card_pos.mp
            rw [card_erase_of_mem hvτ,hτc]
            omega
          obtain ⟨w,hw⟩ := hpos
          have hwv := (mem_erase.mp hw).1
          have hwτ := (mem_erase.mp hw).2
          have he : ({w,v} : Finset V) ∈ T :=
            hT τ hτ _ (insert_subset hwτ (singleton_subset_iff.mpr hvτ))
          have hws : ({w} : Finset V) ∈ T := hT τ hτ _ (singleton_subset_iff.mpr hwτ)
          have hemp : (∅ : Finset V) ∈ T := hT τ hτ _ (empty_subset _)
          have h' := hδ {w,v} he {v} ht
          have hdis : Disjoint ({w} : Finset V) {v} := by simp [hwv]
          unfold delta at h'
          rw [sum_insert (by simpa using hwv),sum_singleton,sum_singleton,
            erase_insert (by simpa using hwv)] at h'
          simp [erase_insert_of_ne hwv,hf.1 _ hws _ ht hdis,hf.1 _ he _ hemp (by simp)] at h'
          exact h'
        · exact hf.2 _ hs _ ht hcard
    · rename_i hne
      exact relative_exact_positive T hT d hb hex q (by omega) hq f hf hδ
  obtain ⟨u,hu0,hu⟩ := extend_periodic_lift T d hd he u0 u1 h0 h0δ h1 h1δ
  refine ⟨u,hu,lift_of_localTrace T d hT u hu ?_,?_⟩
  · intro v hv
    obtain ⟨τ,hτ,hvτ,hc⟩ := hpure v hv
    exact ⟨τ.erase v,notMem_erase _ _,by rwa [insert_erase hvτ],
      by rw [card_erase_of_mem hvτ,hc]; omega,by rw [hu0]; exact htr τ hτ hc v hvτ⟩
  · rw [hu0]
    exact htr

/-- Graded, trace-normalized version of the constructed diagonal. -/
theorem diagonal_of_homologySphere_graded {V : Type*} [LinearOrder V] [Fintype V]
    (T : Set (Finset V)) (d : ℕ) (hd : 0<d)
    (hT : ClosedFaces T) (hb : FaceBound T d) (hL : LinkHomologySphere T d) :
    ∃ u, PartialLift T d d u ∧ DiagonalData T u d ∧
      ∀ τ∈T, τ.card=d+1 → ∀ v∈τ, splitEval (u 0) v (τ.erase v)=1 := by
  have hS := linkSphereHomology_of_homologySphere T d hd hT hb hL
  have hPure := pureFaces_of_links T d hb hS
  have hEven := evenRidges_of_links T d hd hT hS
  have hLoc := localHomology_of_links T d hT hb hS
  exact diagonal_of_columns_graded T d hd hT hb (pureVertices_of_faces T d hPure) hEven
    (LocalProduct.columnExact_of_localHomology T d hT hb hEven hLoc
      (fun S hs hn=>hPure S hn hs))

end TopComb.BorelDiagonal
