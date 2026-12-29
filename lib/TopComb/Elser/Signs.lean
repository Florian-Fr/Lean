module

public import TopComb.Elser.Marking

/-! # The sign theorem for finite multigraphs, arXiv:1905.11330 -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}
variable {k : ℕ}

/-- Theorem 1.1, including loops and parallel edges. -/
theorem signs (hg : G.Conn) (hn : 2 ≤ #G.v) :
    G.els 0 ≤ 0 ∧ G.els 1 = 0 ∧ ∀ k, 2 ≤ k → 0 ≤ G.els k := by
  refine ⟨?_,els_one hg hn,fun k h => els_nonneg hg (by omega)⟩
  by_cases hl : G.Loopless
  · exact (strict_zero hg hl hn).1
  unfold Graph.Loopless at hl
  push Not at hl
  obtain ⟨a,ha,he⟩ := hl
  rw [els_zero,beta_loop ha he]

theorem marks_cover (hu : U.Nonempty) (hk : #U ≤ k) :
    ∃ f ∈ maps k U, marks f = U := by
  have : Nonempty ↥U := ⟨⟨hu.choose,hu.choose_spec⟩⟩
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥U ≤ Fintype.card (Fin k) by simpa)
  let f (i) := (Function.invFun g i).val
  have hm : f ∈ maps k U := Fintype.mem_piFinset.mpr fun i => (Function.invFun g i).property
  refine ⟨f,hm,Subset.antisymm (maps_iff.mp hm) ?_⟩
  intro y hy
  let u : U := ⟨y,hy⟩
  exact mem_image.mpr ⟨g u,mem_univ _,congrArg Subtype.val (Function.leftInverse_invFun
    g.injective u)⟩

theorem positive_iff (hg : G.Conn) (hl : G.Loopless) (hk : 0 < k) :
    0 < G.els k ↔ ∃ U ⊆ G.v, U.Nonempty ∧ #U ≤ k ∧ G.Hits U := by
  rw [els_maps]
  constructor
  · intro h
    by_contra hn
    refine h.not_ge (sum_nonpos fun f hf => le_of_not_gt fun hpos => ?_)
    exact hn ⟨marks f,maps_iff.mp hf,marks_ne hk f,marks_le f,
      (criterion hg hl (marks_ne hk f) (maps_iff.mp hf)).2.mp hpos⟩
  · rintro ⟨U,hs,hu,hk',hh⟩
    obtain ⟨f,hf,he⟩ := marks_cover hu hk'
    refine sum_pos' (fun f hf => beta_nonneg hg (marks_ne hk f) (maps_iff.mp hf))
      ⟨f,maps_mono hs _ hf,?_⟩
    rw [he]
    exact (criterion hg hl hu hs).2.mpr hh

/-- Theorem 1.2(a), also for loopless multigraphs without a cut vertex. -/
theorem solid_signs (hg : G.Conn) (hl : G.Loopless) (hn : 2 ≤ #G.v) (hc : G.Solid) :
    G.els 0 < 0 ∧ G.els 1 = 0 ∧ ∀ k, 2 ≤ k → 0 < G.els k := by
  refine ⟨(strict_zero hg hl hn).2.mpr hc,els_one hg hn,?_⟩
  intro k hk
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hn
  apply (positive_iff hg hl (by omega : 0 < k)).mpr
  exact ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),by simp,
    by simpa [hne] using hk,hc.two hx hy hne⟩

end TopComb.Elser
