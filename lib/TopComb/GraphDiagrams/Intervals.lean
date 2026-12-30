module

public import TopComb.GraphDiagrams.Slopes

/-!
# Continuing an affine branch through a regular interval

A finite collection of affine choices can switch only at a coincidence
or at an endpoint. The corresponding heights suffice as cuts.
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace TopComb.GraphDiagrams.Line

variable {F : Finset Line} {m m' : Line} {I : Set ℝ} {L x y : ℝ}

/-- Endpoint heights and possible crossing heights. -/
def cuts (F : Finset Line) (L : ℝ) : Set ℝ :=
  ⋃ m ∈ F, ({m.eval 0, m.eval L} ∪
    (fun a : Line => (m.offset + a.offset) / 2) '' (F : Set Line))

theorem cuts_finite (F : Finset Line) (L : ℝ) : (cuts F L).Finite := by
  refine F.finite_toSet.biUnion fun m _ => ?_
  exact ((finite_singleton _).insert _).union (F.finite_toSet.image _)

theorem next_zero (hc : x ∉ cuts F L) (hm : m ∈ F) : m.atHeight x ≠ 0 := by
  intro h
  have he : x = m.eval 0 := by rw [← h, eval_atHeight]
  exact hc (mem_iUnion₂.mpr ⟨m,hm,.inl (.inl he)⟩)

theorem next_end (hc : x ∉ cuts F L) (hm : m ∈ F) : m.atHeight x ≠ L := by
  intro h
  have he : x = m.eval L := by rw [← h, eval_atHeight]
  exact hc (mem_iUnion₂.mpr ⟨m,hm,.inl (.inr (mem_singleton_iff.mpr he))⟩)

theorem separated (hc : x ∉ cuts F L) (hm : m ∈ F) (hm' : m' ∈ F)
    (he : m.atHeight x = m'.atHeight x) : m = m' := by
  apply m.crossing he
  intro h
  exact hc (mem_iUnion₂.mpr ⟨m,hm,.inr ⟨m',hm',h.symm⟩⟩)

theorem stays (hI : IsPreconnected I) (hc : ∀ t ∈ I, t ∉ cuts F L)
    (hm : m ∈ F) (hx : x ∈ I) (hp : m.atHeight x ∈ Icc 0 L)
    (hy : y ∈ I) : m.atHeight y ∈ Ioo 0 L := by
  constructor
  · by_contra! h
    obtain ⟨r,hr,he⟩ := hI.intermediate_value hy hx m.continuous_atHeight.continuousOn ⟨h,hp.1⟩
    exact next_zero (hc r hr) hm he
  · by_contra! h
    obtain ⟨r,hr,he⟩ := hI.intermediate_value hx hy m.continuous_atHeight.continuousOn ⟨hp.2,h⟩
    exact next_end (hc r hr) hm he

/-- Once a branch agrees with the graph of a continuous function at one
regular level, it agrees with that graph throughout the interval. -/
theorem continues (hI : IsPreconnected I) (hc : ∀ t ∈ I, t ∉ cuts F L)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hF : ∀ t ∈ Icc 0 L, ∃ l ∈ F, l.eval t = f t)
    (hm : m ∈ F) (hx : x ∈ I) (hp : m.atHeight x ∈ Icc 0 L)
    (he : f (m.atHeight x) = x) (hy : y ∈ I) : f (m.atHeight y) = y := by
  let A := {r | f (m.atHeight r) = r}
  let B := ⋃ l ∈ F.erase m, {r | f (m.atHeight r) = l.eval (m.atHeight r)}
  have ha : IsClosed A := isClosed_eq (hf.comp m.continuous_atHeight) continuous_id
  have hb : IsClosed B := isClosed_biUnion_finset fun l _ =>
    isClosed_eq (hf.comp m.continuous_atHeight) (l.cont.comp m.continuous_atHeight)
  have hs : I ⊆ A ∪ B := by
    intro t ht
    obtain ⟨l,hl,he'⟩ := hF _ (Ioo_subset_Icc_self (stays hI hc hm hx hp ht))
    by_cases h : l = m
    · subst l
      exact .inl (he'.symm.trans (eval_atHeight _ _))
    · exact .inr (mem_iUnion₂.mpr ⟨l,Finset.mem_erase.mpr ⟨h,hl⟩,he'.symm⟩)
  by_contra h
  have hB : y ∈ B := (hs hy).resolve_left h
  obtain ⟨r,hr,hr₁,hr₂⟩ :=
    isPreconnected_closed_iff.mp hI A B ha hb hs ⟨x,hx,he⟩ ⟨y,hy,hB⟩
  obtain ⟨l,hl,he'⟩ := mem_iUnion₂.mp hr₂
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hl
  have heq : l.eval (m.atHeight r) = r := Eq.trans (Eq.symm he') hr₁
  exact hne (separated (hc r hr) hmem hm (by rw [← heq,atHeight_eval,heq]))

end TopComb.GraphDiagrams.Line
