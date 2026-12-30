module

public import TopComb.MetricGraphs.Topology

/-!
# Cutting a metric graph at finitely many levels

A finite set of parameters shared by all edges subdivides the graph into
vertices and open intervals. A closed sublevel set can be assembled from
this subdivision when the zero sets of the edge functions are finite.
-/

@[expose] public section

noncomputable section

open Set TopComb.MetricGraphs TopComb.MetricGraphs.MetricGraph
open scoped NNReal

universe u

namespace TopComb.GraphDiagrams

variable {V E : Type u} {Γ : Multigraph V E} {ℓ : E → ℝ≥0}
  {S : Set (MetricGraph Γ ℓ)} {C : Finset ℝ} {e : E} {a b x : ℝ}

/-- Consecutive cut parameters. -/
structure Next (C : Finset ℝ) (a b : ℝ) : Prop where
  left : a ∈ C
  right : b ∈ C
  lt : a < b
  gap : ∀ t ∈ Ioo a b, t ∉ C

theorem Next.unique {a' b' : ℝ} (h : Next C a b) (h' : Next C a' b')
    (hx : x ∈ Ioo a b) (hx' : x ∈ Ioo a' b') : a = a' ∧ b = b' := by
  constructor
  · exact le_antisymm
      (le_of_not_gt fun hn => h'.gap a ⟨hn,hx.1.trans hx'.2⟩ h.left)
      (le_of_not_gt fun hn => h.gap a' ⟨hn,hx'.1.trans hx.2⟩ h'.left)
  · exact le_antisymm
      (le_of_not_gt fun hn => h.gap b' ⟨hx.1.trans hx'.2,hn⟩ h'.right)
      (le_of_not_gt fun hn => h'.gap b ⟨hx'.1.trans hx.2,hn⟩ h.right)

theorem exists_next {l : ℝ} (hz : 0 ∈ C) (hl : l ∈ C) (hx : x ∈ Icc 0 l)
    (hc : x ∉ C) : ∃ a b, Next C a b ∧ 0 ≤ a ∧ b ≤ l ∧ x ∈ Ioo a b := by
  have h₁ := hx.1.lt_of_ne (fun he => hc (he ▸ hz))
  have h₂ := hx.2.lt_of_ne (fun he => hc (he.symm ▸ hl))
  obtain ⟨a,ha,ha',hm⟩ := Finset.exists_next_left ⟨0,hz,h₁⟩
  obtain ⟨b,hb,hb',hn⟩ := Finset.exists_next_right ⟨l,hl,h₂⟩
  refine ⟨a,b,⟨ha,hb,ha'.trans hb',?_⟩,hm _ hz h₁,hn _ hl h₂,ha',hb'⟩
  intro t ht h
  rcases lt_trichotomy t x with htx | rfl | hxt
  · exact ht.1.not_ge (hm t h htx)
  · exact hc h
  · exact ht.2.not_ge (hn t h hxt)

/-- A finite subdivision adapted to a subspace. -/
structure Subdivision (S : Set (MetricGraph Γ ℓ)) where
  /-- Cut parameters shared by all edges. -/
  cuts : Finset ℝ
  zero : 0 ∈ cuts
  last : ∀ e, (ℓ e : ℝ) ∈ cuts
  fill : ∀ e a b, Next cuts a b → 0 ≤ a → b ≤ ℓ e →
    ∀ t ∈ Ioo a b, point Γ ℓ e t ∈ S → ∀ s ∈ Icc a b, point Γ ℓ e s ∈ S

/-- Between two cuts a continuous function meets the nonpositive half-line
everywhere if it meets it at one interior point and has no interior zeros. -/
theorem sublevel_segment {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t ∈ Ioo a b, f t ≠ 0)
    (hx : x ∈ Ioo a b) (hc : f x ≤ 0) : ∀ t ∈ Icc a b, f t ≤ 0 := by
  have h : Ioo a b ⊆ {t | f t ≤ 0} := by
    intro t ht
    by_contra hh
    have hp : 0 < f t := lt_of_not_ge hh
    obtain ⟨s,hs,he⟩ :=
      isPreconnected_Ioo.intermediate_value hx ht hf.continuousOn ⟨hc,hp.le⟩
    exact hn s hs he
  have hl : closure (Ioo a b) ⊆ {t | f t ≤ 0} :=
    closure_minimal h (isClosed_le hf continuous_const)
  rw [closure_Ioo (hx.1.trans hx.2).ne] at hl
  exact fun _ ht => hl ht

/-- Subdivision by the zeros of a continuous function along the edges. -/
theorem sublevel_subdivision [Finite E] {f : MetricGraph Γ ℓ → ℝ} (hf : Continuous f)
    (hfin : ∀ e, {t ∈ Icc (0 : ℝ) (ℓ e) | f (point Γ ℓ e t) = 0}.Finite) :
    Nonempty (Subdivision {p | f p ≤ 0}) := by
  let A := insert (0 : ℝ) (range (fun e => (ℓ e : ℝ)) ∪
    ⋃ e, {t ∈ Icc (0 : ℝ) (ℓ e) | f (point Γ ℓ e t) = 0})
  have hA : A.Finite :=
    ((finite_range _).union (finite_iUnion hfin)).insert _
  refine ⟨hA.toFinset, hA.mem_toFinset.mpr (mem_insert _ _),
    fun e => hA.mem_toFinset.mpr (.inr (.inl ⟨e,rfl⟩)),?_⟩
  intro e a b h ha hb t ht hft
  apply sublevel_segment (hf.comp (continuous_point e)) _ ht hft
  intro s hs he
  exact h.gap s hs (hA.mem_toFinset.mpr (.inr (.inr (mem_iUnion.mpr
    ⟨e,⟨ha.trans hs.1.le,hs.2.le.trans hb⟩,he⟩))))

end TopComb.GraphDiagrams
