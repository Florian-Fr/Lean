module

public import GeodesicComplexity.OctaWalk

@[expose] public section

/-! # Gluing geodesic motion planning rules

For the upper bound in Section 3.3.3 of arXiv:2508.19362, a pattern records endpoint signs and
the ordering, including ties, of the unfolded distances. If each pattern has a geodesic motion
planning rule, and on each of five locally closed sets the pattern is locally constant, then
the five sets carry geodesic motion planning rules.
-/

noncomputable section

namespace GeodesicComplexity.Octahedron

open Set Filter Topology

/-- Endpoint signs and all pairwise comparisons of the costs in the list of unfoldings. -/
def Pattern (L : Finset (List (Fin 3))) (y x : Surface × Surface) : Prop :=
  (∀ i, (pos y.1 i < 0 ↔ pos x.1 i < 0) ∧ (pos y.1 i = 0 ↔ pos x.1 i = 0) ∧
    (pos y.2 i < 0 ↔ pos x.2 i < 0) ∧ (pos y.2 i = 0 ↔ pos x.2 i = 0)) ∧
  ∀ l ∈ L, ∀ k ∈ L, (cost l y ≤ cost k y ↔ cost l x ≤ cost k x)

variable {L : Finset (List (Fin 3))} {x y z : Surface × Surface}

@[refl] lemma Pattern.refl (L : Finset (List (Fin 3))) (x : Surface × Surface) :
    Pattern L x x := by simp [Pattern]

@[symm] lemma Pattern.symm (h : Pattern L y x) : Pattern L x y :=
  ⟨fun i => ⟨(h.1 i).1.symm, (h.1 i).2.1.symm, (h.1 i).2.2.1.symm, (h.1 i).2.2.2.symm⟩,
    fun l hl k hk => (h.2 l hl k hk).symm⟩

lemma Pattern.trans (h : Pattern L z y) (g : Pattern L y x) : Pattern L z x :=
  ⟨fun i => ⟨(h.1 i).1.trans (g.1 i).1, (h.1 i).2.1.trans (g.1 i).2.1,
    (h.1 i).2.2.1.trans (g.1 i).2.2.1, (h.1 i).2.2.2.trans (g.1 i).2.2.2⟩,
    fun l hl k hk => (h.2 l hl k hk).trans (g.2 l hl k hk)⟩

private lemma Pattern.class_eq (h : Pattern L y x) : {z | Pattern L z y} = {z | Pattern L z x} :=
  Set.ext fun _ => ⟨fun h' => Pattern.trans h' h, fun h' => Pattern.trans h' h.symm⟩

-- Index choices by sets, so two descriptions of the same pattern give the very same rule.
private lemma choose_rules (L : Finset (List (Fin 3)))
    (hg : ∀ x, Nonempty (GMPR Surface {y | Pattern L y x})) :
    ∃ rule : Set (Surface × Surface) → Surface × Surface → GX Surface,
      ∀ x, ContinuousOn (rule {y | Pattern L y x}) {y | Pattern L y x} ∧
        π (rule {y | Pattern L y x} x) = x := by
  classical
  let fallback (x : Surface × Surface) := (exists_geodesic x.1 x.2).choose
  have hex (C : Set (Surface × Surface)) :
      ∃ g : Surface × Surface → GX Surface,
        (∃ x, C = {y | Pattern L y x}) → ContinuousOn g C ∧ ∀ y ∈ C, π (g y) = y := by
    by_cases hc : ∃ x, C = {y | Pattern L y x}
    · obtain ⟨x, hx⟩ := hc
      have hn : Nonempty (GMPR Surface C) := hx.symm ▸ hg x
      obtain ⟨σ⟩ := hn
      let g (y : Surface × Surface) := if h : y ∈ C then σ ⟨y, h⟩ else fallback y
      refine ⟨g, fun _ => ⟨?_, ?_⟩⟩
      · have he : C.domRestrict g = σ.toFun := by
          funext y
          simp [g, y.2]
          rfl
        rw [continuousOn_iff_continuous_domRestrict, he]
        exact σ.continuous
      · intro y hy
        simpa only [g, dite_eq_left hy] using σ.π_apply ⟨y, hy⟩
    · exact ⟨fallback, fun h => (hc h).elim⟩
  choose rule hr using hex
  refine ⟨rule, fun x => ?_⟩
  obtain ⟨hc, he⟩ := hr _ ⟨x, rfl⟩
  exact ⟨hc, he x (Pattern.refl L x)⟩

/-- The upper bound of Theorem 1.1 of arXiv:2508.19362 follows from five locally closed
strata with locally constant patterns, given a motion planning rule on each pattern. -/
theorem gc_le_of_patterns (L : Finset (List (Fin 3)))
    (hs : ∃ S : Fin 5 → Set (Surface × Surface), IsPartition S ∧
      (∀ j, IsLocallyClosed (S j)) ∧ ∀ j, ∀ x ∈ S j, ∀ᶠ y in 𝓝[S j] x, Pattern L y x)
    (hg : ∀ x, Nonempty (GMPR Surface {y | Pattern L y x})) : GC Surface ≤ 4 := by
  obtain ⟨S, hS, hloc, hconst⟩ := hs
  obtain ⟨rule, hr⟩ := choose_rules L hg
  let f (x : Surface × Surface) := rule {y | Pattern L y x} x
  have hc (j : Fin 5) : ContinuousOn f (S j) := by
    intro x hx
    have h := (hr x).1 x (Pattern.refl L x)
    refine (h.mono_of_mem_nhdsWithin (hconst j x hx)).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [hconst j x hx] with y hy
    exact congrArg (fun C => rule C y) hy.class_eq
  have hplan (j : Fin 5) : Nonempty (GMPR Surface (S j)) :=
    ⟨⟨(S j).domRestrict f, (hc j).domRestrict, fun x => (hr x).2⟩⟩
  exact iInf₂_le_of_le 4 ⟨S, hS, fun j => (hloc j).locallyCompactSpace, hplan⟩ (by norm_num)

end GeodesicComplexity.Octahedron
