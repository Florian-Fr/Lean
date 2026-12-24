module

public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
public import TopComb.Kneser.SchrijverCritical

/-!
# Vertex-critical graphs and the stable Kneser graphs

A graph `G` is vertex-critical if `χ(G) = χ(G - v) + 1` for every vertex `v`
(`TopComb.IsVertexCritical`); here `G - v` is the subgraph induced by the other vertices.

* `chromaticNumber_le_induce_compl_add_one`: `χ(G) ≤ χ(G - v) + 1` for every graph.
* `isVertexCritical_schrijverGraph`: **Schrijver's theorem**: the stable Kneser graph
  (`SimpleGraph.schrijverGraph n k`) is vertex-critical for `n ≥ 2k ≥ 2`. The colourings are those
  of `TopComb.familyColorable_isStable_ne`.

## References

* A. Schrijver, *Vertex-critical subgraphs of Kneser graphs*, Nieuw Arch. Wisk. 26 (1978), 454–461.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 17.31, p. 307.
-/

@[expose] public section

open SimpleGraph

namespace TopComb

variable {V : Type*} {n k : ℕ}

/-- A graph is **vertex-critical** if the deletion of any vertex decreases the chromatic number by
one: `χ(G) = χ(G - v) + 1`. -/
def IsVertexCritical (G : SimpleGraph V) : Prop :=
  ∀ v, G.chromaticNumber = (G.induce {v}ᶜ).chromaticNumber + 1

/-- One more colour for the vertex `v` extends a colouring of `G - v` to `G`. -/
theorem colorable_succ_of_induce_compl {G : SimpleGraph V} {v : V}
    (h : (G.induce {v}ᶜ).Colorable n) : G.Colorable (n + 1) := by
  classical
  obtain ⟨c⟩ := h
  refine ⟨Coloring.mk (fun w => if hw : w = v then Fin.last n else (c ⟨w, hw⟩).castSucc) ?_⟩
  intro a b hab
  by_cases ha : a = v
  · have hb : b ≠ v := fun hb => hab.ne (ha.trans hb.symm)
    rw [dite_eq_left ha, dite_eq_right hb]
    exact (Fin.castSucc_lt_last _).ne'
  · by_cases hb : b = v
    · rw [dite_eq_right ha, dite_eq_left hb]
      exact (Fin.castSucc_lt_last _).ne
    · rw [dite_eq_right ha, dite_eq_right hb]
      exact fun h => c.valid (show (G.induce {v}ᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
        (Fin.castSucc_injective _ h)

/-- `χ(G) ≤ χ(G - v) + 1`. -/
theorem chromaticNumber_le_induce_compl_add_one (G : SimpleGraph V) (v : V) :
    G.chromaticNumber ≤ (G.induce {v}ᶜ).chromaticNumber + 1 := by
  by_cases h : (G.induce {v}ᶜ).chromaticNumber = ⊤
  · simp [h]
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
    have := chromaticNumber_le_iff_colorable.1 hm.symm.le
    rw [← hm]
    exact_mod_cast (colorable_succ_of_induce_compl this).chromaticNumber_le

/-- A cyclically stable set, an independent set of the cycle on `[n]`, is `2`-stable. -/
theorem isStable_two_of_isCyclicallyStable {S : Finset (Fin n)} (hS : S.IsCyclicallyStable) :
    IsStable 2 S := by
  intro i hi j hj hij
  have hi' := i.2
  have hj' := j.2
  have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  by_contra hlt
  have e : (j - i).val = (j.val + n - i.val) % n := by
    rw [Fin.val_sub]
    congr 1
    omega
  have h0 : (j - i).val ≠ 0 := fun h => by
    rw [e] at h
    rcases Nat.lt_or_ge (j.val + n - i.val) n with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at h
      omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h
      omega
  exact hS hi hj hij (cycleGraph_adj'.2 (Or.inr (by omega)))

/-- **Schrijver's theorem** (vertex-criticality): for `n ≥ 2k ≥ 2`, the stable Kneser graph is
vertex-critical. -/
theorem isVertexCritical_schrijverGraph (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    IsVertexCritical (schrijverGraph n k) := by
  intro S
  refine le_antisymm (chromaticNumber_le_induce_compl_add_one _ S) ?_
  rw [chromaticNumber_schrijverGraph hk hn]
  have hmem (A : Finset.cyclicallyStableFinsets n k) := Finset.mem_cyclicallyStableFinsets.1 A.2
  obtain ⟨c, hc, hp⟩ := familyColorable_isStable_ne hk (by omega) (hmem S).1
    (isStable_two_of_isCyclicallyStable (hmem S).2)
  have hF (A : ({S}ᶜ : Set (Finset.cyclicallyStableFinsets n k))) :
      A.1.1 ∈ {σ | σ ∈ kSets n k ∧ IsStable 2 σ ∧ σ ≠ S.1} :=
    ⟨(hmem A.1).1, isStable_two_of_isCyclicallyStable (hmem A.1).2,
      fun h => A.2 (Subtype.ext h)⟩
  have hcol : ((schrijverGraph n k).induce {S}ᶜ).Colorable (n + 1 - 2 * k) :=
    ⟨Coloring.mk (fun A => ⟨c A.1.1, hc _ (hF A)⟩) fun {A B} h he => by
      have hd : Disjoint A.1.1 B.1.1 := h.2
      obtain ⟨i, j, hij⟩ := hp ![A.1.1, B.1.1] (by
        intro i; fin_cases i
        exacts [hF A, hF B]) (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [hd.symm])
      have he' : c A.1.1 = c B.1.1 := congrArg Fin.val he
      fin_cases i <;> fin_cases j <;> simp_all⟩
  have h := hcol.chromaticNumber_le
  calc _ ≤ ((n + 1 - 2 * k : ℕ) : ℕ∞) + 1 := add_le_add_left h 1
    _ = _ := by exact_mod_cast (show n + 1 - 2 * k + 1 = n - 2 * k + 2 by omega)

end TopComb
