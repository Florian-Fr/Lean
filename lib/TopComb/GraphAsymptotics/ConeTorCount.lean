module

public import TopComb.GraphAsymptotics.BaseEstimate
public import TopComb.GraphAsymptotics.ContentCount

/-!
# The dimension of `Tor_0` for all contents

For a system of links between components without circles, the space `Tor_0` of the module of tuples
of words and multisets is the free module on the classes of tuples. This file computes its dimension
for all contents, also for those with repeated labels: it is the number of tuples with one word for
each class of linked components without a multiset, and with one multiset for each other class.

## Main results

* `TopComb.GraphAsymptotics.EndPlacement.letterDim_partModule_eq_partCount`: the dimensions of the
  module of tuples.
* `TopComb.GraphAsymptotics.ComponentLinks.card_partClass_eq_partCount`: the number of classes of
  tuples.
* `TopComb.GraphAsymptotics.ComponentLinks.letterDim_coneTor_zero_eq_partCount`: **the dimension of
  `Tor_0` for a system of links**.
* `TopComb.Multigraph.letterDim_coneTor_star_zero_eq_partCount`: the dimension of `Tor_0` for the
  midpoints of the edges of a graph.
* `TopComb.Multigraph.isLittleO_letterDim_coneTor_star_zero_sub`: its leading term for the contents
  `paddedContent k α`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Lemma 6.5 and Proposition 3.10.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Asymptotics Filter

universe u

namespace TopComb.GraphAsymptotics

variable {X W M L : Type u} {I : Type} {F : Type u} [Field F] [Finite W] [Finite M]

section Module

variable [Fintype X] (ε : EndPlacement X W M)

/-- **The dimensions of the module of tuples**, for all contents. -/
theorem EndPlacement.letterDim_partModule_eq_partCount (c : LetterContent X I) :
    letterDim (ε.partModule I F) c = partCount (Nat.card M) (Nat.card W) c.content := by
  rw [← card_part_eq_partCount W M]
  cases nonempty_fintype (WordsAndSets.Part W M c.content)
  exact (finrank_finsupp_self F).trans Nat.card_eq_fintype_card.symm

end Module

namespace ComponentLinks

variable {A : ComponentLinks W M L}

/-- **The number of classes of tuples** for all contents, if no class of linked components is a
circle: the number of tuples of `n` words and `m` multisets, where `m` is the number of classes of
linked components with a multiset, and `n` is the number of the other classes. -/
theorem card_partClass_eq_partCount (hA : A.IsOpen) (c : Multiset I) :
    Nat.card (A.PartClass c) = partCount A.numSets A.numWords c := by
  revert hA
  refine glueInduction (motive := fun W L _ A => A.IsOpen →
    Nat.card (A.PartClass c) = partCount A.numSets A.numWords c) ?_ ?_ A
  · intro W L _ A h hA
    rw [card_partClass_of_ends_eq_inr (h.exists_ends_eq_inr hA), card_part_eq_partCount,
      h.numWords_eq]
    rfl
  · intro W L _ A e b i σ y h h' ih hA
    rw [Nat.card_congr (glueClassEquiv h h' c), ih (hA.glue h h'), numSets_glue, numWords_glue]

/-- The dimension of the cokernel of the differences of the actions of the two ends of the links,
for all contents. -/
theorem finrank_quotient_letterSub_eq_partCount (hA : A.IsOpen) (c : Multiset I) :
    finrank F ((WordsAndSets.Part W M c →₀ F) ⧸ A.letterSubRange F c) =
      partCount A.numSets A.numWords c := by
  rw [(A.quotientLetterSubEquiv F c).finrank_eq, ← card_partClass_eq_partCount hA]
  have : Finite (A.PartClass c) := .of_surjective _ A.surjective_partClass
  cases nonempty_fintype (A.PartClass c)
  rw [finrank_finsupp_self, Nat.card_eq_fintype_card]

variable [Fintype X] {ε : EndPlacement X W M} {a : L → Bool → X}

/-- **The dimension of `Tor_0` for a system of links** without circles, for all contents. -/
theorem letterDim_coneTor_zero_eq_partCount (hO : A.IsOpen)
    (ha : Function.Injective (Function.uncurry a))
    (hA : ∀ e b, ε.place (a e b) = some (A.ends e b)) {l : List L} (hl : l.Nodup)
    (hl' : ∀ e, e ∈ l) (c : LetterContent X I) :
    letterDim ((coneTor (l.map fun e => pairCone (a e)) 0).obj (ε.partModule I F)) c =
      partCount A.numSets A.numWords c.content := by
  have h1 : ⨆ v ∈ l.map fun e => pairCone (a e), LinearMap.range
      (vertexLinear v (ε.partModule I F) c) = A.letterSubRange F c.content := by
    refine Eq.trans (le_antisymm (iSup₂_le fun v hv => ?_) (iSup_le fun e => ?_))
      (iSup_congr fun e => ε.range_vertexLinear_pairCone (hA e false) (hA e true))
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hv
      exact le_iSup (fun e => LinearMap.range (vertexLinear (pairCone (a e)) _ _)) e
    · exact le_iSup₂_of_le (pairCone (a e)) (List.mem_map_of_mem (hl' e)) le_rfl
  refine (TopComb.GraphAsymptotics.letterDim_coneTor_zero _
    (List.pairwise_map.2 (hl.imp (disjoint_pairCone_ends ha))) _).trans ?_
  exact (congrArg (fun S : Submodule F (WordsAndSets.Part W M c.content →₀ F) =>
    finrank F ((WordsAndSets.Part W M c.content →₀ F) ⧸ S)) h1).trans
      (finrank_quotient_letterSub_eq_partCount hO c.content)

end ComponentLinks

end TopComb.GraphAsymptotics

/-! ### Graphs -/

namespace TopComb.Multigraph

open GraphAsymptotics

variable {F : Type u} [Field F] {V E : Type u} [Finite V] [Fintype E]
  {Γ : Multigraph V E} {Q : Set V} (h2 : ∀ v, Γ.degree v ≠ 2) (hV : ∀ v, ∃ e b, Γ.ends e b = v)
  {l : List E} (hl : l.Nodup) (hl' : ∀ e, e ∈ l)
include h2 hV hl hl'

/-- **The dimension of `Tor_0` for the midpoints of the edges**, for all contents: the number of
tuples of `E^Q` multisets and `Λ^Q` words. -/
theorem letterDim_coneTor_star_zero_eq_partCount {I : Type}
    (c : LetterContent ((E × Bool) × Bool) I) :
    letterDim ((coneTor (l.map midpointCone) 0).obj ((Γ.starPlacement Q).partModule I F)) c =
      partCount (Γ.numEssential Q) (Γ.numInessential Q) c.content := by
  rw [← numWords_starLinks h2 hV, ← numSets_starLinks h2 hV]
  exact ComponentLinks.letterDim_coneTor_zero_eq_partCount (a := fun e b => ((e, b), true))
    isOpen_starLinks (fun _ _ h => congrArg Prod.fst h) (fun _ _ => rfl) hl hl' c

/-- **The leading term of the dimension of `Tor_0`** for the contents `paddedContent k α`, if the
graph exploded at `Q` has at least one component. The exponent is `|α| + Δ^Q - 1`. -/
theorem isLittleO_letterDim_coneTor_star_zero_sub (h : 1 ≤ Γ.numComponents Q) (α : Multiset ℕ) :
    (fun k => (letterDim ((coneTor (l.map midpointCone) 0).obj
        ((Γ.starPlacement Q).partModule ℕ F)) ⟨paddedContent k α⟩ : ℝ) -
      α.countPerms * (Γ.numInessential Q).multichoose (Multiset.card α) /
        ((Multiset.card α + (Γ.numComponents Q - 1)).factorial : ℝ) *
          (k : ℝ) ^ (Multiset.card α + (Γ.numComponents Q - 1))) =o[atTop]
      fun k : ℕ => (k : ℝ) ^ (Multiset.card α + (Γ.numComponents Q - 1)) := by
  rw [numComponents_eq_add hV] at h ⊢
  simp only [letterDim_coneTor_star_zero_eq_partCount h2 hV hl hl']
  exact isLittleO_partCount_sub h α

end TopComb.Multigraph
