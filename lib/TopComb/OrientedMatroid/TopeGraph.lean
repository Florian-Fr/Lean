module

public import TopComb.OrientedMatroid.FacePoset
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The tope graph of an oriented matroid

The vertices of the *tope graph* are the topes, the maximal covectors, and two different topes are
adjacent if they have a common facet, a face of corank one less.

## Main results

* `OrientedMatroid.exists_topeGraph_adj`: if `T ≠ R` are topes, then `T` has a neighbor `S` such
  that `sep S R` is a proper subset of `sep T R`.
* `OrientedMatroid.topeGraph_connected`: the tope graph is connected.
* `OrientedMatroid.dist_topeGraph`: **if `M` has no loops and no parallel elements, then the
  distance of two topes is the number of the elements that separate them**. So the tope graph is an
  isometric subgraph of the graph of a cube.
* `OrientedMatroid.dist_topeGraph_neg`: the distance of opposite topes is the number of elements.

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

namespace TopComb

namespace OrientedMatroid

open SignVector

variable {E : Type*} {M : OrientedMatroid E} {T R S Y : E → SignType} {e f : E}

section Finite

variable [Finite E]

/-- The tope graph: two different topes are adjacent if they have a common facet. -/
def topeGraph (M : OrientedMatroid E) : SimpleGraph M.topes where
  Adj T R := T ≠ R ∧ ∃ Y ∈ M.covectors, Y ≤ₛ T ∧ Y ≤ₛ R ∧ M.rank = M.corank Y + 1
  symm := ⟨fun _ _ ⟨h, Y, hY, h1, h2, h3⟩ => ⟨h.symm, Y, hY, h2, h1, h3⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem topeGraph_adj {T R : M.topes} : M.topeGraph.Adj T R ↔
    T ≠ R ∧ ∃ Y ∈ M.covectors, Y ≤ₛ T ∧ Y ≤ₛ R ∧ M.rank = M.corank Y + 1 := Iff.rfl

omit [Finite E] in
/-- Topes that are not separated by an element are equal. -/
theorem eq_of_sep_eq_empty (hT : T ∈ M.topes) (hR : R ∈ M.topes) (h : sep T R = ∅) : T = R :=
  have h0 := zeros_eq_of_mem_topes hT hR
  (conforms_of_zeros_subset h0.ge h).eq_of_zeros_subset h0.le

/-- For different topes `T` and `R` there is a neighbor of `T` that is closer to `R`. -/
theorem exists_topeGraph_adj {T R : M.topes} (h : T ≠ R) :
    ∃ S : M.topes, M.topeGraph.Adj T S ∧ sep S.1 R.1 ⊂ sep T.1 R.1 := by
  obtain ⟨e, he⟩ : (sep T.1 R.1).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 =>
    h (Subtype.ext (eq_of_sep_eq_empty T.2 R.2 h0))
  have hz := zeros_eq_of_mem_topes T.2 R.2
  obtain ⟨Y, hY, -, hYT, hr, hYz⟩ := exists_facet T.2.1 R.2.1 hz.le (zero_conforms T.1)
    (zero_conforms R.1) he
  obtain ⟨a, haY, haT⟩ : ∃ a, Y a = 0 ∧ T.1 a ≠ 0 := by
    by_contra! h'
    have h1 : Y = T.1 := hYT.eq_of_zeros_subset fun a ha => h' a ha
    rw [h1] at hr
    omega
  have haTR : a ∈ sep T.1 R.1 := (hYz haY).resolve_left haT
  have hS : ∀ {f}, f ∈ sep (Y ∘ₛ R.1) R.1 → f ∈ sep T.1 R.1 ∧ Y f ≠ 0 := fun {f} hf => by
    by_cases h1 : Y f = 0
    · have h2 := hf.2
      rw [comp_of_eq_zero h1] at h2
      exact (Set.notMem_empty f (sep_self R.1 ▸ ⟨(mem_sep_comm.mp hf).1, h2⟩)).elim
    · have h2 : (Y ∘ₛ R.1) f = T.1 f := (comp_of_ne_zero h1).trans (hYT f h1)
      exact ⟨⟨h2 ▸ hf.1, h2 ▸ hf.2⟩, h1⟩
  refine ⟨⟨Y ∘ₛ R.1, comp_mem_topes hY R.2⟩, ⟨fun h' => ?_, Y, hY, hYT, conforms_comp _ _, ?_⟩,
    (Set.ssubset_iff_of_subset fun f hf => (hS hf).1).mpr ⟨a, haTR, fun h' => (hS h').2 haY⟩⟩
  · have h1 : T.1 a = R.1 a := (congrFun (congrArg Subtype.val h') a).trans (comp_of_eq_zero haY)
    have h2 := haTR.2
    rw [← h1] at h2
    exact Set.notMem_empty a (sep_self T.1 ▸ ⟨haT, h2⟩)
  · rw [← (mem_topes_iff_corank T.2.1).mp T.2, hr]

/-- Two topes are connected by a walk that is not longer than the number of elements that separate
them. -/
theorem exists_walk_length_le (T R : M.topes) :
    ∃ p : M.topeGraph.Walk T R, p.length ≤ (sep T.1 R.1).ncard := by
  induction h : (sep T.1 R.1).ncard using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases h0 : T = R
    · subst h0
      exact ⟨.nil, Nat.zero_le _⟩
    · obtain ⟨S, hTS, hS⟩ := exists_topeGraph_adj h0
      have h1 := Set.ncard_lt_ncard hS
      obtain ⟨p, hp⟩ := ih _ (h ▸ h1) S rfl
      exact ⟨.cons hTS p, by rw [SimpleGraph.Walk.length_cons]; omega⟩

/-- **The tope graph is connected.** -/
theorem topeGraph_connected (M : OrientedMatroid E) : M.topeGraph.Connected :=
  have : Nonempty M.topes := M.topes_nonempty.to_subtype
  ⟨fun T R => (exists_walk_length_le T R).elim fun p _ => p.reachable⟩

end Finite

/-- An oriented matroid without loops and without parallel elements: for any two different elements
some covector vanishes at the first one and not at the second one. The condition excludes loops only
if there are at least two elements; an oriented matroid on one element satisfies it also if the
element is a loop. -/
def IsSimple (M : OrientedMatroid E) : Prop :=
  ∀ ⦃e f : E⦄, e ≠ f → ∃ X ∈ M.covectors, X e = 0 ∧ X f ≠ 0

variable [Finite E]

/-- In a simple oriented matroid adjacent topes are separated by at most one element. -/
theorem IsSimple.subsingleton_sep (hM : M.IsSimple) {T R : M.topes} (h : M.topeGraph.Adj T R) :
    (sep T.1 R.1).Subsingleton := by
  obtain ⟨-, Y, hY, hYT, hYR, hr⟩ := h
  intro e he f hf
  by_contra hef
  have hY0 : ∀ {g}, g ∈ sep T.1 R.1 → Y g = 0 := fun {g} hg => by
    by_contra h0
    have h1 := hg.2
    rw [← hYT g h0, ← hYR g h0] at h1
    exact Set.notMem_empty g (sep_self Y ▸ ⟨h0, h1⟩)
  obtain ⟨X, hX, h1, h2⟩ := hM hef
  refine h2 (zeros_subset_of_corank T.2.1 hY hX hYT.zeros_subset
    (((mem_topes_iff_corank T.2.1).mp T.2).trans hr) (fun g hg => ?_) he.1 (hY0 he) h1 (hY0 hf))
  -- the zeros of a tope are loops, and there are none
  exfalso
  obtain ⟨a, ha⟩ : ∃ a, a ≠ g := by
    by_contra! h
    exact hef ((h e).trans (h f).symm)
  obtain ⟨W, hW, -, h3⟩ := hM ha
  exact h3 (T.2.2 W hW hg)

omit [Finite E] in
theorem sep_subset_union (T : M.topes) (R S : M.topes) :
    sep T.1 S.1 ⊆ sep T.1 R.1 ∪ sep R.1 S.1 := by
  intro e he
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.mp h
  have hR : R.1 e ≠ 0 := fun h0 => he.1 ((zeros_eq_of_mem_topes R.2 T.2).le h0)
  have hS : S.1 e ≠ 0 := fun h0 => he.1 ((zeros_eq_of_mem_topes S.2 T.2).le h0)
  have h3 := (eq_of_notMem_sep h1 he.1 hR).trans (eq_of_notMem_sep h2 hR hS)
  have h4 := he.2
  rw [← h3] at h4
  exact Set.notMem_empty e (sep_self T.1 ▸ ⟨he.1, h4⟩)

theorem IsSimple.ncard_sep_le_length (hM : M.IsSimple) {T R : M.topes}
    (p : M.topeGraph.Walk T R) : (sep T.1 R.1).ncard ≤ p.length := by
  induction p with
  | nil => simp [sep_self]
  | @cons T S R h p ih =>
    have h1 := Set.ncard_le_ncard (sep_subset_union T S R)
    have h2 := Set.ncard_union_le (sep T.1 S.1) (sep S.1 R.1)
    have h3 := Set.ncard_le_one_iff_subsingleton.mpr (hM.subsingleton_sep h)
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- **The distance in the tope graph.** If an oriented matroid has no loops and no parallel
elements, then the distance of two topes in the tope graph is the number of elements that
separate them. -/
theorem dist_topeGraph (hM : M.IsSimple) (T R : M.topes) :
    M.topeGraph.dist T R = (sep T.1 R.1).ncard := by
  obtain ⟨p, hp⟩ := exists_walk_length_le T R
  obtain ⟨q, hq⟩ := M.topeGraph_connected.exists_walk_length_eq_dist T R
  exact le_antisymm ((SimpleGraph.dist_le p).trans hp) (hq ▸ hM.ncard_sep_le_length q)

/-- The distance of opposite topes is the number of elements, if there are at least two elements,
none of them a loop, and no two of them parallel. -/
theorem dist_topeGraph_neg [Nontrivial E] (hM : M.IsSimple) (T : M.topes) :
    M.topeGraph.dist T ⟨-T.1, neg_mem_topes T.2⟩ = Nat.card E := by
  rw [dist_topeGraph hM, ← Set.ncard_univ]
  congr 1
  refine Set.eq_univ_of_forall fun e => ⟨fun h => ?_, (neg_neg (T.1 e)).symm⟩
  obtain ⟨a, ha⟩ := exists_ne e
  obtain ⟨W, hW, -, h3⟩ := hM ha
  exact h3 (T.2.2 W hW h)

end OrientedMatroid

end TopComb
