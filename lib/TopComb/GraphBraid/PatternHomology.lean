module

public import TopComb.GraphBraid.DiscreteOrderHomology
public import TopComb.GraphBraid.PatternExpansion

/-!
# Relabelling, and the homology of the patterns with a distinguished label

An injective map between sets of labels gives isomorphic posets of patterns. Hence for `k` different
labels the poset depends only on the number `k`. The homology of the poset of the patterns with a
distinguished label is the direct sum, over the labels, of the homology of the posets of the
patterns of the other points. For `k` different labels all summands are isomorphic.

## Main definitions

* `TopComb.Multigraph.contentPartMapIso`: the isomorphism for an injective map of labels.
* `TopComb.Multigraph.labelPart Γ A k`: the patterns with the labels `0, …, k - 1`, each of them
  used once, for the set `A` of allowed ends of edges.

## Main results

* `TopComb.Multigraph.nonempty_orderIso_labelPart`: the posets for `k` different labels.
* `TopComb.Multigraph.finrank_orderHomology_pointedPart`: the homology of the poset of the patterns
  with a distinguished label, as a sum over the labels.
* `TopComb.Multigraph.finrank_orderHomology_pointedPart_univ`: **for `k` different labels its rank
  is `k` times the rank for `k - 1` labels.**

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201.
-/

@[expose] public section

noncomputable section

open Set Module

universe u v w w'

namespace TopComb.Multigraph

open VertexState ContentPattern

/-! ### Relabelling -/

section Map

variable {V : Type u} {E : Type v} {I : Type w} {J : Type w'} {Γ : Multigraph V E}

/-- The state of a vertex with other labels. -/
def VertexState.map (f : I → J) (o : VertexState E I) : VertexState E J :=
  Option.map (Prod.map f id) o

@[simp] theorem VertexState.map_none (f : I → J) :
    VertexState.map f (none : VertexState E I) = none := rfl

@[simp] theorem VertexState.map_some (f : I → J) (l : I) (k : Option (E × Bool)) :
    VertexState.map f (some (l, k) : VertexState E I) = some (f l, k) := rfl

theorem VertexState.map_eq_some_iff {f : I → J} {o : VertexState E I} {j : J}
    {k : Option (E × Bool)} : o.map f = some (j, k) ↔ ∃ l, o = some (l, k) ∧ f l = j := by
  rcases o with _ | ⟨l, m⟩
  · simp
  · simp [and_comm, eq_comm (a := l)]

theorem VertexState.label_map (f : I → J) (o : VertexState E I) :
    (o.map f).label = o.label.map f := by
  rcases o with _ | ⟨l, m⟩ <;> simp

theorem VertexState.pushed_map (f : I → J) (o o' : VertexState E I) (h : E × Bool) :
    VertexState.pushed (o.map f) (o'.map f) h = (VertexState.pushed o o' h).map f := by
  rcases o with _ | ⟨l, m⟩
  · rcases o' with _ | ⟨l, _ | m⟩
    · simp
    · simp
    · by_cases hm : m = h <;> simp [hm]
  · simp

theorem VertexState.map_injective {f : I → J} (hf : Function.Injective f) :
    Function.Injective (VertexState.map (E := E) f) :=
  Option.map_injective (hf.prodMap Function.injective_id)

theorem VertexState.isFace_map_iff {f : I → J} (hf : Function.Injective f)
    {o o' : VertexState E I} : IsFace (o.map f) (o'.map f) ↔ IsFace o o' := by
  refine or_congr (map_injective hf).eq_iff ⟨?_, ?_⟩
  · rintro ⟨j, h, h1, h2⟩
    obtain ⟨l, rfl, rfl⟩ := map_eq_some_iff.1 h1
    exact ⟨l, h, rfl, h2.imp (fun h2 => map_injective hf h2) fun h2 => map_injective hf h2⟩
  · rintro ⟨l, h, rfl, h2⟩
    exact ⟨f l, h, rfl, h2.imp (fun h2 => by rw [h2]; rfl) fun h2 => by rw [h2]; rfl⟩

/-- The pattern with other labels. -/
def ContentPattern.map (f : I → J) (p : Γ.ContentPattern I) : Γ.ContentPattern J where
  state v := (p.state v).map f
  word e := (p.word e).map f
  ends_eq v j h hj := by
    obtain ⟨l, hl, -⟩ := map_eq_some_iff.1 hj
    exact p.ends_eq v l h hl

theorem ContentPattern.map_le_map_iff {f : I → J} (hf : Function.Injective f)
    {p q : Γ.ContentPattern I} : p.map f ≤ q.map f ↔ p ≤ q := by
  refine and_congr (forall_congr' fun v => isFace_map_iff hf) (forall_congr' fun e => ?_)
  have h1 : ∀ h, pushed (p.map f) (q.map f) h = (pushed p q h).map f := fun h =>
    pushed_map f _ _ h
  rw [h1, h1]
  change (p.word e).map f = _ ++ ((q.word e).map f ++ _) ↔ _
  rw [← List.map_append, ← List.map_append, (List.map_injective_iff.2 hf).eq_iff]

theorem ContentPattern.isAllowed_map_iff {f : I → J} {A : Set (E × Bool)}
    {p : Γ.ContentPattern I} : (p.map f).IsAllowed A ↔ p.IsAllowed A := by
  refine forall_congr' fun v => ⟨fun h l k hl => h (f l) k (map_eq_some_iff.2 ⟨l, hl, rfl⟩),
    fun h j k hj => ?_⟩
  obtain ⟨l, hl, -⟩ := map_eq_some_iff.1 hj
  exact h l k hl

variable [Fintype V] [Fintype E]

theorem ContentPattern.content_map (f : I → J) (p : Γ.ContentPattern I) :
    (p.map f).content = p.content.map f := by
  rw [content, content, Multiset.map_add, ← Multiset.coe_mapAddMonoidHom, map_sum, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => label_map f _)
    (Finset.sum_congr rfl fun e _ => ?_)
  exact (Multiset.map_coe _ _).symm

/-- If all labels of a pattern are in the image of `f`, then the pattern arises by relabelling. -/
theorem ContentPattern.exists_map_eq {f : I → J} {q : Γ.ContentPattern J}
    (hq : ∀ j ∈ q.content, j ∈ range f) : ∃ p : Γ.ContentPattern I, p.map f = q := by
  have h1 : ∀ v, ∃ o : VertexState E I, o.map f = q.state v := fun v => by
    rcases h : q.state v with _ | ⟨j, k⟩
    · exact ⟨none, rfl⟩
    · obtain ⟨l, rfl⟩ := hq j (Multiset.mem_add.2 (Or.inl (Multiset.mem_sum.2
        ⟨v, Finset.mem_univ v, by rw [h]; simp⟩)))
      exact ⟨some (l, k), rfl⟩
  have h2 : ∀ e, ∃ w : List I, w.map f = q.word e := fun e => by
    have : q.word e ∈ range (List.map f) := by
      rw [range_list_map]
      exact fun j hj => hq j (Multiset.mem_of_le (q.word_le_content e) hj)
    exact this
  choose o ho using h1
  choose w hw using h2
  refine ⟨⟨o, w, fun v l h hl => q.ends_eq v (f l) h ?_⟩,
    ContentPattern.ext (funext ho) (funext hw)⟩
  rw [← ho, hl]
  rfl

/-- **Relabelling.** An injective map of labels gives an isomorphism of the posets of patterns. -/
def contentPartMapIso (f : I ↪ J) (A : Set (E × Bool)) (c : Multiset I) :
    Γ.contentPart A c ≃o Γ.contentPart A (c.map f) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun p => ⟨p.1.map f, by
      rw [content_map, p.2.1], isAllowed_map_iff.2 p.2.2⟩) fun _ _ => map_le_map_iff f.injective)
    fun q => by
      obtain ⟨p, hp⟩ := exists_map_eq (f := f) (q := q.1) fun j hj => by
        rw [q.2.1] at hj
        obtain ⟨l, -, h⟩ := Multiset.mem_map.1 hj
        exact ⟨l, h⟩
      refine ⟨⟨p, Multiset.map_injective f.injective ?_, isAllowed_map_iff.1 (hp ▸ q.2.2)⟩,
        Subtype.ext hp⟩
      rw [← content_map, hp, q.2.1]

variable (Γ) in
/-- **The patterns with `k` different labels**: the content is the set `{0, …, k - 1}`, and points
move only on the ends of edges in `A`. -/
abbrev labelPart (A : Set (E × Bool)) (k : ℕ) : Set (Γ.ContentPattern (Fin k)) :=
  Γ.contentPart A (Finset.univ : Finset (Fin k)).val

/-- If the labels are different, then the poset depends only on their number. -/
theorem nonempty_orderIso_labelPart (A : Set (E × Bool)) {c : Multiset I} (hc : c.Nodup) {k : ℕ}
    (hk : c.card = k) : Nonempty (Γ.labelPart A k ≃o Γ.contentPart A c) := by
  let e := Finset.equivFinOfCardEq (s := ⟨c, hc⟩) hk
  let f : Fin k ↪ I := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have h1 : (Finset.univ : Finset (Fin k)).val.map f = c := by
    have h2 : (Finset.univ.map f) = ⟨c, hc⟩ := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ (e.symm j).2, fun hi => ⟨e ⟨i, hi⟩, by simp [f]⟩⟩
    exact congrArg Finset.val h2
  exact ⟨(contentPartMapIso f A _).trans (orderIsoOfEq _ _ (by rw [h1]))⟩

end Map

/-! ### The patterns with a distinguished label -/

section Pointed

variable {V E : Type u} {I : Type} {Γ : Multigraph V E} [Fintype V] [Fintype E]
  {A : Set (E × Bool)} {c : Multiset I} {R : Type u} [CommRing R] {i : ℕ}

instance finite_pointedPart [Finite I] : Finite (Γ.PointedPart A c) := inferInstance

/-- The homology of the poset of the patterns with a distinguished label is the direct sum over the
labels. -/
def pointedPartHomologyEquiv [Fintype I] (A : Set (E × Bool)) (c : Multiset I) :
    (∀ l, orderHomology R i (Γ.removePart A c l)) ≃ₗ[R] orderHomology R i (Γ.PointedPart A c) :=
  orderHomologySigmaEquiv fun l => Γ.removePart A c l

theorem finrank_orderHomology_pointedPart [Nontrivial R] [IsNoetherianRing R] [Fintype I]
    [∀ l, Module.Free R (orderHomology R i (Γ.removePart A c l))] :
    finrank R (orderHomology R i (Γ.PointedPart A c)) =
      ∑ l, finrank R (orderHomology R i (Γ.removePart A c l)) :=
  finrank_orderHomology_sigma _

/-- If the label `l` is removed from `k` different labels, then `k - 1` different labels remain. -/
theorem nonempty_orderIso_removePart {k : ℕ} (l : Fin k) :
    Nonempty (Γ.labelPart A (k - 1) ≃o
      Γ.removePart A (Finset.univ : Finset (Fin k)).val l) := by
  classical
  have hl : l ∈ (Finset.univ : Finset (Fin k)).val := Finset.mem_univ l
  obtain ⟨e⟩ := nonempty_orderIso_labelPart (Γ := Γ) A
    ((Finset.univ : Finset (Fin k)).nodup.erase l) (k := k - 1) (by
      rw [Multiset.card_erase_of_mem hl]
      simp)
  exact ⟨e.trans (orderIsoOfEq _ _ (removePart_eq_contentPart hl).symm)⟩

/-- **The patterns with a distinguished label, for `k` different labels.** Over a field the
dimension of the homology is `k` times the dimension for `k - 1` different labels. -/
theorem finrank_orderHomology_pointedPart_univ (F : Type u) [Field F] (Γ : Multigraph V E)
    (A : Set (E × Bool)) (i k : ℕ) :
    finrank F (orderHomology F i (Γ.PointedPart A (Finset.univ : Finset (Fin k)).val)) =
      k * finrank F (orderHomology F i (Γ.labelPart A (k - 1))) := by
  rw [finrank_orderHomology_pointedPart, Finset.sum_congr rfl fun l _ =>
    (orderHomologyCongr (R := F) (i := i)
      (nonempty_orderIso_removePart (Γ := Γ) (A := A) l).some).finrank_eq.symm]
  simp

end Pointed

end TopComb.Multigraph
