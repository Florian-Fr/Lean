module

public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TopComb.GraphBraid.LabelledConfigurations
public import TopComb.GraphBraid.UnorderedLeaves

/-!
# Configurations with repeated labels

Let `f` be a labelling of `n` numbered points on a finite graph, and let `G` be the group of the
permutations of the points that preserve `f`. The points with the same label become
indistinguishable in the orbit space of `G` on the space of `n` ordered points. This module compares
the orbit space with the poset of the patterns of labelled points whose content is the multiset of
the values of `f`: two patterns of numbered points give the same pattern of labelled points if and
only if they are in one orbit of `G`, and every pattern of labelled points with this content
arises.

## Main definitions

* `TopComb.Multigraph.Pattern.labelMap`: the pattern of labelled points of a pattern of numbered
  points and a labelling.
* `TopComb.Multigraph.labelOrbitIso`: **the poset of the orbits of patterns is the poset of the
  patterns of labelled points** with the given content.

## Main results

* `TopComb.Multigraph.Pattern.labelMap_le_labelMap_iff`: the order of the patterns of labelled
  points in terms of patterns of numbered points.
* `TopComb.Multigraph.nonempty_homotopyEquiv_labelledPoints`: **the orbit space of `G` is homotopy
  equivalent to the order complex of the poset of patterns with the content of `f`** in which
  exactly the ends of edges at the vertices of degree different from one are allowed.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201.
* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open Set MulAction TauCeti TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex
open TopComb.InverseBundle
open scoped ContinuousMap Classical

universe u v w w'

namespace TopComb.Multigraph

open VertexState ContentPattern

/-! ### Multisets with a given image -/

section Multiset

variable {I : Type w} {J : Type w'} {f : J → I}

private theorem exists_eq_add_of_map {d : Multiset J} {a b : Multiset I} (h : d.map f = a + b) :
    ∃ a' b', d = a' + b' ∧ a'.map f = a ∧ b'.map f = b := by
  induction a using Multiset.induction generalizing d with
  | empty => exact ⟨0, d, (zero_add d).symm, rfl, h.trans (zero_add b)⟩
  | cons x a ih =>
    rw [Multiset.cons_add] at h
    obtain ⟨j, hj, rfl, h1⟩ := (Multiset.map_eq_cons f d _ _).2 h
    obtain ⟨a', b', h2, rfl, rfl⟩ := ih h1
    refine ⟨j ::ₘ a', b', ?_, Multiset.map_cons _ _ _, rfl⟩
    rw [Multiset.cons_add, ← h2, Multiset.cons_erase hj]

private theorem exists_eq_sum_of_map {K : Type*} (S : Finset K) {d : Multiset J}
    {m : K → Multiset I} (h : d.map f = ∑ x ∈ S, m x) :
    ∃ g : K → Multiset J, d = ∑ x ∈ S, g x ∧ ∀ x ∈ S, (g x).map f = m x := by
  induction S using Finset.induction_on generalizing d with
  | empty => exact ⟨0, Multiset.map_eq_zero.1 h, by simp⟩
  | insert x S hx ih =>
    rw [Finset.sum_insert hx] at h
    obtain ⟨a, b, rfl, h1, h2⟩ := exists_eq_add_of_map h
    obtain ⟨g, rfl, hg⟩ := ih h2
    refine ⟨Function.update g x a, ?_, fun y hy => ?_⟩
    · rw [Finset.sum_insert hx, Function.update_self, Finset.sum_congr rfl fun y hy =>
        (Function.update_of_ne (ne_of_mem_of_not_mem hy hx) a g).symm]
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hy hx), hg y hy]

private theorem exists_list_of_map {d : Multiset J} {l : List I} (h : d.map f = l) :
    ∃ l' : List J, (l' : Multiset J) = d ∧ l'.map f = l := by
  induction l generalizing d with
  | nil => exact ⟨[], (Multiset.map_eq_zero.1 h).symm, rfl⟩
  | cons x l ih =>
    obtain ⟨j, hj, rfl, h1⟩ := (Multiset.map_eq_cons f d (l : Multiset I) _).2 h
    obtain ⟨l', h2, rfl⟩ := ih h1
    exact ⟨j :: l', by rw [← Multiset.cons_coe, h2, Multiset.cons_erase hj], rfl⟩

end Multiset

variable {V : Type u} {E : Type v} {Γ : Multigraph V E} {n : ℕ} {I : Type w} {J : Type w'}

/-! ### Relabelling by arbitrary maps -/

section Relabel

theorem VertexState.moving_map (f : I → J) (o : VertexState E I) (h : E × Bool) :
    (o.map f).moving h = (o.moving h).map f := by
  rcases o with _ | ⟨l, _ | m⟩
  · rfl
  · rfl
  · by_cases hm : m = h <;> simp [hm]

theorem ContentPattern.map_mono (f : I → J) {p q : Γ.ContentPattern I} (h : p ≤ q) :
    p.map f ≤ q.map f := by
  refine ⟨fun v => ?_, fun e => ?_⟩
  · rcases h.1 v with h1 | ⟨l, k, h1, h2⟩
    · exact Or.inl (congrArg (VertexState.map f) h1)
    · refine Or.inr ⟨f l, k, congrArg (VertexState.map f) h1, h2.imp (fun h2 => ?_) fun h2 => ?_⟩
      · exact congrArg (VertexState.map f) h2
      · exact congrArg (VertexState.map f) h2
  · have h1 : ∀ h, pushed (p.map f) (q.map f) h = (pushed p q h).map f := fun h =>
      pushed_map f _ _ h
    rw [h1, h1]
    change (p.word e).map f = _ ++ ((q.word e).map f ++ _)
    rw [← List.map_append, ← List.map_append, ← h.2]

theorem ContentPattern.map_map {K : Type*} (f : I → J) (g : J → K) (p : Γ.ContentPattern I) :
    (p.map f).map g = p.map (g ∘ f) :=
  ContentPattern.ext (funext fun v => by
    change VertexState.map g (VertexState.map f _) = VertexState.map _ _
    rcases p.state v with _ | ⟨l, k⟩ <;> rfl) (funext fun e => List.map_map)

variable [Fintype V] [Fintype E]

/-- **Every content can be lifted.** If the content of a pattern is the image of the multiset `d`
under `f`, then the pattern arises by relabelling from a pattern with the content `d`. -/
theorem ContentPattern.exists_map_eq_of_content {f : J → I} {d : Multiset J}
    {q : Γ.ContentPattern I} (h : d.map f = q.content) :
    ∃ p : Γ.ContentPattern J, p.content = d ∧ p.map f = q := by
  obtain ⟨d₁, d₂, rfl, h1, h2⟩ := exists_eq_add_of_map h
  obtain ⟨g₁, rfl, h3⟩ := exists_eq_sum_of_map _ h1
  obtain ⟨g₂, rfl, h4⟩ := exists_eq_sum_of_map _ h2
  have h5 : ∀ v, ∃ o : VertexState E J, o.label = g₁ v ∧ o.map f = q.state v := fun v => by
    have h4 := h3 v (Finset.mem_univ v)
    rcases h5 : q.state v with _ | ⟨l, k⟩
    · rw [h5] at h4
      exact ⟨none, (Multiset.map_eq_zero.1 h4).symm, rfl⟩
    · rw [h5] at h4
      obtain ⟨j, hj, rfl⟩ := Multiset.map_eq_singleton.1 h4
      exact ⟨some (j, k), hj.symm, rfl⟩
  choose o ho ho' using h5
  choose l hl hl' using fun e => exists_list_of_map (h4 e (Finset.mem_univ e))
  refine ⟨⟨o, l, fun v j k hj => q.ends_eq v (f j) k ?_⟩, ?_,
    ContentPattern.ext (funext ho') (funext hl')⟩
  · rw [← ho', hj]
    rfl
  · exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => ho v)
      (Finset.sum_congr rfl fun e _ => hl e)

end Relabel

/-! ### Two patterns with the same image -/

section Spots

/-- The label of the point at a vertex, or of the point with a given number in the middle of an
edge. -/
private def label? (s : Γ.ContentPattern I) : V ⊕ E × ℕ → Option I
  | .inl v => Option.map Prod.fst (s.state v)
  | .inr x => (s.word x.1)[x.2]?

private theorem label?_map (f : I → J) (s : Γ.ContentPattern I) (x : V ⊕ E × ℕ) :
    label? (s.map f) x = (label? s x).map f := by
  rcases x with v | x
  · change Option.map Prod.fst (VertexState.map f _) = Option.map f (Option.map Prod.fst _)
    rcases s.state v with _ | ⟨l, k⟩ <;> rfl
  · exact List.getElem?_map

variable [Fintype V] [Fintype E] {s t : Γ.ContentPattern (Fin n)}

private theorem exists_label? (h : s.content = (Finset.univ : Finset (Fin n)).val) (i : Fin n) :
    ∃ x, label? s x = some i := by
  obtain ⟨a, ha, -⟩ := existsUnique_isAt h i
  cases a with
  | rest v => exact ⟨.inl v, congrArg (Option.map Prod.fst) ha⟩
  | move e b => exact ⟨.inl (Γ.ends e b), congrArg (Option.map Prod.fst) ha⟩
  | mid e =>
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 ha
    exact ⟨.inr (e, m), hm⟩

private theorem label?_injective (h : s.content = (Finset.univ : Finset (Fin n)).val) {i : Fin n}
    {x y : V ⊕ E × ℕ} (hx : label? s x = some i) (hy : label? s y = some i) : x = y := by
  have key : ∀ x, label? s x = some i → i ∈ s.cellContent (x.map id Prod.fst) := by
    rintro (v | ⟨e, m⟩) hx
    · obtain ⟨⟨_, k⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact mem_label.2 ⟨k, h1⟩
    · exact List.mem_of_getElem? hx
  obtain ⟨a, ha, h1⟩ := exists_isAt (key x hx)
  obtain ⟨b, hb, h2⟩ := exists_isAt (key y hy)
  rw [(existsUnique_isAt h i).unique ha hb, h2] at h1
  rcases x with v | ⟨e, m⟩ <;> rcases y with v' | ⟨e', m'⟩ <;>
    simp only [Sum.map_inl, Sum.map_inr, id, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h1
  · rw [h1]
  · subst h1
    have h3 : (s.word e').Nodup :=
      Multiset.coe_nodup.1 (Multiset.nodup_of_le (s.word_le_content e') (h ▸ Finset.nodup _))
    have h4 : (s.word e')[m]? = some i := hx
    have h5 : (s.word e')[m']? = some i := hy
    obtain ⟨h6, -⟩ := List.getElem?_eq_some_iff.1 h4
    rw [(h3.getElem?_inj h6).1 (h4.trans h5.symm)]

/-- **Two patterns with `n` different labels and the same image** under a labelling differ by a
permutation that preserves the labelling. -/
theorem ContentPattern.exists_perm_of_map_eq (hs : s.content = (Finset.univ : Finset (Fin n)).val)
    (ht : t.content = (Finset.univ : Finset (Fin n)).val) {f : Fin n → I}
    (h : s.map f = t.map f) : ∃ σ : fiberSubgroup f, s = t.map (σ : Equiv.Perm (Fin n)) := by
  have h1 : ∀ x, (label? s x).map f = (label? t x).map f := fun x => by
    rw [← label?_map, ← label?_map, h]
  have h2 : ∀ j, ∃ i x, label? t x = some j ∧ label? s x = some i ∧ f i = f j := fun j => by
    obtain ⟨x, hx⟩ := exists_label? ht j
    have h3 := h1 x
    rw [hx] at h3
    obtain ⟨i, hi, hij⟩ := Option.map_eq_some_iff.1 h3
    exact ⟨i, x, hx, hi, hij⟩
  choose σ x hx hσ hf using h2
  have hinj : Function.Injective σ := fun j j' hj => by
    have h3 := label?_injective hs (hσ j) (hj ▸ hσ j')
    exact Option.some_injective _ ((hx j).symm.trans (h3 ▸ hx j'))
  have h3 : ∀ y, label? s y = (label? t y).map σ := fun y => by
    have h4 := h1 y
    rcases h5 : label? t y with _ | j
    · rw [h5] at h4
      exact Option.map_eq_none_iff.1 h4
    · rw [label?_injective ht h5 (hx j)]
      exact hσ j
  refine ⟨⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj),
    mem_fiberSubgroup.2 hf⟩,
    ContentPattern.ext (funext fun v => ?_) (funext fun e => List.ext_getElem? fun m =>
      (h3 (.inr (e, m))).trans List.getElem?_map.symm)⟩
  have h4 : Option.map Prod.fst (s.state v) = Option.map σ (Option.map Prod.fst (t.state v)) :=
    h3 (.inl v)
  have h5 : VertexState.map f (s.state v) = VertexState.map f (t.state v) :=
    congrFun (congrArg state h) v
  change s.state v = VertexState.map σ (t.state v)
  revert h4 h5
  rcases s.state v with _ | ⟨i, k⟩ <;> rcases t.state v with _ | ⟨j, k'⟩ <;>
    simp +contextual

end Spots

/-! ### Patterns of numbered points and labellings -/

namespace Pattern

variable {p q : Γ.Pattern n}

theorem IsLabelling.smul {s : Γ.ContentPattern (Fin n)} (h : p.IsLabelling s)
    (σ : Equiv.Perm (Fin n)) : (σ • p).IsLabelling (s.map σ) where
  isAt_iff i a := by
    refine Iff.trans ?_ (h.isAt_iff (σ.symm i) a)
    have key : ∀ (o : VertexState E (Fin n)) k,
        o.map σ = some (i, k) ↔ o = some (σ.symm i, k) := fun o k => by
      rw [map_eq_some_iff]
      exact ⟨fun ⟨l, h1, h2⟩ => by rw [h1, ← h2, Equiv.symm_apply_apply],
        fun h1 => ⟨_, h1, σ.apply_symm_apply i⟩⟩
    cases a with
    | rest v => exact key _ _
    | move e b => exact key _ _
    | mid e =>
      refine List.mem_map.trans ⟨fun ⟨j, h1, h2⟩ => ?_, fun h1 => ⟨_, h1, σ.apply_symm_apply i⟩⟩
      rw [← h2, Equiv.symm_apply_apply]
      exact h1
  pairwise e := by
    have h1 : (s.map σ).fullWord e = (s.fullWord e).map σ := by
      rw [fullWord, fullWord, List.map_append, List.map_append]
      exact congrArg₂ (· ++ ·) (moving_map _ _ _) (congrArg (_ ++ ·) (moving_map _ _ _))
    rw [h1]
    refine List.pairwise_map.2 ((h.pairwise e).imp fun {i j} h2 => ?_)
    rwa [lt_smul, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem labelling_smul (σ : Equiv.Perm (Fin n)) (p : Γ.Pattern n) :
    (σ • p).labelling = p.labelling.map σ :=
  have h := p.isLabelling_labelling.smul σ
  le_antisymm ((σ • p).isLabelling_labelling.mono h le_rfl)
    (h.mono (σ • p).isLabelling_labelling le_rfl)

/-- **The pattern of labelled points** of a pattern of numbered points and a labelling. -/
def labelMap (f : Fin n → I) (p : Γ.Pattern n) : Γ.ContentPattern I := p.labelling.map f

theorem labelMap_mono (f : Fin n → I) (h : p ≤ q) : p.labelMap f ≤ q.labelMap f :=
  map_mono f (labelling_le_labelling_iff.2 h)

theorem labelMap_smul {f : Fin n → I} (σ : fiberSubgroup f) (p : Γ.Pattern n) :
    (σ • p).labelMap f = p.labelMap f := by
  change ((σ : Equiv.Perm (Fin n)) • p).labelling.map f = _
  rw [labelling_smul, ContentPattern.map_map]
  exact congrArg (p.labelling.map ·) (funext (mem_fiberSubgroup.1 σ.2))

/-- The patterns below the image of a pattern are images of patterns below it. -/
theorem exists_le_labelMap_eq {f : Fin n → I} {u : Γ.ContentPattern I} (h : u ≤ q.labelMap f) :
    ∃ p ≤ q, p.labelMap f = u := by
  have hq := q.isLabelling_labelling
  let a : Fin n → Place V E := fun i => match q.place i with
    | .rest v => .rest v
    | .mid e => .mid e
    | .move e b => if u.state (Γ.ends e b) = none then .mid e else
        if u.state (Γ.ends e b) = some (f i, none) then .rest (Γ.ends e b) else .move e b
  have ha : ∀ i, (a i).IsFace Γ (q.place i) := fun i => by
    dsimp only [a]
    rcases q.place i with v | ⟨e, b⟩ | e
    · exact .refl _
    · dsimp only
      split_ifs
      · exact Or.inr ⟨e, b, rfl, Or.inr rfl⟩
      · exact Or.inr ⟨e, b, rfl, Or.inl rfl⟩
      · exact .refl _
    · exact .refl _
  have hle : q.restrict a ha ≤ q := ⟨ha, fun _ _ => Iff.rfl⟩
  have hp := (q.restrict a ha).isLabelling_labelling
  refine ⟨_, hle, eq_of_le_of_le (labelMap_mono f hle) h (funext fun v => ?_)⟩
  have h1 : IsFace (u.state v) ((q.labelling.state v).map f) := h.1 v
  have h2 := hp.isFace_state hq hle v
  change ((q.restrict a ha).labelling.state v).map f = _
  rcases h3 : q.labelling.state v with _ | ⟨i, _ | ⟨e, b⟩⟩
  · rw [h3] at h1 h2
    rw [h1.eq_of_none, h2.eq_of_none]
    rfl
  · rw [h3] at h1 h2
    rw [h1.eq_of_rest, h2.eq_of_rest]
    rfl
  · obtain rfl := q.labelling.ends_eq v i _ h3
    have h4 : q.place i = .move e b := (hq.isAt_iff i (.move e b)).1 h3
    have h5 : a i = if u.state (Γ.ends e b) = none then .mid e else
        if u.state (Γ.ends e b) = some (f i, none) then .rest (Γ.ends e b) else .move e b := by
      dsimp only [a]
      rw [h4]
    rw [h3] at h1
    rcases h1 with h1 | ⟨l, k, h6, h1 | h1⟩
    · have h1 : u.state (Γ.ends e b) = some (f i, some (e, b)) := h1
      rw [h1, ite_eq_right (by simp), ite_eq_right (by simp)] at h5
      have h7 : (q.restrict a ha).labelling.state (Γ.ends e b) = some (i, some (e, b)) :=
        (hp.isAt_iff i (.move e b)).2 h5
      rw [h1, h7]
      rfl
    · rw [h1, ite_eq_left rfl] at h5
      rw [h1, hp.state_of_mid hle (by rw [h4]; rfl) h5]
      rfl
    · obtain ⟨rfl, -⟩ : f i = l ∧ _ := by simpa using h6
      rw [h1, ite_eq_right (by simp), ite_eq_left rfl] at h5
      have h7 : (q.restrict a ha).labelling.state (Γ.ends e b) = some (i, none) :=
        (hp.isAt_iff i (.rest _)).2 h5
      rw [h1, h7]
      rfl

variable [Fintype V] [Fintype E]

theorem content_labelMap (f : Fin n → I) (p : Γ.Pattern n) :
    (p.labelMap f).content = (Finset.univ : Finset (Fin n)).val.map f := by
  rw [labelMap, content_map, p.isLabelling_labelling.content_eq]

theorem exists_labelMap_eq {f : Fin n → I} {u : Γ.ContentPattern I}
    (h : u.content = (Finset.univ : Finset (Fin n)).val.map f) :
    ∃ p : Γ.Pattern n, p.labelMap f = u := by
  obtain ⟨s, hs, rfl⟩ := exists_map_eq_of_content h.symm
  obtain ⟨p, rfl⟩ := exists_labelling_eq hs
  exact ⟨p, rfl⟩

/-- **The order of the patterns of labelled points** in terms of patterns of numbered points. -/
theorem labelMap_le_labelMap_iff {f : Fin n → I} :
    p.labelMap f ≤ q.labelMap f ↔ ∃ σ : fiberSubgroup f, p ≤ σ • q := by
  constructor
  · intro h
    obtain ⟨p', hp', h1⟩ := exists_le_labelMap_eq h
    obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq p.isLabelling_labelling.content_eq
      p'.isLabelling_labelling.content_eq h1.symm
    refine ⟨σ, le_trans ?_ (smul_le_smul (σ : Equiv.Perm (Fin n)) _ _ hp')⟩
    rw [← labelling_le_labelling_iff, labelling_smul, hσ]
  · rintro ⟨σ, h⟩
    exact (labelMap_mono f h).trans_eq (labelMap_smul σ q)

end Pattern

/-! ### The poset of orbits -/

section Orbits

/-- The poset of the orbits of patterns under a subgroup of the symmetric group. -/
instance (H : Subgroup (Equiv.Perm (Fin n))) : PartialOrder (orbitRel.Quotient H (Γ.Pattern n)) :=
  StratifyingPoset.orbitPartialOrder fun σ => Pattern.smul_le_smul (σ : Equiv.Perm (Fin n))

variable [Fintype V] [Fintype E]

variable (Γ) in
/-- **The orbits of the patterns of numbered points** under the permutations that preserve a
labelling are the patterns of labelled points with the content of the labelling. -/
def labelOrbitIso (f : Fin n → I) : orbitRel.Quotient (fiberSubgroup f) (Γ.Pattern n) ≃o
    {u : Γ.ContentPattern I | u.content = (Finset.univ : Finset (Fin n)).val.map f} :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (Quotient.lift (fun p => ⟨p.labelMap f, p.content_labelMap f⟩) (by
      rintro _ q ⟨σ, rfl⟩
      exact Subtype.ext (Pattern.labelMap_smul σ q))) (by
      rintro ⟨p⟩ ⟨q⟩
      exact Pattern.labelMap_le_labelMap_iff.trans (StratifyingPoset.mk_le_mk_iff
        fun σ : fiberSubgroup f => Pattern.smul_le_smul (σ : Equiv.Perm (Fin n))).symm))
    fun ⟨u, hu⟩ => by
      obtain ⟨p, rfl⟩ := Pattern.exists_labelMap_eq hu
      exact ⟨Quotient.mk _ p, rfl⟩

/-- The inclusion of the patterns of labelled points in which exactly the ends of edges at the
vertices of degree different from one are allowed. -/
def leafFreeLabelEmbedding (Γ : Multigraph V E) (f : Fin n → I) :
    Γ.contentPart Γ.nonleafEnds ((Finset.univ : Finset (Fin n)).val.map f) ↪o
      orbitRel.Quotient (fiberSubgroup f) (Γ.Pattern n) :=
  OrderEmbedding.ofMapLEIff (fun u => (labelOrbitIso Γ f).symm ⟨u.1, u.2.1⟩) fun _ _ =>
    (labelOrbitIso Γ f).symm.le_iff_le

/-- An equivariant monotone map of the patterns, on the orbits of a subgroup. -/
def orbitOrderHom (H : Subgroup (Equiv.Perm (Fin n))) (φ : Γ.Pattern n → Γ.Pattern n)
    (h : ∀ p q, p ≤ q → φ p ≤ φ q) (hφ : ∀ (σ : Equiv.Perm (Fin n)) p, φ (σ • p) = σ • φ p) :
    orbitRel.Quotient H (Γ.Pattern n) →o orbitRel.Quotient H (Γ.Pattern n) where
  toFun := Quotient.map φ (by rintro _ q ⟨σ, rfl⟩; exact ⟨σ, (hφ σ q).symm⟩)
  monotone' := by
    have key {p q : Γ.Pattern n} := StratifyingPoset.mk_le_mk_iff (p := p) (q := q)
      fun σ : H => Pattern.smul_le_smul (σ : Equiv.Perm (Fin n))
    rintro ⟨p⟩ ⟨q⟩ h1
    obtain ⟨σ, h1⟩ := key.1 h1
    exact key.2 ⟨σ, (h _ _ h1).trans_eq (hφ σ q)⟩

omit [Fintype V] [Fintype E] in
theorem orbitMk_mono (H : Subgroup (Equiv.Perm (Fin n))) {p q : Γ.Pattern n} (h : p ≤ q) :
    (Quotient.mk _ p : orbitRel.Quotient H (Γ.Pattern n)) ≤ Quotient.mk _ q :=
  ⟨p, q, rfl, rfl, h⟩

/-- The points of an orbit of patterns leave the leaves, as a pattern of labelled points. -/
def leaveLeavesLabel (hΓ : ∀ v, Γ.degree v ≠ 0) (f : Fin n → I) :
    orbitRel.Quotient (fiberSubgroup f) (Γ.Pattern n) →o
      Γ.contentPart Γ.nonleafEnds ((Finset.univ : Finset (Fin n)).val.map f) where
  toFun a := ⟨(labelOrbitIso Γ f (orbitOrderHom _ Pattern.leaveLeaves
      (fun _ _ => Pattern.leaveLeaves_mono) Pattern.leaveLeaves_smul a)).1,
    (labelOrbitIso Γ f _).2, by
    induction a using Quotient.inductionOn with
    | h p => exact isAllowed_map_iff.2 ((Pattern.mem_leafFree_iff hΓ).1 p.leaveLeaves_mem)⟩
  monotone' _ _ h := (labelOrbitIso Γ f).monotone (OrderHom.monotone _ h)

/-- **The points can leave the leaves**, for points with labels. -/
theorem closureRetraction_leaveLeavesLabel (hΓ : ∀ v, Γ.degree v ≠ 0) (f : Fin n → I) :
    Nerve.ClosureRetraction (leafFreeLabelEmbedding Γ f) (leaveLeavesLabel hΓ f) := by
  have key : ∀ u, ∃ p ∈ Pattern.leafFree Γ n, leafFreeLabelEmbedding Γ f u = Quotient.mk _ p := by
    rintro ⟨u, hu, hu'⟩
    obtain ⟨p, rfl⟩ := Pattern.exists_labelMap_eq hu
    exact ⟨p, (Pattern.mem_leafFree_iff hΓ).2 (isAllowed_map_iff.1 hu'),
      (labelOrbitIso Γ f).symm_apply_eq.2 rfl⟩
  have key' : ∀ u, labelOrbitIso Γ f (leafFreeLabelEmbedding Γ f u) = ⟨u.1, u.2.1⟩ := fun u =>
    (labelOrbitIso Γ f).apply_symm_apply _
  refine ⟨fun u => ?_, orbitOrderHom _ Pattern.out (fun _ _ => Pattern.out_mono)
    Pattern.out_smul, ?_, ?_, ?_, fun u => ?_⟩
  · obtain ⟨p, hp, h1⟩ := key u
    have h2 := key' u
    rw [h1] at h2 ⊢
    have h3 : p.labelMap f = u.1 := congrArg Subtype.val h2
    exact Subtype.ext ((congrArg (Pattern.labelMap f) (Pattern.leaveLeaves_eq hp)).trans h3)
  · rintro ⟨p⟩
    exact orbitMk_mono _ p.le_out
  · rintro ⟨p⟩
    exact congrArg (Quotient.mk _) (Pattern.eq_of_le_of_place_eq p.out.le_out
      (funext fun i => (Place.out_out (p.place i)).symm)).symm
  · rintro ⟨p⟩
    refine le_of_eq_of_le ?_ (orbitMk_mono _ p.leaveLeaves_le_out)
    exact (labelOrbitIso Γ f).symm_apply_apply (Quotient.mk _ p.leaveLeaves)
  · obtain ⟨p, hp, h1⟩ := key u
    rw [h1]
    exact congrArg (Quotient.mk _) (Pattern.eq_of_le_of_place_eq p.le_out
      (funext fun i => (Place.away_out_of_not_isLeaf (hp i)).1.symm)).symm

omit [Fintype V] [Fintype E] in
/-- **The finite model for the orbit spaces of subgroups.** The orbit space of a subgroup of the
symmetric group on the space of `n` ordered points on a finite graph is homotopy equivalent to the
order complex of the poset of the orbits of patterns. -/
theorem nonempty_homotopyEquiv_subgroup_orderComplex [Finite V] [Finite E] (Γ : Multigraph V E)
    (H : Subgroup (Equiv.Perm (Fin n))) :
    Nonempty (orbitRel.Quotient H (OrderedConfiguration Γ.Realization n) ≃ₕ
      (orderComplex (orbitRel.Quotient H (Γ.Pattern n))).Realization) := by
  let l : E → ℕ := fun _ => n + 2
  have hl : ∀ e, 2 ≤ l e := fun _ => Nat.le_add_left _ _
  exact StratifyingPoset.nonempty_homotopyEquiv_orbitSpace_orderComplex (P := Γ.Pattern n)
    (U := fun p => OrderedConfiguration.point ⁻¹' p.star l)
    (fun σ : H => Pattern.smul_le_smul (σ : Equiv.Perm (Fin n)))
    (fun p => (Pattern.isOpen_star hl p).preimage (continuous_configuration_val n))
    (fun p q h x hx => Pattern.star_anti l h hx)
    (fun p q x hp hq => Pattern.exists_le_le_mem_star hl hp hq)
    (eq_univ_of_forall fun x => mem_iUnion.2 (Pattern.exists_mem_star hl x.2))
    (fun σ p x hx => Pattern.comp_mem_star (σ : Equiv.Perm (Fin n)) hx)
    (fun σ p x hx hx' => Subtype.ext (Pattern.eq_one_of_mem_star hx hx')) fun p =>
      p.contractibleSpace_star hl fun _ => Nat.lt_add_of_pos_right zero_lt_two

/-- **The space of points with labels.** Let `f` be a labelling of `n` points on a finite graph
without isolated vertices. The orbit space of the group of the permutations that preserve `f` on the
space of `n` ordered points is homotopy equivalent to the order complex of the poset of the patterns
of labelled points with the content of `f`. -/
theorem nonempty_homotopyEquiv_labelledPoints (hΓ : ∀ v, Γ.degree v ≠ 0) (f : Fin n → I) :
    Nonempty (orbitRel.Quotient (fiberSubgroup f) (OrderedConfiguration Γ.Realization n) ≃ₕ
      (orderComplex (Γ.contentPart Γ.nonleafEnds
        ((Finset.univ : Finset (Fin n)).val.map f))).Realization) :=
  ⟨(nonempty_homotopyEquiv_subgroup_orderComplex Γ (fiberSubgroup f)).some.trans
    (closureRetraction_leaveLeavesLabel hΓ f).homotopyRetraction.homotopyEquiv⟩

end Orbits

end TopComb.Multigraph
