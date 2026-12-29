module

public import TopComb.GraphAsymptotics.ConeTorCount
public import TopComb.GraphAsymptotics.LinkedSets
public import TopComb.GraphAsymptotics.SetLink
public import TopComb.GraphAsymptotics.TorPermutation

/-!
# The bound for tuples of linked words and multisets in characteristic zero

This file bounds the functors `Tor_p` for a system of links between words and multisets on the
contents `paddedContent k α`, which correspond to the irreducible representations with a long first
row. For every `α` the dimension is in `O(k ^ (card α + d - 1))`, where `d` is the number of classes
of linked components, and it is zero for large `k` if `card α + d = 0`. The bound holds over every
field.

For the links at words, the module for the glued words has the same functors `Tor_p`. For the links
between multisets, one removes the multisets one by one. The multiset is chosen in such a way that
the number of classes does not increase, and one link to another multiset removes its contribution
to the exponent, by a change of coordinates.

For a graph `Γ` and a set `Q` of vertices the exponent is the number of components `Δ` of the graph
exploded at `Q`.

## Main results

* `TopComb.GraphAsymptotics.ComponentLinks.hasPaddedDim_coneTor`: **the bound for a system of
  links.**
* `TopComb.Multigraph.hasPaddedDim_coneTor_star`: the bound for the midpoints of the edges of a
  graph.
* `TopComb.Multigraph.hasPaddedDim_coneTor_starLinksAt`: the bound for the midpoints and one more
  pair of half-edges.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

variable {X W M L : Type u} [Fintype X] {F : Type u} [Field F]

theorem EndPlacement.hasPaddedDim_partModule [Finite W] [Finite M] (ε : EndPlacement X W M) :
    HasPaddedDim (Nat.card M + Nat.card W) (ε.partModule ℕ F) :=
  (isPaddedBounded_partCount _ _).mono fun _ => (ε.letterDim_partModule_eq_partCount _).le

namespace ComponentLinks

variable {A : ComponentLinks W M L}

/-- The number of all classes of linked components. -/
theorem numSets_add_numWords [Finite W] [Finite M] :
    A.numSets + A.numWords = Nat.card (Quot A.Rel) := by
  have : Finite (Quot A.Rel) := Quot.finite _
  exact (Nat.card_sum.symm.trans (Nat.card_congr (Equiv.sumCompl A.IsEssential)))

/-- If no different components are linked, then the classes are the components. -/
theorem card_add_card_le [Finite W] [Finite M] (h : ∀ k k', A.Rel k k' → k = k') :
    Nat.card M + Nat.card W ≤ A.numSets + A.numWords := by
  have : Finite (Quot A.Rel) := Quot.finite _
  rw [numSets_add_numWords, add_comm, ← Nat.card_sum]
  exact Nat.card_le_card_of_injective A.classOf
    (Function.LeftInverse.injective (g := Quot.lift id h) fun _ => rfl)

/-- The bound for a reduced system of links. -/
theorem IsReduced.hasPaddedDim_coneTor [Finite W] [Finite M] (hA : A.IsReduced)
    (ε : EndPlacement X W M) (a : L → Bool → X) (ha : Function.Injective (Function.uncurry a))
    (ha' : ∀ e b, ε.place (a e b) = some (A.ends e b)) (l : List L) (hl : l.Nodup)
    (hl' : ∀ e, e ∈ l) (p : ℕ) :
    HasPaddedDim (A.numSets + A.numWords) ((coneTor (l.map fun e => pairCone (a e)) p).obj
      (ε.partModule ℕ F)) := by
  induction h : Nat.card M using Nat.strong_induction_on generalizing M L p with
  | _ n ih =>
  subst h
  by_cases h1 : ∀ k k', A.Rel k k' → k = k'
  · have h2 : HasPaddedDim (A.numSets + A.numWords) (ε.partModule ℕ F) :=
      IsPaddedBounded.of_le ε.hasPaddedDim_partModule (card_add_card_le h1)
    rcases l with _ | ⟨e, l⟩
    · exact h2.coneTor_nil p
    · refine h2.coneTor ?_ _ p
      have : Finite (Quot A.Rel) := Quot.finite _
      have : Nonempty (Quot A.Rel) := ⟨A.classOf (A.ends e false).component⟩
      rw [numSets_add_numWords]
      exact Nat.card_pos
  · push Not at h1
    obtain ⟨k, k', hk, hk'⟩ := h1
    obtain ⟨m, m', -, -, h2⟩ := (hA.eq_or_adj hk).resolve_left hk'
    obtain ⟨m₁, m₂, ⟨hm, e, b, h3, h4⟩, h5⟩ := hA.exists_numSets_eraseSet_le h2
    have he : ¬∀ b, A.ends e b ≠ .inr m₁ := fun h => h b h3
    let q (e : L) : Bool := decide (∀ b, A.ends e b ≠ .inr m₁)
    let U := l.filter q
    let R := (l.filter fun e => !q e).erase e
    have hU : ∀ e ∈ U, ∀ b, A.ends e b ≠ .inr m₁ := fun e he =>
      of_decide_eq_true (List.mem_filter.1 he).2
    have h6 : l.Perm (R ++ (U ++ [e])) := by
      have h7 : e ∈ l.filter fun e => !q e :=
        List.mem_filter.2 ⟨hl' e, (congrArg not (decide_eq_false he)).trans rfl⟩
      refine (List.filter_append_perm q l).symm.trans ?_
      refine (List.perm_append_comm.trans ((List.perm_cons_erase h7).append_right U)).trans ?_
      rw [← List.append_assoc]
      exact (List.perm_append_singleton e (R ++ U)).symm
    have h0 : 1 ≤ A.numSets + A.numWords := by
      have : Finite (Quot A.Rel) := Quot.finite _
      have : Nonempty (Quot A.Rel) := ⟨A.classOf (.inr m₁)⟩
      rw [numSets_add_numWords]
      exact Nat.card_pos
    let A' := A.eraseSet m₁
    let ε' := ε.eraseSet m₁ (a e !b)
    have hε' (e' : {e // ∀ b, A.ends e b ≠ .inr m₁}) (b' : Bool) :
        ε'.place (a e'.1 b') = some (A'.ends e' b') :=
      EndPlacement.eraseSet_place_eq_some.2 ⟨fun h7 => he (by
        have h8 : e'.1 = e := congrArg Prod.fst (ha (a₁ := (e'.1, b')) (a₂ := (e, !b)) h7)
        exact h8 ▸ e'.2),
          (ha' _ _).trans (congrArg some (A.mapPart_eraseSet_ends e' b').symm)⟩
    have h7 (r : ℕ) : HasPaddedDim (A.numSets + A.numWords)
        ((coneTor (U.map fun e => pairCone (a e)) r).obj (ε'.partModule ℕ F)) := by
      have h8 := ih (Nat.card {m // m ≠ m₁}) (Finite.card_subtype_lt (x := m₁) (by simp))
        (hA.eraseSet m₁) ε' (fun e' => a e'.1)
        (ha.comp (Subtype.val_injective.prodMap Function.injective_id)) hε'
        (U.attachWith _ hU) (List.Nodup.of_map Subtype.val (by
          rw [List.attachWith_map_subtype_val]
          exact hl.filter _)) (fun e' => by
          rw [List.mem_attachWith]
          exact List.mem_filter.2 ⟨hl' _, decide_eq_true e'.2⟩) r rfl
      have h9 : (U.attachWith _ hU).map (fun e' => pairCone (a e'.1)) =
          U.map fun e => pairCone (a e) := by
        refine Eq.trans ?_ (congrArg (List.map _) (List.attachWith_map_subtype_val hU))
        rw [List.map_map]
        rfl
      rw [h9] at h8
      refine IsPaddedBounded.of_le h8 (Nat.add_le_add h5 ?_)
      rw [(hA.eraseSet m₁).numWords_eq, hA.numWords_eq]
    have h8 := EndPlacement.hasPaddedDim_coneTor_append_link (F := F) hm
      ((ha' e b).trans (congrArg some h3)) ((ha' e !b).trans (congrArg some h4))
      (l := U.map fun e => pairCone (a e)) (fun v hv x hx => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 hv
        obtain ⟨b', rfl⟩ := hx
        exact fun h => Option.some_ne_none _ ((hε' ⟨e', hU e' he'⟩ b').symm.trans h)) h7
    have h9 := HasPaddedDim.coneTor_append h0 h8 (R.map fun e => pairCone (a e)) p
    have h10 := h6.map fun e => pairCone (a e)
    rw [List.map_append, List.map_append] at h10
    exact h9.congr (nonempty_coneTor_iso_of_perm h10
      (List.pairwise_map.2 (hl.imp (disjoint_pairCone_ends ha))) _ p).some.symm

/-- **The bound for a system of links**, the parallel of Lemma 6.7 of arXiv:2510.00201 for the
contents `paddedContent k α`. The ends of the links are different elements `a e b` of `X`, and these
are placed at the components that are linked. Then for every `α` the dimension of `Tor_p` of the
module of tuples of words and multisets is in `O(k ^ (card α + d - 1))`, where `d` is the number of
the classes of linked components. -/
theorem hasPaddedDim_coneTor [Finite W] [Finite M] (A : ComponentLinks W M L)
    (ε : EndPlacement X W M) (a : L → Bool → X) (ha : Function.Injective (Function.uncurry a))
    (hA : ∀ e b, ε.place (a e b) = some (A.ends e b)) (l : List L) (hl : l.Nodup)
    (hl' : ∀ e, e ∈ l) (p : ℕ) :
    HasPaddedDim (A.numSets + A.numWords) ((coneTor (l.map fun e => pairCone (a e)) p).obj
      (ε.partModule ℕ F)) := by
  refine ComponentLinks.glueInduction (M := M) (motive := fun W L _ A =>
    ∀ (ε : EndPlacement X W M) (a : L → Bool → X) (_ : Function.Injective (Function.uncurry a))
      (_ : ∀ e b, ε.place (a e b) = some (A.ends e b)) (l : List L) (_ : l.Nodup)
      (_ : ∀ e, e ∈ l), HasPaddedDim (A.numSets + A.numWords)
        ((coneTor (l.map fun e => pairCone (a e)) p).obj
        (ε.partModule ℕ F))) ?_ ?_ A ε a ha hA l hl hl'
  · intro W L _ A hred ε a ha hA l hl hl'
    exact hred.hasPaddedDim_coneTor ε a ha hA l hl hl' p
  · intro W L _ A e b i σ y h h' ih ε a ha hA l hl hl'
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hl' e)
    obtain ⟨h2, h3⟩ := List.nodup_cons.1 (List.nodup_middle.1 hl)
    have he : ∀ e' ∈ l₁ ++ l₂, e' ≠ e := fun e' he' => ne_of_mem_of_not_mem he' h2
    obtain ⟨h0, hS⟩ := ε.exists_shortExact_glueHom (I := ℕ) (F := F) ((hA e b).trans (congrArg _ h))
      ((hA e !b).trans (congrArg _ h'))
    obtain ⟨φ⟩ := nonempty_coneTor_iso hS (l₁.map fun e => pairCone (a e))
      (l₂ := l₂.map fun e => pairCone (a e)) (fun v hv => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 hv
        exact disjoint_pairCone_ends ha (he e' (List.mem_append_right _ he'))) p
    have h5 := ih (ε.glue ((hA e b).trans (congrArg _ h)) ((hA e !b).trans (congrArg _ h')))
      (fun e' => a e'.1) (ha.comp (Subtype.val_injective.prodMap Function.injective_id))
      (fun e' b' => by
        refine (ite_eq_right fun ⟨b'', h6⟩ => e'.2 (congrArg Prod.fst
          (ha (a₁ := (e, b'')) (a₂ := (e'.1, b')) h6)).symm).trans ?_
        rw [hA]
        rfl)
      ((l₁ ++ l₂).attachWith (· ≠ e) he) (List.Nodup.of_map Subtype.val (by
        rw [List.attachWith_map_subtype_val]
        exact h3)) (fun e' => by
        rw [List.mem_attachWith]
        exact (List.mem_append.1 (hl' e')).elim (List.mem_append_left _) fun h6 =>
          List.mem_append_right _ ((List.mem_cons.1 h6).resolve_left e'.2))
    have h7 : ((l₁ ++ l₂).attachWith (· ≠ e) he).map (fun e' => pairCone (a e'.1)) =
        l₁.map (fun e => pairCone (a e)) ++ l₂.map fun e => pairCone (a e) := by
      rw [← List.map_append]
      refine Eq.trans ?_ (congrArg (List.map _) (List.attachWith_map_subtype_val he))
      rw [List.map_map]
      rfl
    rw [ComponentLinks.numWords_glue, ComponentLinks.numSets_glue, h7] at h5
    rw [List.map_append, List.map_cons]
    exact h5.congr φ.symm

end ComponentLinks

end TopComb.GraphAsymptotics

/-! ### Graphs -/

namespace TopComb.Multigraph

open GraphAsymptotics

variable {F : Type u} [Field F] {V E : Type u} [Finite V] [Fintype E] {Γ : Multigraph V E}
  {l : List E} (hl : l.Nodup) (hl' : ∀ e, e ∈ l)
include hl hl'

/-- **The bound for the midpoints of the edges**, the parallel of Lemma 6.7 of arXiv:2510.00201 for
the contents `paddedContent k α`: the exponent is the number of components of the graph exploded at
`Q`. -/
theorem hasPaddedDim_coneTor_star (h2 : ∀ v, Γ.degree v ≠ 2) (hV : ∀ v, ∃ e b, Γ.ends e b = v)
    (Q : Set V) (p : ℕ) : HasPaddedDim (Γ.numComponents Q)
      ((coneTor (l.map midpointCone) p).obj ((Γ.starPlacement Q).partModule ℕ F)) := by
  rw [numComponents_eq_add hV, ← numWords_starLinks h2 hV, ← numSets_starLinks h2 hV]
  exact (Γ.starLinks Q).hasPaddedDim_coneTor _ (fun e b => ((e, b), true))
    (fun _ _ h => congrArg Prod.fst h) (fun _ _ => rfl) l hl hl' p

/-- **The bound for one more pair of half-edges.** The exponent is the number of classes for the
links with one more link between the two half-edges. -/
theorem hasPaddedDim_coneTor_starLinksAt (Q : Set V) {h h' : E × Bool} (hne : h ≠ h') (p : ℕ) :
    HasPaddedDim ((Γ.starLinksAt Q h h' hne).numWords + (Γ.starLinksAt Q h h' hne).numSets)
      ((coneTor (innerCone h h' :: l.map midpointCone) p).obj
        ((Γ.starPlacement Q).partModule ℕ F)) := by
  have h1 := (Γ.starLinksAt Q h h' hne).hasPaddedDim_coneTor (F := F) (Γ.starPlacement Q)
    (fun e b => e.elim (bif b then h' else h, false) fun e => ((e, b), true)) ?_ ?_
    (none :: l.map some) ?_ ?_ p
  · rw [List.map_cons, List.map_map, add_comm] at h1
    exact h1
  · rintro ⟨_ | e, b⟩ ⟨_ | e', b'⟩ h3
    · cases b <;> cases b' <;> simp_all [Function.uncurry, eq_comm]
    · cases congrArg Prod.snd h3
    · cases congrArg Prod.snd h3
    · cases h3
      rfl
  · rintro (_ | e) b
    · exact congrArg some (starLinksAt_ends_none hne b).symm
    · rfl
  · exact List.nodup_cons.2 ⟨by simp, hl.map (Option.some_injective _)⟩
  · rintro (_ | e)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hl' e))

end TopComb.Multigraph
