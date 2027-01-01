module

public import TopComb.TverbergGraphs.BlockGraphs

/-!
# End blocks of graphs whose blocks are chordal graphs or cycles

Let `F` be a finite graph without isolated vertices, all of whose blocks are chordal graphs or
cycles, and choose one root in every connected component of `F`. Then there is a vertex `w` that is
not a root and whose neighbors are pairwise adjacent, or there is a vertex `u` that is not a root,
has exactly two neighbors `y₁` and `y₂`, and lies together with them on an induced cycle of length
at least four in which `u`, `y₁`, `y₂` have no neighbors outside the cycle.

* `TopComb.TverbergGraphs.exists_simplicial_or_cycle_vertex_of_finset`: the statement for a
  connected set of vertices, with the additional property that the neighbors `y₁` and `y₂` are
  different from the root.
* `TopComb.TverbergGraphs.IsBlockChordalOrCycle.exists_simplicial_or_cycle_vertex`: the statement
  for a finite graph with a root in every connected component. After the removal of `u` the vertices
  `y₁` and `y₂` lie on no induced cycle of length at least four, and they are in the same
  connected component.

The proof removes cut vertices: if `s` is a cut vertex of a connected set `W`, then the statement
for `K ∪ {s}` with the root `s`, where `K` is a connected component of `W ∖ {s}` that does not
contain the root of `W`, implies the statement for `W`. For chordal graphs without a cut vertex it
is Dirac's lemma on simplicial vertices.

## References

* arXiv:2611.41670, Step 3 of the proof of Theorem 3.3.
* G. A. Dirac, *On rigid circuit graphs*, Abh. Math. Sem. Univ. Hamburg 25 (1961), 71–76.
-/

@[expose] public section

open TopComb.MonomialIdeals Relation

namespace TopComb.TverbergGraphs

variable {V : Type*} {F : SimpleGraph V}

/-- The vertices `u`, `y₁`, `y₂` of `W` lie on an induced cycle of length at least four, in which
`u` is the middle vertex of the path `y₁, u, y₂`, and these three vertices have only two neighbors
in `W`. The vertices `y₁` and `y₂` are joined by a walk in `W ∖ {u}`. -/
structure IsCycleVertex (F : SimpleGraph V) (W : Set V) (u y₁ y₂ : V) : Prop where
  mem : u ∈ W
  mem₁ : y₁ ∈ W
  mem₂ : y₂ ∈ W
  ne : y₁ ≠ y₂
  adj_iff : ∀ y ∈ W, F.Adj u y ↔ y = y₁ ∨ y = y₂
  not_adj : ¬ F.Adj y₁ y₂
  adj_iff₁ : ∃ z ∈ W, z ≠ u ∧ ∀ y ∈ W, F.Adj y₁ y ↔ y = u ∨ y = z
  adj_iff₂ : ∃ z ∈ W, z ≠ u ∧ ∀ y ∈ W, F.Adj y₂ y ↔ y = u ∨ y = z
  onCycle : OnLongInducedCycle F u
  onCycle₁ : OnLongInducedCycle F y₁
  onCycle₂ : OnLongInducedCycle F y₂
  reachable : ReflTransGen (AdjIn F (W \ {u})) y₁ y₂

theorem reflTransGen_adjIn_mono {U W : Set V} (h : U ⊆ W) {x y : V}
    (hxy : ReflTransGen (AdjIn F U) x y) : ReflTransGen (AdjIn F W) x y :=
  ReflTransGen.mono (fun _ _ hab => ⟨hab.1, h hab.2.1, h hab.2.2⟩) _ _ hxy

/-- A finite chordal graph with at least two vertices has a vertex different from a given vertex
`ρ` whose neighbors are pairwise adjacent. -/
theorem exists_simplicial_of_isChordal {G : SimpleGraph V} [Finite V] (hG : IsChordal G) {ρ x : V}
    (hx : x ≠ ρ) : ∃ w, w ≠ ρ ∧ ∀ y z, G.Adj w y → G.Adj w z → y ≠ z → G.Adj y z := by
  classical
  have := Fintype.ofFinite V
  by_cases h : ∃ b, b ≠ ρ ∧ ¬ G.Adj ρ b
  · obtain ⟨b, hb, hadj⟩ := h
    obtain ⟨z, -, hz, -, hc⟩ := BoundedIndependence.exists_isClique_of_not_adj hG Finset.univ
      (Finset.mem_univ ρ) (Finset.mem_univ b) hb hadj
    exact ⟨z, hz, fun y y' hy hy' hne => hc ⟨Finset.mem_univ _, hy⟩ ⟨Finset.mem_univ _, hy'⟩ hne⟩
  · push Not at h
    obtain ⟨z, hz, hc⟩ := BoundedIndependence.exists_isClique_filter_adj hG
      (W := Finset.univ.erase ρ) ⟨x, by simp [hx]⟩
    refine ⟨z, Finset.ne_of_mem_erase hz, fun y y' hy hy' hne => ?_⟩
    by_cases h1 : y = ρ
    · subst h1
      exact h _ hne.symm
    by_cases h2 : y' = ρ
    · subst h2
      exact (h _ hne).symm
    exact hc ⟨by simp [h1], hy⟩ ⟨by simp [h2], hy'⟩ hne

/-- In an induced cycle with at least four vertices, a vertex at distance two from a given vertex
`ρ` and its two neighbors are different from `ρ`. -/
theorem exists_isCycleVertex {W : Set V} {ρ : V} (hρ : ρ ∈ W)
    (hW : HasNoCutVertex (F.induce W)) {n : ℕ} (hn : 4 ≤ n)
    (e : SimpleGraph.cycleGraph n ≃g F.induce W) :
    ∃ u y₁ y₂, u ≠ ρ ∧ y₁ ≠ ρ ∧ y₂ ≠ ρ ∧ IsCycleVertex F W u y₁ y₂ := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 + 3 := ⟨n - 4, by omega⟩
  obtain ⟨r, hr⟩ := e.surjective ⟨ρ, hρ⟩
  have hinj : ∀ i j, (e i).1 = (e j).1 ↔ i = j := fun i j => by
    rw [← Subtype.ext_iff, e.injective.eq_iff]
  have hadj : ∀ i, ∀ y ∈ W, F.Adj (e i).1 y ↔ y = (e (i + 1)).1 ∨ y = (e (i - 1)).1 := by
    intro i y hy
    obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
    obtain rfl : (e j).1 = y := congrArg Subtype.val hj
    rw [hinj, hinj, ← cycleGraph_adj_iff, ← e.map_adj_iff]
    rfl
  have hon : ∀ i, OnLongInducedCycle F (e i).1 := fun i =>
    ⟨_, hn, e.toEmbedding.trans (SimpleGraph.Embedding.induce W), i, rfl⟩
  have h1 : (1 : Fin (a + 1 + 3)) ≠ 0 := by simp
  have h2 : (1 + 1 : Fin (a + 1 + 3)) ≠ 0 := by
    rw [Ne, Fin.ext_iff, Fin.val_add]
    simp [Nat.mod_eq_of_lt (show 2 < a + 1 + 3 by omega)]
  have h3 : (1 + 1 + 1 : Fin (a + 1 + 3)) ≠ 0 := by
    rw [Ne, Fin.ext_iff, Fin.val_add, Fin.val_add]
    simp [Nat.mod_eq_of_lt (show 3 < a + 1 + 3 by omega)]
  have hρe : (e r).1 = ρ := congrArg Subtype.val hr
  have hsub : ∀ i j : Fin (a + 1 + 3), i - j ≠ 0 → (e i).1 ≠ (e j).1 := fun i j h h' =>
    h (sub_eq_zero.2 ((hinj i j).1 h'))
  have hcut := (hasNoCutVertex_induce_iff.1 hW).2.2
  have hne : ∀ i j : Fin (a + 1 + 3), i - j ≠ 0 → (e i).1 ∈ W \ {(e j).1} := fun i j h =>
    ⟨(e i).2, hsub i j h⟩
  refine ⟨(e (r + 1 + 1)).1, (e (r + 1 + 1 + 1)).1, (e (r + 1 + 1 - 1)).1, ?_, ?_, ?_,
    (e _).2, (e _).2, (e _).2, ?_, hadj _, ?_, ⟨(e (r + 1 + 1 + 1 + 1)).1, (e _).2, ?_, ?_⟩,
    ⟨(e (r + 1 + 1 - 1 - 1)).1, (e _).2, ?_, ?_⟩, hon _, hon _, hon _, ?_⟩
  · rw [← hρe]
    exact hsub _ _ (by convert h2 using 1; abel)
  · rw [← hρe]
    exact hsub _ _ (by convert h3 using 1; abel)
  · rw [← hρe]
    exact hsub _ _ (by convert h1 using 1; abel)
  · exact hsub _ _ (by convert h2 using 1; abel)
  · rw [hadj _ _ (e _).2, hinj, hinj, not_or]
    constructor
    · refine fun h => h3 ?_
      rw [← sub_eq_zero.2 h.symm]
      abel
    · refine fun h => h1 ?_
      rw [← sub_eq_zero.2 h.symm]
      abel
  · exact hsub _ _ (by convert h2 using 1; abel)
  · intro y hy
    rw [hadj _ _ hy, or_comm, add_sub_cancel_right]
  · refine (hsub _ _ ?_).symm
    convert h2 using 1; abel
  · intro y hy
    rw [hadj _ _ hy, sub_add_cancel]
  · refine hcut _ (e _).2 _ (hne _ _ ?_) _ (hne _ _ ?_)
    · convert h1 using 1; abel
    · rw [sub_sub_cancel_left]
      exact neg_ne_zero.2 h1

/-- **End blocks of a connected set of vertices.** Let `W` be a connected set with at least two
vertices, all of whose connected subsets without a cut vertex induce chordal graphs or cycles, and
let `ρ ∈ W`. Then `W` has a vertex `w ≠ ρ` whose neighbors in `W` are pairwise adjacent, or a
vertex `u ≠ ρ` on an induced cycle of length at least four such that `u` and its neighbors `y₁, y₂`
on the cycle are different from `ρ` and have only two neighbors in `W`. -/
theorem exists_simplicial_or_cycle_vertex_of_finset (hF : ∀ S : Set V, HasNoCutVertex (F.induce S) →
      IsChordal (F.induce S) ∨ IsCycle (F.induce S)) (W : Finset V) :
    (∀ x ∈ W, ∀ y ∈ W, ReflTransGen (AdjIn F W) x y) → ∀ ρ ∈ W, (∃ x ∈ W, x ≠ ρ) →
      (∃ w ∈ W, w ≠ ρ ∧ ∀ y ∈ W, ∀ z ∈ W, F.Adj w y → F.Adj w z → y ≠ z → F.Adj y z) ∨
      ∃ u y₁ y₂, u ≠ ρ ∧ y₁ ≠ ρ ∧ y₂ ≠ ρ ∧ IsCycleVertex F W u y₁ y₂ := by
  classical
  induction W using Finset.strongInduction with
  | H W ih =>
  intro hconn ρ hρ ⟨x₀, hx₀, hne₀⟩
  by_cases hcut : ∀ v ∈ (W : Set V), ∀ x ∈ (W : Set V) \ {v}, ∀ y ∈ (W : Set V) \ {v},
      ReflTransGen (AdjIn F ((W : Set V) \ {v})) x y
  · -- `W` has no cut vertex
    have hW : HasNoCutVertex (F.induce (W : Set V)) :=
      hasNoCutVertex_induce_iff.2 ⟨⟨ρ, hρ⟩, hconn, hcut⟩
    have hchord : IsChordal (F.induce (W : Set V)) →
        ∃ w ∈ W, w ≠ ρ ∧ ∀ y ∈ W, ∀ z ∈ W, F.Adj w y → F.Adj w z → y ≠ z → F.Adj y z := by
      intro hc
      obtain ⟨w, hw, h⟩ := exists_simplicial_of_isChordal hc (ρ := ⟨ρ, hρ⟩) (x := ⟨x₀, hx₀⟩)
        fun h => hne₀ (congrArg Subtype.val h)
      exact ⟨w, w.2, fun h => hw (Subtype.ext h), fun y hy z hz h1 h2 h3 =>
        h ⟨y, hy⟩ ⟨z, hz⟩ h1 h2 fun h => h3 (congrArg Subtype.val h)⟩
    rcases hF _ hW with hc | ⟨n, hn, ⟨e⟩⟩
    · exact .inl (hchord hc)
    rcases hn.eq_or_lt with rfl | hn
    · refine .inl (hchord (isChordal_of_embedding ?_ e.symm.toEmbedding))
      rw [SimpleGraph.cycleGraph_three_eq_top]
      exact isChordal_top
    · exact .inr (exists_isCycleVertex hρ hW hn e)
  · -- `s` is a cut vertex of `W`
    push Not at hcut
    obtain ⟨s, hs, a, ha, b, hb, hab⟩ := hcut
    obtain ⟨x, hx, hxρ⟩ : ∃ x ∈ (W : Set V) \ {s},
        ¬ ReflTransGen (AdjIn F ((W : Set V) \ {s})) x ρ := by
      by_contra! h
      exact hab ((h a ha).trans (reflTransGen_adjIn_symm (h b hb)))
    let K : Finset V := W.filter fun z => ReflTransGen (AdjIn F ((W : Set V) \ {s})) x z
    have hK : ∀ z, z ∈ K ↔ ReflTransGen (AdjIn F ((W : Set V) \ {s})) x z := fun z => by
      refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
      rcases ReflTransGen.cases_tail h with rfl | ⟨c, -, hc⟩
      · exact hx.1
      · exact hc.2.2.1
    have hsK : s ∉ K := fun h => by
      rcases ReflTransGen.cases_tail ((hK s).1 h) with rfl | ⟨c, -, hc⟩
      · exact hx.2 rfl
      · exact hc.2.2.2 rfl
    have hρK : ρ ∉ K := fun h => hxρ ((hK ρ).1 h)
    have hKW : K ⊆ W := Finset.filter_subset _ _
    have hxK : x ∈ K := (hK x).2 .refl
    have hKW' : insert s K ⊆ W := Finset.insert_subset hs hKW
    -- the neighbors of a vertex of `K`
    have hclosed : ∀ k ∈ K, ∀ y ∈ W, F.Adj k y → y ∈ insert s K := fun k hk y hy hky => by
      by_cases hys : y = s
      · exact hys ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((hK y).2 (((hK k).1 hk).tail
          ⟨hky, ⟨hKW hk, fun h => hsK (h ▸ hk)⟩, hy, hys⟩))
    have hssub : insert s K ⊂ W := by
      refine hKW'.ssubset_of_ne fun h => hab ?_
      have h1 : ∀ z ∈ (W : Set V) \ {s}, z ∈ K := fun z hz =>
        (Finset.mem_insert.1 (h ▸ hz.1 : z ∈ insert s K)).resolve_left hz.2
      exact (reflTransGen_adjIn_symm ((hK a).1 (h1 a ha))).trans ((hK b).1 (h1 b hb))
    -- `K ∪ {s}` is connected
    have hxz : ∀ z ∈ K, ReflTransGen (AdjIn F (insert s K : Finset V)) x z := fun z hz => by
      have key : ∀ z, ReflTransGen (AdjIn F ((W : Set V) \ {s})) x z →
          ReflTransGen (AdjIn F (insert s K : Finset V)) x z := fun z hz => by
        induction hz with
        | refl => exact .refl
        | tail h1 h2 ih =>
          exact ih.tail ⟨h2.1, Finset.mem_coe.2 (Finset.mem_insert_of_mem ((hK _).2 h1)),
            Finset.mem_coe.2 (Finset.mem_insert_of_mem ((hK _).2 (h1.tail h2)))⟩
      exact key z ((hK z).1 hz)
    have hxs : ReflTransGen (AdjIn F (insert s K : Finset V)) x s := by
      have key : ∀ z, ReflTransGen (AdjIn F (W : Set V)) x z → z ∈ K ∨ ∃ k ∈ K, F.Adj k s := by
        intro z hz
        induction hz with
        | refl => exact .inl hxK
        | tail _ h2 ih =>
          refine ih.elim (fun h => ?_) .inr
          rcases Finset.mem_insert.1 (hclosed _ h _ h2.2.2 h2.1) with rfl | h3
          · exact .inr ⟨_, h, h2.1⟩
          · exact .inl h3
      obtain ⟨k, hk, hks⟩ := (key s (hconn x hx.1 s hs)).resolve_left hsK
      exact (hxz k hk).tail ⟨hks, Finset.mem_coe.2 (Finset.mem_insert_of_mem hk),
        Finset.mem_coe.2 (Finset.mem_insert_self _ _)⟩
    have hx' : ∀ z ∈ insert s K, ReflTransGen (AdjIn F (insert s K : Finset V)) x z := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hxs
      · exact hxz z hz
    have hmem : ∀ z ∈ insert s K, z ≠ s → z ∈ K := fun z hz h =>
      (Finset.mem_insert.1 hz).resolve_left h
    rcases ih _ hssub (fun y hy z hz => (reflTransGen_adjIn_symm (hx' y hy)).trans (hx' z hz)) s
      (Finset.mem_insert_self _ _) ⟨x, Finset.mem_insert_of_mem hxK, hx.2⟩ with
      ⟨w, hw, hws, h⟩ | ⟨u, y₁, y₂, hu, hy₁, hy₂, h⟩
    · have hwK := hmem w hw hws
      exact .inl ⟨w, hKW hwK, fun h => hρK (h ▸ hwK), fun y hy z hz h1 h2 =>
        h y (hclosed w hwK y hy h1) z (hclosed w hwK z hz h2) h1 h2⟩
    · have huK := hmem u h.mem hu
      have h₁K := hmem y₁ h.mem₁ hy₁
      have h₂K := hmem y₂ h.mem₂ hy₂
      have hiff : ∀ k ∈ K, ∀ p ∈ insert s K, ∀ q ∈ insert s K,
          (∀ y ∈ insert s K, F.Adj k y ↔ y = p ∨ y = q) →
          ∀ y ∈ W, F.Adj k y ↔ y = p ∨ y = q := by
        intro k hk p hp q hq h y hy
        refine ⟨fun h1 => (h y (hclosed k hk y hy h1)).1 h1, fun h1 => (h y ?_).2 h1⟩
        rcases h1 with rfl | rfl
        · exact hp
        · exact hq
      obtain ⟨z₁, hz₁, hzu₁, hzz₁⟩ := h.adj_iff₁
      obtain ⟨z₂, hz₂, hzu₂, hzz₂⟩ := h.adj_iff₂
      exact .inr ⟨u, y₁, y₂, fun h => hρK (h ▸ huK), fun h => hρK (h ▸ h₁K),
        fun h => hρK (h ▸ h₂K), hKW huK, hKW h₁K, hKW h₂K, h.ne,
        hiff u huK _ h.mem₁ _ h.mem₂ h.adj_iff, h.not_adj,
        ⟨z₁, hKW' hz₁, hzu₁, hiff y₁ h₁K _ h.mem _ hz₁ hzz₁⟩,
        ⟨z₂, hKW' hz₂, hzu₂, hiff y₂ h₂K _ h.mem _ hz₂ hzz₂⟩, h.onCycle, h.onCycle₁, h.onCycle₂,
        reflTransGen_adjIn_mono (Set.sdiff_subset_sdiff_left (Finset.coe_subset.2 hKW'))
          h.reachable⟩

/-- A vertex on an induced cycle of length at least four has two different neighbors. -/
theorem OnLongInducedCycle.exists_adj {w : V} (h : OnLongInducedCycle F w) :
    ∃ y z, y ≠ z ∧ F.Adj w y ∧ F.Adj w z := by
  obtain ⟨n, hn, e, i, rfl⟩ := h
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 3 := ⟨n - 3, by omega⟩
  exact ⟨e (i + 1), e (i - 1), fun h => add_one_ne_sub_one i (e.injective h),
    e.map_adj_iff.2 (cycleGraph_adj_iff.2 (.inl rfl)),
    e.map_adj_iff.2 (cycleGraph_adj_iff.2 (.inr rfl))⟩

/-- **End blocks of graphs in the class `𝓑`** (Step 3 of the proof of Theorem 3.3 of
arXiv:2611.41670). Let `F` be a finite nonempty graph without isolated vertices, all of whose blocks
are chordal graphs or cycles, and let `ρ` contain exactly one vertex of every connected component.
Then there is a vertex `w ∉ ρ` whose neighbors are pairwise adjacent, or there is a vertex `u ∉ ρ`
with exactly two neighbors `y₁` and `y₂` such that `y₁` and `y₂` are not adjacent and have degree
two, the vertices `u`, `y₁`, `y₂` lie on induced cycles of length at least four, and in `F ∖ u` the
vertices `y₁` and `y₂` lie on no such cycle and are in the same connected component. -/
theorem IsBlockChordalOrCycle.exists_simplicial_or_cycle_vertex [Finite V] [Nonempty V]
    (h : IsBlockChordalOrCycle F) (hF : ∀ v, ∃ w, F.Adj v w) {ρ : Set V}
    (hρ : ∀ v, ∃ x ∈ ρ, F.Reachable x v)
    (hρ' : ∀ x ∈ ρ, ∀ y ∈ ρ, F.Reachable x y → x = y) :
    (∃ w ∉ ρ, ∀ y z, F.Adj w y → F.Adj w z → y ≠ z → F.Adj y z) ∨
    ∃ u ∉ ρ, ∃ y₁ y₂, y₁ ≠ y₂ ∧ (∀ y, F.Adj u y ↔ y = y₁ ∨ y = y₂) ∧ ¬ F.Adj y₁ y₂ ∧
      OnLongInducedCycle F u ∧ OnLongInducedCycle F y₁ ∧ OnLongInducedCycle F y₂ ∧
      (F.neighborSet y₁).ncard = 2 ∧ (F.neighborSet y₂).ncard = 2 ∧
      ∃ (h₁ : y₁ ∈ ({u}ᶜ : Set V)) (h₂ : y₂ ∈ ({u}ᶜ : Set V)),
        ¬ OnLongInducedCycle (F.induce {u}ᶜ) ⟨y₁, h₁⟩ ∧
        ¬ OnLongInducedCycle (F.induce {u}ᶜ) ⟨y₂, h₂⟩ ∧
        (F.induce {u}ᶜ).Reachable ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨r, hr, -⟩ := hρ (Classical.arbitrary V)
  -- the connected component of the root `r`
  let W : Finset V := Finset.univ.filter fun z => F.Reachable r z
  have hW : ∀ z, z ∈ W ↔ F.Reachable r z := fun z => by simp [W]
  have hcl : ∀ k ∈ W, ∀ y, F.Adj k y → y ∈ W := fun k hk y hky =>
    (hW y).2 (((hW k).1 hk).trans hky.reachable)
  have hrz : ∀ z ∈ W, ReflTransGen (AdjIn F (W : Set V)) r z := fun z hz => by
    have key : ∀ z, ReflTransGen F.Adj r z → ReflTransGen (AdjIn F (W : Set V)) r z := by
      intro z hz
      induction hz with
      | refl => exact .refl
      | tail h1 h2 ih =>
        exact ih.tail ⟨h2, (hW _).2 ((SimpleGraph.reachable_iff_reflTransGen _ _).2 h1),
          (hW _).2 ((SimpleGraph.reachable_iff_reflTransGen _ _).2 (h1.tail h2))⟩
    exact key z ((SimpleGraph.reachable_iff_reflTransGen _ _).1 ((hW z).1 hz))
  have hrW : r ∈ W := (hW r).2 .rfl
  have hroot : ∀ w ∈ W, w ≠ r → w ∉ ρ := fun w hw hne hwρ =>
    hne (hρ' r hr w hwρ ((hW w).1 hw)).symm
  obtain ⟨x, hx⟩ := hF r
  rcases exists_simplicial_or_cycle_vertex_of_finset (isBlockChordalOrCycle_iff.1 h) W
    (fun y hy z hz => (reflTransGen_adjIn_symm (hrz y hy)).trans (hrz z hz)) r hrW
    ⟨x, hcl r hrW x hx, hx.ne'⟩ with ⟨w, hw, hwr, h1⟩ | ⟨u, y₁, y₂, hu, -, -, h1⟩
  · exact .inl ⟨w, hroot w hw hwr, fun y z hy hz => h1 y (hcl w hw y hy) z (hcl w hw z hz) hy hz⟩
  · have hiff : ∀ k ∈ W, ∀ p ∈ W, ∀ q ∈ W, (∀ y ∈ (W : Set V), F.Adj k y ↔ y = p ∨ y = q) →
        ∀ y, F.Adj k y ↔ y = p ∨ y = q := by
      intro k hk p hp q hq h y
      refine ⟨fun h1 => (h y (hcl k hk y h1)).1 h1, fun h1 => (h y ?_).2 h1⟩
      rcases h1 with rfl | rfl
      · exact hp
      · exact hq
    have hadj := hiff u h1.mem _ h1.mem₁ _ h1.mem₂ h1.adj_iff
    have hcard : ∀ k p q : V, q ≠ p → (∀ y, F.Adj k y ↔ y = p ∨ y = q) →
        (F.neighborSet k).ncard = 2 := fun k p q hpq h => by
      rw [show F.neighborSet k = {p, q} from Set.ext h, Set.ncard_pair hpq.symm]
    have hnot : ∀ k q (hk : k ∈ ({u}ᶜ : Set V)), (∀ y, F.Adj k y ↔ y = u ∨ y = q) →
        ¬ OnLongInducedCycle (F.induce {u}ᶜ) ⟨k, hk⟩ := fun k q hk h hc => by
      obtain ⟨y, z, hyz, hy, hz⟩ := hc.exists_adj
      exact hyz (Subtype.ext ((((h y).1 hy).resolve_left y.2).trans
        (((h z).1 hz).resolve_left z.2).symm))
    obtain ⟨z₁, hz₁, hzu₁, hzz₁⟩ := h1.adj_iff₁
    obtain ⟨z₂, hz₂, hzu₂, hzz₂⟩ := h1.adj_iff₂
    have e₁ := hiff y₁ h1.mem₁ _ h1.mem _ hz₁ hzz₁
    have e₂ := hiff y₂ h1.mem₂ _ h1.mem _ hz₂ hzz₂
    have h₁ : y₁ ∈ ({u}ᶜ : Set V) := ((hadj y₁).2 (.inl rfl)).ne'
    have h₂ : y₂ ∈ ({u}ᶜ : Set V) := ((hadj y₂).2 (.inr rfl)).ne'
    refine .inr ⟨u, hroot u h1.mem hu, y₁, y₂, h1.ne, hadj, h1.not_adj, h1.onCycle, h1.onCycle₁,
      h1.onCycle₂, hcard _ _ _ hzu₁ e₁, hcard _ _ _ hzu₂ e₂, h₁, h₂, hnot _ _ h₁ e₁,
      hnot _ _ h₂ e₂, reachable_induce_iff.2 (reflTransGen_adjIn_mono ?_ h1.reachable)⟩
    exact fun z hz => hz.2

end TopComb.TverbergGraphs
