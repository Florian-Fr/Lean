module

public import TopComb.Rigidity.EdgeLifts
public import TopComb.Rigidity.VertexSplitting

/-!
# The rigidity of the graphs of minimal cycles

* `TopComb.Rigidity.isRigidOn_of_mem_span`: let a minimal cycle modulo two be a sum of cycles, such
  that the framework is infinitesimally rigid on a set of vertices containing the vertices of each
  summand. Then it is infinitesimally rigid on the vertices of the minimal cycle.
* `TopComb.Rigidity.genericallyRigid_of_isMinimalChain`: **Fogelsanger's theorem**: for `d ≥ 3` the
  graph of a minimal cycle modulo two on faces with `d` vertices is generically `d`-rigid. The
  version of the theorem for finite families of sets is
  `TopComb.Rigidity.IsMinimalCycle.genericallyRigid` in `TopComb.Rigidity.Fogelsanger`.

The proof is by induction on the number of vertices. The contraction of an edge `uv` gives a cycle
with fewer vertices, which is a sum of minimal cycles. Each of them is the contraction of a cycle
whose graph is contained in the given graph, and this cycle has a rigid graph by vertex splitting.
These cycles and the boundaries of `d`-dimensional simplices that contain `u` and `v` have the given
cycle as their sum.

## References

* A. Fogelsanger, *The generic rigidity of minimal cycles*, Ph.D. thesis, Cornell University, 1988.
* J. Cruickshank, B. Jackson and S. Tanigawa, *Global rigidity of triangulated manifolds*,
  arXiv:2204.02503.
-/

@[expose] public section

open Finset Finsupp TopComb.SetChain Filter

namespace TopComb.Rigidity

variable {V : Type*}

variable {K : Type*} [Field K] {d : ℕ}

/-- **Gluing along a minimal cycle.** Let the minimal cycle `x` be a sum of cycles from a family,
such that for each cycle of the family the framework `p` is infinitesimally rigid on a set `T` of
vertices of `x` that contains the vertices of the cycle. If any `d` vertices are affinely
independent, `p` is infinitesimally rigid on the set of vertices of `x`. -/
theorem isRigidOn_of_mem_span [LinearOrder V] {G : SimpleGraph V} {x : Finset V →₀ ZMod 2}
    (hx : IsMinimalChain d x) {p : V → Fin d → K}
    (hp : ∀ s : Finset V, s.card ≤ d + 1 → AffineIndependent K fun v : s => p v)
    {R : Set (Finset V →₀ ZMod 2)}
    (hR : ∀ z ∈ R, bd (ZMod 2) z = 0 ∧ (∀ s ∈ z.support, s.card = d) ∧
      ∃ T : Set V, (∀ s ∈ z.support, (s : Set V) ⊆ T) ∧ T ⊆ vertexSet (x.support : Set (Finset V)) ∧
        IsRigidOn G T p)
    (h : x ∈ Submodule.span (ZMod 2) R) : IsRigidOn G (vertexSet (x.support : Set (Finset V)))
      p := by
  classical
  intro m hm
  -- the faces on which the motion agrees with a given trivial motion form a cycle
  let P : Matrix (Fin d) (Fin d) K → (Fin d → K) → Finset V → Prop := fun A b s =>
    ∀ w ∈ s, m w = A.mulVec (p w) + b
  have key : ∀ A ∈ alternatingMatrices d K, ∀ b, ∀ z ∈ Submodule.span (ZMod 2) R,
      bd (ZMod 2) (z.filter (P A b)) = 0 := by
    intro A hA b z hz
    induction hz using Submodule.span_induction with
    | zero => rw [Finsupp.filter_zero, map_zero]
    | add y z _ _ hy hz => rw [Finsupp.filter_add, map_add, hy, hz, add_zero]
    | smul a z _ hz => rw [Finsupp.filter_smul, map_smul, hz, smul_zero]
    | mem z hz =>
      obtain ⟨hbz, hcard, T, hT, hTS, hrig⟩ := hR z hz
      obtain ⟨A', hA', b', hb'⟩ := hrig m fun u hu v hv => hm u (hTS hu) v (hTS hv)
      by_cases hAA : A = A' ∧ b = b'
      · obtain ⟨rfl, rfl⟩ := hAA
        rw [(Finsupp.filter_eq_self_iff _ _).mpr, hbz]
        exact fun s hs w hw => hb' w (hT s (Finsupp.mem_support_iff.mpr hs) hw)
      · rw [(Finsupp.filter_eq_zero_iff _ _).mpr, map_zero]
        intro s hs
        by_contra hs0
        have hs' := Finsupp.mem_support_iff.mpr hs0
        obtain ⟨h1, h2⟩ := eq_zero_of_affineIndependent (hp s (by rw [hcard s hs']; omega))
          (by rw [Fintype.card_coe, hcard s hs']) (sub_mem hA hA') (b := b - b') fun i => by
            have h : A.mulVec (p i) + b = A'.mulVec (p i) + b' :=
              (hs i i.2).symm.trans (hb' _ (hT s hs' i.2))
            rw [Matrix.sub_mulVec, sub_add_sub_comm, h, sub_self]
        exact hAA ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  obtain ⟨s₀, hs₀⟩ := Finsupp.support_nonempty_iff.mpr hx.ne_zero
  -- the trivial motion on the face `s₀`
  obtain ⟨z, hzR, hz₀⟩ : ∃ z ∈ R, s₀ ∈ z.support := by
    by_contra hcon
    push Not at hcon
    have hle : Submodule.span (ZMod 2) R ≤ LinearMap.ker (Finsupp.lapply (R := ZMod 2) s₀) :=
      Submodule.span_le.mpr fun z hz => Finsupp.notMem_support_iff.mp (hcon z hz)
    exact Finsupp.mem_support_iff.mp hs₀ (hle h)
  obtain ⟨-, -, T, hT, hTS, hrig⟩ := hR z hzR
  obtain ⟨A, hA, b, hb⟩ := hrig m fun u hu v hv => hm u (hTS hu) v (hTS hv)
  have hP₀ : P A b s₀ := fun w hw => hb w (hT s₀ hz₀ hw)
  have hfil : x.filter (P A b) = x := by
    refine hx.eq_of_subset _ (fun h0 => ?_) (fun s hs => (mem_support_filter hs).1) (key A hA b x h)
    have := DFunLike.congr_fun h0 s₀
    rw [Finsupp.filter_apply_pos _ _ hP₀] at this
    exact Finsupp.mem_support_iff.mp hs₀ this
  refine ⟨A, hA, b, fun w hw => ?_⟩
  obtain ⟨s, hs, hws⟩ := hw
  exact (Finsupp.filter_eq_self_iff _ _).mp hfil s (Finsupp.mem_support_iff.mp hs) w hws

/-- The induced subgraph of a graph on a set of pairwise adjacent vertices is generically rigid. -/
theorem genericallyRigid_induce_of_isClique [Infinite K] {G : SimpleGraph V} (Q : Finset V)
    (h : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → G.Adj a b) :
    GenericallyRigid K d (G.induce (Q : Set V)) :=
  (genericallyRigid_top (V := (Q : Set V)) (K := K) (d := d)).mono fun a b hab =>
    h a a.2 b b.2 fun h => (SimpleGraph.top_adj a b).mp hab (Subtype.ext h)

/-- Vertex splitting for sets of vertices. Let `u ∉ W`, `v ∈ W`, let `uv` be an edge of `G`, and let
`C` be a set of at least `d - 1` common neighbours of `u` and `v` in `W`. If `H` is generically
`d`-rigid on `W`, and the edges of `H` in `W` come from edges of `G` by the contraction of `u` to
`v`, then `G` is generically `d`-rigid on `W ∪ {u}`. -/
theorem GenericallyRigid.vertexSplitting_insert [Finite V] [Infinite K] {G H : SimpleGraph V}
    {u v : V}
    {W : Set V} (hu : u ∉ W) (hv : v ∈ W) (huv : G.Adj u v) {C : Finset V} (hCW : ∀ c ∈ C, c ∈ W)
    (hCd : d ≤ C.card + 1) (hC : ∀ c ∈ C, G.Adj c u ∧ G.Adj c v)
    (hH : GenericallyRigid K d (H.induce W))
    (h : ∀ a ∈ W, ∀ b ∈ W, H.Adj a b → G.Adj a b ∨ (a = v ∧ G.Adj u b) ∨ (b = v ∧ G.Adj a u)) :
    GenericallyRigid K d (G.induce (Insert.insert u W)) := by
  classical
  let I : Set V := Insert.insert u W
  let u' : I := ⟨u, .inl rfl⟩
  let v' : I := ⟨v, .inr hv⟩
  let e : W ≃ ({u'}ᶜ : Set I) :=
    { toFun := fun w => ⟨⟨w, .inr w.2⟩, fun h => hu (by
        have h' : (w : V) = u := congrArg Subtype.val h
        exact h' ▸ w.2)⟩
      invFun := fun w => ⟨w.1.1, w.1.2.resolve_left fun h => w.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine GenericallyRigid.vertexSplitting (G := G.induce I) (H := H.induce I) (u := u') (v := v')
    (C := C.subtype (· ∈ I)) huv ?_ ?_ (hH.of_equiv e fun _ _ h => h) ?_
  · have h1 : C.filter (· ∈ I) = C := Finset.filter_true_of_mem fun c hc => Or.inr (hCW c hc)
    rwa [Finset.card_subtype, h1]
  · intro c hc
    exact hC c (Finset.mem_subtype.mp hc)
  · intro a b ha hb hab
    have ha' : (a : V) ∈ W := a.2.resolve_left fun h => ha (Subtype.ext h)
    have hb' : (b : V) ∈ W := b.2.resolve_left fun h => hb (Subtype.ext h)
    rcases h a ha' b hb' hab with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl h1
    · exact .inr (.inl ⟨Subtype.ext h1, h2⟩)
    · exact .inr (.inr ⟨Subtype.ext h1, h2⟩)

/-! ### Fogelsanger's theorem -/

/-- **Fogelsanger's theorem** for chains: for `d ≥ 3` the graph of a minimal cycle modulo two on
faces with `d` vertices is generically `d`-rigid. -/
theorem genericallyRigid_of_isMinimalChain [LinearOrder V] [Finite V] [Infinite K] (hd : 3 ≤ d)
    {x : Finset V →₀ ZMod 2} (hx : IsMinimalChain d x) :
    GenericallyRigid K d ((facetGraph (x.support : Set (Finset V))).induce
      (vertexSet (x.support : Set (Finset V)))) := by
  classical
  induction hn : (vertexSet (x.support : Set (Finset V))).ncard using Nat.strong_induction_on
    generalizing x with | _ n ih => ?_
  subst hn
  set G := facetGraph (x.support : Set (Finset V)) with hG
  set S := vertexSet (x.support : Set (Finset V)) with hS
  -- an edge `uv`
  obtain ⟨s₀, hs₀⟩ := Finsupp.support_nonempty_iff.mpr hx.ne_zero
  obtain ⟨u, hu₀, v, hv₀, huv⟩ : ∃ u ∈ s₀, ∃ v ∈ s₀, u ≠ v :=
    Finset.one_lt_card.mp (by rw [hx.card_eq s₀ hs₀]; omega)
  have hGuv : G.Adj u v := ⟨huv, s₀, hs₀, hu₀, hv₀⟩
  -- a framework that is rigid on all sets with generically rigid graphs
  have hev : ∀ᶠ p in genericFrameworks V d K, ∀ T : Set V, GenericallyRigid K d (G.induce T) →
      IsRigidOn G T p := eventually_all.mpr fun T => by
    by_cases hT : GenericallyRigid K d (G.induce T)
    · exact hT.eventually_isRigidOn.mono fun p hp _ => hp
    · exact Eventually.of_forall fun p h => absurd h hT
  obtain ⟨p, hp1, hp2⟩ := (hev.and eventually_affineIndependent).exists
  refine (isRigidOn_of_mem_span hx hp2 ?_ (mem_span_edgeLifts hx huv hs₀ hu₀ hv₀)).genericallyRigid
  rintro z (⟨c, hc, hz⟩ | ⟨s, hs, hus, hvs, hs', rfl⟩)
  · -- the lifts
    have hzG := fun a b => hz.facetGraph_le (a := a) (b := b)
    have hVz := hz.vertexSet_subset hs₀ hu₀
    have hVeq := hz.vertexSet_eq huv
    have huW := hz.notMem_vertexSet huv
    refine ⟨hz.isMinimalChain.bd_eq_zero, hz.isMinimalChain.card_eq,
      vertexSet (z.support : Set (Finset V)), fun s hs a ha => ⟨s, hs, ha⟩, hVz, hp1 _ ?_⟩
    obtain ⟨s₁, hs₁, hu₁, hv₁⟩ := hz.exists_mem
    obtain ⟨C, hCd, hC⟩ := hz.isMinimalChain.exists_commonNeighbors hd huv hs₁ hu₁ hv₁
    have hvW : v ∈ vertexSet (c.support : Set (Finset V)) :=
      (hVeq.subset ⟨s₁, hs₁, hv₁⟩).resolve_left huv.symm
    have hlt : (vertexSet (c.support : Set (Finset V))).ncard < S.ncard :=
      Set.ncard_lt_ncard ⟨fun a ha => hVz (hVeq ▸ .inr ha), fun h => huW (h ⟨s₀, hs₀, hu₀⟩)⟩
        (Set.toFinite _)
    rw [hVeq]
    refine GenericallyRigid.vertexSplitting_insert huW hvW hGuv (fun a ha => ?_) hCd
      (fun a ha => ⟨hzG _ _ (hC a ha).1, hzG _ _ (hC a ha).2⟩) (ih _ hlt hc rfl) fun a _ b _ hab =>
        (hz.adj_or hab).imp (hzG a b) (Or.imp (And.imp_right (hzG u b)) (And.imp_right (hzG a u)))
    obtain ⟨-, t, ht, hat, -⟩ := (hC a ha).1
    exact (hVeq.subset ⟨t, ht, hat⟩).resolve_left (hC a ha).1.1
  · -- the simplices
    have hcard : (insert v s).card = d + 1 := by
      rw [Finset.card_insert_of_notMem hvs, hx.card_eq s hs]
    have hface : ∀ t ∈ (bdFace (ZMod 2) (insert v s)).support, t ⊆ insert v s ∧ t.card = d := by
      intro t ht
      rw [← bd_single_one] at ht
      obtain ⟨t', ht', w, hw, rfl⟩ := exists_of_mem_support_bd ht
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset ht')
      exact ⟨Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hw, hcard,
        Nat.add_sub_cancel]⟩
    refine ⟨bd_bdFace _ _, fun t ht => (hface t ht).2, ((insert v s : Finset V) : Set V),
      fun t ht => Finset.coe_subset.mpr (hface t ht).1, fun a ha => ?_, hp1 _ ?_⟩
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨s₀, hs₀, hv₀⟩
      · exact ⟨s, hs, ha⟩
    · exact genericallyRigid_induce_of_isClique _ fun a ha b hb hab =>
        adj_of_mem_insert hs₀ hu₀ hv₀ hs hvs hs' ha hb hab

end TopComb.Rigidity
