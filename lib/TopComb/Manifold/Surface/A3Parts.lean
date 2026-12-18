module

public import TopComb.Manifold.Surface.A3Lift

/-!
# Boundary cycles of a glued complex from their parts

Half A3 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816).
After a `1`-handle is attached, the new boundary cycles are cut and reconnected old cycles with
the two free edges of the new disc. `GlueData.bdryOfParts` builds the boundary cycles of the new
complex from cycles whose entries are, up to permutation, lifts of old oriented edges `olds` that
are not glued and oriented edges `news` of the new disc that are free; the conditions on edges
and on starting points reduce to sub-permutations of the old ones.
-/

@[expose] public section

open Set Topology Function Real

noncomputable section

namespace TopComb.Surface

theorem subperm_nodup {α : Type*} {l₁ l₂ : List α} (h : l₁.Subperm l₂) (hn : l₂.Nodup) :
    l₁.Nodup := by
  obtain ⟨l, hp, hs⟩ := h
  exact hp.nodup_iff.1 (hn.sublist hs)

namespace PolyComplex.GlueData

variable {P : PolyComplex} (G : P.GlueData)

open Classical in
/-- **Boundary cycles of the new complex from their parts.** -/
def bdryOfParts (B : P.Bdry) (newCyc : List (List G.toComplex.OEdge))
    (hne : ∀ L ∈ newCyc, L ≠ []) (hlink : ∀ L ∈ newCyc, CycChain G.toComplex.Link L)
    (olds : List P.OEdge) (glued : List P.OEdge) (news : List G.toComplex.OEdge)
    (extras : List P.Space)
    (hperm : newCyc.flatten.Perm (olds.map G.liftO ++ news))
    (hedge : (olds.map Prod.fst ++ glued.map Prod.fst).Subperm (B.cyc.flatten.map Prod.fst))
    (hglued : ∀ f, G.src f ≠ none → ∃ x ∈ glued, x.1 = f)
    (hstart : (olds.map P.startPt ++ extras).Subperm (B.cyc.flatten.map P.startPt))
    (holds : ∀ x ∈ olds, ∃ L ∈ B.cyc, ∃ y ∈ L, y.1 = x.1)
    (hnews : ∀ y ∈ news, ∃ l < G.m, G.att l = none ∧ y.1 = (none, l))
    (hnewsnd : (news.map Prod.fst).Nodup)
    (hnewstart : news.map G.toComplex.startPt = extras.map G.incl)
    (hcovold : ∀ x ∈ B.cyc.flatten, G.src x.1 = none → ∃ y ∈ olds, y.1 = x.1)
    (hcovnew : ∀ l < G.m, G.att l = none → ∃ y ∈ news, y.1 = (none, l))
    (hinj : Injective G.incl) : G.toComplex.Bdry where
  cyc := newCyc
  ne_nil := hne
  free L hL y hy := by
    have hmem : y ∈ olds.map G.liftO ++ news := hperm.mem_iff.1 (List.mem_flatten.2 ⟨L, hL, hy⟩)
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      obtain ⟨M, hM, z, hz, hzx⟩ := holds x hx
      have hfr := B.free M hM z hz
      rw [hzx] at hfr
      refine G.free_liftO hfr.1 hfr.2 ?_
      by_contra hs
      obtain ⟨w, hw, hwx⟩ := hglued _ hs
      -- `x.1` would be both an old and a glued edge
      have hnd := (subperm_nodup hedge B.nodup_edge)
      rw [List.nodup_append] at hnd
      exact hnd.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hw) hwx.symm
    · obtain ⟨l, hl, hatt, hy'⟩ := hnews y h
      have := G.free_newO hl hatt y.2
      simpa [newO, ← hy'] using this
  link := hlink
  nodup_edge := by
    rw [(hperm.map Prod.fst).nodup_iff, List.map_append, List.map_map]
    have h1 : (olds.map Prod.fst).Nodup :=
      (List.nodup_append.1 (subperm_nodup hedge B.nodup_edge)).1
    have h2 : (olds.map (Prod.fst ∘ G.liftO)) = (olds.map Prod.fst).map liftE := by
      rw [List.map_map]; rfl
    rw [h2]
    refine List.nodup_append.2 ⟨h1.map liftE_injective, hnewsnd, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, hyf⟩ := List.mem_map.1 hb
    obtain ⟨l, -, -, hy'⟩ := hnews y hy
    rw [hy'] at hyf
    simp [liftE] at hyf
  nodup_start := by
    rw [(hperm.map _).nodup_iff, List.map_append, List.map_map, hnewstart]
    have h2 : olds.map (G.toComplex.startPt ∘ G.liftO) = (olds.map P.startPt).map G.incl := by
      rw [List.map_map]
      exact List.map_congr_left fun x _ => G.startPt_liftO x
    rw [h2, ← List.map_append]
    exact (subperm_nodup hstart B.nodup_start).map hinj
  cover f hf hfree := by
    rcases (G.toComplex_pair_eq_self_iff hf).1 hfree with ⟨h1, h2⟩ | ⟨j, h1, h2, h3⟩
    · obtain ⟨o, l⟩ := f
      simp only at h1 h2
      subst h1
      obtain ⟨y, hy, hyl⟩ := hcovnew l hf h2
      have hmem : y ∈ newCyc.flatten := hperm.mem_iff.2 (List.mem_append_right _ hy)
      obtain ⟨L, hL, hyL⟩ := List.mem_flatten.1 hmem
      exact ⟨L, hL, y, hyL, hyl⟩
    · obtain ⟨o, l⟩ := f
      simp only at h1 h2 h3
      subst h1
      obtain ⟨M, hM, x, hx, hxf⟩ := B.cover (j, l) hf h2
      obtain ⟨y, hy, hyx⟩ := hcovold x (List.mem_flatten.2 ⟨M, hM, hx⟩) (by rw [hxf]; exact h3)
      have hmem : G.liftO y ∈ newCyc.flatten :=
        hperm.mem_iff.2 (List.mem_append_left _ (List.mem_map_of_mem hy))
      obtain ⟨L, hL, hyL⟩ := List.mem_flatten.1 hmem
      exact ⟨L, hL, G.liftO y, hyL, by simp [liftO, hyx, hxf]⟩

end PolyComplex.GlueData

end TopComb.Surface
