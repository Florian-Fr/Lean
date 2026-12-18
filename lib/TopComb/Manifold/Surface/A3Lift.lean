module

public import TopComb.Manifold.Surface.A3Subdiv
public import TopComb.Manifold.Surface.A3Glue
public import TopComb.Manifold.Surface.A3Disks

/-!
# Boundary cycles after attaching a disc

Half A3 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816).
When a disc is attached to a polygon complex `P` (`G : P.GlueData`), the oriented edges of `P`
lift to the new complex (`GlueData.liftO`) and their points are the images of the old points
under the inclusion `G.incl`. The boundary cycles of the new complex for a `0`-handle
(`bdryZero`: a new cycle of two edges) and for a `2`-handle (`bdryTwo`: the capped cycle
removed) are built here; the `1`-handle is in `A3HandleOne.lean`.
-/

@[expose] public section

open Set Topology Function Real

noncomputable section

namespace TopComb.Surface

namespace PolyComplex.GlueData

variable {P : PolyComplex} (G : P.GlueData)

/-- An oriented edge of the old complex in the new one. -/
def liftO (x : P.OEdge) : G.toComplex.OEdge := ((some x.1.1, x.1.2), x.2)

/-- An edge of the old complex in the new one. -/
def liftE (f : P.ι × ℕ) : Option P.ι × ℕ := (some f.1, f.2)

theorem liftE_injective : Injective (liftE (P := P)) := fun a b h => by
  simp only [liftE, Prod.mk.injEq, Option.some.injEq] at h
  exact Prod.ext h.1 h.2

/-- An oriented edge of the new disc. -/
def newO (l : ℕ) (d : Bool) : G.toComplex.OEdge := ((none, l), d)

theorem opt_liftO (x : P.OEdge) (τ : ℝ) : G.toComplex.opt (G.liftO x) τ = G.incl (P.opt x τ) := by
  unfold opt liftO
  rw [G.toComplex_point_some x.1, G.incl_proj]

theorem startPt_liftO (x : P.OEdge) : G.toComplex.startPt (G.liftO x) = G.incl (P.startPt x) :=
  G.opt_liftO x 0

theorem endPt_liftO (x : P.OEdge) : G.toComplex.endPt (G.liftO x) = G.incl (P.endPt x) :=
  G.opt_liftO x 1

theorem opt_newO (l : ℕ) (d : Bool) (τ : ℝ) :
    G.toComplex.opt (G.newO l d) τ = G.toComplex.proj ⟨none, edgeDisk G.m l (flipParam d τ)⟩ :=
  rfl

theorem free_liftO {x : P.OEdge} (hx : P.IsEdge x.1) (hfree : P.pair x.1 = x.1)
    (hsrc : G.src x.1 = none) :
    G.toComplex.IsEdge (G.liftO x).1 ∧ G.toComplex.pair (G.liftO x).1 = (G.liftO x).1 :=
  ⟨hx, (G.toComplex_pair_eq_self_iff (y := (G.liftO x).1) hx).2 (Or.inr ⟨x.1.1, rfl, hfree, hsrc⟩)⟩

theorem free_newO {l : ℕ} (hl : l < G.m) (hatt : G.att l = none) (d : Bool) :
    G.toComplex.IsEdge (G.newO l d).1 ∧ G.toComplex.pair (G.newO l d).1 = (G.newO l d).1 :=
  ⟨hl, (G.toComplex_pair_eq_self_iff (y := (G.newO l d).1) hl).2 (Or.inl ⟨rfl, hatt⟩)⟩

theorem cycChain_map_liftO {L : List P.OEdge} (hl : CycChain P.Link L) :
    CycChain G.toComplex.Link (L.map G.liftO) := by
  refine ⟨?_, ?_⟩
  · rw [List.isChain_map]
    refine hl.1.imp fun a b h => ?_
    simp only [Link] at h ⊢
    rw [G.endPt_liftO, G.startPt_liftO, h]
  · intro a ha b hb
    rw [List.getLast?_map] at ha
    rw [List.head?_map] at hb
    simp only [Option.mem_def, Option.map_eq_some_iff] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    simp only [Link]
    rw [G.endPt_liftO, G.startPt_liftO, hl.2 a' ha' b' hb']

theorem map_fst_liftO (cs : List (List P.OEdge)) :
    (cs.map (List.map G.liftO)).flatten.map Prod.fst = (cs.flatten.map Prod.fst).map liftE := by
  induction cs with
  | nil => rfl
  | cons L rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, ih, List.map_map]
    rfl

theorem map_startPt_liftO (cs : List (List P.OEdge)) :
    (cs.map (List.map G.liftO)).flatten.map G.toComplex.startPt =
      (cs.flatten.map P.startPt).map G.incl := by
  induction cs with
  | nil => rfl
  | cons L rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, ih, List.map_map]
    congr 1
    exact List.map_congr_left fun x _ => G.startPt_liftO x

/-- **Boundary cycles after a `0`-handle**: the old cycles and the boundary of the new disc,
with two edges. -/
def bdryZero (B : P.Bdry) (hm : G.m = 2) (hatt : ∀ l, G.att l = none) (hinj : Injective G.incl)
    (hY2 : ∀ z z', G.toComplex.proj ⟨none, z⟩ = G.toComplex.proj ⟨none, z'⟩ → z = z')
    (hY3 : ∀ z q, G.toComplex.proj ⟨none, z⟩ ≠ G.incl q) : G.toComplex.Bdry where
  cyc := B.cyc.map (List.map G.liftO) ++ [[G.newO 0 false, G.newO 1 false]]
  ne_nil L hL := by
    rcases List.mem_append.1 hL with hL | hL
    · obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.1 hL
      simpa using B.ne_nil L₀ hL₀
    · rw [List.mem_singleton.1 hL]; simp
  free L hL := by
    have hsrc : ∀ f, G.src f = none := fun f => G.src_eq_none_iff.2 fun l _ => by simp [hatt l]
    rcases List.mem_append.1 hL with hL | hL
    · obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.1 hL
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact G.free_liftO (B.free L₀ hL₀ x hx).1 (B.free L₀ hL₀ x hx).2 (hsrc _)
    · rw [List.mem_singleton.1 hL]
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact G.free_newO (by omega) (hatt 0) false
      · exact G.free_newO (by omega) (hatt 1) false
  link L hL := by
    rcases List.mem_append.1 hL with hL | hL
    · obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.1 hL
      exact G.cycChain_map_liftO (B.link L₀ hL₀)
    · rw [List.mem_singleton.1 hL]
      refine ⟨List.isChain_pair.2 ?_, ?_⟩
      · simp only [Link, endPt, startPt, opt_newO, flipParam_false]
        rw [edgeDisk_one]
      · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq, List.head?_cons, forall_eq']
        simp only [Link, endPt, startPt, opt_newO, flipParam_false]
        rw [hm]
        exact congrArg _ (congrArg _ (edgeDisk_last (m := 2) (by norm_num)))
  nodup_edge := by
    rw [List.flatten_append, List.map_append, map_fst_liftO]
    refine List.nodup_append.2 ⟨B.nodup_edge.map liftE_injective, by simp [newO], ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha
    simp [newO, liftE] at hb
  nodup_start := by
    rw [List.flatten_append, List.map_append, map_startPt_liftO]
    refine List.nodup_append.2 ⟨B.nodup_start.map hinj, ?_, ?_⟩
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons,
        List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_self, and_true]
      intro h
      have := hY2 (edgeDisk G.m 0 0) (edgeDisk G.m 1 0) h
      rw [hm, edgeDisk_eq_edgeDisk_iff, circS_eq_circS_iff] at this
      obtain ⟨k, hk⟩ := this
      push_cast at hk
      have h1' : (-1 : ℝ) < k := by linarith
      have h2' : (k : ℝ) < 0 := by linarith
      have h1'' : (-1 : ℤ) < k := by exact_mod_cast h1'
      have h2'' : k < (0 : ℤ) := by exact_mod_cast h2'
      omega
    · intro a ha b hb hab
      subst hab
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons,
        List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with hb | hb <;> exact hY3 _ _ hb.symm
  cover f hf hfree := by
    rcases (G.toComplex_pair_eq_self_iff hf).1 hfree with ⟨h1, -⟩ | ⟨j, h1, h2, -⟩
    · obtain ⟨o, l⟩ := f
      simp only at h1
      subst h1
      have hl : l < 2 := by rw [← hm]; exact hf
      refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), G.newO l false, ?_, rfl⟩
      interval_cases l <;> simp
    · obtain ⟨o, l⟩ := f
      simp only at h1 h2
      subst h1
      obtain ⟨L, hL, x, hx, hxf⟩ := B.cover (j, l) hf h2
      exact ⟨L.map G.liftO, List.mem_append_left _ (List.mem_map_of_mem hL), G.liftO x,
        List.mem_map_of_mem hx, by simp [liftO, hxf]⟩

/-- **Boundary cycles after a `2`-handle** capping the first cycle `L`: the other cycles. -/
def bdryTwo (B : P.Bdry) {L : List P.OEdge} {rest : List (List P.OEdge)}
    (hcyc : B.cyc = L :: rest)
    (hatt : ∀ f, (∃ l < G.m, G.att l = some f) ↔ ∃ x ∈ L, x.1 = f)
    (hnone : ∀ l < G.m, G.att l ≠ none) (hinj : Injective G.incl) : G.toComplex.Bdry where
  cyc := rest.map (List.map G.liftO)
  ne_nil M hM := by
    obtain ⟨M₀, hM₀, rfl⟩ := List.mem_map.1 hM
    simpa using B.ne_nil M₀ (by rw [hcyc]; exact List.mem_cons_of_mem _ hM₀)
  free M hM := by
    obtain ⟨M₀, hM₀, rfl⟩ := List.mem_map.1 hM
    have hM₀' : M₀ ∈ B.cyc := by rw [hcyc]; exact List.mem_cons_of_mem _ hM₀
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    refine G.free_liftO (B.free M₀ hM₀' x hx).1 (B.free M₀ hM₀' x hx).2 ?_
    rw [G.src_eq_none_iff]
    intro l hl h
    obtain ⟨x', hx', hxx⟩ := (hatt _).1 ⟨l, hl, h⟩
    -- the edge `x.1` would lie on `L` and on `M₀`
    have hnd := B.nodup_edge
    rw [hcyc, List.flatten_cons, List.map_append, List.nodup_append] at hnd
    exact hnd.2.2 _ (List.mem_map_of_mem hx') _
      (List.mem_map.2 ⟨x, List.mem_flatten.2 ⟨M₀, hM₀, hx⟩, rfl⟩) hxx
  link M hM := by
    obtain ⟨M₀, hM₀, rfl⟩ := List.mem_map.1 hM
    exact G.cycChain_map_liftO (B.link M₀ (by rw [hcyc]; exact List.mem_cons_of_mem _ hM₀))
  nodup_edge := by
    rw [map_fst_liftO]
    have hnd := B.nodup_edge
    rw [hcyc, List.flatten_cons, List.map_append, List.nodup_append] at hnd
    exact hnd.2.1.map liftE_injective
  nodup_start := by
    rw [map_startPt_liftO]
    have hnd := B.nodup_start
    rw [hcyc, List.flatten_cons, List.map_append, List.nodup_append] at hnd
    exact hnd.2.1.map hinj
  cover f hf hfree := by
    rcases (G.toComplex_pair_eq_self_iff hf).1 hfree with ⟨h1, h2⟩ | ⟨j, h1, h2, h3⟩
    · obtain ⟨o, l⟩ := f
      simp only at h1 h2
      subst h1
      exact absurd h2 (hnone l hf)
    · obtain ⟨o, l⟩ := f
      simp only at h1 h2 h3
      subst h1
      obtain ⟨M, hM, x, hx, hxf⟩ := B.cover (j, l) hf h2
      rw [hcyc] at hM
      rcases List.mem_cons.1 hM with rfl | hM
      · exfalso
        obtain ⟨k, hk, hk'⟩ := (hatt (j, l)).2 ⟨x, hx, hxf⟩
        rw [G.src_eq_none_iff] at h3
        exact h3 k hk hk'
      · exact ⟨M.map G.liftO, List.mem_map_of_mem hM, G.liftO x, List.mem_map_of_mem hx,
          by simp [liftO, hxf]⟩

end PolyComplex.GlueData

end TopComb.Surface
