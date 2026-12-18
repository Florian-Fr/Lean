module

public import TopComb.Manifold.Surface.A3OneGlue

/-!
# Boundary cycles after a `1`-handle

Half A3 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816).
Let the two attaching arcs of a `1`-handle run through the oriented free edges `A₁` and `A₂`.
The new boundary cycles (`GlueData.bdryOfArcsA`, `…B`, `…C`):
* the arcs on two different cycles `A₁ ++ R₁` and `A₂ ++ R₂`: one cycle
  `R₁, bottom⁻¹, R₂, top⁻¹`;
* the arcs on one cycle `A₁ ++ S ++ A₂ ++ T`: two cycles `S, top⁻¹` and `T, bottom⁻¹`;
* the arcs on one cycle `A₁ ++ S ++ Q ++ T` with `A₂` the reversal of `Q`: one cycle
  `S, bottom, T⁻¹, top⁻¹`.
-/

@[expose] public section

open Set Topology Function Real

noncomputable section

namespace TopComb.Surface

/-! ### Cyclic chains of concatenations -/

section Chains

variable {α : Type*} {R : α → α → Prop}

theorem cycChain_two {l : List α} (hl : l ≠ []) (hc : l.IsChain R) {x : α}
    (h1 : R (l.getLast hl) x) (h2 : R x (l.head hl)) : CycChain R (l ++ [x]) := by
  refine ⟨List.isChain_append.2 ⟨hc, List.isChain_singleton x, ?_⟩, ?_⟩
  · intro a ha b hb
    rw [List.getLast?_eq_some_getLast hl, Option.mem_def, Option.some.injEq] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    rw [← ha, ← hb]; exact h1
  · intro a ha b hb
    simp only [List.getLast?_append, List.getLast?_singleton, Option.mem_def] at ha
    rw [List.head?_append, List.head?_eq_some_head hl, Option.mem_def] at hb
    simp only [Option.some_or, Option.some.injEq] at ha hb
    rw [← ha, ← hb]; exact h2

theorem cycChain_four {l₁ l₂ : List α} (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) (hc₁ : l₁.IsChain R)
    (hc₂ : l₂.IsChain R) {x y : α} (h1 : R (l₁.getLast hl₁) x) (h2 : R x (l₂.head hl₂))
    (h3 : R (l₂.getLast hl₂) y) (h4 : R y (l₁.head hl₁)) :
    CycChain R (l₁ ++ [x] ++ l₂ ++ [y]) := by
  have hc : (l₁ ++ [x] ++ l₂).IsChain R := by
    refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨hc₁, List.isChain_singleton x, ?_⟩,
      hc₂, ?_⟩
    · intro a ha b hb
      rw [List.getLast?_eq_some_getLast hl₁, Option.mem_def, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      rw [← ha, ← hb]; exact h1
    · intro a ha b hb
      simp only [List.getLast?_append, List.getLast?_singleton, Option.mem_def,
        Option.some_or, Option.some.injEq] at ha
      rw [List.head?_eq_some_head hl₂, Option.mem_def, Option.some.injEq] at hb
      rw [← ha, ← hb]; exact h2
  have hne : l₁ ++ [x] ++ l₂ ≠ [] := by simp
  have hlast : (l₁ ++ [x] ++ l₂).getLast hne = l₂.getLast hl₂ :=
    List.getLast_append_of_ne_nil hne hl₂
  have hhead : (l₁ ++ [x] ++ l₂).head hne = l₁.head hl₁ := by
    simp only [List.append_assoc]
    exact List.head_append_of_ne_nil hl₁
  have := cycChain_two hne hc (x := y) (by rw [hlast]; exact h3) (by rw [hhead]; exact h4)
  exact this

/-- The junctions of a cyclic chain of two blocks. -/
theorem CycChain.junctions {l₁ l₂ : List α} (h : CycChain R (l₁ ++ l₂)) (hl₁ : l₁ ≠ [])
    (hl₂ : l₂ ≠ []) : R (l₁.getLast hl₁) (l₂.head hl₂) ∧ R (l₂.getLast hl₂) (l₁.head hl₁) := by
  obtain ⟨hc, hcyc⟩ := h
  refine ⟨(List.isChain_append.1 hc).2.2 _ (List.getLast_mem_getLast? hl₁) _
    (List.head_mem_head? hl₂), hcyc _ ?_ _ ?_⟩
  · rw [List.getLast?_append, List.getLast?_eq_some_getLast hl₂]; rfl
  · rw [List.head?_append, List.head?_eq_some_head hl₁]; rfl

end Chains

namespace PolyComplex

variable {P : PolyComplex}

theorem isChain_revL {L : List P.OEdge} (hl : L.IsChain P.Link) : (P.revL L).IsChain P.Link := by
  unfold revL
  rw [List.isChain_map, List.isChain_reverse]
  refine hl.imp fun a b h => ?_
  simp only [Link] at h ⊢
  rw [endPt_revO, startPt_revO, h]

theorem isChain_map_liftO (G : P.GlueData) {L : List P.OEdge} (hl : L.IsChain P.Link) :
    (L.map G.liftO).IsChain G.toComplex.Link := by
  rw [List.isChain_map]
  refine hl.imp fun a b h => ?_
  simp only [Link] at h ⊢
  rw [G.endPt_liftO, G.startPt_liftO, h]

theorem isChain_junction {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) :
    R (l₁.getLast h1) (l₂.head h2) :=
  (List.isChain_append.1 h).2.2 _ (List.getLast_mem_getLast? h1) _ (List.head_mem_head? h2)

theorem head_revL {L : List P.OEdge} (h : P.revL L ≠ []) (hL : L ≠ []) :
    (P.revL L).head h = P.revO (L.getLast hL) := by
  simp [revL, List.head_reverse]

theorem getLast_revL {L : List P.OEdge} (h : P.revL L ≠ []) (hL : L ≠ []) :
    (P.revL L).getLast h = P.revO (L.head hL) := by
  simp [revL, List.getLast_reverse]

theorem map_fst_revL (L : List P.OEdge) : (P.revL L).map Prod.fst = (L.map Prod.fst).reverse := by
  simp [revL, List.map_reverse, revO]

theorem map_startPt_revL (L : List P.OEdge) :
    (P.revL L).map P.startPt = (L.map P.endPt).reverse := by
  simp only [revL, List.map_map, List.map_reverse]
  congr 1
  exact List.map_congr_left fun x _ => P.startPt_revO x

theorem map_endPt_of_isChain {a z : P.OEdge} {T : List P.OEdge}
    (h : ((a :: T) ++ [z]).IsChain P.Link) :
    (a :: T).map P.endPt = (T ++ [z]).map P.startPt := by
  induction T generalizing a with
  | nil =>
    have := List.isChain_pair.1 (by simpa using h)
    simp only [List.map_cons, List.map_nil, List.nil_append]
    rw [this]
  | cons b T ih =>
    have h' : ((b :: T) ++ [z]).IsChain P.Link := (List.isChain_cons.1 h).2
    have ha : P.Link a b := (List.isChain_cons.1 h).1 _ (by simp)
    rw [List.map_cons, ih h', ha]
    rfl

namespace GlueData

variable (A₁ A₂ : List P.OEdge) (hfree : ∀ x ∈ A₁ ++ A₂, P.IsEdge x.1 ∧ P.pair x.1 = x.1)
  (hnd : ((A₁ ++ A₂).map Prod.fst).Nodup)

theorem startPt_newO_true (G : P.GlueData) (l : ℕ) :
    G.toComplex.startPt (G.newO l true) = G.toComplex.endPt (G.newO l false) := by
  simp [startPt, endPt, opt_newO]

theorem endPt_newO_true (G : P.GlueData) (l : ℕ) :
    G.toComplex.endPt (G.newO l true) = G.toComplex.startPt (G.newO l false) := by
  simp [startPt, endPt, opt_newO]

/-- The start of the top edge is the end of `A₁`. -/
theorem ofArcs_startPt_top (hA₁ : A₁ ≠ []) :
    (ofArcs A₁ A₂ hfree hnd).toComplex.startPt ((ofArcs A₁ A₂ hfree hnd).newO A₁.length false) =
      (ofArcs A₁ A₂ hfree hnd).incl (P.endPt (A₁.getLast hA₁)) := by
  have hp : 0 < A₁.length := List.length_pos_of_ne_nil hA₁
  have h : edgeDisk (A₁.length + A₂.length + 2) A₁.length 0 =
      edgeDisk (A₁.length + A₂.length + 2) (A₁.length - 1) 1 := by
    rw [edgeDisk_one, Nat.sub_add_cancel hp]
  change (ofArcs A₁ A₂ hfree hnd).toComplex.proj
    ⟨none, edgeDisk (A₁.length + A₂.length + 2) A₁.length 0⟩ = _
  rw [h, ofArcs_proj_left _ _ _ _ (by omega) ⟨zero_le_one, le_rfl⟩, List.getLast_eq_getElem]
  rfl

/-- The end of the top edge is the start of `A₂`. -/
theorem ofArcs_endPt_top (hA₂ : A₂ ≠ []) :
    (ofArcs A₁ A₂ hfree hnd).toComplex.endPt ((ofArcs A₁ A₂ hfree hnd).newO A₁.length false) =
      (ofArcs A₁ A₂ hfree hnd).incl (P.startPt (A₂.head hA₂)) := by
  have hq : 0 < A₂.length := List.length_pos_of_ne_nil hA₂
  change (ofArcs A₁ A₂ hfree hnd).toComplex.proj
    ⟨none, edgeDisk (A₁.length + A₂.length + 2) A₁.length 1⟩ = _
  rw [edgeDisk_one, show A₁.length + 1 = A₁.length + 1 + 0 from rfl,
    ofArcs_proj_right _ _ _ _ hq ⟨le_rfl, zero_le_one⟩, List.head_eq_getElem]
  rfl

/-- The start of the bottom edge is the end of `A₂`. -/
theorem ofArcs_startPt_bot (hA₂ : A₂ ≠ []) :
    (ofArcs A₁ A₂ hfree hnd).toComplex.startPt
        ((ofArcs A₁ A₂ hfree hnd).newO (A₁.length + A₂.length + 1) false) =
      (ofArcs A₁ A₂ hfree hnd).incl (P.endPt (A₂.getLast hA₂)) := by
  have hq : 0 < A₂.length := List.length_pos_of_ne_nil hA₂
  have h : edgeDisk (A₁.length + A₂.length + 2) (A₁.length + A₂.length + 1) 0 =
      edgeDisk (A₁.length + A₂.length + 2) (A₁.length + 1 + (A₂.length - 1)) 1 := by
    rw [edgeDisk_one]; congr 1; omega
  change (ofArcs A₁ A₂ hfree hnd).toComplex.proj
    ⟨none, edgeDisk (A₁.length + A₂.length + 2) (A₁.length + A₂.length + 1) 0⟩ = _
  rw [h, ofArcs_proj_right _ _ _ _ (by omega) ⟨zero_le_one, le_rfl⟩, List.getLast_eq_getElem]
  rfl

/-- The end of the bottom edge is the start of `A₁`. -/
theorem ofArcs_endPt_bot (hA₁ : A₁ ≠ []) :
    (ofArcs A₁ A₂ hfree hnd).toComplex.endPt
        ((ofArcs A₁ A₂ hfree hnd).newO (A₁.length + A₂.length + 1) false) =
      (ofArcs A₁ A₂ hfree hnd).incl (P.startPt (A₁.head hA₁)) := by
  have hp : 0 < A₁.length := List.length_pos_of_ne_nil hA₁
  have h : edgeDisk (A₁.length + A₂.length + 2) (A₁.length + A₂.length + 1) 1 =
      edgeDisk (A₁.length + A₂.length + 2) 0 0 := by
    rw [show A₁.length + A₂.length + 1 = A₁.length + A₂.length + 2 - 1 by omega]
    exact edgeDisk_last (by omega)
  change (ofArcs A₁ A₂ hfree hnd).toComplex.proj
    ⟨none, edgeDisk (A₁.length + A₂.length + 2) (A₁.length + A₂.length + 1) 1⟩ = _
  rw [h, ofArcs_proj_left _ _ _ _ hp ⟨le_rfl, zero_le_one⟩, List.head_eq_getElem]
  rfl

theorem ofArcs_att_none {l : ℕ} (hl : l < (ofArcs A₁ A₂ hfree hnd).m)
    (h : (ofArcs A₁ A₂ hfree hnd).att l = none) :
    l = A₁.length ∨ l = A₁.length + A₂.length + 1 := by
  rcases ofArcs_att_cases A₁ A₂ hfree hnd hl with h' | rfl | ⟨l', hl', rfl⟩ | rfl
  · rw [(ofArcs_att_left A₁ A₂ hfree hnd h').1] at h; cases h
  · exact Or.inl rfl
  · rw [(ofArcs_att_right A₁ A₂ hfree hnd hl').1] at h; cases h
  · exact Or.inr rfl

theorem subperm_map' {α β : Type*} (f : α → β) {l₁ l₂ : List α} (h : l₁.Subperm l₂) :
    (l₁.map f).Subperm (l₂.map f) := by
  obtain ⟨l, hp, hs⟩ := h
  exact ⟨l.map f, hp.map f, hs.map f⟩

theorem take_one_map {α β : Type*} (f : α → β) {l : List α} (hl : l ≠ []) :
    (l.take 1).map f = [f (l.head hl)] := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => rfl

theorem count_take_drop {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    l.count x = (l.take 1).count x + (l.drop 1).count x := by
  rw [← List.count_append, List.take_append_drop]

open Classical in
/-- **Boundary cycles after a `1`-handle on two different cycles** `A₁ ++ R₁` and
`A₂ ++ R₂`: one cycle `R₁, bottom⁻¹, R₂, top⁻¹`. -/
def bdryOfArcsA (B : P.Bdry) {R₁ R₂ : List P.OEdge} {rest : List (List P.OEdge)}
    (hcyc : B.cyc = (A₁ ++ R₁) :: (A₂ ++ R₂) :: rest) (hA₁ : A₁ ≠ []) (hA₂ : A₂ ≠ [])
    (hR₁ : R₁ ≠ []) (hR₂ : R₂ ≠ []) (hinj : Injective (ofArcs A₁ A₂ hfree hnd).incl) :
    (ofArcs A₁ A₂ hfree hnd).toComplex.Bdry :=
  let G := ofArcs A₁ A₂ hfree hnd
  have hL₀ := B.link _ (by rw [hcyc]; exact List.mem_cons_self)
  have hL₁ := B.link _ (by rw [hcyc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hrest : ∀ L ∈ rest, L ∈ B.cyc := fun L hL => by
    rw [hcyc]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hL)
  G.bdryOfParts B
    ((R₁.map G.liftO ++ [G.newO (A₁.length + A₂.length + 1) true] ++ R₂.map G.liftO ++
      [G.newO A₁.length true]) :: rest.map (List.map G.liftO))
    (by
      intro L hL
      rcases List.mem_cons.1 hL with rfl | hL
      · simp
      · obtain ⟨L', hL', rfl⟩ := List.mem_map.1 hL
        simpa using B.ne_nil L' (hrest L' hL'))
    (by
      intro L hL
      rcases List.mem_cons.1 hL with rfl | hL
      · obtain ⟨j₁, j₂⟩ := hL₀.junctions hA₁ hR₁
        obtain ⟨k₁, k₂⟩ := hL₁.junctions hA₂ hR₂
        refine cycChain_four (by simpa using hR₁) (by simpa using hR₂)
          (isChain_map_liftO G (hL₀.1.right_of_append))
          (isChain_map_liftO G (hL₁.1.right_of_append)) ?_ ?_ ?_ ?_
        · simp only [Link, List.getLast_map, G.endPt_liftO, startPt_newO_true]
          rw [ofArcs_endPt_bot _ _ _ _ hA₁, j₂]
        · simp only [Link, List.head_map, G.startPt_liftO, endPt_newO_true]
          rw [ofArcs_startPt_bot _ _ _ _ hA₂, k₁]
        · simp only [Link, List.getLast_map, G.endPt_liftO, startPt_newO_true]
          rw [ofArcs_endPt_top _ _ _ _ hA₂, k₂]
        · simp only [Link, List.head_map, G.startPt_liftO, endPt_newO_true]
          rw [ofArcs_startPt_top _ _ _ _ hA₁, j₁]
      · obtain ⟨L', hL', rfl⟩ := List.mem_map.1 hL
        exact G.cycChain_map_liftO (B.link L' (hrest L' hL')))
    (R₁ ++ R₂ ++ rest.flatten) (A₁ ++ A₂)
    [G.newO (A₁.length + A₂.length + 1) true, G.newO A₁.length true]
    ((A₁.take 1 ++ A₂.take 1).map P.startPt)
    (by
      rw [List.flatten_cons, ← List.map_flatten]
      rw [List.perm_iff_count]
      intro x
      simp only [List.count_append, List.map_append, List.count_cons, List.count_nil,
        List.map_flatten]
      omega)
    (by
      rw [hcyc, ← List.map_append]
      refine subperm_map' _ (List.Perm.subperm ?_)
      rw [List.perm_iff_count]
      intro x
      simp only [List.flatten_cons, List.count_append]
      omega)
    (fun f hf => ofArcs_exists_of_src A₁ A₂ hfree hnd hf)
    (by
      rw [hcyc, ← List.map_append]
      refine subperm_map' _ ?_
      rw [List.subperm_iff_count]
      intro x
      simp only [List.flatten_cons, List.count_append]
      rw [count_take_drop A₁, count_take_drop A₂]
      omega)
    (by
      intro x hx
      simp only [List.mem_append, List.mem_flatten] at hx
      rcases hx with (hx | hx) | ⟨L, hL, hx⟩
      · exact ⟨_, by rw [hcyc]; exact List.mem_cons_self, x, List.mem_append_right _ hx, rfl⟩
      · exact ⟨_, by rw [hcyc]; exact List.mem_cons_of_mem _ List.mem_cons_self, x,
          List.mem_append_right _ hx, rfl⟩
      · exact ⟨L, hrest L hL, x, hx, rfl⟩)
    (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨_, by change _ < A₁.length + A₂.length + 2; omega,
          ofArcs_att_bot A₁ A₂ hfree hnd, rfl⟩
      · exact ⟨_, by change _ < A₁.length + A₂.length + 2; omega,
          ofArcs_att_top A₁ A₂ hfree hnd, rfl⟩)
    (by simp [newO]; omega)
    (by
      simp only [G, List.map_cons, List.map_nil, List.map_append, take_one_map _ hA₁,
        take_one_map _ hA₂, List.cons_append, List.nil_append, startPt_newO_true,
        ofArcs_endPt_bot _ _ _ _ hA₁, ofArcs_endPt_top _ _ _ _ hA₂])
    (by
      intro x hx hsrc
      have hx' : x ∉ A₁ ++ A₂ := fun h => ofArcs_src_ne_none A₁ A₂ hfree hnd h hsrc
      rw [hcyc] at hx
      simp only [List.flatten_cons, List.mem_append] at hx hx'
      push Not at hx'
      refine ⟨x, ?_, rfl⟩
      simp only [List.mem_append]
      tauto)
    (by
      intro l hl hatt
      rcases ofArcs_att_none A₁ A₂ hfree hnd hl hatt with rfl | rfl
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      · exact ⟨_, List.mem_cons_self, rfl⟩)
    hinj

open Classical in
/-- **Boundary cycles after a `1`-handle on one cycle** `A₁ ++ S ++ A₂ ++ T`: two cycles
`S, top⁻¹` and `T, bottom⁻¹`. -/
def bdryOfArcsB (B : P.Bdry) {S T : List P.OEdge} {rest : List (List P.OEdge)}
    (hcyc : B.cyc = (A₁ ++ S ++ A₂ ++ T) :: rest) (hA₁ : A₁ ≠ []) (hA₂ : A₂ ≠ [])
    (hS : S ≠ []) (hT : T ≠ []) (hinj : Injective (ofArcs A₁ A₂ hfree hnd).incl) :
    (ofArcs A₁ A₂ hfree hnd).toComplex.Bdry :=
  let G := ofArcs A₁ A₂ hfree hnd
  have hL₀ := B.link (A₁ ++ S ++ A₂ ++ T) (by rw [hcyc]; exact List.mem_cons_self)
  have hrest : ∀ L ∈ rest, L ∈ B.cyc := fun L hL => by
    rw [hcyc]; exact List.mem_cons_of_mem _ hL
  have hS' : (S.IsChain P.Link) := hL₀.1.infix ⟨A₁, A₂ ++ T, by simp⟩
  have hT' : (T.IsChain P.Link) := hL₀.1.infix ⟨A₁ ++ S ++ A₂, [], by simp⟩
  have j₁ : P.Link (A₁.getLast hA₁) (S.head hS) :=
    isChain_junction (hL₀.1.infix ⟨[], A₂ ++ T, by simp⟩) hA₁ hS
  have j₂ : P.Link (S.getLast hS) (A₂.head hA₂) :=
    isChain_junction (hL₀.1.infix ⟨A₁, T, by simp⟩) hS hA₂
  have j₃ : P.Link (A₂.getLast hA₂) (T.head hT) :=
    isChain_junction (hL₀.1.infix ⟨A₁ ++ S, [], by simp⟩) hA₂ hT
  have j₄ : P.Link (T.getLast hT) (A₁.head hA₁) :=
    hL₀.2 (T.getLast hT) (by rw [List.getLast?_append, List.getLast?_eq_some_getLast hT]; rfl)
      (A₁.head hA₁) (by
        rw [List.append_assoc, List.append_assoc, List.head?_append,
          List.head?_eq_some_head hA₁]; rfl)
  G.bdryOfParts B
    ((S.map G.liftO ++ [G.newO A₁.length true]) ::
      (T.map G.liftO ++ [G.newO (A₁.length + A₂.length + 1) true]) ::
        rest.map (List.map G.liftO))
    (by
      intro L hL
      simp only [List.mem_cons, List.mem_map] at hL
      rcases hL with rfl | rfl | ⟨L', hL', rfl⟩
      · simp
      · simp
      · simpa using B.ne_nil L' (hrest L' hL'))
    (by
      intro L hL
      simp only [List.mem_cons, List.mem_map] at hL
      rcases hL with rfl | rfl | ⟨L', hL', rfl⟩
      · refine cycChain_two (by simpa using hS) (isChain_map_liftO G hS') ?_ ?_
        · simp only [Link, List.getLast_map, G.endPt_liftO, startPt_newO_true]
          rw [ofArcs_endPt_top _ _ _ _ hA₂, j₂]
        · simp only [Link, List.head_map, G.startPt_liftO, endPt_newO_true]
          rw [ofArcs_startPt_top _ _ _ _ hA₁, j₁]
      · refine cycChain_two (by simpa using hT) (isChain_map_liftO G hT') ?_ ?_
        · simp only [Link, List.getLast_map, G.endPt_liftO, startPt_newO_true]
          rw [ofArcs_endPt_bot _ _ _ _ hA₁, j₄]
        · simp only [Link, List.head_map, G.startPt_liftO, endPt_newO_true]
          rw [ofArcs_startPt_bot _ _ _ _ hA₂, j₃]
      · exact G.cycChain_map_liftO (B.link L' (hrest L' hL')))
    (S ++ T ++ rest.flatten) (A₁ ++ A₂)
    [G.newO A₁.length true, G.newO (A₁.length + A₂.length + 1) true]
    ((A₂.take 1 ++ A₁.take 1).map P.startPt)
    (by
      rw [List.flatten_cons, List.flatten_cons, ← List.map_flatten]
      rw [List.perm_iff_count]
      intro x
      simp only [List.count_append, List.map_append, List.count_cons, List.count_nil,
        List.map_flatten]
      omega)
    (by
      rw [hcyc, ← List.map_append]
      refine subperm_map' _ (List.Perm.subperm ?_)
      rw [List.perm_iff_count]
      intro x
      simp only [List.flatten_cons, List.count_append]
      omega)
    (fun f hf => ofArcs_exists_of_src A₁ A₂ hfree hnd hf)
    (by
      rw [hcyc, ← List.map_append]
      refine subperm_map' _ ?_
      rw [List.subperm_iff_count]
      intro x
      simp only [List.flatten_cons, List.count_append]
      rw [count_take_drop A₁, count_take_drop A₂]
      omega)
    (by
      intro x hx
      simp only [List.mem_append, List.mem_flatten] at hx
      rcases hx with (hx | hx) | ⟨L, hL, hx⟩
      · exact ⟨_, by rw [hcyc]; exact List.mem_cons_self, x, by simp [hx], rfl⟩
      · exact ⟨_, by rw [hcyc]; exact List.mem_cons_self, x, by simp [hx], rfl⟩
      · exact ⟨L, hrest L hL, x, hx, rfl⟩)
    (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨_, by change _ < A₁.length + A₂.length + 2; omega,
          ofArcs_att_top A₁ A₂ hfree hnd, rfl⟩
      · exact ⟨_, by change _ < A₁.length + A₂.length + 2; omega,
          ofArcs_att_bot A₁ A₂ hfree hnd, rfl⟩)
    (by simp [newO]; omega)
    (by
      simp only [G, List.map_cons, List.map_nil, List.map_append, take_one_map _ hA₁,
        take_one_map _ hA₂, List.cons_append, List.nil_append, startPt_newO_true,
        ofArcs_endPt_bot _ _ _ _ hA₁, ofArcs_endPt_top _ _ _ _ hA₂])
    (by
      intro x hx hsrc
      have hx' : x ∉ A₁ ++ A₂ := fun h => ofArcs_src_ne_none A₁ A₂ hfree hnd h hsrc
      rw [hcyc] at hx
      simp only [List.flatten_cons, List.mem_append] at hx hx'
      push Not at hx'
      refine ⟨x, ?_, rfl⟩
      simp only [List.mem_append]
      tauto)
    (by
      intro l hl hatt
      rcases ofArcs_att_none A₁ A₂ hfree hnd hl hatt with rfl | rfl
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
    hinj

open Classical in
/-- **Boundary cycles after a twisted `1`-handle on one cycle** `A₁ ++ S ++ Q ++ T`, with `A₂`
the reversal of `Q`: one cycle `S, bottom, T⁻¹, top⁻¹`. -/
def bdryOfArcsC (B : P.Bdry) {S Q T : List P.OEdge} {rest : List (List P.OEdge)}
    (hcyc : B.cyc = (A₁ ++ S ++ Q ++ T) :: rest) (hA₂ : A₂ = P.revL Q) (hA₁ : A₁ ≠ [])
    (hS : S ≠ []) (hQ : Q ≠ []) (hT : T ≠ []) (hinj : Injective (ofArcs A₁ A₂ hfree hnd).incl) :
    (ofArcs A₁ A₂ hfree hnd).toComplex.Bdry :=
  let G := ofArcs A₁ A₂ hfree hnd
  have hA₂ne : A₂ ≠ [] := by rw [hA₂]; exact P.revL_ne_nil hQ
  have hL₀ := B.link (A₁ ++ S ++ Q ++ T) (by rw [hcyc]; exact List.mem_cons_self)
  have hrest : ∀ L ∈ rest, L ∈ B.cyc := fun L hL => by
    rw [hcyc]; exact List.mem_cons_of_mem _ hL
  have hS' : (S.IsChain P.Link) := hL₀.1.infix ⟨A₁, Q ++ T, by simp⟩
  have hT' : (T.IsChain P.Link) := hL₀.1.infix ⟨A₁ ++ S ++ Q, [], by simp⟩
  have j₁ : P.Link (A₁.getLast hA₁) (S.head hS) :=
    isChain_junction (hL₀.1.infix ⟨[], Q ++ T, by simp⟩) hA₁ hS
  have j₂ : P.Link (S.getLast hS) (Q.head hQ) :=
    isChain_junction (hL₀.1.infix ⟨A₁, T, by simp⟩) hS hQ
  have j₃ : P.Link (Q.getLast hQ) (T.head hT) :=
    isChain_junction (hL₀.1.infix ⟨A₁ ++ S, [], by simp⟩) hQ hT
  have j₄ : P.Link (T.getLast hT) (A₁.head hA₁) :=
    hL₀.2 (T.getLast hT) (by rw [List.getLast?_append, List.getLast?_eq_some_getLast hT]; rfl)
      (A₁.head hA₁) (by
        rw [List.append_assoc, List.append_assoc, List.head?_append,
          List.head?_eq_some_head hA₁]; rfl)
  have hlast : P.endPt (A₂.getLast hA₂ne) = P.startPt (Q.head hQ) := by
    subst hA₂; rw [getLast_revL _ hQ, endPt_revO]
  have hhead : P.startPt (A₂.head hA₂ne) = P.endPt (Q.getLast hQ) := by
    subst hA₂; rw [head_revL _ hQ, startPt_revO]
  -- the ends of `T` are the starts of the next edges
  have hTe : T.map P.endPt = (T.drop 1 ++ A₁.take 1).map P.startPt := by
    obtain ⟨t, T', rfl⟩ := List.exists_cons_of_ne_nil hT
    obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil hA₁
    have hc := (show CycChain P.Link ((t :: T') ++ (a :: A' ++ S ++ Q)) from
      CycChain.append_comm (by simpa using hL₀)).1
    have : ((t :: T') ++ [a]).IsChain P.Link := hc.infix ⟨[], A' ++ S ++ Q, by simp⟩
    rw [map_endPt_of_isChain this]
    rfl
  G.bdryOfParts B
    ((S.map G.liftO ++ [G.newO (A₁.length + A₂.length + 1) false] ++
      (P.revL T).map G.liftO ++ [G.newO A₁.length true]) :: rest.map (List.map G.liftO))
    (by
      intro L hL
      rcases List.mem_cons.1 hL with rfl | hL
      · simp
      · obtain ⟨L', hL', rfl⟩ := List.mem_map.1 hL
        simpa using B.ne_nil L' (hrest L' hL'))
    (by
      intro L hL
      rcases List.mem_cons.1 hL with rfl | hL
      · refine cycChain_four (by simpa using hS) (by simpa using P.revL_ne_nil hT)
          (isChain_map_liftO G hS') (isChain_map_liftO G (isChain_revL hT')) ?_ ?_ ?_ ?_
        · simp only [Link, List.getLast_map, G.endPt_liftO]
          rw [ofArcs_startPt_bot _ _ _ _ hA₂ne, hlast, j₂]
        · simp only [Link, List.head_map, G.startPt_liftO]
          rw [ofArcs_endPt_bot _ _ _ _ hA₁, head_revL _ hT, startPt_revO, j₄]
        · simp only [Link, List.getLast_map, G.endPt_liftO, startPt_newO_true]
          rw [ofArcs_endPt_top _ _ _ _ hA₂ne, getLast_revL _ hT, endPt_revO, hhead, j₃]
        · simp only [Link, List.head_map, G.startPt_liftO, endPt_newO_true]
          rw [ofArcs_startPt_top _ _ _ _ hA₁, j₁]
      · obtain ⟨L', hL', rfl⟩ := List.mem_map.1 hL
        exact G.cycChain_map_liftO (B.link L' (hrest L' hL')))
    (S ++ P.revL T ++ rest.flatten) (A₁ ++ A₂)
    [G.newO (A₁.length + A₂.length + 1) false, G.newO A₁.length true]
    ((Q.take 1 ++ T.take 1).map P.startPt)
    (by
      rw [List.flatten_cons, ← List.map_flatten]
      rw [List.perm_iff_count]
      intro x
      simp only [List.count_append, List.map_append, List.count_cons, List.count_nil,
        List.map_flatten]
      omega)
    (by
      rw [hcyc, ← List.map_append]
      refine List.Perm.subperm ?_
      rw [List.perm_iff_count]
      intro x
      simp only [List.flatten_cons, List.map_append, List.count_append, map_fst_revL, hA₂,
        List.count_reverse]
      omega)
    (fun f hf => ofArcs_exists_of_src A₁ A₂ hfree hnd hf)
    (by
      rw [hcyc, List.subperm_iff_count]
      intro x
      have h1 := count_take_drop (A₁.map P.startPt) x
      have h2 := count_take_drop (Q.map P.startPt) x
      have h3 := count_take_drop (T.map P.startPt) x
      simp only [List.flatten_cons, List.map_append, List.count_append, map_startPt_revL, hTe,
        List.count_reverse, List.map_take, List.map_drop] at h1 h2 h3 ⊢
      omega)
    (by
      intro x hx
      simp only [List.mem_append, List.mem_flatten] at hx
      rcases hx with (hx | hx) | ⟨L, hL, hx⟩
      · exact ⟨_, by rw [hcyc]; exact List.mem_cons_self, x, by simp [hx], rfl⟩
      · simp only [revL, List.mem_map, List.mem_reverse] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨_, by rw [hcyc]; exact List.mem_cons_self, y, by simp [hy], rfl⟩
      · exact ⟨L, hrest L hL, x, hx, rfl⟩)
    (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨_, by change _ < A₁.length + A₂.length + 2; omega,
          ofArcs_att_bot A₁ A₂ hfree hnd, rfl⟩
      · exact ⟨_, by change _ < A₁.length + A₂.length + 2; omega,
          ofArcs_att_top A₁ A₂ hfree hnd, rfl⟩)
    (by simp [newO]; omega)
    (by
      simp only [G, List.map_cons, List.map_nil, List.map_append, take_one_map _ hQ,
        take_one_map _ hT, List.cons_append, List.nil_append, startPt_newO_true,
        ofArcs_startPt_bot _ _ _ _ hA₂ne, ofArcs_endPt_top _ _ _ _ hA₂ne, hlast, hhead,
        show P.endPt (Q.getLast hQ) = P.startPt (T.head hT) from j₃])
    (by
      intro x hx hsrc
      have hx' : x ∉ A₁ ++ A₂ := fun h => ofArcs_src_ne_none A₁ A₂ hfree hnd h hsrc
      have hxQ : x ∉ Q := fun h => by
        apply ofArcs_src_ne_none A₁ A₂ hfree hnd (x := P.revO x) _ hsrc
        rw [hA₂]
        exact List.mem_append_right _ (List.mem_map.2 ⟨x, List.mem_reverse.2 h, rfl⟩)
      rw [hcyc] at hx
      simp only [List.flatten_cons, List.mem_append] at hx hx'
      push Not at hx'
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact absurd hx hx'.1
      · exact ⟨x, by simp [hx], rfl⟩
      · exact absurd hx hxQ
      · exact ⟨P.revO x, List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.2 ⟨x, List.mem_reverse.2 hx, rfl⟩)), rfl⟩
      · exact ⟨x, by simp [hx], rfl⟩)
    (by
      intro l hl hatt
      rcases ofArcs_att_none A₁ A₂ hfree hnd hl hatt with rfl | rfl
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      · exact ⟨_, List.mem_cons_self, rfl⟩)
    hinj

end GlueData

end PolyComplex

end TopComb.Surface
