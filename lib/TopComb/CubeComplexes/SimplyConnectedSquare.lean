module

public import TopComb.CubeComplexes.Quadrangle
public import TopComb.CubeComplexes.SquareComplex

/-!
# Simply connected nonpositively curved square complexes have median graphs

* `SquareComplex.IsPath x w y`: the word `w` is an edge path from `x` to `y`.
* `SquareComplex.IsSimplyConnected`: any two vertices are joined by an edge path, and any two edge
  paths with the same ends are homotopic.
* `SquareComplex.skeleton`: the `1`-skeleton, as a simple graph.
* `SquareComplex.isMedianGraph_skeleton`: **the `1`-skeleton of a simply connected nonpositively
  curved square complex is a median graph.** This is the main part of Chepoi's theorem.
* `SquareComplex.IsReduced.length_eq_dist`: reduced edge paths are shortest paths.

## References

* V. Chepoi, *Graphs of some CAT(0) complexes*, Adv. in Appl. Math. 24 (2000).
-/

@[expose] public section

namespace TopComb.CubeComplexes.SquareComplex

variable {V E : Type*} {S : SquareComplex V E} {x y z : V}

variable (S) in
/-- The word `w` is an edge path from `x` to `y`. The head of the list is the last edge. -/
inductive IsPath (x : V) : List E → V → Prop
  | nil : IsPath x [] x
  | cons {w : List E} {e : E} (h : IsPath x w (S.src e)) : IsPath x (e :: w) (S.tgt e)

theorem isPath_nil_iff : S.IsPath x [] y ↔ x = y :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .nil⟩

theorem isPath_cons_iff {e : E} {w : List E} :
    S.IsPath x (e :: w) y ↔ S.IsPath x w (S.src e) ∧ S.tgt e = y :=
  ⟨fun h => by cases h; exact ⟨‹_›, rfl⟩, fun h => h.2 ▸ .cons h.1⟩

theorem isPath_append_iff {w w' : List E} :
    S.IsPath x (w ++ w') y ↔ ∃ z, S.IsPath x w' z ∧ S.IsPath z w y := by
  induction w generalizing y with
  | nil => simp [isPath_nil_iff]
  | cons e w ih =>
    simp only [List.cons_append, isPath_cons_iff, ih]
    exact ⟨fun ⟨⟨z, h₁, h₂⟩, h₃⟩ => ⟨z, h₁, h₂, h₃⟩, fun ⟨z, h₁, h₂, h₃⟩ => ⟨⟨z, h₁, h₂⟩, h₃⟩⟩

theorem IsPath.of_flipStep {w w' : List E} (h : S.IsPath x w y) (hw : S.FlipStep w w') :
    S.IsPath x w' y := by
  induction hw generalizing y with
  | here hf w =>
    simp only [isPath_cons_iff] at *
    obtain ⟨⟨h₁, h₂⟩, rfl⟩ := h
    rw [S.src_eq_src_of_flip hf] at h₁
    exact ⟨⟨h₁, S.tgt_eq_src_of_flip (S.flip_symm hf)⟩, (tgt_eq_tgt_of_flip hf).symm⟩
  | cons e _ ih =>
    rw [isPath_cons_iff] at *
    exact ⟨ih h.1, h.2⟩

theorem IsPath.of_flipEquiv {w w' : List E} (h : S.IsPath x w y) (hw : S.FlipEquiv w w') :
    S.IsPath x w' y := by
  induction hw with
  | refl => exact h
  | tail _ hw ih => exact ih.of_flipStep hw

theorem IsPath.addEdge {w : List E} {f : E} (h : S.IsPath x w (S.src f)) :
    S.IsPath x (S.addEdge w f) (S.tgt f) := by
  by_cases hex : ∃ u, S.FlipEquiv w (S.rev f :: u)
  · rw [SquareComplex.addEdge, dite_eq_left hex]
    have := (isPath_cons_iff.1 (h.of_flipEquiv hex.choose_spec)).1
    rwa [S.src_rev] at this
  · rw [addEdge_of_not (not_exists.1 hex)]
    exact .cons h

theorem IsPath.normalForm {w : List E} (h : S.IsPath x w y) : S.IsPath x (S.normalForm w) y := by
  induction h with
  | nil => exact .nil
  | cons _ ih => exact ih.addEdge

variable (S) in
/-- A square complex is simply connected if any two vertices are joined by an edge path and any two
edge paths with the same ends are homotopic. -/
structure IsSimplyConnected : Prop where
  /-- There is a vertex. -/
  nonempty : Nonempty V
  /-- Any two vertices are joined by an edge path. -/
  exists_isPath : ∀ x y, ∃ w, S.IsPath x w y
  /-- Edge paths with the same ends are homotopic. -/
  pathHomotopic : ∀ {x y w w'}, S.IsPath x w y → S.IsPath x w' y → S.PathHomotopic w w'

variable (S) in
/-- The `1`-skeleton of a square complex: two different vertices are adjacent if there is an edge
from one to the other. -/
def skeleton : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e, S.src e = x ∧ S.tgt e = y
  symm := ⟨fun x y ⟨h, e, h₁, h₂⟩ => ⟨h.symm, S.rev e, by rw [S.src_rev, h₂], by rw [tgt_rev, h₁]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem skeleton_adj : S.skeleton.Adj x y ↔ x ≠ y ∧ ∃ e, S.src e = x ∧ S.tgt e = y := Iff.rfl

section Main

variable (hS : S.IsNonpositivelyCurved) (hc : S.IsSimplyConnected)

include hS hc

theorem flipEquiv_of_isPath {w w' : List E} (hw : S.IsReduced w) (hw' : S.IsReduced w')
    (h : S.IsPath x w y) (h' : S.IsPath x w' y) : S.FlipEquiv w w' :=
  hw.flipEquiv_of_pathHomotopic hS hw' (hc.pathHomotopic h h')

omit hS hc in
theorem isReduced_singleton (e : E) : S.IsReduced [e] := by
  intro w hw hb
  have := hw.length_eq
  cases hb with
  | here f w => simp at this
  | cons f hb =>
    rename_i w
    have hnil : w = [] := by simpa using this.symm
    subst hnil
    cases hb

/-- A simply connected nonpositively curved square complex has no loops. -/
theorem src_ne_tgt (e : E) : S.src e ≠ S.tgt e := fun h => by
  have h₁ : S.IsPath (S.src e) [e] (S.src e) := isPath_cons_iff.2 ⟨.nil, h.symm⟩
  have := (flipEquiv_of_isPath hS hc (isReduced_singleton e) isReduced_nil h₁ .nil).length_eq
  simp at this

/-- A simply connected nonpositively curved square complex has no double edges. -/
theorem eq_of_src_eq_of_tgt_eq {e e' : E} (h : S.src e = S.src e') (h' : S.tgt e = S.tgt e') :
    e = e' := by
  have h₁ : S.IsPath (S.src e) [e] (S.tgt e) := .cons .nil
  have h₂ : S.IsPath (S.src e) [e'] (S.tgt e) := isPath_cons_iff.2 ⟨isPath_nil_iff.2 h, h'.symm⟩
  rcases cons_flipEquiv_cons hS (flipEquiv_of_isPath hS hc (isReduced_singleton e)
    (isReduced_singleton e') h₁ h₂) with h | ⟨a, a', u, -, h, -⟩
  · exact h.1
  · simpa using h.length_eq

theorem skeleton_adj_edge (e : E) : S.skeleton.Adj (S.src e) (S.tgt e) :=
  ⟨src_ne_tgt hS hc e, e, rfl, rfl⟩

omit hS in
theorem connected_skeleton : S.skeleton.Connected := by
  have := hc.nonempty
  refine ⟨fun x y => ?_⟩
  obtain ⟨w, hw⟩ := hc.exists_isPath x y
  induction hw with
  | nil => exact .refl _
  | @cons w e _ ih =>
    by_cases he : S.src e = S.tgt e
    · rwa [← he]
    · exact ih.trans (SimpleGraph.Adj.reachable ⟨he, e, rfl, rfl⟩)

omit hS in
theorem dist_le_length {w : List E} (h : S.IsPath x w y) : S.skeleton.dist x y ≤ w.length := by
  induction h with
  | nil => simp
  | @cons w e _ ih =>
    rw [List.length_cons]
    by_cases he : S.src e = S.tgt e
    · rw [← he]; omega
    · have h₁ := (connected_skeleton hc).dist_triangle (u := x) (v := S.src e) (w := S.tgt e)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 (show S.skeleton.Adj (S.src e) (S.tgt e) from
        ⟨he, e, rfl, rfl⟩)] at h₁
      omega

omit hS hc in
theorem exists_isPath_of_walk (p : S.skeleton.Walk x y) :
    ∃ w, S.IsPath x w y ∧ w.length = p.length := by
  induction p using SimpleGraph.Walk.concatRec with
  | Hnil => exact ⟨[], .nil, rfl⟩
  | Hconcat p h ih =>
    obtain ⟨w, hw, hl⟩ := ih
    obtain ⟨-, e, rfl, rfl⟩ := id h
    exact ⟨e :: w, .cons hw, by rw [List.length_cons, hl, SimpleGraph.Walk.length_concat p h]⟩

/-- **Reduced edge paths are shortest paths** in a simply connected nonpositively curved square
complex. -/
theorem IsReduced.length_eq_dist {w : List E} (hw : S.IsReduced w) (h : S.IsPath x w y) :
    w.length = S.skeleton.dist x y := by
  refine le_antisymm ?_ (dist_le_length hc h)
  obtain ⟨p, hp⟩ := (connected_skeleton hc).exists_walk_length_eq_dist x y
  obtain ⟨w', hw', hl⟩ := exists_isPath_of_walk p
  rw [← hp, ← hl]
  exact hw.length_le hS (hc.pathHomotopic h hw')

theorem exists_isReduced_isPath (x y : V) : ∃ w, S.IsReduced w ∧ S.IsPath x w y := by
  obtain ⟨w, hw⟩ := hc.exists_isPath x y
  exact ⟨_, isReduced_normalForm hS w, hw.normalForm⟩

/-- An edge is the last edge of a reduced path, or its reverse is. -/
theorem dist_tgt (x : V) (e : E) : S.skeleton.dist x (S.tgt e) = S.skeleton.dist x (S.src e) + 1 ∨
    S.skeleton.dist x (S.src e) = S.skeleton.dist x (S.tgt e) + 1 := by
  obtain ⟨w, hw, h⟩ := exists_isReduced_isPath hS hc x (S.src e)
  by_cases hex : ∃ u, S.FlipEquiv w (S.rev e :: u)
  · obtain ⟨u, hu⟩ := hex
    have h₁ := isPath_cons_iff.1 (h.of_flipEquiv hu)
    rw [S.src_rev] at h₁
    right
    rw [← hw.length_eq_dist hS hc h, ← (hw.congr hu).of_cons.length_eq_dist hS hc h₁.1,
      hu.length_eq, List.length_cons]
  · left
    rw [← hw.length_eq_dist hS hc h,
      ← (hw.cons hS (not_exists.1 hex)).length_eq_dist hS hc (.cons h), List.length_cons]

/-- If `e` leads away from `x`, a reduced path to its start can be extended by `e`. -/
theorem IsReduced.cons_of_dist {w : List E} (hw : S.IsReduced w) {e : E}
    (h : S.IsPath x w (S.src e))
    (he : S.skeleton.dist x (S.src e) + 1 = S.skeleton.dist x (S.tgt e)) :
    S.IsReduced (e :: w) := by
  refine hw.cons hS fun u hu => ?_
  have h₁ := isPath_cons_iff.1 (h.of_flipEquiv hu)
  rw [S.src_rev] at h₁
  have h₂ := dist_le_length hc h₁.1
  have h₃ := hw.length_eq_dist hS hc h
  have h₄ := hu.length_eq
  rw [List.length_cons] at h₄
  omega

/-- Two different edges that lead away from `x` to the same vertex lie in a square with a corner
that is still closer to `x`. -/
theorem exists_flip_of_dist {f f' : E} (hff : f ≠ f') (ht : S.tgt f = S.tgt f')
    (hf : S.skeleton.dist x (S.src f) + 1 = S.skeleton.dist x (S.tgt f))
    (hf' : S.skeleton.dist x (S.src f') + 1 = S.skeleton.dist x (S.tgt f)) :
    ∃ e e', S.flip e f e' f' ∧ S.skeleton.dist x (S.src e) + 1 = S.skeleton.dist x (S.src f) := by
  obtain ⟨w, hw, h⟩ := exists_isReduced_isPath hS hc x (S.src f)
  obtain ⟨w', hw', h'⟩ := exists_isReduced_isPath hS hc x (S.src f')
  have h₁ := hw.cons_of_dist hS hc h hf
  have h₂ := hw'.cons_of_dist hS hc h' (by rw [← ht]; exact hf')
  rcases cons_flipEquiv_cons hS (flipEquiv_of_isPath hS hc h₁ h₂ (.cons h)
    (isPath_cons_iff.2 ⟨h', ht.symm⟩)) with h₃ | ⟨e, e', u, h₃, h₄, -⟩
  · exact absurd h₃.1 hff
  · refine ⟨e, e', h₃, ?_⟩
    have h₅ := h.of_flipEquiv h₄
    rw [← hw.length_eq_dist hS hc h, h₄.length_eq, List.length_cons,
      ← (hw.congr h₄).of_cons.length_eq_dist hS hc (isPath_cons_iff.1 h₅).1]

theorem src_eq_of_common_ends (x : V) (n : ℕ) : ∀ e₁ e₂ f₁ f₂ : E, S.src e₁ = S.src e₂ →
    S.src f₁ = S.src f₂ → S.tgt e₁ = S.tgt f₁ → S.tgt e₂ = S.tgt f₂ → S.tgt e₁ ≠ S.tgt e₂ →
    S.skeleton.dist x (S.src e₁) = n →
    S.skeleton.dist x (S.src e₁) + 1 = S.skeleton.dist x (S.tgt e₁) →
    S.skeleton.dist x (S.src e₁) + 1 = S.skeleton.dist x (S.tgt e₂) →
    S.skeleton.dist x (S.src f₁) + 1 = S.skeleton.dist x (S.tgt e₁) → S.src e₁ = S.src f₁ := by
  induction n with
  | zero =>
    intro e₁ e₂ f₁ f₂ _ _ _ _ _ hn h₁ _ h₃
    have hG := connected_skeleton hc
    exact (hG.dist_eq_zero_iff.1 hn).symm.trans
      (hG.dist_eq_zero_iff.1 (show S.skeleton.dist x (S.src f₁) = 0 by omega))
  | succ n ih =>
    intro e₁ e₂ f₁ f₂ hs hs' ht ht' hne hn h₁ h₂ h₃
    by_contra hv
    obtain ⟨a, b, hab, ha⟩ := exists_flip_of_dist hS hc (x := x) (f := e₁) (f' := f₁)
      (by rintro rfl; exact hv rfl) ht h₁ h₃
    obtain ⟨a', b', hab', ha'⟩ := exists_flip_of_dist hS hc (x := x) (f := e₂) (f' := f₂)
      (by rintro rfl; exact hv (hs.trans hs'.symm)) ht' (by rw [← hs]; exact h₂)
      (by rw [← hs']; omega)
    -- the first vertices of the two squares agree by induction
    have e₁' := S.tgt_eq_src_of_flip hab
    have e₂' := S.tgt_eq_src_of_flip hab'
    have e₃' := S.tgt_eq_src_of_flip (S.flip_symm hab)
    have e₄' := S.tgt_eq_src_of_flip (S.flip_symm hab')
    have hsrc := S.src_eq_src_of_flip hab
    have hsrc' := S.src_eq_src_of_flip hab'
    rw [← hs] at ha' e₂'
    rw [← hs'] at e₄'
    have hm : S.src a = S.src a' := by
      have hra := S.src_rev a
      refine ih a b a' b' hsrc hsrc' (e₁'.trans e₂'.symm) (e₃'.trans e₄'.symm)
        (by rw [e₁', e₃']; exact hv) (by omega) (by rw [e₁', ha]) (by rw [e₃']; omega)
        (by rw [e₁', ha'])
    have haa : a = a' := eq_of_src_eq_of_tgt_eq hS hc hm (e₁'.trans e₂'.symm)
    have hbb : b = b' := eq_of_src_eq_of_tgt_eq hS hc (hsrc.symm.trans (hm.trans hsrc'))
      (e₃'.trans e₄'.symm)
    subst haa hbb
    -- a square is determined by its corner at the first vertex
    obtain ⟨h₄, -⟩ := hS.unique_of_flip' (flip_reverse hab) (flip_reverse hab')
    exact hne (by rw [← S.src_rev, h₄, S.src_rev])

/-- **Chepoi's theorem** for square complexes: the `1`-skeleton of a simply connected nonpositively
curved square complex is a median graph. -/
theorem isMedianGraph_skeleton : IsMedianGraph S.skeleton := by
  refine isMedianGraph_of_quadrangle (connected_skeleton hc) ?_ ?_ ?_
  · rintro x _ _ ⟨-, e, rfl, rfl⟩
    have := dist_tgt hS hc x e
    omega
  · rintro x z v w hv hw hvw h₁ h₂
    obtain ⟨-, e, rfl, rfl⟩ := hv.symm
    obtain ⟨-, e', rfl, he'⟩ := hw.symm
    obtain ⟨a, b, hab, ha⟩ := exists_flip_of_dist hS hc (x := x) (f := e) (f' := e')
      (by rintro rfl; exact hvw rfl) he'.symm h₁ h₂
    refine ⟨S.src a, ?_, ?_, ha⟩
    · rw [← S.tgt_eq_src_of_flip hab]; exact skeleton_adj_edge hS hc a
    · rw [S.src_eq_src_of_flip hab, ← S.tgt_eq_src_of_flip (S.flip_symm hab)]
      exact skeleton_adj_edge hS hc b
  · rintro x y z v w hyz ⟨-, e₁, rfl, rfl⟩ ⟨-, e₂, h₁, rfl⟩ ⟨-, f₁, rfl, h₂⟩ ⟨-, f₂, h₃, h₄⟩
      h₅ h₆ h₇
    exact src_eq_of_common_ends hS hc x _ e₁ e₂ f₁ f₂ h₁.symm h₃.symm h₂.symm h₄.symm hyz rfl
      h₅ h₆ h₇

end Main

end TopComb.CubeComplexes.SquareComplex
