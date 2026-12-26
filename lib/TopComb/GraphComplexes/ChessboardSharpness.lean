module

public import TopComb.GraphComplexes.MatchingTorsion
public import TopComb.Combinatorics.Chessboard.Connectivity
public import Mathlib.Data.Finset.Sum

/-!
# The bottom homology of chessboard complexes does not vanish

The chessboard complex `M_{m,n}` is the complex of the placements of rooks that do not attack each
other on an `m × n` board, i.e. the matching complex of the complete bipartite graph `K_{m,n}`.
For `μ = min {m, n, ⌊(m + n + 1) / 3⌋}` it is `(μ - 2)`-connected (A. Björner, L. Lovász,
S. T. Vrećica, R. T. Živaljević; `TopComb.Chessboard.isConnBelow_poly_rookPre`). In this file, for
`m, n ≥ 1` and `m + n ≥ 3`:

* `TopComb.GraphComplexes.not_acyc_rookPre`: the reduced homology `H̃_{μ-1}(M_{m,n}; R)` does not
  vanish, for each coefficient ring `R` with a homomorphism to `ℤ/3`, for instance `ℤ`;
* `TopComb.GraphComplexes.isConnBelow_poly_rookPre_iff`: `M_{m,n}` is `(k - 1)`-connected if and
  only if `k ≤ μ - 1`. The bound is sharp for all `m`, `n`.

The nonvanishing is a theorem of J. Shareshian and M. L. Wachs. Let `m ≤ n`. If `n < 2 m`, the
cycles `(ab - ac) * (de - df) * ⋯` of the matching complex on `m + n` vertices
(`TopComb.GraphComplexes.tripleCycle`), where each triple consists of a row and two columns
or of a column and two rows, are cycles of the chessboard complex. They are not boundaries in the
larger complex. If `n ≥ 2 m`, the complex has dimension `m - 1` and contains the join of `m` pairs
of points.

## References

* A. Björner, L. Lovász, S. T. Vrećica and R. T. Živaljević, *Chessboard complexes and matching
  complexes*, J. London Math. Soc. (2) 49 (1994), 25–39.
* J. Shareshian and M. L. Wachs, *Torsion in the matching complex and chessboard complex*,
  Adv. Math. 212 (2007), 525–570, arXiv:math/0409054.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopologicalSpace

namespace TopComb.GraphComplexes

open SetChain Chessboard

variable {α β : Type}

/-- A list of rows and columns in which each of the consecutive triples consists of one row and two
columns or of one column and two rows, with the single element in front. -/
def IsMixed : List (α ⊕ β) → Prop
  | a :: b :: c :: l => a.isLeft ≠ b.isLeft ∧ a.isLeft ≠ c.isLeft ∧ IsMixed l
  | _ => True

/-- The rows and columns of a board with `a + 2 b` rows and `2 a + b` columns form such a list. -/
theorem exists_isMixed (a b : ℕ) (r : List α) (c : List β) (hr : r.length = a + 2 * b)
    (hc : c.length = 2 * a + b) :
    ∃ l : List (α ⊕ β), l.Perm (r.map Sum.inl ++ c.map Sum.inr) ∧ IsMixed l := by
  induction a generalizing r c with
  | zero =>
    induction b generalizing r c with
    | zero =>
      obtain rfl := List.length_eq_zero_iff.1 (hr.trans (by omega))
      obtain rfl := List.length_eq_zero_iff.1 (hc.trans (by omega))
      exact ⟨[], .refl _, by simp [IsMixed]⟩
    | succ b ih =>
      match r, c, hr, hc with
      | x :: x' :: r, y :: c, hr, hc =>
        simp only [List.length_cons] at hr hc
        obtain ⟨l, hl, hm⟩ := ih r c (by omega) (by omega)
        refine ⟨.inr y :: .inl x :: .inl x' :: l, ?_, by simp [IsMixed, hm]⟩
        refine (((hl.cons _).cons _).cons _).trans ?_
        exact (List.perm_middle (l₁ := .inl x :: .inl x' :: r.map Sum.inl)).symm
      | [], _, hr, _ => simp only [List.length_nil] at hr; omega
      | [_], _, hr, _ => simp only [List.length_cons, List.length_nil] at hr; omega
      | _, [], _, hc => simp only [List.length_nil] at hc; omega
  | succ a ih =>
    match r, c, hr, hc with
    | x :: r, y :: y' :: c, hr, hc =>
      simp only [List.length_cons] at hr hc
      obtain ⟨l, hl, hm⟩ := ih r c (by omega) (by omega)
      refine ⟨.inl x :: .inr y :: .inr y' :: l, ?_, by simp [IsMixed, hm]⟩
      refine List.Perm.cons _ (((hl.cons _).cons _).trans ?_)
      exact ((List.perm_middle (l₁ := r.map Sum.inl)).symm.cons _).trans
        (List.perm_middle (l₁ := r.map Sum.inl)).symm
    | [], _, hr, _ => simp only [List.length_nil] at hr; omega
    | _, [], _, hc => simp only [List.length_nil] at hc; omega
    | _, [_], _, hc => simp only [List.length_cons, List.length_nil] at hc; omega

variable {E : Type*} [LinearOrder E] [DecidableEq α] [DecidableEq β] {ρ : E ≃ Finset (α ⊕ β)}
  {R : Type*} [CommRing R]

variable (ρ) in
/-- The edge of a row and a column. -/
def IsCross (x : E) : Prop := ∃ a b, ρ x = {Sum.inl a, Sum.inr b}

omit [LinearOrder E] in
theorem isCross_pairEdge {a b : α ⊕ β} (h : a.isLeft ≠ b.isLeft) :
    IsCross ρ (pairEdge ρ a b) := by
  rcases a with a | a <;> rcases b with b | b
  · simp at h
  · exact ⟨a, b, apply_pairEdge _ _⟩
  · exact ⟨b, a, by rw [apply_pairEdge, pair_comm]⟩
  · simp at h

variable (ρ) in
/-- The matchings of the complete bipartite graph, as faces of the matching complex on the rows and
the columns. -/
def crossFaces (W : Finset (α ⊕ β)) : Set (Finset E) :=
  {s | s ∈ matchingFaces ρ W ∧ ∀ x ∈ s, IsCross ρ x}

/-- The chains that contain only edges between rows and columns. -/
def CrossChain (ρ : E ≃ Finset (α ⊕ β)) (c : Finset E →₀ R) : Prop :=
  ∀ s, c s ≠ 0 → ∀ x ∈ s, IsCross ρ x

omit [LinearOrder E] in
theorem supp_crossFaces {W : Finset (α ⊕ β)} {n : ℕ} {c : Finset E →₀ R}
    (h : SetChain.supp R (matchingFaces ρ W) n c) (hc : CrossChain ρ c) :
    SetChain.supp R (crossFaces ρ W) n c :=
  (supp_iff R).2 fun s hs => ⟨⟨((supp_iff R).1 h s hs).1, hc s hs⟩, ((supp_iff R).1 h s hs).2⟩

theorem crossChain_cone {c : Finset E →₀ R} (hc : CrossChain ρ c) {a b : α ⊕ β}
    (h : a.isLeft ≠ b.isLeft) : CrossChain ρ (cone R (pairEdge ρ a b) c) := by
  intro s hs x hx
  obtain ⟨t, ht, -, rfl⟩ := exists_of_cone_apply_ne_zero R hs
  rcases mem_insert.1 hx with rfl | hx
  · exact isCross_pairEdge h
  · exact hc t ht x hx

omit [LinearOrder E] in
theorem crossChain_add {c d : Finset E →₀ R} (hc : CrossChain ρ c) (hd : CrossChain ρ d) :
    CrossChain ρ (c + d) := by
  intro s hs
  by_cases h : c s = 0
  · exact hd s fun h' => hs (by rw [Finsupp.add_apply, h, h', add_zero])
  · exact hc s h

omit [LinearOrder E] in
theorem crossChain_neg {c : Finset E →₀ R} (hc : CrossChain ρ c) : CrossChain ρ (-c) :=
  fun s hs => hc s fun h => hs (by rw [Finsupp.neg_apply, h, neg_zero])

omit [LinearOrder E] in
theorem crossChain_single_empty : CrossChain ρ (single ∅ (1 : R)) := by
  classical
  intro s hs x hx
  rw [single_apply] at hs
  split_ifs at hs with h
  · subst h; simp at hx
  · exact absurd rfl hs

theorem crossChain_tripleCycle : ∀ l : List (α ⊕ β), IsMixed l →
    CrossChain ρ (tripleCycle ρ R l)
  | a :: b :: c :: l, h => by
    rw [IsMixed] at h
    rw [tripleCycle_cons, sub_eq_add_neg]
    have hl := crossChain_tripleCycle l h.2.2
    exact crossChain_add (crossChain_cone hl h.1) (crossChain_neg (crossChain_cone hl h.2.1))
  | [], _ => by rw [tripleCycle_nil]; exact crossChain_single_empty
  | [a], _ => by rw [tripleCycle_singleton]; exact crossChain_single_empty
  | [a, b], _ => by
    rw [tripleCycle]
    · exact crossChain_single_empty
    · simp

variable {ι : Type} (e : ι ≃ α × β)

omit [LinearOrder E] in
theorem pairEdge_square_injective : Function.Injective
    fun v => pairEdge ρ (Sum.inl (e v).1) (Sum.inr (e v).2) := by
  intro v w hvw
  have h1 : ({Sum.inl (e v).1, Sum.inr (e v).2} : Finset (α ⊕ β)) =
      {Sum.inl (e w).1, Sum.inr (e w).2} := by
    rw [← apply_pairEdge (ρ := ρ), ← apply_pairEdge (ρ := ρ)]
    exact congrArg ρ hvw
  have h2 : Sum.inl (e v).1 ∈ ({Sum.inl (e w).1, Sum.inr (e w).2} : Finset (α ⊕ β)) :=
    h1 ▸ by simp
  have h3 : Sum.inr (e v).2 ∈ ({Sum.inl (e w).1, Sum.inr (e w).2} : Finset (α ⊕ β)) :=
    h1 ▸ by simp
  exact e.injective (Prod.ext (by simpa using h2) (by simpa using h3))

omit [LinearOrder E] in
/-- The faces of the chessboard complex are the matchings with edges between rows and columns. -/
theorem mem_crossFaces_iff [DecidableEq E] {A : Finset α} {C : Finset β} (t : Finset E) :
    t ∈ crossFaces ρ (A.disjSum C) ↔ ∃ s ∈ augFaces (rookPre e A C),
      s.image (fun v => pairEdge ρ (Sum.inl (e v).1) (Sum.inr (e v).2)) = t := by
  have hmem : ∀ a b, ({Sum.inl a, Sum.inr b} : Finset (α ⊕ β)) ⊆ A.disjSum C ↔ a ∈ A ∧ b ∈ C := by
    intro a b; simp [insert_subset_iff]
  classical
  constructor
  · rintro ⟨ht, hcr⟩
    -- the square of an edge
    have hsq : ∀ x ∈ t, ∃ v, pairEdge ρ (Sum.inl (e v).1) (Sum.inr (e v).2) = x := by
      intro x hx
      obtain ⟨a, b, hab⟩ := hcr x hx
      exact ⟨e.symm (a, b), by rw [pairEdge, e.apply_symm_apply, ← hab, ρ.symm_apply_apply]⟩
    set f : ι → E := fun v => pairEdge ρ (Sum.inl (e v).1) (Sum.inr (e v).2) with hf
    have hinj : Function.Injective f := pairEdge_square_injective e
    refine ⟨t.preimage f hinj.injOn, ?_, ?_⟩
    · rcases (t.preimage f hinj.injOn).eq_empty_or_nonempty with h0 | hne
      · exact .inl h0
      refine .inr ⟨hne, fun v hv => ?_, fun v hv w hw h => ?_, fun v hv w hw h => ?_⟩
      · have := (ht.1 _ (mem_preimage.1 hv)).1
        rwa [hf, apply_pairEdge, hmem] at this
      all_goals
        by_contra hne
        have h1 := ht.2 _ (mem_preimage.1 (mem_coe.1 hv)) _ (mem_preimage.1 (mem_coe.1 hw))
          fun h' => hne (hinj h')
        rw [hf, apply_pairEdge, apply_pairEdge] at h1
        dsimp only at h
        simp [h] at h1
    · exact (image_preimage f t _).trans (filter_true_of_mem fun x hx => hsq x hx)
  · rintro ⟨s, rfl | ⟨-, h1, h2, h3⟩, rfl⟩
    · exact ⟨by rw [image_empty]; exact empty_mem_matchingFaces _, by simp⟩
    · refine ⟨⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, fun x hx => ?_⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
        rw [apply_pairEdge, hmem]
        exact ⟨h1 v hv, card_pair (by simp)⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
        have hvw : v ≠ w := fun h => hxy (h ▸ rfl)
        rw [apply_pairEdge, apply_pairEdge]
        have h4 : (e v).1 ≠ (e w).1 := fun h => hvw (h2 (mem_coe.2 hv) (mem_coe.2 hw) h)
        have h5 : (e v).2 ≠ (e w).2 := fun h => hvw (h3 (mem_coe.2 hv) (mem_coe.2 hw) h)
        simp [h4.symm, h5.symm]
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨_, _, apply_pairEdge _ _⟩

omit [LinearOrder E] in
/-- A face of the chessboard complex has at most as many edges as there are rows. -/
theorem card_le_of_mem_crossFaces {A : Finset α} {C : Finset β} {t : Finset E}
    (ht : t ∈ crossFaces ρ (A.disjSum C)) : #t ≤ #A := by
  classical
  obtain ⟨s, hs, rfl⟩ := (mem_crossFaces_iff (Equiv.refl (α × β)) t).1 ht
  refine card_image_le.trans ?_
  rcases hs with rfl | ⟨-, h1, h2, -⟩
  · simp
  · exact card_le_card_of_injOn _ (fun v hv => (h1 v hv).1) h2

/-- The homology of the chessboard complex on `A × C` with `|A| ≤ |C|` does not vanish in degree
`min {|A|, |C|, ⌊(|A| + |C| + 1) / 3⌋} - 1`. -/
theorem not_acyc_crossFaces [Fintype α] [Fintype β] (φ : R →+* ZMod 3) {A : Finset α}
    {C : Finset β} (hAC : #A ≤ #C) (hA : 1 ≤ #A) (h3 : 3 ≤ #A + #C) :
    ¬ Acyc R (crossFaces ρ (A.disjSum C)) (connBound #A #C) := by
  have hrows : A.toList.length = #A := length_toList A
  have hcols : C.toList.length = #C := length_toList C
  have hnd : (A.toList.map Sum.inl ++ C.toList.map (Sum.inr (α := α))).Nodup := by
    refine List.nodup_append.2 ⟨A.nodup_toList.map Sum.inl_injective,
      C.nodup_toList.map Sum.inr_injective, by simp⟩
  have hset : (A.toList.map Sum.inl ++ C.toList.map (Sum.inr (α := α))).toFinset =
      A.disjSum C := by
    ext x
    rcases x with x | x <;> simp
  by_cases h2 : 2 * #A ≤ #C
  · -- the join of pairs of points
    rw [show connBound #A #C = #A by unfold connBound; omega]
    obtain ⟨c, hsub, hcnd, hclen⟩ : ∃ c : List β, c ⊆ C.toList ∧ c.Nodup ∧ c.length = 2 * #A :=
      ⟨C.toList.take (2 * #A), List.take_subset _ _,
        C.nodup_toList.sublist (List.take_sublist _ _), by rw [List.length_take]; omega⟩
    obtain ⟨l, hl, hm⟩ := exists_isMixed #A 0 A.toList c (by omega) (by omega)
    have hl' : l.Nodup := hl.nodup_iff.2 (List.nodup_append.2
      ⟨A.nodup_toList.map Sum.inl_injective, hcnd.map Sum.inr_injective, by simp⟩)
    have hlen : l.length = 3 * #A := by
      rw [hl.length_eq, List.length_append, List.length_map, List.length_map]
      omega
    have hlW : ∀ x ∈ l, x ∈ A.disjSum C := by
      intro x hx
      have := hl.mem_iff.1 hx
      rcases x with x | x
      · simpa using this
      · simp only [List.mem_append, List.mem_map, Sum.inr.injEq, exists_eq_right, reduceCtorEq,
          and_false, exists_false, false_or] at this
        simpa using hsub this
    intro h
    obtain ⟨y, hy, hby⟩ := h _ (supp_crossFaces (supp_tripleCycle (r := 0) hl' hlen (by omega) hlW)
      (crossChain_tripleCycle l hm)) (bd_tripleCycle l)
    have hy0 : y = 0 := by
      ext s
      by_contra hs
      obtain ⟨h1, h2⟩ := (supp_iff R).1 hy s hs
      have := card_le_of_mem_crossFaces h1
      omega
    refine tripleCycle_ne_bd (ρ := ρ) φ hl' (.inl hlen) (y := 0) (Submodule.zero_mem _) ?_
    rw [← hby, hy0]
  · -- cycles of the matching complex on all rows and columns
    have hμ : connBound #A #C = (#A + #C + 1) / 3 := by unfold connBound; omega
    rw [hμ]
    have key : ∀ {l : List (α ⊕ β)}, l.Perm (A.toList.map Sum.inl ++ C.toList.map Sum.inr) →
        l.Nodup ∧ l.toFinset = A.disjSum C ∧ l.length = #A + #C := fun hl =>
      ⟨hl.nodup_iff.2 hnd, by rw [List.toFinset_eq_of_perm _ _ hl, hset], by
        rw [hl.length_eq]; simp⟩
    have hsub : ∀ {l : List (α ⊕ β)}, l.toFinset = A.disjSum C →
        crossFaces ρ (A.disjSum C) ⊆ matchingFaces ρ l.toFinset := fun h s hs => h ▸ hs.1
    obtain ⟨m, hm⟩ : ∃ m, #A + #C = 3 * m ∨ #A + #C = 3 * m + 1 ∨ #A + #C = 3 * m + 5 :=
      ⟨if (#A + #C) % 3 = 2 then (#A + #C - 5) / 3 else (#A + #C) / 3, by split_ifs <;> omega⟩
    by_cases h5 : #A + #C = 3 * m + 5
    · -- a hexagon with two rows and three columns
      rw [show (#A + #C + 1) / 3 = m + 2 by omega]
      match hr : A.toList, hc : C.toList, hrows, hcols with
      | a :: b :: r, x :: y :: z :: c, hrows, hcols =>
        simp only [List.length_cons] at hrows hcols
        obtain ⟨l, hl, hmix⟩ := exists_isMixed ((2 * #C - #A - 4) / 3) ((2 * #A - #C - 1) / 3) r c
          (by omega) (by omega)
        have hp : (Sum.inl a :: Sum.inl b :: Sum.inr x :: Sum.inr y :: Sum.inr z :: l).Perm
            (A.toList.map Sum.inl ++ C.toList.map Sum.inr) := by
          rw [hr, hc]
          refine List.Perm.cons _ (List.Perm.cons _ ((((hl.cons _).cons _).cons _).trans ?_))
          simpa using (List.perm_append_comm_assoc [Sum.inr x, Sum.inr y, Sum.inr z]
            (r.map Sum.inl) (c.map Sum.inr))
        obtain ⟨h1, h2, h3⟩ := key hp
        have hlen : l.length = 3 * m := by simp only [List.length_cons] at h3; omega
        refine not_acyc_of_hexagonCycle φ h1 hlen (hsub h2) (supp_crossFaces
          (supp_hexagonCycle h1 hlen fun v hv => h2 ▸ List.mem_toFinset.2 hv) ?_)
        have hc : ∀ u v w : β, CrossChain ρ (cone R (pairEdge ρ (Sum.inl a) (Sum.inr u))
            (tripleCycle ρ R (Sum.inl b :: Sum.inr v :: Sum.inr w :: l))) := fun u v w =>
          crossChain_cone (crossChain_tripleCycle _ (by simp [IsMixed, hmix])) (by simp)
        exact crossChain_add (crossChain_add (hc _ _ _) (hc _ _ _)) (hc _ _ _)
      | [], _, h, _ => simp only [List.length_nil] at h; omega
      | [_], _, h, _ => simp only [List.length_cons, List.length_nil] at h; omega
      | _, [], _, h => simp only [List.length_nil] at h; omega
      | _, [_], _, h => simp only [List.length_cons, List.length_nil] at h; omega
      | _, [_, _], _, h => simp only [List.length_cons, List.length_nil] at h; omega
    · rw [show (#A + #C + 1) / 3 = m by omega]
      have main : ∀ l : List (α ⊕ β), l.Perm (A.toList.map Sum.inl ++ C.toList.map Sum.inr) →
          CrossChain ρ (tripleCycle ρ R l) → ¬ Acyc R (crossFaces ρ (A.disjSum C)) m := by
        intro l hl hc
        obtain ⟨h1, h2, h3⟩ := key hl
        exact not_acyc_of_tripleCycle φ h1 (by omega) (hsub h2) (supp_crossFaces
          (supp_tripleCycle (r := #A + #C - 3 * m) h1 (by omega) (by omega)
            fun v hv => h2 ▸ List.mem_toFinset.2 hv) hc)
      by_cases h0 : #A + #C = 3 * m
      · obtain ⟨l, hl, hmix⟩ := exists_isMixed ((2 * #C - #A) / 3) ((2 * #A - #C) / 3) A.toList
          C.toList (by omega) (by omega)
        exact main l hl (crossChain_tripleCycle l hmix)
      · -- one row remains
        match hr : A.toList, hrows with
        | a :: r, hrows =>
          simp only [List.length_cons] at hrows
          obtain ⟨l, hl, hmix⟩ := exists_isMixed ((2 * #C - #A + 1) / 3) ((2 * #A - #C - 2) / 3) r
            C.toList (by omega) (by omega)
          have hlen : l.length = 3 * m := by rw [hl.length_eq]; simp; omega
          refine main (l ++ [Sum.inl a]) ?_ ?_
          · rw [hr]
            exact (List.perm_append_comm (l₁ := l) (l₂ := [Sum.inl a])).trans (hl.cons _)
          · rw [tripleCycle_append_singleton hlen]
            exact crossChain_tripleCycle l hmix
        | [], h => simp only [List.length_nil] at h; omega

omit [LinearOrder E] [DecidableEq α] [DecidableEq β] in
/-- **Nonvanishing of the bottom homology of chessboard complexes** (Shareshian and Wachs). For a
board with rows `A` and columns `C`, not empty and not both of size one, the reduced homology of the
chessboard complex does not vanish in degree `min {|A|, |C|, ⌊(|A| + |C| + 1) / 3⌋} - 1`, with
coefficients in `ℤ` or in every other ring with a homomorphism to `ℤ/3`. (`Acyc R S j` is about
chains with `j` vertices, i.e. of degree `j - 1`.) -/
theorem not_acyc_rookPre [Fintype α] [Fintype β] [LinearOrder ι] (φ : R →+* ZMod 3) {A : Finset α}
    {C : Finset β} (hA : 1 ≤ #A) (hC : 1 ≤ #C) (h3 : 3 ≤ #A + #C) :
    ¬ Acyc R (augFaces (rookPre e A C)) (connBound #A #C) := by
  classical
  have key : ∀ {α β : Type} [Fintype α] [Fintype β] (e : ι ≃ α × β) {A : Finset α}
      {C : Finset β}, #A ≤ #C → 1 ≤ #A → 3 ≤ #A + #C →
      ¬ Acyc R (augFaces (rookPre e A C)) (connBound #A #C) := by
    intro α β _ _ e A C hAC hA h3
    obtain ⟨E, _, ⟨ρ⟩⟩ : ∃ (E : Type) (_ : LinearOrder E), Nonempty (E ≃ Finset (α ⊕ β)) :=
      ⟨_, (exists_linearOrder _).some, ⟨Equiv.refl _⟩⟩
    have hinj : Function.Injective
        fun v => pairEdge ρ (Sum.inl (e v).1) (Sum.inr (e v).2) := pairEdge_square_injective e
    rw [← acyc_iff_of_image R hinj (mem_crossFaces_iff (ρ := ρ) e)]
    exact not_acyc_crossFaces φ hAC hA h3
  rcases le_total #A #C with h | h
  · exact key e h hA h3
  · rw [← rookPre_prodComm, connBound_comm]
    exact key _ h hC (by omega)

omit [LinearOrder E] [DecidableEq α] [DecidableEq β] in
/-- **The connectivity of chessboard complexes.** For a board with rows `A` and columns `C`, not
empty and not both of size one, the chessboard complex is `(k - 1)`-connected if and only if
`k ≤ min {|A|, |C|, ⌊(|A| + |C| + 1) / 3⌋} - 1`. -/
theorem isConnBelow_poly_rookPre_iff [Fintype α] [Fintype β] {A : Finset α} {C : Finset β}
    (hA : 1 ≤ #A) (hC : 1 ≤ #C) (h3 : 3 ≤ #A + #C) {k : ℕ} :
    IsConnBelow k (Nerve.Poly (rookPre e A C)) ↔ k ≤ connBound #A #C - 1 := by
  classical
  have hμ : 1 ≤ connBound #A #C := by unfold connBound; omega
  refine ⟨fun h => ?_, fun h => (isConnBelow_poly_rookPre ⊤ A C
    (PreAbstractSimplicialComplex.le_top _) hμ).mono h⟩
  by_contra hk
  obtain ⟨o⟩ := exists_linearOrder ι
  exact not_acyc_rookPre e (Int.castRingHom (ZMod 3)) hA hC h3
    (isAcyclicBelow_of_isConnBelow (R := ℤ) h o _ (by omega))

end TopComb.GraphComplexes
